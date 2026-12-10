(** Admitting native x86-64 code without trusting the compiler requires a
    fast, decidable [[validator|verifier]] whose acceptance rules can be
    proved sound once in Rocq. This module implements [sfi_valid] over the
    typed x86-64 programs of [AnfSfi.v], separating untrusted abstract-state
    inference in [infer_func] from a single-pass certificate checker in
    [check_func_with]. Because the soundness proof in [AnfSfiSound.v]
    depends only on [check_ins] and [abs_sub], fixpoint inference never
    enters the trusted base.

    Every accepted module enforces four confinement invariants:
    - `%r14` holds the immutable arena base, and every arena access uses
      `disp(%r14, %idx, 2)` with `0 <= disp <= 4092` and a statically
      tracked 32-bit zero-extended index `%idx`.
    - `%rsp` allocates a bounded, aligned fixed [[frame]] `F`, checks
      `anf_stack_limit` before accessing the frame or calling out, never
      writes at or above `F(%rsp)`, and restores `%rsp` before every
      `ret` or tail jump.
    - `%r15` checks `anf_roots_limit` for `4 * R` bytes before accessing
      shadow [[root|roots]], keeps every access within `[0, 4 * R)`, and
      balances `addq` and `subq` around calls.
    - Indirect calls and tail jumps dispatch solely through verified
      `.data.rel.ro` tables after explicit evenness and upper-bound checks
      on `%eax`.

    To keep verification linear on million-instruction modules, [build_env]
    indexes functions, dispatch tables, and runtime helpers into hash-bucketed
    `ZMap` tables, [z32_pack] flattens per-register predicates, and
    [sfi_valid_eq] proves exact equivalence against the list specification. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Nanofil Require Import Maps.
From Backend Require Import Amd64Word.
From Anf Require Import AnfSfi.
Import ListNotations.
Local Open Scope Z_scope.

(** ## Abstract Domain *)

(** Facts known about processor flags at the current PC. *)
Inductive flag_fact : Type :=
| FFNone
| FFStackLim
| FFRootsLim
| FFTestEven
| FFCmpBound (n : Z).

Definition flag_fact_eqb (a b : flag_fact) : bool :=
  match a, b with
  | FFNone, FFNone | FFStackLim, FFStackLim
  | FFRootsLim, FFRootsLim | FFTestEven, FFTestEven => true
  | FFCmpBound x, FFCmpBound y => x =? y
  | _, _ => false
  end.

(** Facts known about `%rbp` during verified indirect dispatch. *)
Inductive rbp_fact : Type :=
| RbpNone
| RbpTable (tbl : string)
| RbpCode (ar : nat).

Definition rbp_fact_eqb (a b : rbp_fact) : bool :=
  match a, b with
  | RbpNone, RbpNone => true
  | RbpTable s1, RbpTable s2 => String.eqb s1 s2
  | RbpCode n1, RbpCode n2 => Nat.eqb n1 n2
  | _, _ => false
  end.

Definition opt_Z_eqb (a b : option Z) : bool :=
  match a, b with
  | None, None => true
  | Some x, Some y => x =? y
  | _, _ => false
  end.

(** Abstract state at a program counter inside a function [f]. *)
Record abs_state := mkabs {
  as_z32 : gpr -> bool;          (* register holds 0 <= v < 2^32 *)
  as_rsp_active : bool;          (* %rsp = entry_sp - F (when F > 0) *)
  as_rsp_checked : bool;         (* entry_sp - F > stack_limit *)
  as_roots_checked : bool;       (* entry_rp + 4 * R <= roots_limit *)
  as_rp_adj : Z;                 (* %r15 = entry_rp + as_rp_adj *)
  as_flag : flag_fact;           (* guard flag fact *)
  as_rax_roots : bool;           (* %rax = entry_rp + 4 * R *)
  as_eax_even : bool;            (* %eax is even (requires as_z32 RAx) *)
  as_eax_bound : option Z;       (* %eax < n (requires as_z32 RAx) *)
  as_rbp : rbp_fact;             (* %rbp holds a verified table or code addr *)
  as_rt_rdi : bool;              (* %rdi = arena_base *)
  as_rt_rsi : option Z           (* %rsi = entry_rp + off *)
}.

(** Materialize a [gpr -> bool] predicate as a flat 1-hop table so repeated
    updates and joins never build nested closure chains in extracted OCaml. *)
Definition z32_pack (m : gpr -> bool) : gpr -> bool :=
  let b0  := m RAx in let b1  := m RBx in let b2  := m RCx in let b3  := m RDx in
  let b4  := m RSi in let b5  := m RDi in let b6  := m RBp in let b7  := m RSp in
  let b8  := m R8  in let b9  := m R9  in let b10 := m R10 in let b11 := m R11 in
  let b12 := m R12 in let b13 := m R13 in let b14 := m R14 in let b15 := m R15 in
  fun r =>
    match r with
    | RAx => b0  | RBx => b1  | RCx => b2  | RDx => b3
    | RSi => b4  | RDi => b5  | RBp => b6  | RSp => b7
    | R8  => b8  | R9  => b9  | R10 => b10 | R11 => b11
    | R12 => b12 | R13 => b13 | R14 => b14 | R15 => b15
    end.

Lemma z32_pack_eq : forall m r, z32_pack m r = m r.
Proof. intros m []; reflexivity. Qed.

Definition z32_set (m : gpr -> bool) (r : gpr) (b : bool) : gpr -> bool :=
  z32_pack (fun r' => if gpr_eqb r r' then b else m r').

Lemma z32_set_eq : forall m r b r',
  z32_set m r b r' = if gpr_eqb r r' then b else m r'.
Proof. intros m r b r'. unfold z32_set. rewrite z32_pack_eq. reflexivity. Qed.

Definition z32_none : gpr -> bool := fun _ => false.

Definition z32_ret : gpr -> bool :=
  z32_set (z32_set (z32_set z32_none RAx true) R12 true) R13 true.

Fixpoint z32_add_args (n : nat) (i : nat) (m : gpr -> bool) : gpr -> bool :=
  match n with
  | O => m
  | S n' =>
      match gpr_arg i with
      | Some r => z32_add_args n' (S i) (z32_set m r true)
      | None => m
      end
  end.

Definition z32_entry (ar : nat) : gpr -> bool :=
  z32_add_args ar 0%nat (z32_set (z32_set z32_none R12 true) R13 true).

(** Initial abstract state at PC 0 of function [f]. *)
Definition entry_abs (f : sfi_func) : abs_state :=
  mkabs (z32_entry (sf_arity f))
        false
        (sf_frame f =? 0)
        (sf_roots f =? 0)
        0
        FFNone
        false
        false
        None
        RbpNone
        false
        None.

(** Check whether all register arguments of arity [ar] (plus R12, R13) are
    known 32-bit zero-extended in [m]. *)
Fixpoint check_arg_z32 (ar : nat) (i : nat) (m : gpr -> bool) : bool :=
  match ar with
  | O => true
  | S ar' =>
      match gpr_arg i with
      | Some r => m r && check_arg_z32 ar' (S i) m
      | None => true
      end
  end.

Definition z32_sub (a b : gpr -> bool) : bool :=
  forallb (fun r => implb (b r) (a r)) all_gprs.

Definition flag_sub (a b : flag_fact) : bool :=
  match b with
  | FFNone => true
  | _ => flag_fact_eqb a b
  end.

Definition bound_sub (a b : option Z) : bool :=
  match b with
  | None => true
  | Some nb => match a with Some na => na <=? nb | None => false end
  end.

Definition rbp_sub (a b : rbp_fact) : bool :=
  match b with
  | RbpNone => true
  | _ => rbp_fact_eqb a b
  end.

Definition rsi_sub (a b : option Z) : bool :=
  match b with
  | None => true
  | Some ob => match a with Some oa => oa =? ob | None => false end
  end.

(** Subsumption [abs_sub a b]: every concrete state satisfying [a] also
    satisfies [b]. *)
Definition abs_sub (a b : abs_state) : bool :=
  z32_sub (as_z32 a) (as_z32 b)
  && Bool.eqb (as_rsp_active a) (as_rsp_active b)
  && implb (as_rsp_checked b) (as_rsp_checked a)
  && implb (as_roots_checked b) (as_roots_checked a)
  && (as_rp_adj a =? as_rp_adj b)
  && flag_sub (as_flag a) (as_flag b)
  && implb (as_rax_roots b) (as_rax_roots a)
  && implb (as_eax_even b) (as_eax_even a)
  && bound_sub (as_eax_bound a) (as_eax_bound b)
  && rbp_sub (as_rbp a) (as_rbp b)
  && implb (as_rt_rdi b) (as_rt_rdi a)
  && rsi_sub (as_rt_rsi a) (as_rt_rsi b).

(** Pointwise join used during inference (never trusted by soundness). *)
Definition abs_join (a b : abs_state) : option abs_state :=
  if negb (Bool.eqb (as_rsp_active a) (as_rsp_active b)) then None
  else if negb (as_rp_adj a =? as_rp_adj b) then None
  else
    Some (mkabs
      (z32_pack (fun r => as_z32 a r && as_z32 b r))
      (as_rsp_active a)
      (as_rsp_checked a && as_rsp_checked b)
      (as_roots_checked a && as_roots_checked b)
      (as_rp_adj a)
      (if flag_fact_eqb (as_flag a) (as_flag b) then as_flag a else FFNone)
      (as_rax_roots a && as_rax_roots b)
      (as_eax_even a && as_eax_even b)
      (match as_eax_bound a, as_eax_bound b with
       | Some x, Some y => Some (Z.max x y)
       | _, _ => None
       end)
      (if rbp_fact_eqb (as_rbp a) (as_rbp b) then as_rbp a else RbpNone)
      (as_rt_rdi a && as_rt_rdi b)
      (match as_rt_rsi a, as_rt_rsi b with
       | Some x, Some y => if x =? y then Some x else None
       | _, _ => None
       end)).

(** ## Abstract State Transformers *)

(** Registers that general 32-bit ALU/mov instructions may write: never
    `%rsp`, `%r14` (arena base), or `%r15` (shadow-root pointer). *)
Definition writable_gpr32 (r : gpr) : bool :=
  negb (gpr_eqb r RSp || gpr_eqb r R14 || gpr_eqb r R15).

(** Update abstract state after writing a 32-bit value to register [dst]. *)
Definition abs_write32 (a : abs_state) (dst : gpr) : abs_state :=
  mkabs
    (z32_set (as_z32 a) dst true)
    (as_rsp_active a)
    (as_rsp_checked a)
    (as_roots_checked a)
    (as_rp_adj a)
    FFNone
    (if gpr_eqb dst RAx then false else as_rax_roots a)
    (if gpr_eqb dst RAx then false else as_eax_even a)
    (if gpr_eqb dst RAx then None else as_eax_bound a)
    (if gpr_eqb dst RBp then RbpNone else as_rbp a)
    (if gpr_eqb dst RDi then false else as_rt_rdi a)
    (if gpr_eqb dst RSi then None else as_rt_rsi a).

(** Update abstract state after updating flags only. *)
Definition abs_set_flag (a : abs_state) (ff : flag_fact) : abs_state :=
  mkabs
    (as_z32 a) (as_rsp_active a) (as_rsp_checked a) (as_roots_checked a)
    (as_rp_adj a) ff (as_rax_roots a) (as_eax_even a) (as_eax_bound a)
    (as_rbp a) (as_rt_rdi a) (as_rt_rsi a).

(** Update abstract state after an unguarded 64-bit write to [dst]. *)
Definition abs_clobber64 (a : abs_state) (dst : gpr) : abs_state :=
  mkabs
    (z32_set (as_z32 a) dst false)
    (as_rsp_active a) (as_rsp_checked a) (as_roots_checked a)
    (as_rp_adj a) FFNone
    (if gpr_eqb dst RAx then false else as_rax_roots a)
    (if gpr_eqb dst RAx then false else as_eax_even a)
    (if gpr_eqb dst RAx then None else as_eax_bound a)
    (if gpr_eqb dst RBp then RbpNone else as_rbp a)
    (if gpr_eqb dst RDi then false else as_rt_rdi a)
    (if gpr_eqb dst RSi then None else as_rt_rsi a).

(** State immediately after a verified direct, indirect, or runtime call returns. *)
Definition abs_after_call (a : abs_state) : abs_state :=
  mkabs z32_ret
        (as_rsp_active a) (as_rsp_checked a) (as_roots_checked a)
        (as_rp_adj a) FFNone false false None RbpNone false None.

(** ## Operand Safety Checks *)

(** Number of caller-allocated outgoing stack argument bytes guaranteed
    on entry to a function of arity [ar]. *)
Definition incoming_stack_bytes (ar : nat) : Z :=
  8 * Z.of_nat (ar - 6).

(** Check that a 32-bit stack read at [off(%rsp)] is within the current
    frame `[0, F)` or within the caller's read-only incoming argument
    area `[F + 8, F + 8 + incoming_stack_bytes ar)`. *)
Definition check_stack_read (f : sfi_func) (a : abs_state) (off : Z) : bool :=
  let own := as_rsp_active a && as_rsp_checked a && (0 <=? off) && (off + 4 <=? sf_frame f) in
  let in_base := if as_rsp_active a then sf_frame f + 8 else 8 in
  let inc := (in_base <=? off) && (off + 4 <=? in_base + incoming_stack_bytes (sf_arity f)) in
  own || inc.

(** Check that a 32-bit stack write at [off(%rsp)] is strictly inside
    the function's own frame `[0, F)` — never touching the saved return
    address at `F(%rsp)`. *)
Definition check_stack_write (f : sfi_func) (a : abs_state) (off : Z) : bool :=
  as_rsp_active a && as_rsp_checked a && (0 <=? off) && (off + 4 <=? sf_frame f).

(** Check that a 32-bit shadow-root access at [off(%r15)] lies in
    `[0, 4 * R)` after the roots-limit check, with `%r15` unadjusted. *)
Definition check_root_access (f : sfi_func) (a : abs_state) (off : Z) : bool :=
  as_roots_checked a && (as_rp_adj a =? 0) && (0 <=? off) && (off + 4 <=? 4 * sf_roots f).

(** Check that a 32-bit arena access `disp(%r14, %idx, 2)` satisfies
    `0 <= disp <= 4092` and `%idx` is 32-bit zero-extended. *)
Definition check_arena_access (a : abs_state) (disp : Z) (idx : gpr) : bool :=
  (0 <=? disp) && (disp <=? 4092) && as_z32 a idx.

Definition check_op32 (f : sfi_func) (a : abs_state) (o : op32) : bool :=
  match o with
  | O32Imm _ | O32Reg _ => true
  | O32Stack off => check_stack_read f a off
  | O32Root off => check_root_access f a off
  | O32Arena disp idx => check_arena_access a disp idx
  end.

(** ## Indexed Program Environment

    Looking up functions, dispatch tables, and runtime helpers linearly
    in [sp_funcs], [sp_tables], and [sp_rt] is quadratic on large modules.
    We index all three into hash-bucketed balanced [ZMap]s once per module
    and prove exact lookup equality against the list specifications. *)

Definition smap (A : Type) : Type := ZMap.t (list (string * A)).

Definition smap_empty {A : Type} : smap A := ZMap.empty _.

Fixpoint slookup {A : Type} (k : string) (ps : list (string * A)) : option A :=
  match ps with
  | [] => None
  | (k', v) :: rest => if String.eqb k' k then Some v else slookup k rest
  end.

Definition smap_find {A : Type} (k : string) (m : smap A) : option A :=
  match ZMap.find (string_hash k 0) m with
  | Some b => slookup k b
  | None => None
  end.

Definition smap_add {A : Type} (k : string) (v : A) (m : smap A) : smap A :=
  let h := string_hash k 0 in
  let b := match ZMap.find h m with Some xs => xs | None => [] end in
  ZMap.add h ((k, v) :: b) m.

Definition smap_of_list {A : Type} (key : A -> string) (xs : list A) : smap A :=
  fold_left (fun m x => smap_add (key x) x m) (rev xs) smap_empty.

Lemma smap_find_empty : forall A k, smap_find k (@smap_empty A) = None.
Proof. intros A k. unfold smap_find, smap_empty. rewrite ZF.empty_o. reflexivity. Qed.

Lemma smap_find_add : forall A k k' (v : A) m,
  smap_find k (smap_add k' v m) = if String.eqb k' k then Some v else smap_find k m.
Proof.
  intros A k k' v m. unfold smap_find, smap_add.
  destruct (Z.eq_dec (string_hash k' 0) (string_hash k 0)) as [Eh | Eh].
  - rewrite ZF.add_eq_o by exact Eh.
    simpl. destruct (String.eqb k' k) eqn:Es; [reflexivity |].
    rewrite <- Eh. destruct (ZMap.find (string_hash k' 0) m); reflexivity.
  - rewrite ZF.add_neq_o by exact Eh.
    destruct (String.eqb k' k) eqn:Es; [| reflexivity].
    apply String.eqb_eq in Es. subst. contradiction.
Qed.

Lemma find_app_list : forall A (f : A -> bool) xs ys,
  find f (xs ++ ys) = match find f xs with Some x => Some x | None => find f ys end.
Proof.
  intros A f xs ys. induction xs as [| x xs IH]; simpl; [reflexivity |].
  destruct (f x); [reflexivity | exact IH].
Qed.

Lemma smap_find_fold_left : forall A (key : A -> string) xs m k,
  smap_find k (fold_left (fun acc x => smap_add (key x) x acc) xs m) =
  match find (fun x => String.eqb (key x) k) (rev xs) with
  | Some x => Some x
  | None => smap_find k m
  end.
Proof.
  intros A key xs. induction xs as [| x xs IH]; intros m k; simpl; [reflexivity |].
  rewrite IH, find_app_list, smap_find_add. simpl.
  destruct (find (fun y => String.eqb (key y) k) (rev xs)); [reflexivity |].
  destruct (String.eqb (key x) k); reflexivity.
Qed.

Lemma smap_find_of_list : forall A (key : A -> string) xs k,
  smap_find k (smap_of_list key xs) = find (fun x => String.eqb (key x) k) xs.
Proof.
  intros A key xs k. unfold smap_of_list.
  rewrite smap_find_fold_left, rev_involutive, smap_find_empty.
  destruct (find (fun x => String.eqb (key x) k) xs); reflexivity.
Qed.

Record sfi_env := mksfienv {
  se_funcs : smap sfi_func;
  se_tables : smap (sfi_table * Z);
  se_rt : smap rt_entry
}.

Definition build_env (p : sfi_prog) : sfi_env :=
  mksfienv
    (smap_of_list sf_name (sp_funcs p))
    (smap_of_list (fun x => st_name (fst x))
                  (map (fun t => (t, 2 * Z.of_nat (length (st_entries t)))) (sp_tables p)))
    (smap_of_list rt_sym (sp_rt p)).

Lemma env_find_func : forall p k,
  smap_find k (se_funcs (build_env p)) = find_func p k.
Proof. intros p k. unfold build_env, find_func; simpl. apply smap_find_of_list. Qed.

Lemma env_find_rt : forall p k,
  smap_find k (se_rt (build_env p)) = find_rt p k.
Proof. intros p k. unfold build_env, find_rt; simpl. apply smap_find_of_list. Qed.

Lemma find_map_table : forall ts k,
  find (fun x : sfi_table * Z => String.eqb (st_name (fst x)) k)
       (map (fun t => (t, 2 * Z.of_nat (length (st_entries t)))) ts) =
  option_map (fun t => (t, 2 * Z.of_nat (length (st_entries t))))
             (find (fun t => String.eqb (st_name t) k) ts).
Proof.
  intros ts k. induction ts as [| t ts IH]; simpl; [reflexivity |].
  destruct (String.eqb (st_name t) k); [reflexivity | exact IH].
Qed.

Lemma env_find_table : forall p k,
  smap_find k (se_tables (build_env p)) =
  option_map (fun t => (t, 2 * Z.of_nat (length (st_entries t)))) (find_table p k).
Proof.
  intros p k. unfold build_env, find_table; simpl.
  rewrite smap_find_of_list. apply find_map_table.
Qed.

(** ## Single-Instruction Verification *)

(** Parameterized single-instruction checker, instantiated either with
    specification list lookups ([check_ins]) or indexed O(1) maps
    ([check_ins_env]). *)
Definition check_ins_with
    (fn_of : string -> option sfi_func)
    (tbl_of : string -> option (sfi_table * Z))
    (rt_of : string -> option rt_entry)
    (f : sfi_func) (flen : nat) (pc : nat) (a : abs_state) (ins : sfi_ins)
  : option (list (nat * abs_state)) :=
  let next a' := Some [(S pc, a')] in
  let check_call_env (callee_ar : nat) : bool :=
    (0 <? sf_frame f) && as_rsp_active a && as_rsp_checked a
    && (0 <=? as_rp_adj a) && (as_rp_adj a <=? 4 * sf_roots f)
    && (as_rp_adj a mod 4 =? 0)
    && implb (0 <? as_rp_adj a) (as_roots_checked a)
    && (incoming_stack_bytes callee_ar <=? sf_frame f)
    && check_arg_z32 callee_ar 0%nat (as_z32 a)
    && as_z32 a R12 && as_z32 a R13 in
  let check_tail_env (callee_ar : nat) : bool :=
    negb (as_rsp_active a) && (as_rp_adj a =? 0)
    && (callee_ar <=? 6)%nat
    && check_arg_z32 callee_ar 0%nat (as_z32 a)
    && as_z32 a R12 && as_z32 a R13 in
  match ins with
  | IMov32 src dst =>
      if writable_gpr32 dst && check_op32 f a src then next (abs_write32 a dst) else None
  | ILea32DoubleR12 dst =>
      if writable_gpr32 dst then next (abs_write32 a dst) else None
  | IAlu32 _ src dst =>
      if writable_gpr32 dst && check_op32 f a src then next (abs_write32 a dst) else None
  | IImul32Imm _ _ dst =>
      if writable_gpr32 dst then next (abs_write32 a dst) else None
  | INeg32 dst =>
      if writable_gpr32 dst then next (abs_write32 a dst) else None
  | ISetccAl _ =>
      next (abs_clobber64 a RAx)
  | IMovzblAl dst =>
      if writable_gpr32 dst then next (abs_write32 a dst) else None
  | IStoreStack32 _ off =>
      if check_stack_write f a off then next a else None
  | IStoreRoot32 _ off =>
      if check_root_access f a off then next a else None
  | IStoreArena32 _ disp idx =>
      if check_arena_access a disp idx then next a else None
  | ICmp32 rhs lhs =>
      if check_op32 f a rhs && check_op32 f a lhs then
        let ff :=
          match rhs, lhs with
          | O32Imm k, O32Reg RAx =>
              if as_z32 a RAx && (0 <=? k) && (k <? 2 ^ 32) then FFCmpBound k else FFNone
          | _, _ => FFNone
          end in
        next (abs_set_flag a ff)
      else None
  | ITest32 rhs lhs =>
      let ff :=
        match rhs, lhs with
        | IRImm k, IRReg RAx =>
            if (k =? 1) && as_z32 a RAx then FFTestEven else FFNone
        | _, _ => FFNone
        end in
      next (abs_set_flag a ff)
  | ISubRsp n =>
      if (n =? sf_frame f) && (0 <? n) && negb (as_rsp_active a) && (as_rp_adj a =? 0) then
        next (mkabs (z32_set (as_z32 a) RSp false) true false (as_roots_checked a) 0 FFNone
                    (as_rax_roots a) (as_eax_even a) (as_eax_bound a) (as_rbp a)
                    (as_rt_rdi a) (as_rt_rsi a))
      else None
  | IAddRsp n =>
      if (n =? sf_frame f) && (0 <? n) && as_rsp_active a && (as_rp_adj a =? 0) then
        next (mkabs (z32_set (as_z32 a) RSp false) false (as_rsp_checked a) (as_roots_checked a) 0 FFNone
                    (as_rax_roots a) (as_eax_even a) (as_eax_bound a) (as_rbp a)
                    (as_rt_rdi a) (as_rt_rsi a))
      else None
  | ICmpStackLimit =>
      if as_rsp_active a then next (abs_set_flag a FFStackLim) else None
  | ILeaRoot off dst =>
      if (as_rp_adj a =? 0) && (0 <=? off) && (off <=? 4 * sf_roots f) && (off mod 4 =? 0) then
        if gpr_eqb dst RAx then
          let a' := abs_clobber64 a RAx in
          next (mkabs (as_z32 a') (as_rsp_active a') (as_rsp_checked a') (as_roots_checked a')
                      0 FFNone (off =? 4 * sf_roots f) false None (as_rbp a')
                      (as_rt_rdi a') (as_rt_rsi a'))
        else if gpr_eqb dst RSi then
          let a' := abs_clobber64 a RSi in
          next (mkabs (as_z32 a') (as_rsp_active a') (as_rsp_checked a') (as_roots_checked a')
                      0 FFNone (as_rax_roots a') (as_eax_even a') (as_eax_bound a') (as_rbp a')
                      (as_rt_rdi a') (Some off))
        else None
      else None
  | ICmpRootsLimit =>
      if as_rax_roots a && (as_rp_adj a =? 0) then next (abs_set_flag a FFRootsLim) else None
  | IAddR15 n =>
      if (as_rp_adj a =? 0) && as_roots_checked a && (0 <? n) && (n <=? 4 * sf_roots f) && (n mod 4 =? 0) then
        next (mkabs (z32_set (as_z32 a) R15 false) (as_rsp_active a) (as_rsp_checked a) true n FFNone
                    false (as_eax_even a) (as_eax_bound a) (as_rbp a)
                    (as_rt_rdi a) None)
      else None
  | ISubR15 n =>
      if (as_rp_adj a =? n) && (0 <? n) then
        next (mkabs (z32_set (as_z32 a) R15 false) (as_rsp_active a) (as_rsp_checked a) (as_roots_checked a) 0 FFNone
                    false (as_eax_even a) (as_eax_bound a) (as_rbp a)
                    (as_rt_rdi a) None)
      else None
  | IMovR14Rdi =>
      let a' := abs_clobber64 a RDi in
      next (mkabs (as_z32 a') (as_rsp_active a') (as_rsp_checked a') (as_roots_checked a')
                  (as_rp_adj a') FFNone (as_rax_roots a') (as_eax_even a') (as_eax_bound a')
                  (as_rbp a') true (as_rt_rsi a'))
  | IMovR15Rsi =>
      if as_rp_adj a =? 0 then
        let a' := abs_clobber64 a RSi in
        next (mkabs (as_z32 a') (as_rsp_active a') (as_rsp_checked a') (as_roots_checked a')
                    0 FFNone (as_rax_roots a') (as_eax_even a') (as_eax_bound a')
                    (as_rbp a') (as_rt_rdi a') (Some 0))
      else None
  | ILeaTable tbl =>
      match tbl_of tbl with
      | None => None
      | Some _ =>
          let a' := abs_clobber64 a RBp in
          next (mkabs (as_z32 a') (as_rsp_active a') (as_rsp_checked a') (as_roots_checked a')
                      (as_rp_adj a') FFNone (as_rax_roots a') (as_eax_even a') (as_eax_bound a')
                      (RbpTable tbl) (as_rt_rdi a') (as_rt_rsi a'))
      end
  | ILoadTableInd =>
      match as_rbp a, as_eax_bound a with
      | RbpTable tbl, Some bnd =>
          match tbl_of tbl with
          | Some (t, tlim) =>
              if as_z32 a RAx && as_eax_even a && (bnd <=? tlim) then
                let a' := abs_clobber64 a RBp in
                next (mkabs (as_z32 a') (as_rsp_active a') (as_rsp_checked a') (as_roots_checked a')
                            (as_rp_adj a') FFNone (as_rax_roots a') (as_eax_even a') (as_eax_bound a')
                            (RbpCode (st_arity t)) (as_rt_rdi a') (as_rt_rsi a'))
              else None
          | None => None
          end
      | _, _ => None
      end
  | IJmp TTrap => Some []
  | IJmp (TLocal pc') =>
      if (as_rp_adj a =? 0) && (pc' <? flen)%nat then Some [(pc', a)] else None
  | IJcc cc TTrap =>
      let a_fall :=
        match cc, as_flag a with
        | CBE, FFStackLim =>
            mkabs (as_z32 a) (as_rsp_active a) true (as_roots_checked a) (as_rp_adj a) FFNone
                  (as_rax_roots a) (as_eax_even a) (as_eax_bound a) (as_rbp a) (as_rt_rdi a) (as_rt_rsi a)
        | CA, FFRootsLim =>
            mkabs (as_z32 a) (as_rsp_active a) (as_rsp_checked a) true (as_rp_adj a) FFNone
                  (as_rax_roots a) (as_eax_even a) (as_eax_bound a) (as_rbp a) (as_rt_rdi a) (as_rt_rsi a)
        | CNE, FFTestEven =>
            mkabs (as_z32 a) (as_rsp_active a) (as_rsp_checked a) (as_roots_checked a) (as_rp_adj a) FFNone
                  (as_rax_roots a) true (as_eax_bound a) (as_rbp a) (as_rt_rdi a) (as_rt_rsi a)
        | CAE, FFCmpBound k =>
            mkabs (as_z32 a) (as_rsp_active a) (as_rsp_checked a) (as_roots_checked a) (as_rp_adj a) FFNone
                  (as_rax_roots a) (as_eax_even a) (Some k) (as_rbp a) (as_rt_rdi a) (as_rt_rsi a)
        | _, _ => abs_set_flag a FFNone
        end in
      next a_fall
  | IJcc _ (TLocal pc') =>
      if (as_rp_adj a =? 0) && (pc' <? flen)%nat then
        let a' := abs_set_flag a FFNone in
        Some [(pc', a'); (S pc, a')]
      else None
  | ITailDirect fn =>
      match fn_of fn with
      | Some cf => if check_tail_env (sf_arity cf) then Some [] else None
      | None => None
      end
  | ITailInd =>
      match as_rbp a with
      | RbpCode ar => if check_tail_env ar then Some [] else None
      | _ => None
      end
  | ICallDirect fn =>
      match fn_of fn with
      | Some cf => if check_call_env (sf_arity cf) then next (abs_after_call a) else None
      | None => None
      end
  | ICallInd =>
      match as_rbp a with
      | RbpCode ar => if check_call_env ar then next (abs_after_call a) else None
      | _ => None
      end
  | ICallRt sym =>
      match rt_of sym, as_rt_rsi a with
      | Some rte, Some off =>
          let need := if rt_collects rte then off + 4 else off in
          if (0 <? sf_frame f) && as_rsp_active a && as_rsp_checked a && (as_rp_adj a =? 0)
             && as_rt_rdi a && (0 <=? off) && (need <=? 4 * sf_roots f)
             && implb (0 <? need) (as_roots_checked a)
             && as_z32 a R12 && as_z32 a R13 then
            next (abs_after_call a)
          else None
      | _, _ => None
      end
  | IRet =>
      if negb (as_rsp_active a) && (as_rp_adj a =? 0)
         && as_z32 a RAx && as_z32 a R12 && as_z32 a R13 then
        Some []
      else None
  | IUd2 => Some []
  | IBad => None
  end.

(** Specification single-instruction checker over [sfi_prog]. *)
Definition check_ins (p : sfi_prog) (f : sfi_func) (pc : nat) (a : abs_state) (ins : sfi_ins)
  : option (list (nat * abs_state)) :=
  check_ins_with
    (find_func p)
    (fun s => option_map (fun t => (t, 2 * Z.of_nat (length (st_entries t)))) (find_table p s))
    (find_rt p)
    f (length (sf_code f)) pc a ins.

(** Indexed single-instruction checker over [sfi_env]. *)
Definition check_ins_env (env : sfi_env) (f : sfi_func) (flen : nat) (pc : nat) (a : abs_state) (ins : sfi_ins)
  : option (list (nat * abs_state)) :=
  check_ins_with
    (fun s => smap_find s (se_funcs env))
    (fun s => smap_find s (se_tables env))
    (fun s => smap_find s (se_rt env))
    f flen pc a ins.

Lemma check_ins_env_eq : forall p f pc a ins,
  check_ins_env (build_env p) f (length (sf_code f)) pc a ins = check_ins p f pc a ins.
Proof.
  intros p f pc a ins.
  unfold check_ins_env, check_ins, check_ins_with.
  destruct ins; try reflexivity.
  - rewrite env_find_table. reflexivity.
  - destruct (as_rbp a), (as_eax_bound a); try reflexivity.
    rewrite env_find_table. reflexivity.
  - rewrite env_find_func. reflexivity.
  - rewrite env_find_func. reflexivity.
  - rewrite env_find_rt. reflexivity.
Qed.

(** ## Certificate Checking and Inference *)

(** Function header well-formedness: bounded, aligned frame and roots. *)
Definition func_header_ok (f : sfi_func) : bool :=
  let F := sf_frame f in
  let R := sf_roots f in
  ((F =? 0) || ((0 <? F) && (F <=? max_frame_bytes) && (F mod 16 =? 8)))
  && (0 <=? R) && (4 * R <=? max_root_bytes)
  && (0 <? Z.of_nat (length (sf_code f))).

(** Check a proposed map [inv] of abstract states for function [f] against [env]. *)
Definition check_func_with_env (env : sfi_env) (f : sfi_func) (inv : ZMap.t abs_state) : bool :=
  let n := length (sf_code f) in
  func_header_ok f
  && match ZMap.find 0 inv with
     | Some a0 => abs_sub (entry_abs f) a0
     | None => false
     end
  && fst (fold_left
            (fun acc ins =>
               let '(ok, pc) := acc in
               if negb ok then (false, S pc)
               else
                 match ZMap.find (Z.of_nat pc) inv with
                 | None => (true, S pc)  (* unreachable dead instruction *)
                 | Some a =>
                     match check_ins_env env f n pc a ins with
                     | None => (false, S pc)
                     | Some succs =>
                         let ok_s :=
                           forallb (fun s =>
                                      let '(npc, na) := s in
                                      (npc <? n)%nat
                                      && match ZMap.find (Z.of_nat npc) inv with
                                         | Some ta => abs_sub na ta
                                         | None => false
                                         end) succs in
                         (ok_s, S pc)
                     end
                 end)
            (sf_code f) (true, 0%nat)).

(** Specification certificate checker over [sfi_prog]. *)
Definition check_func_with (p : sfi_prog) (f : sfi_func) (inv : ZMap.t abs_state) : bool :=
  let n := length (sf_code f) in
  func_header_ok f
  && match ZMap.find 0 inv with
     | Some a0 => abs_sub (entry_abs f) a0
     | None => false
     end
  && fst (fold_left
            (fun acc ins =>
               let '(ok, pc) := acc in
               if negb ok then (false, S pc)
               else
                 match ZMap.find (Z.of_nat pc) inv with
                 | None => (true, S pc)  (* unreachable dead instruction *)
                 | Some a =>
                     match check_ins p f pc a ins with
                     | None => (false, S pc)
                     | Some succs =>
                         let ok_s :=
                           forallb (fun s =>
                                      let '(npc, na) := s in
                                      (npc <? n)%nat
                                      && match ZMap.find (Z.of_nat npc) inv with
                                         | Some ta => abs_sub na ta
                                         | None => false
                                         end) succs in
                         (ok_s, S pc)
                     end
                 end)
            (sf_code f) (true, 0%nat)).

Lemma fold_left_ext : forall A B (f g : A -> B -> A) xs acc,
  (forall a b, f a b = g a b) ->
  fold_left f xs acc = fold_left g xs acc.
Proof.
  intros A B f g xs. induction xs as [| x xs IH]; intros acc Hfg; simpl; [reflexivity |].
  rewrite Hfg. apply IH. exact Hfg.
Qed.

Lemma check_func_with_env_eq : forall p f inv,
  check_func_with_env (build_env p) f inv = check_func_with p f inv.
Proof.
  intros p f inv. unfold check_func_with_env, check_func_with.
  f_equal. f_equal.
  apply fold_left_ext. intros [ok pc] ins.
  destruct ok; [| reflexivity].
  destruct (ZMap.find (Z.of_nat pc) inv) as [a |]; [| reflexivity].
  rewrite check_ins_env_eq. reflexivity.
Qed.

(** Untrusted worklist inference of [inv] for function [f] using [env]. *)
Definition infer_func_env (env : sfi_env) (f : sfi_func) : ZMap.t abs_state :=
  let n := length (sf_code f) in
  let code_m :=
    snd (fold_left (fun acc ins => (S (fst acc), ZMap.add (Z.of_nat (fst acc)) ins (snd acc)))
                   (sf_code f) (0%nat, ZMap.empty sfi_ins)) in
  let push_succ (st : ZMap.t abs_state * list nat) (s : nat * abs_state)
    : ZMap.t abs_state * list nat :=
    let '(inv, wl) := st in
    let '(npc, na) := s in
    if negb (npc <? n)%nat then st
    else
      let k := Z.of_nat npc in
      match ZMap.find k inv with
      | None => (ZMap.add k na inv, npc :: wl)
      | Some old =>
          if abs_sub na old then st
          else match abs_join old na with
               | Some j => (ZMap.add k j inv, npc :: wl)
               | None => st  (* conflict: checker will reject *)
               end
      end in
  let fix go (fuel : nat) (inv : ZMap.t abs_state) (wl : list nat) : ZMap.t abs_state :=
    match fuel, wl with
    | O, _ | _, [] => inv
    | S fuel', pc :: wl' =>
        match ZMap.find (Z.of_nat pc) inv, ZMap.find (Z.of_nat pc) code_m with
        | Some a, Some ins =>
            match check_ins_env env f n pc a ins with
            | None => inv
            | Some succs =>
                let '(inv', wl'') := fold_left push_succ succs (inv, wl') in
                go fuel' inv' wl''
            end
        | _, _ => go fuel' inv wl'
        end
    end in
  let init := ZMap.add 0 (entry_abs f) (ZMap.empty abs_state) in
  go (16 * n + 64)%nat init [0%nat].

Definition infer_func (p : sfi_prog) (f : sfi_func) : ZMap.t abs_state :=
  infer_func_env (build_env p) f.

Definition check_func_env (env : sfi_env) (f : sfi_func) : bool :=
  check_func_with_env env f (infer_func_env env f).

Definition check_func (p : sfi_prog) (f : sfi_func) : bool :=
  check_func_with p f (infer_func p f).

Lemma check_func_env_eq : forall p f,
  check_func_env (build_env p) f = check_func p f.
Proof.
  intros p f. unfold check_func_env, check_func, infer_func.
  apply check_func_with_env_eq.
Qed.

(** Check that every `.data.rel.ro` dispatch table has valid length and
    points solely to verified functions of its declared arity. *)
Definition check_table_env (env : sfi_env) (t : sfi_table) : bool :=
  (Z.of_nat (length (st_entries t)) <? 2 ^ 29)
  && forallb (fun fn =>
                match smap_find fn (se_funcs env) with
                | Some f => Nat.eqb (sf_arity f) (st_arity t)
                | None => false
                end) (st_entries t).

Definition check_table (p : sfi_prog) (t : sfi_table) : bool :=
  (Z.of_nat (length (st_entries t)) <? 2 ^ 29)
  && forallb (fun fn =>
                match find_func p fn with
                | Some f => Nat.eqb (sf_arity f) (st_arity t)
                | None => false
                end) (st_entries t).

Lemma check_table_env_eq : forall p t,
  check_table_env (build_env p) t = check_table p t.
Proof.
  intros p t. unfold check_table_env, check_table. f_equal.
  induction (st_entries t) as [| fn rest IH]; cbn [forallb]; [reflexivity |].
  rewrite env_find_func, IH. reflexivity.
Qed.

(** Top-level decidable SFI verifier using pre-indexed O(1) lookup tables. *)
Definition sfi_valid (p : sfi_prog) : bool :=
  let env := build_env p in
  forallb (check_table_env env) (sp_tables p)
  && forallb (check_func_env env) (sp_funcs p).

Lemma sfi_valid_eq : forall p,
  sfi_valid p = forallb (check_table p) (sp_tables p) && forallb (check_func p) (sp_funcs p).
Proof.
  intro p. unfold sfi_valid. f_equal.
  - induction (sp_tables p) as [| t rest IH]; cbn [forallb]; [reflexivity |].
    rewrite check_table_env_eq, IH. reflexivity.
  - induction (sp_funcs p) as [| f rest IH]; cbn [forallb]; [reflexivity |].
    rewrite check_func_env_eq, IH. reflexivity.
Qed.
