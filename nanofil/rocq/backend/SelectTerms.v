(** The processor and the IR describe the same call in different ways.
    Selection relates their arguments, memory accesses and outcomes. *)

From Stdlib Require Import List String ZArith.
From Backend Require Import Asm Layout Amd64Machine Amd64Procedure.
From Backend Require EmitObject.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics.
From Backend Require Import Located LocatedAllocation.
Import ListNotations.

(** ## What an access needs

    A [[raw-access|raw access]] uses a pointer or a [[proof]] that the
    instruction names. A variadic function can also read its fixed
    arguments from a [[snapshot]]. To read the next argument, [VaArg]
    uses the capability stored beside the cursor in the list. *)

(** A data getter reads two words that the file reserves in its BSS.
    The symbol prefix alone proves nothing. The assembly must reserve
    the pair, and the linker must resolve the word that the getter reads. *)
Definition getter_read (rt : Amd64Flow.linkage) (code : list line) (p n : Z) (need : rights) :=
  need = Read /\ n = 8%Z /\ exists (name : string) (d : Z) before after,
    let gp := (".LpizlonatedGP_" ++ name)%string in
    (d = 0%Z \/ d = 8%Z) /\ linked_word rt gp d = Some p /\
    code = (before ++ Dir (DSection SBss) :: Dir (DP2align (LInt 4)) ::
      Label (LSym gp) :: Dir (DZero (LInt 16)) :: after)%list.

(** The adapter reads the private entry address from the word after
    the aligned function object. The linker must resolve that exact word. *)
Definition body_read (rt : Amd64Flow.linkage) (code : list line) (p n : Z) (need : rights) :=
  need = Read /\ n = 8%Z /\ exists name sig before after,
      let body := (impl_symbol 0 name ++ ".body")%string in
      linked_word rt body 0 = Some p /\
      code = (before ++ [Dir (DSection SDataRelRo); Dir (DP2align (LInt 4))] ++
        EmitObject.function_object_data (function_object_symbol name) None (impl_symbol 0 name) 0 ++
        [Label (LSym body); quad_sym (impl_symbol sig name)] ++ after)%list.

Definition file_read rt code p n need := getter_read rt code p n need \/ body_read rt code p n need.

(** Even at a linked cache word, the getter has no permission to write. *)
Example cache_write_denied rt code p : ~ file_read rt code p 8 Write.
Proof. intros [[Bad _]|[Bad _]]; discriminate. Qed.

(** A positive range cannot fit in a freed object. We also require the
    live bit explicitly so the statement does not depend on callers
    remembering that a freed object's bounds coincide. *)
Definition grants m p c n need :=
  (0 < n)%Z /\ access_res m p c n need 1 = Some ok /\ exists b obj,
    (c = Obj b \/ c = Ro b) /\ object_region b (m_regions m) = Some obj /\ r_life obj = Live.

(** A check inspects one pointer. Earlier proofs and other arguments
    of a call give it no authority to inspect their headers. A folded
    flight must reach the check before the guard reads the header.
    Selection refuses functions that use setjmp, so this rule does
    not cover the check on a jump buffer. The rule identifies the
    operands of [CheckAhead], [RenewIf] and [CheckLimit] even though
    [source_check] currently refuses those three operations. *)
Definition checked_operand (f : func) (pt : point) : option name :=
  match pt with
  | Exec _ (Let _ A (Check _ _ _ _ | CheckAhead _ _ _ _ _) [Tmp q] :: _) _
  | Exec _ (Let _ A (Renew _ _ _ _ | HalfCheck _ _ _ _ _) [Tmp _; Tmp q] :: _) _
  | Exec _ (Let _ A (RenewHull _ _ _ _) [Tmp _; Tmp _; Tmp q] :: _) _
  | Exec _ (Let _ A (RenewIf _ _ _ _ | CheckLimit _ _ _ _) [Tmp q; Tmp _] :: _) _
  | Exec _ (Let _ W (SpanTest _ _) [Tmp q] :: _) _
  | Exec _ (Let _ F CheckFunction [Tmp q] :: _) _ => Some q
  | Exec _ [] (JRet (Tmp q)) => match fn_ret f with RData => Some q | _ => None end
  | _ => None
  end.

Lemma checked_use f pt q : checked_operand f pt = Some q -> In q (next_uses pt).
Proof.
  unfold checked_operand.
  repeat match goal with
  | |- None = Some _ -> _ => discriminate
  | |- Some _ = Some _ -> _ => intro E; injection E as <-; simpl; auto
  | |- context [match ?x with _ => _ end] => destruct x
  end.
Qed.

(** A check may read the bound, tag word or flag bytes of the handle
    it inspects. It may neither write there nor read the object body. *)
Definition operand_kind cap b := (exists k i, cap = Special k i /\ b = addr i) \/ cap = OpaqueFn b.

Definition operand_header f pt (e : env) (p n : Z) need :=
  need = Read /\ exists q a cap b,
    checked_operand f pt = Some q /\ lookup q e = Some (WPtr (mkPtr a cap)) /\
    operand_kind cap b /\
    ((n = 8 /\ (p = b-16 \/ p = b-8)) \/ (n = 1 /\ (p = b-2 \/ (p = b-1 /\ cap <> OpaqueFn b))))%Z.

Definition access_through (e : env) (m : mem) (uses : list name)
    (p n : Z) (need : rights) : Prop :=
  exists q a c, In q uses /\ lookup q e = Some (WPtr (mkPtr a c)) /\
    grants m p c n need.

(** The IR already knows the values of the named arguments. The
    processor must fetch them from the [[snapshot]] as the function
    starts. It may read one word per named argument and no padding. *)
Definition snapshot_read f pt e m p n need :=
  need = Read /\ n = 8%Z /\ variadic_func f = true /\ exists label b i,
    pt = Enter label None /\ lookup va_snapshot e = Some (WPtr (mkPtr (addr b) (Ro b))) /\
    (i < List.length (fn_params f))%nat /\ p = (addr b + 8 * Z.of_nat i)%Z /\ (p mod 8 = 0)%Z /\
    grants m p (Ro b) n need.

(** The next [VaArg] reads the cursor from its named list and checks
    the aligned address through the [[capability]] stored beside it.
    A word advances by four bytes even though the next read aligns to eight. *)
Definition cursor_read pt e m p n need :=
  need = Read /\ exists label d k q rest j list x next,
    pt = Exec label (Let d k VaArg [Tmp q] :: rest) j /\ lookup q e = Some (WPtr list) /\
    va_cell k = Some (n,8%Z) /\
    va_arg_res k list m = Some (RVal x,next) /\
    p = align_up (load_bytes m (ptr_addr list) 8) 8 /\ grants m p (aux_at m (ptr_addr list)) n need.

(** Allocation preserves the pointer that justified the access because
    the next instruction reads it. The proof needs no agreement about
    temporaries that the instruction ignores. *)
Lemma access_matches lo c l p n need : matches lo c l ->
  access_through (view (lo_place lo (lf_fn (lc_frame l))) (lf_store (lc_frame l)))
    (lc_mem l) (next_uses (lf_at (lc_frame l))) p n need ->
  access_through (fr_env (c_frame c)) (c_mem c) (next_uses (fr_at (c_frame c))) p n need.
Proof.
  intros ((_ & _ & _ & Point) & _ & Mem & _ & Reads) (q & a & cap & Used & Value & Allowed).
  exists q, a, cap. rewrite Mem, Point.
  split; [exact Used|]. split; [|exact Allowed].
  rewrite <- (Reads _ q (loses_same _ _) Used). exact Value.
Qed.

(** A return must match an IR return. A failed [[check]] must match a trap. *)
Definition same_exit (why : procedure_exit) (o : outcome) : Prop :=
  match why, o with
  | Returned _, (Ret _ | Rets _ | RetVoid | RetData _) => True
  | AccessFailure, Trap _ => True
  | _, _ => False
  end.

(** A call has two descriptions of one moment. The IR sees a function,
    its arguments and the memory. The processor sees the label it
    jumps to and the contents of its registers and memory. *)
Record function_call : Type := mkFunctionCall {
  call_label : string;
  call_function : func;
  call_arguments : list word;
  call_memory : mem;
  call_machine : machine
}.

(** A memory access is a range of bytes and what the instruction does
    to them. *)
Record memory_access : Type := mkMemoryAccess {
  access_address : Z;
  access_size : Z;
  access_rights : rights
}.

(** How can the processor check a pointer after the collector has
    reclaimed its object? The collector can redirect the pointer to
    [filc_free_singleton]. The guard may read the upper bound and flags
    in that header, but it may never write either field. *)
Definition singleton_read (rt : Amd64Flow.linkage) (access : memory_access) :=
  access_rights access = Read /\ (0 < access_size access)%Z /\ exists base,
    Amd64Flow.symbol_address rt "filc_free_singleton"%string = Some base /\
    (base <= access_address access /\ access_address access + access_size access <= base + 16)%Z.

(** Before the processor stores a pointer, it may check whether the
    collector is marking. The comparison reads exactly four bytes at
    the address that the linker gives the flag. *)
Definition marking_read (rt : Amd64Flow.linkage) (access : memory_access) :=
  access_rights access = Read /\ access_size access = 4%Z /\
  Amd64Flow.symbol_address rt "filc_current_marking_state"%string = Some (access_address access).

(** A data access checks the upper bound. A call reads the flags and
    signature to choose between the fast and generic entry addresses.
    A data return reads just the flag byte at offset 14 to reject a
    function object before it tries to copy any words. *)
Definition function_object_read (rt : Amd64Flow.linkage) (access : memory_access) :=
  access_rights access = Read /\
  if Z.eqb (access_size access) 1 then exists n h,
    Amd64Flow.symbol_address rt (function_object_symbol (name_text n)) = Some h /\
    access_address access = (h+14)%Z
  else access_size access = 8%Z /\ exists n h,
    Amd64Flow.symbol_address rt (function_object_symbol (name_text n)) = Some h /\
    (access_address access = h \/ access_address access = (h+8)%Z \/
     access_address access = (h+16)%Z \/ access_address access = (h+32)%Z \/ access_address access = (h+24)%Z).

(** A handle or an unnamed function needs an operand witness.
    A named function still uses the linker's symbol. *)
Definition guard_operand lo l b cap := let lf := lc_frame l in
  operand_kind cap b ->
  exists q a, checked_operand (lf_fn lf) (lf_at lf) = Some q /\
    lookup q (view (lo_place lo (lf_fn lf)) (lf_store lf)) = Some (WPtr (mkPtr a cap)).

Definition guard_read rt lo l p n := let lf := lc_frame l in
  function_object_read rt (mkMemoryAccess p n Read) \/
  operand_header (lf_fn lf) (lf_at lf) (view (lo_place lo (lf_fn lf)) (lf_store lf)) p n Read.

Lemma checked_read rt lo l b cap p n : guard_operand lo l b cap ->
  (exists k i, cap = Special k i /\ b = addr i) ->
  ((n = 8 /\ (p = b-16 \/ p = b-8)) \/ (n = 1 /\ (p = b-2 \/ p = b-1)))%Z ->
  guard_read rt lo l p n.
Proof.
  intros Current Kind Pair. destruct (Current (or_introl Kind)) as (q & a & Q & V).
  right. split; [reflexivity|]. exists q,a,cap,b. split; [exact Q|]. split; [exact V|].
  split; [now left|]. destruct Kind as (k & i & -> & _). intuition discriminate.
Qed.

Lemma opaque_read rt lo l b p n : guard_operand lo l b (OpaqueFn b) ->
  ((n = 8 /\ (p = b-16 \/ p = b-8)) \/ (n = 1 /\ p = b-2))%Z ->
  guard_read rt lo l p n.
Proof.
  intros Current Pair. destruct (Current (or_intror eq_refl)) as (q & a & Q & V).
  right. split; [reflexivity|]. exists q,a,(OpaqueFn b),b. split; [exact Q|]. split; [exact V|].
  split; [now right|]. tauto.
Qed.

Lemma named_bound rt lo l b name :
  Amd64Flow.symbol_address rt (function_object_symbol (name_text name)) = Some (b-16)%Z ->
  guard_read rt lo l (b-16)%Z 8.
Proof.
  intro Link. left. split; [reflexivity|]. split; [reflexivity|].
  exists name,(b-16)%Z. split; [exact Link|now left].
Qed.

Local Definition one_function := Amd64Flow.mkLinkage
  (fun s => if String.eqb s "pizlonatedFO_f" then Some 4080%Z else None)
  (fun _ _ => None) Amd64Flow.no_stops.

Example bound_read_allowed : function_object_read one_function (mkMemoryAccess 4080 8 Read).
Proof. split; [reflexivity|]. split; [reflexivity|]. exists (TAtom "f"%string),4080%Z. split; [reflexivity|now left]. Qed.

Example function_write_denied rt p z : ~ function_object_read rt (mkMemoryAccess p z Write).
Proof. intros [Bad _]. discriminate. Qed.

Example flag_byte_allowed : function_object_read one_function (mkMemoryAccess 4094 1 Read).
Proof. split; [reflexivity|]. exists (TAtom "f"%string),4080%Z. now split. Qed.

Example next_byte_denied : ~ function_object_read one_function (mkMemoryAccess 4095 1 Read).
Proof.
  intros (_ & n & h & Link & Off). unfold one_function in Link. cbn [Amd64Flow.symbol_address] in Link.
  destruct (String.eqb (function_object_symbol (name_text n)) "pizlonatedFO_f") in Link; [|discriminate].
  injection Link as <-. discriminate.
Qed.

Example flag_pair_denied : ~ function_object_read one_function (mkMemoryAccess 4094 2 Read).
Proof. intros (_ & Bad & _). discriminate. Qed.

Example fast_entry_allowed : function_object_read one_function (mkMemoryAccess 4096 8 Read).
Proof. split; [reflexivity|]. split; [reflexivity|]. exists (TAtom "f"%string),4080%Z. split; [reflexivity|right; right; now left]. Qed.

Example generic_entry_allowed : function_object_read one_function (mkMemoryAccess 4104 8 Read).
Proof. split; [reflexivity|]. split; [reflexivity|]. exists (TAtom "f"%string),4080%Z. split; [reflexivity|now do 4 right]. Qed.

Example unaligned_entry_denied : ~ function_object_read one_function (mkMemoryAccess 4105 8 Read).
Proof.
  intros (_ & _ & n & h & Link & Off). unfold one_function in Link. cbn [Amd64Flow.symbol_address] in Link.
  destruct (String.eqb (function_object_symbol (name_text n)) "pizlonatedFO_f") in Link; [|discriminate].
  injection Link as <-. destruct Off as [Bad|[Bad|[Bad|[Bad|Bad]]]]; discriminate.
Qed.

Example marking_write_denied rt p : ~ marking_read rt (mkMemoryAccess p 4 Write).
Proof. intros [Bad _]. discriminate. Qed.

Example marking_word_denied rt p : ~ marking_read rt (mkMemoryAccess p 8 Read).
Proof. intros [_ [Bad _]]. discriminate. Qed.
