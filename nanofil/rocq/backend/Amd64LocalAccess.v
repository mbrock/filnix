(** A [[check]] on a named stack object compares a constant
    offset with the declared size of that object. The validator
    accepts offsets outside the object, so the machine must
    reject them before it touches the payload or the shadow word.

    The emitter subtracts the access width from the object size.
    We show why the sign test on this difference must precede
    the unsigned comparison of the offset with the difference. *)

From Stdlib Require Import String List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax.
From Nanofil Require Validate.
From Backend Require Import Asm Plan Abi Layout EmitInst
  Amd64Word Amd64Machine Amd64Step Amd64Asm Amd64Checks Amd64Reload Amd64Flow.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The arithmetic of the check

    A negative offset looks large in an unsigned register.
    A negative limit would look large too. The separate sign
    test rules out that case even for an object of size zero. *)

Definition local_parameters off n al :=
  - 2 ^ 63 <= off < 2 ^ 63 /\ 0 < n < 2 ^ 31 /\
  (al = 1 \/ al = 2 \/ al = 4 \/ al = 8 \/ al = 16).

Definition local_pass off extent n al :=
  (0 <=? off) && (off <=? extent - n) && (Z.land off (al - 1) =? 0).

Lemma local_parameters_valid id off n r al :
  Validate.valid_op (CheckLocal id off n r al) = true ->
  local_parameters off n al.
Proof.
  cbn [Validate.valid_op Validate.local_offset Validate.check_align existsb].
  unfold Validate.local_offset. rewrite !andb_true_iff, !orb_true_iff, !Z.eqb_eq, !Z.leb_le, !Z.ltb_lt.
  unfold local_parameters. intuition (lia || discriminate).
Qed.

Local Lemma offset_pattern x :
  - 2 ^ 63 <= x < 2 ^ 63 ->
  wrap S64 x = if x <? 0 then x + 2 ^ 64 else x.
Proof.
  intro Range. destruct (x <? 0) eqn:E.
  - apply Z.ltb_lt in E. unfold wrap.
    symmetry. apply Z.mod_unique with (-1).
    + left. change (0 <= x + 2 ^ 64 < 2 ^ 64). lia.
    + change (x = 2 ^ 64 * -1 + (x + 2 ^ 64)). lia.
  - apply Z.ltb_ge in E. apply wrap_small. change (0 <= x < 2 ^ 64). lia.
Qed.

Local Lemma local_comparison off extent n al :
  local_parameters off n al -> 0 <= extent < 2 ^ 31 ->
  let limit := extent - n in
  negb (sign_bit S64 (wrap S64 limit)) &&
  (wrap S64 off <=? wrap S64 limit) &&
  (Z.land (wrap S64 off) (al - 1) =? 0) = local_pass off extent n al.
Proof.
  intros (Range & Width & _) Extent limit.
  unfold sign_bit, local_pass. rewrite wrap_wrap.
  change (size_modulus S64 / 2) with (2 ^ 63).
  rewrite (offset_pattern limit), (offset_pattern off) by (unfold limit; lia).
  unfold limit. apply eq_true_iff_eq.
  destruct (Z.ltb_spec0 (extent - n) 0), (Z.ltb_spec0 off 0);
    rewrite !andb_true_iff, !negb_true_iff, !Z.leb_le, !Z.leb_gt;
    intuition (lia || discriminate).
Qed.

Lemma local_pass_spec off extent n al :
  local_parameters off n al ->
  local_pass off extent n al = true <->
  0 <= off /\ off + n <= extent /\ off mod al = 0.
Proof.
  intros (_ & _ & Align). unfold local_pass.
  rewrite !andb_true_iff, !Z.leb_le, Z.eqb_eq.
  assert (Mask : Z.land off (al - 1) = off mod al).
  { destruct Align as [-> | [-> | [-> | [-> | ->]]]].
    - exact (Z.land_ones off 0 ltac:(lia)).
    - exact (Z.land_ones off 1 ltac:(lia)).
    - exact (Z.land_ones off 2 ltac:(lia)).
    - exact (Z.land_ones off 3 ltac:(lia)).
    - exact (Z.land_ones off 4 ltac:(lia)). }
  rewrite Mask. lia.
Qed.

(** ## The instructions before either exit

    The same three branches serve every access to a local.
    Each branch leads to the stack reporter on failure. The
    reporter needs the offset and object size even when the
    first branch rejects the access. *)

Definition local_tests fail al :=
  [ins "test" "q" [reg "rdx"; reg "rdx"]; ins0 "js" [sym fail];
   ins "cmp" "q" [reg "rdx"; reg "rax"]; ins0 "ja" [sym fail];
   ins "test" "q" [imm (al - 1); reg "rax"]; ins0 "jnz" [sym fail]].

Local Lemma tests_decide fail al s :
  al = 1 \/ al = 2 \/ al = 4 \/ al = 8 \/ al = 16 ->
  let x := get_reg S64 RAX s in
  let y := get_reg S64 RDX s in
  decides (local_tests fail al) s fail
    (negb (sign_bit S64 y) && (x <=? y) && (Z.land x (al - 1) =? 0)).
Proof.
  intros Align x y hs.
  set (t := set_flags (hs O) (binary_flags BTest S64 y y) s).
  set (u := set_flags (hs 2%nat) (binary_flags BCmp S64 x y) t).
  set (v := set_flags (hs 4%nat) (binary_flags BTest S64 x (al-1)) u).
  assert (E : run_check hs (local_tests fail al) s =
    match (if sign_bit S64 (Z.land y y) then Some fail else None) with
    | Some l => Some (Some l,t)
    | None =>
      match (if negb ((x <? y) || (wrap S64 (x-y) =? 0)) then Some fail else None) with
      | Some l => Some (Some l,u)
      | None =>
        match (if negb (Z.land x (al-1) =? 0) then Some fail else None) with
        | Some l => Some (Some l,v) | None => Some (None,v) end
      end
    end).
  { unfold v. destruct Align as [-> | [-> | [-> | [-> | ->]]]]; reflexivity. }
  rewrite E, Z.land_diag, unsigned_above by apply get_reg_range.
  destruct (sign_bit S64 y).
  - exists t. repeat split; auto.
  - destruct (x <=? y).
    + exists v. destruct (Z.land x (al-1) =? 0); repeat split; auto.
    + exists u. repeat split; auto.
Qed.

Definition local_prefix cx off extent n al fail :=
  load cx (Const off) L "a" ++
  load cx (Const extent) L "c" ++
  load cx (Const (extent - n)) L "d" ++
  local_tests fail al.

Theorem local_prefix_decides cx off extent n al fail s hs :
  local_parameters off n al -> 0 <= extent < 2 ^ 31 ->
  exists t,
    run_check hs (local_prefix cx off extent n al fail) s =
      Some ((if local_pass off extent n al then None else Some fail),t) /\
    get_reg S64 RAX t = wrap S64 off /\
    get_reg S64 RCX t = extent /\
    regs t RBP = regs s RBP /\ bytes t = bytes s /\ mapped t = mapped s.
Proof.
  intros Params Size.
  unfold local_prefix.
  rewrite run_check_app, (constant_address _ _ _ _ "a" RAX eq_refl).
  rewrite run_check_app, (constant_address _ _ _ _ "c" RCX eq_refl).
  rewrite run_check_app, (constant_address _ _ _ _ "d" RDX eq_refl).
  match goal with
  | |- exists _, run_check ?flags _ ?state = _ /\ _ =>
    destruct (tests_decide fail al state (proj2 (proj2 Params)) flags)
      as (t & Run & B & M & R)
  end.
  rewrite (get_set_reg_same S64 S64 RDX) in Run by reflexivity.
  rewrite (get_set_reg_other _ _ RDX RAX), (get_set_reg_other _ _ RCX RAX) in Run by discriminate.
  rewrite !get_set_reg_same, !wrap_wrap in Run by reflexivity.
  rewrite (local_comparison _ _ _ _ Params Size) in Run.
  exists t. split; [exact Run|].
  unfold get_reg. rewrite !R by discriminate. split.
  - change (get_reg S64 RAX (set_reg S64 RAX (wrap S64 off) s) = wrap S64 off).
    rewrite get_set_reg_same, wrap_wrap by reflexivity. reflexivity.
  - rewrite (regs_set_reg_other _ RDX RCX) by discriminate.
    rewrite regs_set_reg_64, !wrap_wrap, wrap_small by (change (0 <= extent < 2 ^ 64); lia).
    now repeat split.
Qed.

Lemma local_prefix_flow rt cx off extent n al fail s hs :
  local_parameters off n al -> 0 <= extent < 2 ^ 31 ->
  exists t,
    run_flow rt hs (local_prefix cx off extent n al fail) s =
      Some ((if local_pass off extent n al then None else Some fail),t,[]) /\
    get_reg S64 RAX t = wrap S64 off /\
    get_reg S64 RCX t = extent /\
    regs t RBP = regs s RBP /\ bytes t = bytes s /\ mapped t = mapped s.
Proof.
  intros P Size.
  destruct (local_prefix_decides cx _ _ _ _ fail s hs P Size) as (t & Run & Keep).
  exists t. split; [|exact Keep].
  destruct (local_pass _ _ _ _).
  - exact (checked_flow _ _ _ _ _ Run).
  - exact (checked_exit _ _ _ _ _ _ Run eq_refl).
Qed.

(** ## The two exits

    The successful path jumps over a call and a trap.
    The failing path prepares the stack reporter's arguments.
    Even a reporter that returns cannot reach the address calculation. *)

Definition local_exits fail good origin :=
  [ins0 "jmp" [sym good]; label fail;
   ins "mov" "q" [reg "rax"; reg "rdi"];
   ins "mov" "q" [reg "rcx"; reg "rsi"];
   ins "lea" "q" [rip origin; reg "rdx"];
   ins0 "call" [plt "filc_optimized_stack_access_check_fail"];
   ins0 "ud2" []; label good].

Definition local_addresses obj off n al :=
  local_address off (ls_size obj - n) (al - 1) (eight - ls_aux obj) (- ls_payload obj).

Lemma local_check_parts cx b i id obj off n r al :
  let kind := mkKind n (rights_write r) al in
  let fail := local_label cx b i "localfail" in
  let good := local_label cx b i "localok" in
  let origin := check_origin_label (cx_name cx) kind in
  nm_find id (cx_locals cx) = Some obj ->
  local_check cx b i id off kind =
    local_prefix cx off (ls_size obj) n al fail ++
    local_exits fail good origin ++ local_addresses obj off n al.
Proof.
  intros kind fail good origin Found. unfold local_check. rewrite Found. reflexivity.
Qed.

Lemma local_failed_exit rt hs fail good origin rest t :
  forward rt hs (local_exits fail good origin ++ rest) (Some fail) t = None.
Proof.
  cbn [local_exits app forward seek label ins0 ins].
  rewrite String.eqb_refl. cbn [forward].
  set (u := set_reg S64 RDI (get_reg S64 RAX t) t).
  set (v := set_reg S64 RSI (get_reg S64 RCX u) u).
  change (flow_step rt (hs 2%nat) _ t) with (Some (@None string,u,@nil (string * machine))).
  cbn beta iota. rewrite record_empty.
  change (flow_step rt (hs 3%nat) _ u) with (Some (@None string,v,@nil (string * machine))).
  cbn beta iota. rewrite record_empty.
  change (flow_step rt (hs 4%nat) _ v) with (symbolic_address rt origin "rdx" v).
  unfold symbolic_address. destruct (symbol_address rt origin) as [addr|]; [|reflexivity].
  change (sized_register S64 (reg "rdx")) with (Some RDX).
  cbn beta iota. rewrite record_empty.
  change (flow_step rt (hs 5%nat) _ ?w) with
    (match call_helper rt "filc_optimized_stack_access_check_fail" w with
     | Some t => Some (@None string,t,[("filc_optimized_stack_access_check_fail",w)])
     | None => None end).
  destruct (call_helper _ _ _); reflexivity.
Qed.

Theorem local_rejects rt hs cx b i id obj off n r al rest s :
  nm_find id (cx_locals cx) = Some obj ->
  local_parameters off n al -> 0 <= ls_size obj < 2 ^ 31 ->
  local_pass off (ls_size obj) n al = false ->
  run_flow rt hs (local_check cx b i id off (mkKind n (rights_write r) al) ++ rest) s = None.
Proof.
  intros Found Params Size Fail.
  destruct (local_prefix_flow rt cx _ _ _ _ (local_label cx b i "localfail") s hs Params Size)
    as (t & Run & _).
  rewrite Fail in Run.
  rewrite (local_check_parts _ _ _ _ _ _ _ _ _ Found), <- !app_assoc.
  rewrite run_flow_app, Run, record_empty. apply local_failed_exit.
Qed.

(** ## The two addresses

    A local has a payload and a separate array of [[lower]]
    words. Both addresses use the same byte offset. The first
    word of the auxiliary area precedes the shadow array. *)

Inductive local_area := LocalPayload | LocalShadow.

Definition local_depth obj area :=
  match area with
  | LocalPayload => ls_payload obj
  | LocalShadow => ls_aux obj - eight
  end.

Definition local_target obj area off s :=
  wrap S64 (get_reg S64 RBP s - local_depth obj area + off).

Definition local_encodable obj off :=
  fits_signed S32 (eight - ls_aux obj + off) &&
  fits_signed S32 (- ls_payload obj + off).

Definition set_local_addresses obj off s :=
  set_reg S64 RAX (local_target obj LocalPayload off s)
    (set_reg S64 RDX (local_target obj LocalShadow off s) s).

Lemma local_address_flow rt hs obj off n al s :
  local_pass off (ls_size obj) n al = true ->
  run_flow rt hs (local_addresses obj off n al) s =
    if local_encodable obj off
    then Some (None,set_local_addresses obj off s,[])
    else None.
Proof.
  intro Pass. unfold local_addresses, local_address. unfold local_pass in Pass.
  rewrite Pass. unfold run_flow. cbn [forward].
  set (a := eight - ls_aux obj + off).
  set (p := -ls_payload obj + off).
  change (flow_step rt _ _ s) with
    (match (if fits_signed S32 a then Some (mkAddress RBP a) else None) with
     | Some loc => Some (@None string,set_reg S64 RDX (effective_address loc s) s,([] : calls))
     | None => None end).
  unfold local_encodable. fold a p.
  destruct (fits_signed S32 a); [|reflexivity].
  cbn beta iota. rewrite record_empty.
  change (flow_step rt _ _ ?t) with
    (match (if fits_signed S32 p then Some (mkAddress RBP p) else None) with
     | Some loc => Some (@None string,set_reg S64 RAX (effective_address loc t) t,([] : calls))
     | None => None end).
  destruct (fits_signed S32 p); [|reflexivity].
  unfold effective_address, set_local_addresses, local_target.
  cbn [local_depth address_base address_displacement].
  rewrite get_set_reg_other by discriminate.
  unfold a,p.
  replace (get_reg S64 RBP s + (eight - ls_aux obj + off)) with
    (get_reg S64 RBP s - (ls_aux obj - eight) + off) by ring.
  replace (get_reg S64 RBP s + (-ls_payload obj + off)) with
    (get_reg S64 RBP s - ls_payload obj + off) by ring.
  reflexivity.
Qed.

Lemma local_good_exit rt hs cx b i origin t :
  let fail := local_label cx b i "localfail" in
  let good := local_label cx b i "localok" in
  run_flow rt hs (local_exits fail good origin) t = Some (None,t,[]).
Proof.
  intros fail good. unfold run_flow, local_exits.
  cbn [forward].
  change (flow_step rt _ _ t) with (Some (Some good,t,([] : calls))).
  cbn [forward seek label ins ins0]. rewrite record_empty.
  unfold fail, good. rewrite local_label_eqb.
  change (String.eqb "localfail" "localok") with false.
  cbn beta iota. now rewrite String.eqb_refl.
Qed.

Theorem local_accepts rt hs cx b i id obj off n r al s :
  nm_find id (cx_locals cx) = Some obj ->
  local_parameters off n al -> 0 <= ls_size obj < 2 ^ 31 ->
  local_pass off (ls_size obj) n al = true ->
  local_encodable obj off = true ->
  exists t,
    run_flow rt hs (local_check cx b i id off (mkKind n (rights_write r) al)) s =
      Some (None,t,[]) /\
    get_reg S64 RAX t = local_target obj LocalPayload off s /\
    get_reg S64 RDX t = local_target obj LocalShadow off s /\
    regs t RBP = regs s RBP /\ bytes t = bytes s /\ mapped t = mapped s.
Proof.
  intros Found Params Size Pass Fits.
  destruct (local_prefix_flow rt cx _ _ _ _ (local_label cx b i "localfail") s hs Params Size)
    as (u & Run & _ & _ & Base & Bytes & Map).
  rewrite Pass in Run.
  rewrite (local_check_parts _ _ _ _ _ _ _ _ _ Found).
  rewrite run_flow_app, Run, record_empty.
  change (forward rt ?flags ?lines None u) with (run_flow rt flags lines u).
  rewrite run_flow_app, local_good_exit, record_empty.
  change (forward rt ?flags ?lines None u) with (run_flow rt flags lines u).
  rewrite local_address_flow, Fits by exact Pass.
  exists (set_local_addresses obj off u). split; [reflexivity|].
  unfold set_local_addresses, local_target.
  rewrite (get_set_reg_other _ _ RAX RDX) by discriminate.
  rewrite !get_set_reg_same, !wrap_wrap by reflexivity.
  unfold get_reg. rewrite Base. now repeat split.
Qed.
