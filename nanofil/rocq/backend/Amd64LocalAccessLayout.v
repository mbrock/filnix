(** The frame reserves two arrays for a named local object.
    One holds the payload. The other holds the [[lower]] word
    of each pointer stored in the payload. We locate both
    arrays in the frame that the emitter actually selected. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Dominance Walk.
From Nanofil Require Validate Coverage.
From Backend Require Import Plan FrameSlots Abi Layout Regs RegsProof
  Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Frame Amd64Layout
  Amd64Lowering Amd64Survives Amd64LocalAccess Amd64LocalAccessSource.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Reserving a local object

    Offsets increase as the frame grows downwards. The
    payload starts on a sixteen-byte boundary, and the shadow
    array ends where the payload starts. Both arrays have
    room for the declared size. *)

Definition local_bounds obj used :=
  0 <= ls_size obj <= ls_padded obj /\
  ls_padded obj <= ls_payload obj /\ ls_payload obj mod 16 = 0 /\
  ls_padded obj mod 16 = 0 /\
  ls_aux obj = ls_payload obj + ls_padded obj + eight /\
  ls_aux obj <= used.

Local Definition located id extent tab used :=
  exists obj, nm_find id tab = Some obj /\ ls_size obj = extent /\ local_bounds obj used.

Local Lemma located_weaken id extent tab used more :
  used <= more -> located id extent tab used -> located id extent tab more.
Proof.
  intros Le (obj & Found & Size & Bounds). exists obj.
  split; [exact Found|]. split; [exact Size|]. unfold local_bounds in *. lia.
Qed.

Local Lemma place_key id extent keys k slots tab used :
  0 <= used ->
  (forall x n, k = KLocal x n -> 0 <= n) ->
  (forall n, k = KLocal id n -> n = extent) ->
  located id extent tab used \/ In (KLocal id extent) (k :: keys) ->
  let '(_,tab',used') := plain_slot (slots,tab,used) k in
  0 <= used' /\ (located id extent tab' used' \/ In (KLocal id extent) keys).
Proof.
  intros Used Size Same Present.
  destruct k as [x | x | [| |] j | | | | x n | k | x | d];
    cbn [plain_slot]; unfold eight, sixteen;
    try solve [
      split; [lia|]; destruct Present as [Prev|[Impossible|Later]];
        [left; eapply located_weaken; [|exact Prev]; lia|discriminate|now right]].
  specialize (Size x n eq_refl).
  pose proof (round16_bounds n) as Pad.
  pose proof (round16_bounds (used + round16 n)) as Payload.
  split; [lia|]. destruct (name_eqb id x) eqn:Eq.
  - apply name_eqb_true in Eq. subst x. specialize (Same n eq_refl).
    left. unfold located.
    eexists. split; [rewrite nm_find_add, name_eqb_refl; reflexivity|]. unfold local_bounds, eight.
    cbn [ls_size ls_padded ls_payload ls_aux]. lia.
  - destruct Present as [(obj & Found & Extent & Bounds)|[Impossible|Later]].
    + left. exists obj. rewrite nm_find_add, Eq.
      split; [exact Found|]. split; [exact Extent|]. unfold local_bounds in *. lia.
    + injection Impossible as -> ->. now rewrite name_eqb_refl in Eq.
    + now right.
Qed.

Local Lemma place_keys id extent keys slots tab used :
  0 <= used ->
  (forall x n, In (KLocal x n) keys -> 0 <= n) ->
  (forall n, In (KLocal id n) keys -> n = extent) ->
  located id extent tab used \/ In (KLocal id extent) keys ->
  let '(_,tab',used') := fold_left plain_slot keys (slots,tab,used) in
  located id extent tab' used'.
Proof.
  revert slots tab used. induction keys as [|k keys IH];
    intros slots tab used Used Sized Same Present.
  - destruct Present as [Found|[]]. exact Found.
  - pose proof (place_key _ _ _ _ slots _ _ Used
      (fun x n E => Sized x n (or_introl E)) (fun n E => Same n (or_introl E)) Present)
      as Step.
    cbn [fold_left]. destruct (plain_slot (slots,tab,used) k) as [[slots' tab'] used'].
    apply IH; [exact (proj1 Step)| | |exact (proj2 Step)].
    + intros x n Member. apply (Sized x). now right.
    + intros n Member. apply Same. now right.
Qed.

(** ## The emitter's choice of frame

    The stack emitter places every key in the plan. The
    register emitter removes some spill slots. Neither choice
    removes a local or changes its size. *)

Definition local_layout cx id extent :=
  exists obj, nm_find id (cx_locals cx) = Some obj /\
    ls_size obj = extent /\ local_bounds obj (cx_size cx).

Definition local_planned pl id extent :=
  locals_sized pl /\ In (KLocal id extent) (fr_plain (pl_frame pl)) /\
  forall n, In (KLocal id n) (fr_plain (pl_frame pl)) -> n = extent.

Lemma local_planned_check sy md f pl b q id off n r al :
  Validate.valid md = Some true -> In (IFunc f) md -> In b (fn_blocks f) ->
  In (Let q A (CheckLocal id off n r al) []) (b_insts b) ->
  lower_function sy f = Some pl ->
  setjmp_func f = false /\
  exists extent, In (id,extent) (local_objects f) /\
    0 <= extent < 2 ^ 31 /\ local_planned pl id extent.
Proof.
  intros Valid Fn Block Here Lower.
  destruct (local_declaration _ _ _ _ _ _ _ _ _ Valid Fn Block Here)
    as (Stack & extent & Member & Range & Unique).
  split; [exact Stack|]. exists extent. split; [exact Member|]. split; [exact Range|].
  split; [exact (validated_locals _ _ _ _ Valid Fn Lower)|]. split.
  - now apply (local_key _ _ _ _ _ Lower).
  - intros m Key. apply Unique. now apply (local_key _ _ _ _ _ Lower).
Qed.

Lemma local_stack_layout pl id extent :
  local_planned pl id extent -> local_layout (plan_ctx pl) id extent.
Proof.
  intros (Sized & Key & Same).
  pose proof (place_keys id extent _ nm_empty nm_empty 0 ltac:(lia) Sized Same
    (or_intror Key)) as Placed.
  unfold plan_ctx.
  destruct (fold_left plain_slot (fr_plain (pl_frame pl)) (nm_empty, nm_empty, 0))
    as [[slots tab] used].
  set (base := used + sixteen + eight * Zlength (fr_roots (pl_frame pl))).
  destruct (fold_left (lower_slot base) (fr_roots (pl_frame pl)) (slots,0)).
  apply (located_weaken id extent tab used (round16 base)); [|exact Placed].
  pose proof (round16_bounds base). unfold base, sixteen, eight in *.
  rewrite !Zlength_correct in *. lia.
Qed.

Lemma local_register_layout pl names cm rm id extent :
  local_planned pl id extent ->
  local_layout (rc_cx (build_rctx pl names cm rm)) id extent.
Proof.
  intros (Sized & Key & Same).
  set (reg := build_name_reg_map names O rm nm_empty).
  set (fr := pl_frame pl).
  assert (Kept : forall x n, In (KLocal x n) (rplain_keys reg fr) <->
                            In (KLocal x n) (fr_plain fr)).
  { intros x n. unfold rplain_keys. rewrite filter_In. split; [apply proj1|].
    intro InKeys. now split. }
  pose proof (place_keys id extent (rplain_keys reg fr) nm_empty nm_empty 0 ltac:(lia)
    (fun x n H => Sized x n (proj1 (Kept x n) H))
    (fun n H => Same n (proj1 (Kept id n) H)) (or_intror (proj2 (Kept id extent) Key)))
    as Placed.
  unfold build_rctx. fold fr reg.
  destruct (fold_left plain_slot (rplain_keys reg fr) (nm_empty,nm_empty,0))
    as [[slots tab] used].
  rewrite RegsProof.place_callee_saves_spec.
  set (saved := collect_used_cs_acc callee_saved_hregs (ZMap.elements rm) []).
  set (base := used + eight * Z.of_nat (List.length saved) +
               sixteen + eight * Zlength (fr_roots fr)).
  destruct (fold_left (lower_slot base) (fr_roots fr) (slots,0)).
  apply (located_weaken id extent tab used (round16 base)); [|exact Placed].
  pose proof (round16_bounds base). unfold base, sixteen, eight in *.
  rewrite !Zlength_correct in *. lia.
Qed.

Lemma local_selected_layout sy f pl rc id extent :
  context_selection sy f pl rc -> local_planned pl id extent ->
  local_layout (rc_cx rc) id extent.
Proof.
  unfold context_selection. destruct (number_func_blocks _ _) as [[[tm cm] names] count].
  intros (rm & _ & Choice) Planned. rewrite Choice. cbn [rc_cx].
  apply local_register_layout. unfold entry_plan, share_param_lowers.
  destruct (shared_flights f); exact Planned.
Qed.

(** ## From a displacement to an address

    A successful check keeps both displacements inside the
    frame. When the frame is placed and aligned, the processor
    cannot wrap either sum, and every byte in the checked
    range is mapped. *)

Definition local_frame cx s :=
  frame_placed cx s /\ regs s RBP mod 16 = 0.

Definition local_start obj area s := regs s RBP - local_depth obj area.

Lemma local_depth_bounds obj used area :
  local_bounds obj used ->
  ls_size obj <= local_depth obj area <= used /\ local_depth obj area mod 16 = 0.
Proof.
  unfold local_bounds, eight.
  intros (Size & Payload & Align & Pad & Aux & Bound).
  destruct area; cbn [local_depth]; [lia|].
  unfold eight. rewrite Aux, Z.add_simpl_r. split; [lia|].
  rewrite Z.add_mod, Align, Pad by lia. reflexivity.
Qed.

Lemma local_encodable_frame cx obj off n al :
  local_bounds obj (cx_size cx) -> frame_encodable cx ->
  local_parameters off n al -> local_pass off (ls_size obj) n al = true ->
  local_encodable obj off = true.
Proof.
  intros Bounds Frame Params Pass.
  apply (local_pass_spec _ _ _ _ Params) in Pass.
  pose proof (local_depth_bounds _ _ LocalPayload Bounds) as Payload.
  pose proof (local_depth_bounds _ _ LocalShadow Bounds) as Shadow.
  cbn [local_depth] in Payload, Shadow.
  unfold frame_encodable in Frame. destruct Params as (_ & Width & _).
  unfold local_encodable, fits_signed. change (size_modulus S32 / 2) with 2147483648.
  rewrite !andb_true_iff, !Z.leb_le, !Z.ltb_lt. lia.
Qed.

Lemma local_aligned_start cx obj area off n al s :
  local_parameters off n al ->
  local_bounds obj (cx_size cx) -> local_frame cx s ->
  local_start obj area s mod al = 0.
Proof.
  intros (_ & _ & Align) Bounds (_ & Base).
  pose proof (proj2 (local_depth_bounds _ _ area Bounds)) as Aligned.
  assert (Mod : local_start obj area s mod 16 = 0).
  { unfold local_start. rewrite Zminus_mod, Aligned, Base. reflexivity. }
  eapply Coverage.aligned_divisor; [|exact Mod|].
  all: destruct Align as [-> | [-> | [-> | [-> | ->]]]]; reflexivity.
Qed.

Definition local_in_bounds cx obj area off n al s :=
  let a := local_target obj area off s in
  let base := local_start obj area s in
  a = base + off /\ base <= a /\ a + n <= base + ls_size obj /\
  regs s RBP - cx_size cx <= base /\ base + ls_size obj <= regs s RBP /\
  a mod al = 0 /\ (forall j, 0 <= j < n -> mapped s (a+j) = true).

Theorem local_target_bounds cx obj area off n al s :
  local_parameters off n al -> local_pass off (ls_size obj) n al = true ->
  local_bounds obj (cx_size cx) -> local_frame cx s ->
  local_in_bounds cx obj area off n al s.
Proof.
  intros Params Pass Bounds Frame.
  pose proof (local_aligned_start _ _ area _ _ _ _ Params Bounds Frame) as Align.
  apply (local_pass_spec _ _ _ _ Params) in Pass.
  destruct (local_depth_bounds _ _ area Bounds) as (Depth & _).
  destruct Params as (_ & Width & Allowed).
  destruct Frame as ((Base & Map) & _).
  assert (Positive : 0 < al) by lia.
  assert (Target : local_target obj area off s = local_start obj area s + off).
  { unfold local_target, local_start, get_reg.
    unfold local_bounds in Bounds.
    rewrite (wrap_small S64 (regs s RBP)) by lia.
    apply wrap_small. lia. }
  unfold local_in_bounds. rewrite Target.
  assert (Location : regs s RBP - cx_size cx <= local_start obj area s /\
    local_start obj area s + ls_size obj <= regs s RBP) by (unfold local_start; lia).
  repeat split; try lia.
  - apply Coverage.aligned_add; tauto.
  - intros j Range. apply Map. lia.
Qed.

(** The two ranges are disjoint even if the last payload
    byte uses the last available byte of the object. *)
Lemma local_areas_disjoint cx obj off n al s :
  local_parameters off n al -> local_pass off (ls_size obj) n al = true ->
  local_bounds obj (cx_size cx) -> local_frame cx s ->
  local_target obj LocalShadow off s + n <= local_target obj LocalPayload off s.
Proof.
  intros Params Pass Bounds Frame.
  pose proof (local_target_bounds _ _ LocalPayload _ _ _ _ Params Pass Bounds Frame) as P.
  pose proof (local_target_bounds _ _ LocalShadow _ _ _ _ Params Pass Bounds Frame) as A.
  unfold local_in_bounds, local_start in P,A. cbn [local_depth] in P,A.
  unfold local_bounds in Bounds. lia.
Qed.
