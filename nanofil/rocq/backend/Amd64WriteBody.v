(** The same word store can start with a fresh check
    or use an earlier one. We identify the lines that
    both choices emit. A zero displacement also matters.
    The selector can copy an address instead of adding
    zero and can sometimes omit the copy too. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Fuse FrameSlots Abi Layout EmitInst Emit Regs
  Amd64Survives Amd64StaticUsesLines Amd64EmitSafety Amd64ByteFamily
  Amd64Patch Amd64PatchFuse Amd64PatchPlan Amd64PatchBlocks Amd64PatchBody Amd64PatchCode
  Amd64MovesLive Amd64Overlay Amd64OverlayFuse Amd64OverlayFrame
  Amd64OverlayBlocks Amd64OverlayAllocate Amd64OverlayCode Amd64PatchLive
  Amd64TwinWords Amd64TwinValid Amd64TwinFuse Amd64TwinPlan Amd64TwinBlocks
  Amd64TwinLive Amd64TwinWeights Amd64TwinAllocate Amd64Access Amd64Guarded
  EmitObject Amd64Machine Amd64Word Amd64AuditWorld Amd64AuditInterface Amd64AuditOperand
  Amd64AllocatedChoice Amd64TwinLayout Amd64WriteChecks Amd64WriteFuse Amd64WritePlan
  Amd64WriteBlocks Amd64WriteNumbers Amd64WriteClasses
  Amd64WriteLayout Amd64TwinBody Amd64EmitReuse.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition fresh_setup form to := [select_address form to;reload_lower form].

Definition repeated_lines form action :=
  let w := write action in
  if fresh action
  then fresh_setup form (fst w) ++ access_check patch_cx (patch_kind 8)
       ++ store_lines (choose_store (snd w))
  else twin_lines form w.

Definition copy_sum first :=
  ins "mov" "q" [reg (hreg64 (address_home (Separate first) Base));
                   reg (hreg64 (address_home (Separate first) Derived))].

Definition zero_setup form :=
  match form with
  | InlineAddress => first_setup form
  | InPlace => fresh_setup form Derived
  | Separate first => copy_sum first :: fresh_setup form Derived
  end.

Definition second_address form d :=
  if d =? 0 then zero_setup form else second_setup form d.

Lemma write_first_lines sy framed form cls b n x :
  let rc := write_rc sy framed form cls in
  reinst_lines rc b (EPlain 0 (PInst (patch_check n x))) =
  first_setup form ++ access_check patch_cx (patch_kind n) ++ store_lines (choose_store x).
Proof.
  intro rc. change (store_lines (choose_store x)) with (field_store LongField x).
  rewrite <- (literal_store rc LongField). unfold rc.
  now destruct form as [| |[]].
Qed.

Lemma write_repeated_lines sy framed form cls b i action :
  retained_store form (write action) ->
  let rc := write_rc sy framed form cls in
  reinst_lines rc b (EPlain i (PInst (choose_write action))) =
    repeated_lines form action.
Proof.
  destruct action as [again [to x]]. intros Kept rc.
  unfold repeated_lines, twin_lines. cbn [write fst snd].
  change (store_lines (choose_store x)) with (field_store LongField x).
  rewrite <- (literal_store rc LongField). unfold rc.
  destruct form as [| |[]],to; try discriminate Kept; destruct again.
  all: cbn [fresh choose_write write test_word fst snd reinst_lines rpinst_lines word_store
            access_place rraw_access]; f_equal; reflexivity.
Qed.

Lemma write_later_lines sy framed form cls b i steps :
  Forall (retained_store form) (map write steps) ->
  flat_map (reinst_lines (write_rc sy framed form cls) b) (later_selected i steps) =
    flat_map (repeated_lines form) steps.
Proof.
  rewrite Forall_map. intro Keep. revert i.
  induction Keep as [|w steps Kept Keep IH]; intro i; [reflexivity|].
  cbn [later_selected flat_map]. rewrite write_repeated_lines, IH by exact Kept. reflexivity.
Qed.

(** ## Keeping the address for another store

    The second pointer can occupy its own register.
    If no later store uses the first pointer, the two
    pointers can share the same register. In both cases
    we reload the same lower word. *)

Definition write_sum form d :=
  if d =? 0 then match form with Separate first => [copy_sum first] | _ => [] end
  else [sum_line (address_home form Base) (hreg64 (address_home form Derived)) d].

Lemma write_addition sy framed form cls b d :
  -2147483648 <= d <= 2147483647 -> form <> InlineAddress ->
  reinst_lines (write_rc sy framed form cls) b (EPlain 1 (PInst (FPlain (flight d)))) =
  write_sum form d.
Proof.
  intros Fits Other. unfold write_sum.
  set (rc := write_rc sy framed form cls).
  assert (Shared : shared_lower (rc_cx rc) (LowerOf (Tmp (TAtom "p"))) (TAtom "a") = true).
  { unfold rc. destruct form as [| |[]]; [contradiction| | |]; vm_compute; reflexivity. }
  assert (Chosen : nm_find (TAtom "a") (rc_reg rc) = Some (address_home form Derived)).
  { unfold rc. destruct form as [| |[]]; [contradiction| | |]; reflexivity. }
  cbn [reinst_lines rpinst_lines flight]. unfold rflight_lines.
  rewrite Shared, Chosen. cbn [app].
  destruct (d =? 0) eqn:Zero.
  - apply Z.eqb_eq in Zero. subst d. destruct form as [| |[]]; [contradiction| | |]; reflexivity.
  - apply Z.eqb_neq in Zero.
    set (dst := address_home form Derived).
    assert (Home : nm_find (TAtom "p") (rc_reg rc) = Some (address_home form Base))
      by now destruct form as [| |[]].
    rewrite <- (add_immediate rc d _ (Some dst) _ (hreg32 dst) Fits Zero Home).
    reflexivity.
Qed.

Lemma write_next_lines sy framed form cls b d y m :
  -2147483648 <= d <= 2147483647 -> form <> InlineAddress ->
  let rc := write_rc sy framed form cls in
  reinst_lines rc b (EPlain 1 (PInst (FPlain (flight d)))) ++
    reinst_lines rc b (EPlain 2 (PInst (test_word m (Derived,y)))) =
    second_address form d ++ access_check patch_cx (patch_kind m) ++ store_lines (choose_store y).
Proof.
  intros Fits Other rc. unfold rc.
  rewrite (write_addition _ _ _ _ _ _ Fits Other).
  change (store_lines (choose_store y)) with (field_store LongField y).
  rewrite <- (literal_store (write_rc sy framed form cls) LongField).
  assert (At : reinst_lines (write_rc sy framed form cls) b
    (EPlain 2 (PInst (test_word m (Derived,y)))) =
    fresh_setup form Derived ++ access_check patch_cx (patch_kind m) ++
      rraw_store (write_rc sy framed form cls) (field_width LongField) (Const y)).
  { cbn [test_word fst snd reinst_lines rpinst_lines word_store access_place rraw_access].
    destruct form as [| |[]]; [contradiction| | |]; f_equal; reflexivity. }
  rewrite At, app_assoc. f_equal.
  unfold write_sum, second_address.
  destruct form as [| |[]]; [contradiction| | |]; destruct (d =? 0); reflexivity.
Qed.

Lemma write_inline_lines sy framed cls b d y m :
  -2147483648 <= d <= 2147483647 ->
  let rc := write_rc sy framed InlineAddress cls in
  reinst_lines rc b (write_combined d y m) =
  second_address InlineAddress d ++ access_check patch_cx (patch_kind m) ++
    store_lines (choose_store y).
Proof.
  intros Fits rc. change (store_lines (choose_store y)) with (field_store LongField y).
  rewrite <- (literal_store rc LongField). unfold second_address.
  destruct (d =? 0) eqn:Zero.
  - apply Z.eqb_eq in Zero. subst d. reflexivity.
  - apply Z.eqb_neq in Zero. change (second_setup InlineAddress d) with
      ([sum_line HR10 "rax" d] ++ [reload_lower InlineAddress]).
    rewrite <- (add_immediate rc d HR10 None "rax" "eax" Fits Zero eq_refl).
    rewrite <- app_assoc. reflexivity.
Qed.

Definition write_payload form x d y n m steps :=
  first_setup form ++ access_check patch_cx (patch_kind n) ++ store_lines (choose_store x) ++
  second_address form d ++ access_check patch_cx (patch_kind m) ++ store_lines (choose_store y) ++
  flat_map (repeated_lines form) steps.

Theorem write_body_lines sy framed b cls x d y n m steps :
  -2147483648 <= d <= 2147483647 ->
  let form := write_form steps in
  flat_map (reinst_lines (write_rc sy framed form cls) b) (write_choices x d y n m steps) =
    write_payload form x d y n m steps.
Proof.
  intros Fits form. pose proof (stores_retained None (map write steps)) as Keep.
  unfold write_form in form. fold form in Keep.
  unfold write_choices, write_payload. cbn [flat_map]. rewrite write_first_lines.
  destruct (combines None (map write steps)) eqn:Test.
  - assert (Same : form = InlineAddress) by (unfold form, addresses; now rewrite Test).
    rewrite Same in Keep |- *. cbn [flat_map].
    rewrite (write_inline_lines _ _ _ _ _ _ _ Fits), (write_later_lines _ _ _ _ _ _ _ Keep).
    now rewrite <- !app_assoc.
  - assert (Other : form <> InlineAddress).
    { unfold form, addresses. rewrite Test. now destruct (can_share (map write steps)). }
    cbn [flat_map]. rewrite (write_later_lines _ _ _ _ _ _ _ Keep).
    pose proof (write_next_lines sy framed form cls b d y m Fits Other) as Second.
    cbn zeta in Second.
    rewrite (app_assoc (reinst_lines _ _ _) (reinst_lines _ _ _) _), Second.
    now rewrite <- !app_assoc.
Qed.
