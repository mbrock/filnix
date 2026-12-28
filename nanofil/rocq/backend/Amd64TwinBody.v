(** The first check starts with the argument in RAX
    and its [[lower]] in RCX. For the second check the
    emitter can put a sum directly in RAX, change the
    argument register in place or use a second register.
    We compute all three sequences for any nonzero
    displacement that fits the instruction. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Fuse FrameSlots Abi Layout EmitInst Emit Regs
  Amd64Survives Amd64StaticUsesLines Amd64EmitSafety Amd64ByteFamily
  Amd64Patch Amd64PatchFuse Amd64PatchPlan Amd64PatchBlocks Amd64PatchBody Amd64PatchCode
  Amd64MovesLive Amd64Overlay Amd64OverlayFuse Amd64OverlayFrame
  Amd64OverlayBlocks Amd64OverlayAllocate Amd64OverlayCode Amd64PatchLive
  Amd64TwinWords Amd64TwinValid Amd64TwinFuse Amd64TwinPlan Amd64TwinBlocks
  Amd64TwinLive Amd64TwinWeights Amd64TwinAllocate Amd64Access Amd64Guarded
  Amd64TwinLayout Amd64EmitReuse
  EmitObject Amd64Machine Amd64Word Amd64AuditWorld Amd64AuditInterface Amd64AuditOperand.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition reload_lower form :=
  ins "mov" "q" [mem (saved_lower form) "rbp"; reg "rcx"].

Definition select_address form to :=
  ins "mov" "q" [reg (hreg64 (address_home form to)); reg "rax"].

Definition first_setup form := [select_address form Base;reload_lower form].

Definition separate_sum first d :=
  ins "lea" "q" [mem d (hreg64 (address_home (Separate first) Base));
                   reg (hreg64 (address_home (Separate first) Derived))].

Definition change_in_place d := ins "add" "q" [imm d;reg "r10"].

Definition second_setup form d :=
  match form with
  | InlineAddress => [address_line HR10 d;reload_lower form]
  | InPlace => [change_in_place d;select_address form Derived;reload_lower form]
  | Separate first => [separate_sum first d;select_address form Derived;reload_lower form]
  end.

Definition twin_lines form w :=
  address_line (address_home form (fst w)) 0 :: store_lines (choose_store (snd w)).

Lemma initial_guard sy framed form b x :
  reinst_lines (twin_rc sy framed form) b (EPlain 0 (PInst (patch_check 8 x))) =
  first_setup form ++ access_check patch_cx (patch_kind 8) ++ store_lines (choose_store x).
Proof.
  change (store_lines (choose_store x)) with (field_store LongField x).
  rewrite <- (literal_store (twin_rc sy framed form) LongField).
  now destruct form as [| |[]].
Qed.

Lemma subsequent_lines sy framed form b i ws :
  Forall (retained_store form) ws ->
  flat_map (reinst_lines (twin_rc sy framed form) b) (subsequent i ws) =
    flat_map (twin_lines form) ws.
Proof.
  intro Kept. revert i. induction Kept as [|[to x] ws Here Kept IH]; intro i; [reflexivity|].
  cbn [subsequent flat_map]. rewrite IH.
  unfold twin_lines at 2. cbn [snd].
  change (store_lines (choose_store x)) with (field_store LongField x).
  rewrite <- (literal_store (twin_rc sy framed form) LongField).
  destruct form as [| |[]],to; try discriminate Here; reflexivity.
Qed.


(** ## Computing the address

    When the destination already contains the argument,
    the emitter can use an immediate addition. Otherwise
    it uses a single address calculation. The instruction
    width accepts either sign of displacement. *)

Definition sum_line src dst d :=
  if String.eqb (hreg64 src) dst then ins "add" "q" [imm d;reg dst]
  else ins "lea" "q" [mem d (hreg64 src);reg dst].

Lemma add_immediate rc d src hr dst short :
  -2147483648 <= d <= 2147483647 -> d <> 0 ->
  nm_find (TAtom "p") (rc_reg rc) = Some src ->
  radd_into rc false (operand Base) (Const d) hr dst short = [sum_line src dst d].
Proof.
  intros Fits Nonzero Home. cbn [operand radd_into].
  rewrite Home, (displacement_immediate d Fits), (proj2 (Z.eqb_neq _ _) Nonzero).
  unfold sum_line. now destruct (String.eqb (hreg64 src) dst).
Qed.

Lemma sum_into_register sy framed form b d :
  -2147483648 <= d <= 2147483647 -> d <> 0 -> form <> InlineAddress ->
  let src := address_home form Base in
  let dst := address_home form Derived in
  reinst_lines (twin_rc sy framed form) b (EPlain 1 (PInst (FPlain (flight d)))) =
  [sum_line src (hreg64 dst) d].
Proof.
  intros Fits Nonzero SeparateForm src dst.
  assert (Home : nm_find (TAtom "p") (rc_reg (twin_rc sy framed form)) = Some src)
    by now destruct form as [| |[]].
  rewrite <- (add_immediate _ d _ (Some dst) _ (hreg32 dst) Fits Nonzero Home).
  unfold dst. destruct form as [| |[]]; [contradiction| | |]; reflexivity.
Qed.

Lemma sum_into_rax sy framed b d y :
  -2147483648 <= d <= 2147483647 -> d <> 0 ->
  reinst_lines (twin_rc sy framed InlineAddress) b (combined_store d y) =
  second_setup InlineAddress d ++ access_check patch_cx (patch_kind 8) ++
    store_lines (choose_store y).
Proof.
  intros Fits Nonzero. set (rc := twin_rc sy framed InlineAddress).
  change (store_lines (choose_store y)) with (field_store LongField y).
  rewrite <- (literal_store rc LongField).
  change (second_setup InlineAddress d) with
    ([sum_line HR10 "rax" d] ++ [reload_lower InlineAddress]).
  rewrite <- (add_immediate rc d HR10 None "rax" "eax" Fits Nonzero eq_refl).
  rewrite <- app_assoc. reflexivity.
Qed.


Lemma second_from_register sy framed form b d y side :
  -2147483648 <= d <= 2147483647 -> d <> 0 -> form <> InlineAddress ->
  let rc := twin_rc sy framed form in
  reinst_lines rc b (EPlain 1 (PInst (FPlain (flight d)))) ++
    reinst_lines rc b (EPlain 2 (PInst (twin_guard side y))) =
  second_setup form d ++ guard_lines patch_cx side 8 Write 1 ++ store_lines (choose_store y).
Proof.
  intros Fits Nonzero SeparateForm rc. unfold rc.
  rewrite (sum_into_register _ _ _ _ _ Fits Nonzero SeparateForm).
  change (store_lines (choose_store y)) with (field_store LongField y).
  rewrite <- (literal_store (twin_rc sy framed form) LongField).
  destruct form as [| |[]]; [contradiction| | |]; destruct side; reflexivity.
Qed.

Definition twin_payload form x d y side ws :=
  first_setup form ++ access_check patch_cx (patch_kind 8) ++ store_lines (choose_store x) ++
  second_setup form d ++ guard_lines patch_cx side 8 Write 1 ++ store_lines (choose_store y) ++
  flat_map (twin_lines form) ws.

Theorem emitted_payload sy framed b x d y side ws :
  -2147483648 <= d <= 2147483647 -> d <> 0 ->
  let form := addresses side ws in
  flat_map (reinst_lines (twin_rc sy framed form) b) (twin_instructions x d y side ws) =
    twin_payload form x d y side ws.
Proof.
  intros Fits Nonzero form. pose proof (stores_retained side ws) as Keep.
  pose proof (consistent side ws) as Mode. fold form in Keep,Mode.
  unfold twin_instructions, twin_payload. cbn [flat_map]. rewrite initial_guard.
  destruct (combines side ws) eqn:Test.
  - assert (Same : form = InlineAddress) by (unfold form, addresses; now rewrite Test).
    specialize (Mode Same).
    rewrite Same in Keep |- *. subst side.
    cbn [flat_map]. rewrite (sum_into_rax _ _ _ _ _ Fits Nonzero),
      (subsequent_lines _ _ _ _ _ _ Keep). now rewrite <- !app_assoc.
  - assert (Other : form <> InlineAddress).
    { unfold form, addresses. rewrite Test. now destruct (can_share ws). }
    cbn [flat_map]. rewrite (subsequent_lines _ _ _ _ _ _ Keep).
    pose proof (second_from_register sy framed form b d y side Fits Nonzero Other) as Second.
    cbn zeta in Second.
    rewrite (app_assoc (reinst_lines _ _ _) (reinst_lines _ _ _) _), Second.
    now rewrite <- !app_assoc.
Qed.
