(** A pointer copy can take its address and its [[lower]] word from
    different operands. The emitter skips both moves exactly when the
    address stays in its register and the lower stays in its slot. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Syntax Semantics Validate Dominance.
From Backend Require Import Asm Plan Fuse Abi Layout Emit EmitInst Regs
  Amd64StaticUsesLines Amd64Survives Amd64EmitAllocation Amd64Lowering Amd64Compiled
  Located LocatedAllocation SelectDriver SelectSpill SelectFamilies
  SelectLoadForm SelectOffset SelectCarry SelectFlightInputs SelectNoLower SelectAdjust.
From Backend Require LocatedSlots LocatedSharedCaps LocatedBindings SelectOrigin
  SelectCopyItems SelectJumpInput SelectObligations SelectFused.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma store cx r k : slot_store cx r k <> [] /\ forallb no_local (slot_store cx r k) = true.
Proof. unfold slot_store,with_slot. destruct (slot _ _); split; discriminate || reflexivity. Qed.

Lemma address rc v r : rload_into rc v false (hreg64 r) (hreg32 r) = [] ->
  exists n, v = Tmp n /\ nm_find n (rc_reg rc) = Some r.
Proof.
  destruct v as [n|z|g]; [| |discriminate].
  2: { exact (fun E => False_rect _ (proj1 (SelectCopyItems.literal z false (Some r)) E)). }
  unfold rload_into. destruct (nm_find _ _) as [s|] eqn:R.
  - intro E. exists n. split; [reflexivity|]. rewrite R. destruct s,r; discriminate || reflexivity.
  - unfold with_slot. destruct (slot _ _); discriminate.
Qed.

Theorem silent rc d a lw : rflight_lines rc d Copy [a] lw = [] <->
  shared_lower (rc_cx rc) lw d = true /\ exists n r, flight_arg_val a = Tmp n /\
    nm_find n (rc_reg rc) = Some r /\ nm_find d (rc_reg rc) = Some r.
Proof.
  unfold rflight_lines. cbn [rflight_addr_into]. split.
  - destruct (nm_find d _) as [r|] eqn:D; intro E; apply app_eq_nil in E as [A B].
    + split.
      * destruct (shared_lower _ _ _); [reflexivity|]. apply app_eq_nil in A as [_ S].
        now destruct (proj1 (store _ _ _) S).
      * destruct (address _ _ _ B) as (n & V & R). exists n,r. auto.
    + apply app_eq_nil in B as [_ S]. now destruct (proj1 (store _ _ _) S).
  - intros [Share (n & r & V & R & D)]. rewrite Share,D,V. unfold rload_into. rewrite R,String.eqb_refl. reflexivity.
Qed.

Lemma uninterrupted_copy rc d a lw : forallb no_local (rflight_lines rc d Copy [a] lw) = true.
Proof.
  assert (Load : forall v dst low, forallb no_local (rload_into rc v false dst low) = true).
  { intros [n|z|g] dst low; unfold rload_into.
    - destruct (nm_find _ _) as [r|].
      + destruct (String.eqb _ _); reflexivity.
      + unfold with_slot. destruct (slot _ _); reflexivity.
    - unfold load_const_reg. cbn zeta. repeat match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity.
    - reflexivity. }
  assert (Lower : forallb no_local (match lw with LowerOf p => rlower_load rc p "rcx"
    | LowerNone => [ins "xor" "l" [reg "ecx"; reg "ecx"]] end) = true).
  { destruct lw as [|[n|z|g]]; try reflexivity. unfold rlower_load,lower_load,slot_load,with_slot.
    destruct (slot _ _); reflexivity. }
  unfold rflight_lines. cbn [rflight_addr_into]. destruct (nm_find _ _), (shared_lower _ _ _);
    repeat rewrite forallb_app; rewrite Load; repeat rewrite (proj2 (store _ _ _)); try rewrite Lower; reflexivity.
Qed.

Section File.
Context (md : Syntax.module) (x : plan_item).
Let rc := context x.
Let sy := module_symbols md.
Hypothesis V : valid md = Some true.
Hypothesis M : In (IFunc (fn x)) md.
Hypothesis Low : lower_function sy (fn x) = Some (lowered x).
Hypothesis C : allocated_context sy (fn x) (lowered x) = Some rc.

(** A spilled address cannot overlap the destination's lower word.
    This argument leaves the two lower words free to share a slot. *)
Lemma payload d dest n k : In (d,P) (function_temps (fn x)) ->
  pm_lower (placement_of x) d = HSlot dest -> word_input x k (Tmp n) = true ->
  kept x n = true /\ temp x n k = true /\ exists p, locate rc (Tmp n) = Some p /\ avoids dest p = true.
Proof.
  intros Def Root Word. unfold word_input,register_input,spilled in Word.
  split.
  { cbn [placement_of allocated_placement pm_home] in Word. unfold temp_home in Word.
    unfold kept. destruct (has_home _ _ _); [reflexivity|discriminate]. }
  unfold locate,rc. destruct (pm_home _ _) as [r|off|] eqn:H; [| |discriminate].
  - rewrite orb_false_r in Word. split; [exact Word|]. rewrite (reg_at _ _ _ H). eauto.
  - split; [exact Word|]. destruct (spill_at _ _ _ H) as [R S]. rewrite R,S.
    exists (FromSlot off). split; [reflexivity|]. unfold avoids. apply negb_true_iff,Z.eqb_neq.
    intro Eq. subst off. exact (LocatedSlots.root_excludes_payload _ _ _ _ _ _ _ V M Low
      (LocatedSlots.slot_context _ _ _ _ C) Def (eq_sym Root) (eq_sym H)).
Qed.

Lemma complete eb idx d args lw : In eb (allocated_blocks (lowered x)) ->
  In (EPlain idx (PInst (FPlain (Flight d Copy args lw)))) (eb_insts eb) ->
  exists a, args = [a] /\ adjust_ok x d Unchanged a a lw = true.
Proof.
  intros B I. destruct (SelectOrigin.plain_source _ _ _ _ _ _ Low B I) as (b & raw & Here & Src & Eq).
  assert (Raw : raw = Flight d Copy args lw).
  { unfold prepared_check in Eq. repeat match type of Eq with
    | (match ?v with _ => _ end) = _ => destruct v
    end; discriminate || exact Eq. }
  subst raw. pose proof (validated_inst _ _ _ _ V M Here Src) as U.
  destruct args as [|a [|w vs]]; [discriminate| |discriminate]. exists a. split; [reflexivity|].
  cbn [valid_inst forallb] in U. rewrite !andb_true_iff in U. destruct U as [[_ [Arg _]] Donor].
  assert (Def : In (d,P) (temp_defs (fn x))).
  { apply in_or_app. right. apply in_flat_map. exists b. split; [exact Here|]. apply in_or_app. right.
    apply in_flat_map. exists (Flight d Copy [a] lw). split; [exact Src|now left]. }
  assert (Kept : In d (materialized (fn x) (allocated_blocks (lowered x)))).
  { apply in_or_app. right. apply in_flat_map. exists eb. split; [exact B|]. apply in_or_app. right.
    apply in_flat_map. eexists. split; [exact I|now left]. }
  destruct (SelectJumpInput.home md sy x V M Low C _ _ Def eq_refl Kept) as [Word Root].
  specialize (Root eq_refl). unfold root_slot in Root.
  destruct (pm_lower _ _) as [|dest|] eqn:D; try discriminate.
  pose proof (LocatedBindings.inventory_in _ _ Def) as Inv.
  destruct (payload _ _ _ _ Inv D Word) as (Kd & Td & out & Out & Sep).
  pose proof (proj2 (LocatedSharedCaps.lower_slot_home _ _ _ _ _ D)) as Slot.
  assert (Read : forall n k, k = P \/ k = L -> valid_use (temp_defs (fn x)) k (Tmp n) = true ->
    In n (inst_uses (Flight d Copy [a] lw)) ->
    word_input x k (Tmp n) = true /\ (k = P -> root_slot x n = true)).
  { intros n k Kind Use Used. unfold valid_use in Use. destruct (lookup _ _) as [h|] eqn:E; [|discriminate].
    destruct (lookup_some_in _ _ _ _ E) as (q & Name & InT). apply name_eqb_true in Name. subst q.
    assert (Same : h = k) by (destruct Kind as [->| ->]; destruct h; discriminate || reflexivity).
    subst h. assert (Class : proof_class k = false) by (destruct Kind as [->| ->]; reflexivity).
    apply (SelectJumpInput.home md sy x V M Low C _ _ InT Class).
    exact (SelectCopyItems.material _ _ _ _ _ _ _ _ Low B I Used (LocatedBindings.inventory_in _ _ InT) Class). }
  assert (Don : donor_ok x lw = true).
  { destruct lw as [|[n|z|g]]; try reflexivity; try discriminate.
    destruct (Read n P (or_introl eq_refl) Donor) as [Wn Rn].
    { destruct a as [[| |]|[| |]]; cbn; auto. }
    specialize (Rn eq_refl). unfold root_slot in Rn. destruct (pm_lower (placement_of x) n) as [|s|] eqn:H; try discriminate.
    destruct (LocatedSharedCaps.lower_slot_home _ _ _ _ _ H) as [_ S].
    destruct (payload _ _ _ _ Inv D Wn) as (Kn & Tn & _). unfold donor_ok. now rewrite Kn,Tn,S. }
  assert (Input : arg_ok x a = true /\ exists p, locate rc (flight_arg_val a) = Some p /\ avoids dest p = true).
  { destruct a as [[n|z|g]|[n|z|g]]; try discriminate;
      try (split; [reflexivity|exists (Literal z); now split]).
    - destruct (payload _ _ _ _ Inv D (proj1 (Read n L (or_intror eq_refl) Arg (or_introl eq_refl)))) as (K & T & A).
      split; [unfold arg_ok; cbn [flight_arg_val]; now rewrite K,T|exact A].
    - destruct (payload _ _ _ _ Inv D (proj1 (Read n P (or_introl eq_refl) Arg (or_introl eq_refl)))) as (K & T & A).
      split; [unfold arg_ok; cbn [flight_arg_val]; now rewrite K,T|exact A]. }
  destruct Input as (Ok & p & At & Safe). unfold adjust_ok. fold rc in Slot |- *. cbn zeta.
  now rewrite At,Out,Slot,Kd,Td,Don,Ok,Sep,Safe.
Qed.
End File.

Theorem operands md os x n eb off idx d args lw :
  valid md = Some true -> force_pieces (module_code_allocated md) = Some os ->
  In x (items md) -> action x = Instruction n eb off (EPlain idx (PInst (FPlain (Flight d Copy args lw)))) ->
  exists a, args = [a] /\ adjust_ok x d Unchanged a a lw = true /\ SelectFused.no_calls x = true.
Proof.
  intros V Built Member Act.
  apply (SelectObligations.enumerated Built) in Member as
    (i & f & pl & rc & code & u & At & _ & Low & C & _ & _ & -> & Need).
  cbn [action] in Act. subst u.
  destruct Need as [Eq|[[_ Eq]|(j & block & Block & [[_ Eq]|[(pos & op & Op & Eq)|Eq]])]]; try discriminate.
  injection Eq as <- <- <- <-.
  set (x := Item i f pl rc (Instruction n eb off (EPlain idx (PInst (FPlain (Flight d Copy args lw)))))).
  destruct (complete md x V (nth_error_In _ _ At) Low C eb idx d args lw
    (nth_error_In _ _ Block) (nth_error_In _ _ Op)) as (a & -> & Ok).
  exists a. split; [reflexivity|]. split; [exact Ok|exact (uninterrupted_copy rc d a lw)].
Qed.

(** The current adjustment rule requires an instruction to execute.
    Its only remaining test on a valid copy is whether the emitter
    left any instructions at all. *)
Theorem active md os x n eb off idx d args lw :
  valid md = Some true -> force_pieces (module_code_allocated md) = Some os ->
  In x (items md) -> action x = Instruction n eb off (EPlain idx (PInst (FPlain (Flight d Copy args lw)))) ->
  fam_adjust x = match emitted x with [] => false | _ => true end.
Proof.
  intros V Built Member Act.
  destruct (operands _ _ _ _ _ _ _ _ _ _ V Built Member Act) as (a & -> & Ok & Calls).
  unfold fam_adjust,active_lines. now rewrite Act,Ok,Calls.
Qed.

(** Every validated pointer copy either executes the adjustment or
    advances the IR at the same program counter. The emitter's empty
    list proves that the result shares both the address register and
    the donor's lower slot. *)
Theorem enumerated borrowed enabled md os x n eb off idx d args lw :
  valid md = Some true -> force_pieces (module_code_allocated md) = Some os ->
  In x (items md) -> action x = Instruction n eb off (EPlain idx (PInst (FPlain (Flight d Copy args lw)))) ->
  family_with borrowed enabled md x = true.
Proof.
  intros V Built Member Act.
  assert (Covered : fam_adjust x = true \/ fam_silent x = true).
  { destruct (emitted x) eqn:Lines.
    2: { left. now rewrite (active _ _ _ _ _ _ _ _ _ _ V Built Member Act),Lines. }
    right. destruct (operands _ _ _ _ _ _ _ _ _ _ V Built Member Act) as (a & -> & Ok & _).
    assert (Empty : rflight_lines (context x) d Copy [a] lw = []).
    { unfold emitted in Lines. now rewrite Act in Lines. }
    apply silent in Empty as [Lower (p & r & Arg & Src & Dst)].
    unfold fam_silent. rewrite Act. cbn [SelectSilentFlight.source_arg].
    unfold SelectSilentFlight.accepts. cbn zeta.
    rewrite Ok,Lower,Arg,Src,Dst,Lines. now destruct r. }
  unfold family_with. destruct Covered as [H|H]; rewrite H; repeat rewrite orb_true_r; reflexivity.
Qed.
