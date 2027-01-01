(** A reused frame can still contain pointers from the previous call.
    The prologue must replace every [[root]] with zero or a pointer
    bound from the caller. This obligation depends on the frame layout
    and the argument moves, independently of the parameter checks. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Semantics Validate.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Machine Amd64Survives
  Amd64StaticUsesLines Amd64AuditInterface Amd64EmitFrame Amd64EmitListing Amd64Labels
  Located LocatedAllocation SelectDriver SelectRep SelectInstall SelectHomes SelectMapEntry
  SelectImagePrefix SelectImageHeader SelectImageOrdinary SelectImageBank
  SelectSlotInputs SelectSlotMoves SelectSlotGroup SelectSlotClear.
From Backend Require SelectPollLayout SelectMapPayload SelectRoots SelectImageMoves
  SelectOrdinaryInputs Gimso Encode.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section Function.
Context (md : Syntax.module) (f : func) (pl : plan) (rc : rctx).
Hypothesis V : valid md = Some true.
Hypothesis M : In (IFunc f) md.
Hypothesis L : lower_function (module_symbols md) f = Some pl.
Hypothesis C : allocated_context (module_symbols md) f pl = Some rc.
Hypothesis Ret : pl_return pl = Registers.
Let p := entry_plan f pl.
Let base := cx_base (rc_cx rc).
Let ws := fast_params (fn_params (private_body f)).
Let priv := has_private_entry p.
Let names := symbolic_labels (allocated_tail f pl rc).

Local Lemma words : pl_incoming p = ws /\ pl_return p = Registers /\
  fr_roots (pl_frame p) = fr_roots (pl_frame pl) /\ pl_sites p = pl_sites pl /\ pl_nlocals p = pl_nlocals pl.
Proof.
  pose proof (lowered_words _ _ _ L) as W.
  unfold p,entry_plan,share_param_lowers. destruct (shared_flights _); repeat split; assumption.
Qed.

Local Lemma stages : rc_framed rc = true ->
  early rc p = (if priv then group rc (Some true) ws (inputs (private_body f)) [] else []) ++
    rlowers_zeroing (root_count p) base (skipped rc (private_body f)) /\
  late rc p = group rc (if priv then None else Some false) ws (inputs (private_body f)) [].
Proof.
  intro Fr. unfold early,late,inputs. rewrite Fr,(proj1 words). unfold ws,priv.
  destruct (typed_locations _ _) as [[ls n] x],(has_private_entry p); now split.
Qed.

Local Lemma root rs out i : rc_framed rc = true -> shim_regs (private_body f) Original (shim f pl rc) = Some rs ->
  arguments f pl rc rs = Some out -> 0 <= i < root_count p ->
  let d := base - 16 - 8*i in
  if existsb (Z.eqb d) (skipped rc (private_body f)) then supplied (private_body f) (slots out d) else slots out d = Low Zero.
Proof.
  intros Fr Shim Run Range d.
  assert (Apart : forall n, slot (rc_cx rc) (KTmp n) <> Some d).
  { intros n H. pose proof (SelectMapPayload.payload_before _ _ _ _ _ _ V M L C (or_intror (ex_intro _ n eq_refl)) H) as Bound.
    unfold d,base in Bound. unfold root_count,p in Range. lia. }
  pose proof (valid_function_temps _ _ V M) as Names. unfold function_temps in Names. rewrite map_app,map_map in Names. apply NoDup_app_remove_r in Names.
  destruct (stages Fr) as [Early Late]. unfold arguments in Run. fold p names in Run.
  rewrite Early,Late,append in Run.
  destruct (compute _ _ _ _ _) as [a|] eqn:First; [|discriminate].
  destruct (compute rc (private_body f) names a _) as [b|] eqn:Clear; [|discriminate].
  assert (Live : live (Some priv) (packet (private_body f)) (registers (installed rc rs))).
  { rewrite (proj1 (unchanged rc rs)). exact (SelectSlotInputs.initial _ _ _ _ (proj1 words) (proj1 (proj2 words)) Shim). }
  assert (A : (forall r, public r -> registers a r = expected r) /\
    (priv = true -> filled (private_body f) rc d a \/ ~ hit rc d (Some true) (packet (private_body f)))).
  { destruct priv.
    - destruct (execute (private_body f) _ _ Names d Apart _ _ _ Live First) as [Bank Effect]. tauto.
    - injection First as <-. split; [intros; apply Live; now left|discriminate]. }
  destruct A as [Bank Effect].
  destruct (SelectSlotClear.clear _ _ _ _ _ _ _ _ _ Range Clear) as [Preserve Zeroed].
  destruct (SelectSlotClear.header rc b d ltac:(unfold d,base; lia)) as [Slot Reg].
  assert (B : live (if priv then None else Some false) (packet (private_body f)) (registers (publish rc b))).
  { intros r [P|[Bad _]]; [now rewrite Reg,Preserve,Bank|destruct priv; discriminate]. }
  destruct (execute (private_body f) _ _ Names d Apart _ _ _ B Run) as [_ [[I Good]|[E Miss]]].
  - rewrite (proj2 (test _ _) I). exact Good.
  - fold d in Zeroed. rewrite E,Slot,Zeroed. destruct (existsb _ _) eqn:Skip; [|reflexivity].
    apply test in Skip. apply skip in Skip as (n & l & I & S).
    assert (Absent : active (if priv then None else Some false) (lower n) l <> true) by
      (intro H; apply Miss; now exists n,l).
    destruct priv; [|now elim Absent]. destruct (Effect eq_refl) as [[_ Good]|No]; [exact Good|].
    exfalso. apply No. exists n,l. split; [exact I|]. split; [|exact S].
    unfold active in *. destruct (private_reg _ _); [reflexivity|now elim Absent].
Qed.

(** A successful image suffices here. The object encoding is needed
    later to show that the prologue actually produces such an image. *)
Theorem slots_checked rs im : shim_regs (private_body f) Original (shim f pl rc) = Some rs ->
  arguments f pl rc rs = Some im -> check_entry_slots rc pl im (args_of (private_body f)) = true.
Proof.
  intros Shim Run. unfold check_entry_slots. destruct (rc_framed rc) eqn:Fr; [|reflexivity].
  cbn [negb orb]. apply andb_true_iff.
  destruct words as (W & R & Roots & Sites & Locals).
  pose proof (root rs im) as Check. specialize (fun i => Check i Fr Shim Run) as CheckAt.
  split.
  - unfold empty_suffix. rewrite <- Roots,<- Sites,<- Locals. apply forallb_forall. intros j J. apply in_seq in J.
    set (i := Zlength (fr_roots (pl_frame p)) - Zlength (pl_sites p) - 1 - Z.of_nat j).
    destruct (SelectRoots.root_prefix _ _ _ L) as (pre & post & _ & Size & _). fold p in Size.
    assert (0 <= Zlength pre) by (rewrite Zlength_correct; lia).
    assert (0 <= Zlength (pl_sites p)) by (rewrite Zlength_correct; lia).
    unfold SelectRoots.count in Size.
    specialize (CheckAt i ltac:(unfold i,root_count; lia)). cbv zeta in CheckAt.
    destruct (existsb _ _) eqn:E in CheckAt.
    + apply test in E. destruct (before _ _ _ _ _ V M L C E) as (k & K & Eq).
      unfold SelectRoots.count in K. fold p in K. unfold base,i in Eq. lia.
    + fold base. rewrite CheckAt. reflexivity.
  - rewrite <- Roots. apply forallb_forall. intros j J. apply in_seq in J.
    assert (I : 0 <= Z.of_nat j < root_count p) by (unfold root_count; rewrite Zlength_correct; lia).
    pose proof (SelectPollLayout.ready _ _ _ _ _ V M L C) as Ready.
    destruct (proj1 (SelectImageMoves.root _ _ Ready _ I)) as [Bounds Align].
    unfold entry_slot. apply andb_true_iff. split.
    + pose proof (base_bounds _ _ Ready). unfold slot_test,depth. rewrite !andb_true_iff,!Z.leb_le,Z.eqb_eq. lia.
    + pose proof (lowered_words _ _ _ L) as Inp. rewrite Inp.
      specialize (CheckAt _ I). cbv zeta in CheckAt. unfold skipped,base in CheckAt.
      destruct (existsb _ _); [exact CheckAt|now rewrite CheckAt].
Qed.
End Function.

Theorem ordinary md code rest obj f pl rc : valid md = Some true -> Gimso.compiles_to_amd64 md code ->
  Encode.encode_lines rest code = inl obj -> In (IFunc f) md ->
  lower_function (module_symbols md) f = Some pl -> allocated_context (module_symbols md) f pl = Some rc ->
  variadic_func f = false -> pl_return pl = Registers -> setjmp_func f = false ->
  exists im, final_image f pl rc = Some im /\ check_entry_slots rc pl im (args_of f) = true /\
    (checked_image f pl rc = true <->
      parameters im (allocated_placement f pl rc) (args_of f) (incoming_registers pl) = true).
Proof.
  intros V Built Enc M L C Fixed Ret Plain.
  destruct (SelectOrdinaryInputs.ordinary _ _ _ _ _ _ _ V Built Enc M L C Fixed Ret Plain) as (im & Run & Tests).
  destruct (SelectImageOrdinary.ordinary _ _ _ _ _ _ _ V Built Enc M L C Fixed Ret) as (rs & Shim & _ & Image & _).
  assert (Slots : check_entry_slots rc pl im (args_of f) = true).
  { rewrite Image in Run. destruct (pl_sites pl); [|discriminate]. pose proof (slots_checked _ _ _ _ V M L C Ret rs im) as E. rewrite (fixed_body _ Fixed) in E. exact (E Shim Run). }
  exists im. tauto.
Qed.
