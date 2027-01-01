(** The adapter passes the private body one extra pointer to the
    variadic snapshot. Its address and [[lower]] may cross the end of
    the integer register bank. The shim leaves every register that
    carries an incoming lower alone. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Syntax Semantics Validate.
From Backend Require Import Plan Abi Layout Regs Amd64Machine Amd64Survives Amd64StaticUsesLines
  Amd64AuditInterface Located LocatedAllocation SelectRep SelectInstall SelectDriver SelectHomes
  SelectSlotInputs SelectBodyShim SelectRetained SelectImageOrdinary SelectParameters.
From Backend Require SelectParameterCount SelectImageExecution SelectEntrySlots SelectMapEntry Gimso Encode.
Import ListNotations.

Local Lemma addresses ps ls acc n a l : In (n,Pointer a l) (sources ps ls acc) ->
  In (n,Pointer a l) acc \/ In l ls.
Proof.
  revert ls acc. induction ps as [|[k m] ps IH]; intros ls acc I; [now left|].
  destruct ls as [|x xs]; [destruct k; now left|].
  destruct k; cbn [sources] in I;
    try (destruct (IH _ _ I) as [[Bad|Old]|Here]; [discriminate|apply filter_In in Old; tauto|right; now right]).
  destruct xs as [|y ys].
  - destruct (IH _ _ I) as [[Bad|Old]|[]]; [discriminate|apply filter_In in Old; tauto].
  - destruct (IH _ _ I) as [[E|Old]|Here].
    + injection E as _ _ <-. right. right. now left.
    + apply filter_In in Old. tauto.
    + right. right. now right.
Qed.

Lemma preserved md f pl rc rs : lower_function (module_symbols md) f = Some pl -> pl_return pl = Registers ->
  shim_regs (private_body f) Original (shim f pl rc) = Some rs ->
  forallb (fun entry => unchanged_lower rs (snd entry)) (body_sources f) = true.
Proof.
  intros L Ret Shim. destruct (SelectEntrySlots.words md f pl L Ret) as (W & R & _).
  pose proof (SelectSlotInputs.initial f pl rc rs W R Shim) as Live.
  apply forallb_forall. intros [n [k loc|a l]] I; [reflexivity|].
  destruct (addresses _ _ _ _ _ _ I) as [Bad|Here]; [contradiction|].
  change (In l (inputs (private_body f))) in Here.
  destruct l as [s|x|i]; try reflexivity.
  pose proof (proj1 (proj2 (layout (private_body f)))) as All.
  assert (exists q, In (s,q) SelectPacket.bank) as [q Bank].
  { clear -All Here. induction All as [|k l ks ls Lane Tail IH]; [contradiction|].
    destruct Here as [E|I]; [subst l; exact (proj2 Lane)|now apply IH]. }
  assert (Keep : rs q = expected q) by (apply Live; left; destruct Bank as [E|[E|[E|[E|[]]]]]; injection E as <- <-; unfold public; auto).
  destruct Bank as [E|[E|[E|[E|[]]]]]; injection E as <- <-;
    match type of Keep with rs ?r = _ => change (same_source (rs r) (Original r) = true); now rewrite Keep end.
Qed.

(** A setjmp site emits a helper call that the symbolic prologue cannot
    run. Otherwise the only remaining test concerns a Single that the
    private shim loads as a full word. *)
Theorem body md code rest obj f pl rc : valid md = Some true -> Gimso.compiles_to_amd64 md code ->
  Encode.encode_lines rest code = inl obj -> In (IFunc f) md ->
  lower_function (module_symbols md) f = Some pl -> allocated_context (module_symbols md) f pl = Some rc ->
  pl_return pl = Registers ->
  (match body_image f pl rc, shim_regs (private_body f) Original (shim f pl rc) with
   | Some im, Some rs =>
       let src := body_sources f in
       saved_image rc im && origin_image f rc im && SelectMapEntry.check_entry_slots rc pl im src &&
       parameters im (allocated_placement f pl rc) src (incoming_registers pl) &&
       forallb (fun entry => unchanged_lower rs (snd entry)) src
   | _,_ => false end = true <-> pl_sites pl = [] /\ compatible f pl = true).
Proof.
  intros V Built Enc M L C Ret.
  destruct (SelectImageOrdinary.body _ _ _ _ _ _ _ V Built Enc M L C Ret) as (rs & Shim & _ & Image & Keep).
  destruct (proj2 (SelectImageExecution.execution _ _ _ _ _ _ _ V Built Enc M L C Ret rs)
    (SelectParameterCount.compiled _ _ _ _ _ V Built Enc M)) as [im Run].
  rewrite Image,Shim. destruct (pl_sites pl); [|intuition discriminate]. rewrite Run.
  destruct (Keep _ Run) as [Saved Origin].
  pose proof (SelectEntrySlots.slots_checked _ _ _ _ V M L C Ret _ _ Shim Run) as Slots.
  change (SelectMapEntry.check_entry_slots rc pl im (body_sources f) = true) in Slots.
  cbv zeta.
  rewrite Saved,Origin,Slots,(preserved _ _ _ _ _ L Ret Shim),andb_true_r. cbn [andb].
  split; [intro H; split; [reflexivity|]|intros [_ H]]; now apply (parameters_exact _ _ _ _ V M L C Ret _ _ Shim Run).
Qed.
