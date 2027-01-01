(** Suppose the ordinary compiler has produced an AMD64 object. When
    will the certified compiler return the same listing? We answer
    this question for both ways the frontend enters the compiler.
    The answer depends on the final IR and the actual allocation. It
    does not ask for a proof about any particular source program. *)
From Stdlib Require Import List Bool.
From Nanofil Require Import Term Syntax Transport ValidFast.
From Backend Require Import Asm Compile Fuse Abi Regs Amd64Compiled Amd64AuditCompiler
  Amd64Labels Amd64StaticUsesLines Amd64Survives LocatedAllocation SelectReads SelectDriver.
From Backend Require Amd64EncodeLabels Certified CertifiedShared ChecksProof Encode Gimso SelectFamilies
  SelectObligations SelectEntryStructure SelectPlain SelectRetains SelectValidated SelectRep SelectRuntime SelectLibrary.

(** The read check visits the original instructions. A failed fusion
    would make the check return false before it visited any of them.
    The emitted function supplies the missing evidence that fusion
    succeeded and that the allocator chose a context for this plan. *)
Lemma reads md code : Gimso.validated md -> Gimso.compiles_to_amd64 md code ->
  (plain_reads md = true <-> no_dropped_reads md).
Proof.
  intros V Compiled. split; [intro Ok; exact (proj2 (plain_ok _ Ok))|].
  intro Kept. pose proof (SelectPlain.compiled _ _ V Compiled) as Plain.
  destruct Compiled as (os & Built & _).
  unfold plain_reads. apply forallb_forall. intros [f| | |] Member; try reflexivity.
  destruct (In_nth_error _ _ Member) as [i At].
  destruct (SelectObligations.function_at Built i f At) as (pl & rc & lines & Low & Ctx & _).
  cbn beta iota. rewrite (Plain f Member),andb_true_l.
  destruct (fused_blocks (fn_params f) (fn_blocks f)) as [bs|] eqn:F.
  - apply forallb_forall. intros b B. apply forallb_forall. intros inst I.
    destruct (retains _ _) as [|Lost]; [reflexivity|].
    exact (False_rect _ (Lost (Kept f pl rc bs b inst Member Low Ctx F B I))).
  - unfold lower_function in Low. rewrite F in Low. discriminate.
Qed.

(** A function must use the ordinary backend and satisfy its entry
    convention. Inside each block only the instructions left by
    [SelectValidated.instructions] need attention. The compiler has
    already settled every branch, including the moves for [[phi]]s.
    Selection rejects any plan that drops a required read, so the
    caller need not prove that property separately. *)
Definition remaining md :=
  forall i f pl rc, nth_error md i = Some (IFunc f) ->
    lower_function (module_symbols md) f = Some pl -> allocated_context (module_symbols md) f pl = Some rc ->
    setjmp_func f = false /\ SelectEntryStructure.remaining f pl rc /\
    forall n eb, nth_error (allocated_blocks pl) n = Some eb -> SelectValidated.instructions false false md i f pl rc n eb.

(** The encoder rejects duplicate labels, so a second test for unique
    labels cannot reject an object that the encoder produced. *)
Theorem checked md os pad obj : Gimso.validated md -> force_pieces (module_code_allocated md) = Some os ->
  Encode.encode_lines pad (output_lines os) = inl obj ->
  (CertifiedShared.checked md = Some (output_lines os) <-> remaining md).
Proof.
  intros V Built Enc. pose proof (Amd64EncodeLabels.encode_lines_unique _ _ _ Enc) as Unique.
  assert (Compiled : Gimso.compiles_to_amd64 md (output_lines os)) by (exists os; auto).
  rewrite CertifiedShared.checked_eq. unfold Certified.checked.
  unfold Gimso.validated in V. rewrite valid_fast_eq,V,Built,Unique.
  assert (Pass : forall b : bool, (if b then Some (output_lines os) else None) = Some (output_lines os) <-> b = true)
    by (intros []; intuition discriminate).
  rewrite Pass,andb_true_iff,(reads _ _ V Compiled).
  unfold SelectFamilies.family,SelectFamilies.family_for,remaining.
  rewrite <- (SelectValidated.encoded false false md _ _ _ V Compiled Enc).
  split; [apply proj2|]. intro Selected. split; [now apply (SelectRetains.retained false false)|exact Selected].
Qed.

(** The optimizing frontend supplies a module after copy propagation.
    A successful ordinary compilation pins down the same validated
    module that the certified compiler checks. *)
Theorem copied mode src ps os pad obj : checked_lines_allocated_checks mode src = Pieces ps ->
  force_pieces ps = Some os -> Encode.encode_lines pad (output_lines os) = inl obj ->
  (CertifiedShared.copied mode src = Some (output_lines os) <->
   exists md, checked_final mode src = Some md /\ remaining md).
Proof.
  intros Ordinary Built Enc. destruct (checked_allocated_valid _ _ _ Ordinary) as (md & Final & V & ->).
  rewrite Final. assert (Same : CertifiedShared.copied mode src = CertifiedShared.checked md).
  { unfold checked_lines_allocated_checks in Ordinary. rewrite ChecksProof.checked_code_eq in Ordinary.
    unfold checked_code_with in Ordinary. unfold CertifiedShared.copied,checked_final in *.
    destruct (Pizlonate.pizlonate_module src) as [encoded|]; [|discriminate].
    destruct (decode_module encoded) as [raw|]; [|discriminate].
    destruct (valid_fast raw) as [[]|]; try discriminate. now injection Final as ->. }
  rewrite Same,(checked _ _ _ _ V Built Enc). split.
  - intro R. now exists md.
  - intros [m [E R]]. now injection E as <-.
Qed.

(** The other frontend asks the compiler to promote locals and
    propagate copies first. These passes are identical in both modes. *)
Theorem full mode src ps os pad obj : cc_allocated_checks mode src = Pieces ps ->
  force_pieces ps = Some os -> Encode.encode_lines pad (output_lines os) = inl obj ->
  (CertifiedShared.full mode src = Some (output_lines os) <->
   exists md, final_module mode src = Some md /\ remaining md).
Proof.
  unfold cc_allocated_checks,promoted_code,CertifiedShared.full,final_module.
  destruct (Promote.promote_module src) as [promoted|]; [|discriminate].
  destruct (Copy.copy_module promoted) as [propagated|]; [|discriminate].
  exact (copied mode propagated ps os pad obj).
Qed.

(** The ordinary compiler can use the same safety proof without
    running the certified compiler. The compiler owes the remaining
    facts about its final module. The runtime must still restrict
    indirect calls to the destinations that the proof covers. *)
Theorem ordinary_safe mode src ps os pad obj md E w table :
  cc_allocated_checks mode src = Pieces ps -> force_pieces ps = Some os ->
  Encode.encode_lines pad (output_lines os) = inl obj -> final_module mode src = Some md ->
  remaining md -> SelectFamilies.dispatch_closed w md ->
  Gimso.memory_safe E (SelectRuntime.honest w) (SelectRuntime.ready w) SelectRep.FileCall.owned
    (SelectLibrary.links E w table) (SelectFamilies.sites w) md (output_lines os).
Proof.
  intros Ordinary Built Enc Final Rest Registry.
  assert (Accepted : Certified.full mode src = Some (output_lines os)).
  { rewrite <- CertifiedShared.full_eq, (full _ _ _ _ _ _ Ordinary Built Enc). now exists md. }
  assert (Closed : forall m, final_module mode src = Some m -> SelectFamilies.dispatch_closed w m).
  { intros m Same. rewrite Final in Same. now injection Same as <-. }
  destruct (Certified.full_safe _ _ _ E w table Closed Accepted) as (m & Same & _ & _ & _ & _ & Safe).
  rewrite Final in Same. now injection Same as <-.
Qed.
