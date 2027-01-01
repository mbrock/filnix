(** A linker receives a listing and a table of addresses for each
    file. Certification already tells us that the compiler produced
    that listing. It cannot tell us where the linker put it, or which
    definition the linker chose for an imported name. We separate
    these questions in the first check on a linked image. *)
From Stdlib Require Import List Bool ZArith.
From Nanofil Require Import Syntax ValidFast.
From Backend Require Import Asm Amd64Compiled Amd64AuditCompiler Amd64Labels SelectDriver SelectReads.
From Backend Require Amd64ProcedureLoop Certified CertifiedShared CertifiedStructure ImageBuild ImageEnvironment ImageFold
  Amd64EncodeLabels Checks Encode FreshChecks Gimso ImageLines ImageResume LocatedAllocation Regs SelectFamilies GetterSource
  SelectForwardPipeline SelectGetterLink SelectRetains SelectValidated.
Local Open Scope Z_scope.

(** The linker's replay checks the listing against the final IR. The
    certified compiler also checks every action in the allocated plan.
    Neither check needs a runtime or a choice of symbol addresses. *)
Theorem replay md code : CertifiedShared.checked md = Some code <->
  ImageBuild.replay md code = true /\ all_in_family SelectFamilies.family md = true.
Proof.
  rewrite CertifiedShared.checked_eq. unfold Certified.checked,ImageBuild.replay.
  destruct (valid_fast md) as [[]|]; try (split; [discriminate|intros [H _]; discriminate]).
  destruct (plain_reads md), (all_in_family SelectFamilies.family md);
    cbn [andb]; try (split; [discriminate|intros [H F]; discriminate]).
  destruct (force_pieces _) as [os|]; [|split; [discriminate|intros [H _]; discriminate]].
  split.
  - destruct (unique_labels (output_lines os)) eqn:U; [|discriminate].
    intros [= <-]. rewrite U,andb_true_r. split; [|reflexivity].
    unfold ImageFold.equal. destruct (list_eq_dec _ _ _); congruence.
  - intros [H _]. apply andb_true_iff in H as [Same U].
    apply ImageFold.eq_lines in Same. now rewrite <- Same,U.
Qed.

(** The ordinary compiler gives the linker the same evidence when
    its output encodes and satisfies the remaining selection rules. *)
Corollary ordinary md os pad obj : Gimso.validated md ->
  force_pieces (Regs.module_code_allocated md) = Some os ->
  Encode.encode_lines pad (output_lines os) = inl obj -> CertifiedStructure.remaining md ->
  ImageBuild.replay md (output_lines os) = true.
Proof.
  intros V Built Enc Rest. apply (proj2 (CertifiedStructure.checked _ _ _ _ V Built Enc)) in Rest.
  exact (proj1 (proj1 (replay _ _) Rest)).
Qed.

(** The machine jumps to the line after a label. The linker instead
    records the address of the label itself. Certification rules out
    duplicate definitions, and the line table gives both positions
    the same byte offset, even when several labels occur in a row. *)
Lemma labels table base listing points i :
  unique_labels (listing i) = true -> ImageLines.checked (listing i) (points i) = true ->
  (forallb (ImageBuild.local table base listing points i) (listing i) = true <->
   forall n s, nth_error (listing i) n = Some (Label (LSym s)) ->
     ImageEnvironment.symbol table i s = Some (base + ImageLines.offset (points i) n)).
Proof.
  intros Unique Lines.
  assert (At : forall n s, nth_error (listing i) n = Some (Label (LSym s)) ->
    (ImageBuild.local table base listing points i (Label (LSym s)) = true <->
     ImageEnvironment.symbol table i s = Some (base + ImageLines.offset (points i) n))).
  { intros n s Here. destruct (nth_error_split _ _ Here) as (pre & post & Code & Len).
    destruct (ImageLines.landing _ _ Lines _ _ Here) as (_ & q & _ & _ & _ & Offset).
    unfold ImageBuild.local. rewrite (Amd64ProcedureLoop.label_pc_at _ _ _ _ Unique Code),Len,
      <- (Offset _ eq_refl). destruct (ImageEnvironment.symbol table i s) as [x|];
      [rewrite Z.eqb_eq; split; congruence|split; discriminate]. }
  rewrite forallb_forall. split.
  - intros All n s Here. apply (At n s Here). exact (All _ (nth_error_In _ _ Here)).
  - intros All [[|s]| | |] Member; try reflexivity.
    destruct (In_nth_error _ _ Member) as [n Here]. apply (At n s Here). now apply All.
Qed.

(** Once the linker can reproduce each file, it still checks the
    base address, line positions, local labels and symbol table.
    Later checks justify the relocations and calls between files. *)
Theorem placement table base source listing points count :
  (forall i, (i < count)%nat -> ImageBuild.replay (source i) (listing i) = true) ->
  (ImageBuild.check table base source listing points count = true <->
   0 <= base < 2^48 /\ forall i, (i < count)%nat ->
     ImageLines.checked (listing i) (points i) = true /\
     (forall n s, nth_error (listing i) n = Some (Label (LSym s)) ->
       ImageEnvironment.symbol table i s = Some (base + ImageLines.offset (points i) n)) /\
     exists env, ImageEnvironment.candidate table ImageBuild.inert i (source i) = Some env).
Proof.
  intro Replay.
  assert (Unique : forall i, (i < count)%nat -> unique_labels (listing i) = true).
  { intros i I. destruct (ImageBuild.compiled _ _ (Replay i I)) as (_ & _ & os & _ & _ & U). exact U. }
  unfold ImageBuild.check.
  rewrite !andb_true_iff,Z.leb_le,Z.ltb_lt,forallb_forall.
  split; intros [Base All]; split; try exact Base; intros i I.
  - assert (Member : In i (seq 0 count)) by (apply in_seq; split; [apply Nat.le_0_l|exact I]).
    specialize (All i Member).
    unfold ImageBuild.check_file in All. rewrite !andb_true_iff in All.
    destruct All as [[[_ Lines] Labels] Env]. split; [exact Lines|]. split.
    + exact (proj1 (labels _ _ _ _ _ (Unique i I) Lines) Labels).
    + destruct (ImageEnvironment.candidate table ImageBuild.inert i (source i)) eqn:E; [eauto|discriminate].
  - apply in_seq in I as [_ I]. destruct (All i I) as [Lines [Labels [env Env]]].
    unfold ImageBuild.check_file.
    rewrite (Replay i I),Lines,(proj2 (labels table base listing points i (Unique i I) Lines) Labels),Env. reflexivity.
Qed.

(** Suppose the compiler produced an object from validated IR. The
    linker can reproduce the listing exactly when lowering kept the
    operand reads that register allocation relies on. The choice of
    a provider for each imported symbol plays no part in this test. *)
Theorem replay_reads md os pad obj : Gimso.validated md ->
  force_pieces (Regs.module_code_allocated md) = Some os ->
  Encode.encode_lines pad (output_lines os) = inl obj ->
  (ImageBuild.replay md (output_lines os) = true <-> LocatedAllocation.no_dropped_reads md).
Proof.
  intros V Built Enc. pose proof (Amd64EncodeLabels.encode_lines_unique _ _ _ Enc) as Unique.
  assert (Compiled : Gimso.compiles_to_amd64 md (output_lines os)) by (exists os; auto).
  rewrite <- (CertifiedStructure.reads _ _ V Compiled).
  unfold ImageBuild.replay. unfold Gimso.validated in V. rewrite valid_fast_eq,V,Built,Unique.
  unfold ImageFold.equal. destruct (list_eq_dec _ _ _); [now rewrite andb_true_r|congruence].
Qed.

(** Suppose the input contains no checks introduced by optimization.
    Unless we select guard insertion or limit hoisting, the linker can
    replay the listing before it checks how any function runs. *)
Corollary pipeline mode input os pad obj : FreshChecks.unstaged_checks_module input = true ->
  mode <> Checks.CMGuard -> mode <> Checks.CMHoist ->
  let md := Checks.checks_module mode input in
  Gimso.validated md -> force_pieces (Regs.module_code_allocated md) = Some os ->
  Encode.encode_lines pad (output_lines os) = inl obj -> ImageBuild.replay md (output_lines os) = true.
Proof.
  intros U Guard Hoist md V Built Enc. apply (replay_reads _ _ _ _ V Built Enc).
  exact (SelectForwardPipeline.retained mode input U Guard Hoist).
Qed.

(** The standalone checker and the linker allow different kinds of
    calls. Both reject a plan that discards a required read. That
    fact lets us reproduce the listing under either set of rules. *)
Lemma reproduce borrowed enabled md os pad obj {T H k ge rt} :
  Gimso.validated md -> force_pieces (Regs.module_code_allocated md) = Some os ->
  Encode.encode_lines pad (output_lines os) = inl obj ->
  GetterSource.result SelectGetterLink.string_name md ->
  ImageEnvironment.candidate T H k md = Some (ge,rt) -> SelectValidated.bodies borrowed enabled md ->
  ImageBuild.replay md (output_lines os) = true.
Proof.
  intros V Built Enc Names Table Body. apply (replay_reads _ _ _ _ V Built Enc).
  pose proof (Amd64EncodeLabels.encode_lines_unique _ _ _ Enc) as Unique.
  assert (Compiled : Gimso.compiles_to_amd64 md (output_lines os)) by (exists os; auto).
  pose proof (proj2 (SelectValidated.encoded borrowed enabled md _ _ _ V Compiled Enc)
    (proj2 (SelectGetterLink.named_bodies borrowed enabled Names Table V Built) Body)) as All.
  exact (SelectRetains.retained _ _ _ All).
Qed.

(** The ordinary compiler need not certify each file before the linker
    sees it. When the files use string names, the same symbol table
    that the linker checks also settles the compiler's global lookups.
    The linker supplies byte offsets. We can tell whether any choice
    of resume lines works from the layout and the function bodies. *)
Theorem ordinary_image table base source listing offsets count :
  (forall i, (i < count)%nat -> Gimso.validated (source i) /\
    GetterSource.result SelectGetterLink.string_name (source i) /\
    (exists os, force_pieces (Regs.module_code_allocated (source i)) = Some os /\ listing i = output_lines os) /\
    (exists pad obj, Encode.encode_lines pad (listing i) = inl obj)) ->
  ((exists rows, ImageBuild.check table base source listing rows count = true /\
      forall i, (i < count)%nat -> List.length (rows i) = List.length (offsets i) /\
        forall n, ImageLines.offset (rows i) n = ImageLines.offset (offsets i) n) /\
    (forall i, (i < count)%nat -> CertifiedShared.checked (source i) = Some (listing i)) <->
   0 <= base < 2^48 /\ forall i, (i < count)%nat ->
     ImageResume.fits (listing i) (offsets i) /\
     (forall n s, nth_error (listing i) n = Some (Label (LSym s)) ->
       ImageEnvironment.symbol table i s = Some (base + ImageLines.offset (offsets i) n)) /\
     (exists env, ImageEnvironment.candidate table ImageBuild.inert i (source i) = Some env) /\
     SelectValidated.bodies false false (source i)).
Proof.
  intro Compiled. rewrite <- (ImageResume.complete table base source listing offsets count).
  assert (Offset : forall i n, ImageLines.offset (ImageResume.points (listing i) (offsets i)) n =
    ImageLines.offset (offsets i) n).
  { intro i. exact (proj2 (ImageResume.positions (ImageResume.choose (listing i) (offsets i)) (offsets i) O)). }
  assert (Bodies : forall i, (i < count)%nat ->
    (exists env, ImageEnvironment.candidate table ImageBuild.inert i (source i) = Some env) ->
    (CertifiedShared.checked (source i) = Some (listing i) <-> SelectValidated.bodies false false (source i))).
  { intros i I [[ge rt] Table].
    destruct (Compiled i I) as (V & Names & (os & Built & Same) & pad & obj & Enc).
    rewrite Same in Enc |- *. rewrite (CertifiedStructure.checked _ _ _ _ V Built Enc).
    exact (SelectGetterLink.named_module Names Table V Built). }
  split.
  - intros [Image All].
    apply (placement _ _ _ _ _ _ (fun i I => proj1 (proj1 (replay _ _) (All i I)))) in Image as [Base Files].
    split; [exact Base|]. intros i I. destruct (Files i I) as (Lines & Labels & Table).
    apply ImageResume.criterion in Lines. split; [exact Lines|]. split.
    + intros n s At. rewrite <- Offset. now apply Labels.
    + exact (conj Table (proj1 (Bodies i I Table) (All i I))).
  - intros [Base Files].
    assert (All : forall i, (i < count)%nat -> CertifiedShared.checked (source i) = Some (listing i)).
    { intros i I. destruct (Files i I) as (_ & _ & Table & Body). now apply (Bodies i I Table). }
    split; [apply (placement _ _ _ _ _ _ (fun i I => proj1 (proj1 (replay _ _) (All i I))))|exact All].
    split; [exact Base|].
    intros i I. destruct (Files i I) as (Lines & Labels & Table & _).
    split; [now apply ImageResume.criterion|]. split; [|exact Table].
    intros n s At. rewrite Offset. now apply Labels.
Qed.
