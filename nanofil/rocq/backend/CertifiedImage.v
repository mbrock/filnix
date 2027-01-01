(** A linker receives a listing and a table of addresses for each
    file. Certification already tells us that the compiler produced
    that listing. It cannot tell us where the linker put it, or which
    definition the linker chose for an imported name. We separate
    these questions in the first check on a linked image. *)
From Stdlib Require Import List Bool ZArith.
From Nanofil Require Import Syntax ValidFast.
From Backend Require Import Asm Amd64Compiled Amd64AuditCompiler Amd64Labels SelectDriver SelectReads.
From Backend Require Certified CertifiedShared CertifiedStructure ImageBuild ImageEnvironment ImageFold
  Encode Gimso ImageLines Regs SelectFamilies.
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

(** For any number of certified files, the first image check has
    only the base address, line positions, local labels and symbol
    environment left to check. Later checks still have to justify
    each relocation and the calls between files. *)
Theorem placement table base source listing points count :
  (forall i, (i < count)%nat -> CertifiedShared.checked (source i) = Some (listing i)) ->
  (ImageBuild.check table base source listing points count = true <->
   0 <= base < 2^48 /\ forall i, (i < count)%nat ->
     ImageLines.checked (listing i) (points i) = true /\
     forallb (ImageBuild.local table base listing points i) (listing i) = true /\
     exists env, ImageEnvironment.candidate table ImageBuild.inert i (source i) = Some env).
Proof.
  intro Certified. unfold ImageBuild.check.
  rewrite !andb_true_iff,Z.leb_le,Z.ltb_lt,forallb_forall.
  split; intros [Base All]; split; try exact Base; intros i I.
  - assert (Member : In i (seq 0 count)) by (apply in_seq; split; [apply Nat.le_0_l|exact I]).
    specialize (All i Member).
    unfold ImageBuild.check_file in All. rewrite !andb_true_iff in All.
    destruct All as [[[_ Lines] Labels] Env]. split; [exact Lines|]. split; [exact Labels|].
    destruct (ImageEnvironment.candidate table ImageBuild.inert i (source i)) eqn:E; [eauto|discriminate].
  - apply in_seq in I as [_ I]. destruct (All i I) as [Lines [Labels [env Env]]].
    unfold ImageBuild.check_file. rewrite (proj1 (proj1 (replay _ _) (Certified i I))),Lines,Labels,Env. reflexivity.
Qed.
