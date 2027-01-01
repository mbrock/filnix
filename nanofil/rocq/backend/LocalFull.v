(** The static checks cannot tell whether the loader wrote the right
    adapter address and signature. We prove safety for the original
    image and show that changing either word breaks the loader law
    while leaving every other premise intact. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Semantics ExternalMachine.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Flow Amd64Step Amd64File Amd64Machine
  Amd64Word Amd64Memory Amd64Procedure Amd64AuditInterface Amd64ProcedureLoop SelectFootprint
  Gimso SelectTerms SelectRuntime SelectRep SelectContext SelectImport SelectCrossEdge SelectCrossLinks
  FunctionImage PacketFixture PacketImage PacketHeap PacketRuntime PacketPlacement PacketSpace PacketLinks.
From Backend Require PacketRoot SelectReturn.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
From Backend Require Import ImageViews LocalImage LocalTable LocalBad SelectDriver.
From Backend Require PacketWords LocalSafety LocalWords LocalStartup NextChoice DirectManifest Joint JointFamilies DirectGrants.
From Backend Require Import LocalReady LocalSupply.
From Backend Require LinkedStack BufferedOrigin DirectBuild ImageEnvironment FixedActivation ImageExtended PrivateHeap
  Resolution Placement PacketManifest DirectEntry Ownership LocalRule.
Definition loaded_at data := LocalSafety.words raw units bind (view_at data) [].
Example difference : loaded_at contents /\ ~ loaded_at erased /\ ~ loaded_at tagged.
Proof.
  unfold loaded_at, LocalSafety.words. cbn zeta. rewrite <- !LocalWords.equivalent.
  exact (conj loaded (conj rejected rejected_tag)).
Qed.
Definition inputs data := let view := view_at data in let c := call_at data in let files := fs data in
  let W := at_file view root in
  Resolution.check T 0 text points 1 (fun _ => O) patches choose = true /\
  Placement.check T 0 source text points 1 (fun _ => O) (Resolution.resolve T patches) [] = true /\
  PacketManifest.providers_ok raw units view [] where_at bind = true /\
  forallb (fun i => DirectEntry.check view c i (program (files i))) (Ownership.enumerate 1) = true /\
  Joint.checked_with raw units view [] where_at bind (fun _ _ => None) (fun _ _ => false) (fun _ => false)
    (JointFamilies.dyn (LocalSafety.only raw units bind view [])) (LocalRule.arm raw units bind view []) = true /\
  ImageEnvironment.library_sound T LocalTable.runtime /\ direct_services files where_at view /\
  honest W (rt (files root)) /\ FixedActivation.admission W (files root) c /\
  where_at (SelectReturn.caller_pc (call_machine c)) = None /\
  ImageExtended.globals files view m /\ PacketRoot.stack_space W (BufferedOrigin.lender c) /\
  DirectBuild.stack_contract T LocalTable.runtime (BufferedOrigin.lender c) /\ DirectGrants.guarded_grants files view c where_at bind /\
  PrivateHeap.registered [] m /\ Joint.LocalRoot raw view [] root c /\ PacketWords.check raw view [] (call_machine c) = true /\
  PacketWords.preserved raw view [] (call_machine c) /\
  Joint.RuntimeAtChild raw units view [] where_at bind root c /\
  Joint.Supply raw units view [] where_at bind (fun _ _ => None) (fun _ _ => false) (fun _ => false) root c.
Lemma common data (Kind : data = contents \/ data = erased \/ data = tagged) : inputs data.
Proof.
  pose proof (ceiling data Kind) as Lim.
  assert (Hon : forall D, high D -> honest (active_world (view_at data) root D) (rt (raw root))).
  { intros D High. apply runtime_honest; [exact High|destruct Kind as [->|[->| ->]]; reflexivity|destruct Kind as [->|[->| ->]]; reflexivity]. }
  unfold inputs. cbn zeta.
  assert (Checks : checks (view_at data) (call_at data) = repeat true 5).
  { destruct LocalBad.negative as (_ & _ & _ & [E _] & [Tg _]).
    destruct Kind as [->|[->| ->]]; [exact (proj1 LocalTable.passes)|exact E|exact Tg]. }
  split; [exact (f_equal (fun xs => nth 0 xs false) Checks)|].
  split; [exact (f_equal (fun xs => nth 1 xs false) Checks)|].
  split; [exact (f_equal (fun xs => nth 2 xs false) Checks)|].
  split; [change (DirectEntry.check (view_at data) (call_at data) root together && true = true);
    rewrite andb_true_r; exact (f_equal (fun xs => nth 3 xs false) Checks)|].
  split; [vm_compute; reflexivity|]. split; [exact library_ok|]. split; [exact (services data)|].
  split; [exact (Hon empty_frame ltac:(intros x Bad; contradiction))|].
  split; [apply FixedActivation.fast_admission; exact (first_ready data Kind)|].
  split; [destruct Kind as [->|[->| ->]]; vm_compute; reflexivity|].
  split; [intros i n g flag w _ _ Bad; discriminate|]. split.
  { intros v t Hist K ro arrays Heap Auth x I.
    change (limit (machine_at data) - 32768 <= x < PacketRoot.stack_end (call_at data)) in I. rewrite Lim in I. split.
    - intros b r Keep F. destruct (stored_at _ _ _ _ _ _ _ Hist Heap Keep F) as [-> [-> Z]].
      split; [right; change (96 <= x); lia|]. split; [intros [NZ _]|intros a q (r' & _ & _ & NZ & _)]; contradiction.
    - split; [|intros (k & d & Held & _); contradiction (Auth k d Held)].
      intros lw cap (b & r & a & Keep & F & _ & NZ & _). exact (False_rect _ (NZ (proj2 (proj2 (stored_at _ _ _ _ _ _ _ Hist Heap Keep F))))). }
  split; [exact (maps data)|]. split; [exact (loans data Lim)|]. split; [intros p []|].
  split; [intro Has; vm_compute in Has; discriminate|]. split; [reflexivity|].
  split; [intros a []|].
  split; [|exact (supply data Lim)]. apply LinkedStack.child.
  intros j D Within. rewrite (unique_file j). apply Hon. intros x P.
  destruct (Within x P) as [Bad|Range]; [contradiction|].
  change (limit (machine_at data)-32768 <= x < 132424+8) in Range. rewrite Lim in Range. lia.
Qed.
Definition conclusion data := ImageExtended.safe_extended_roots (extra:=[]) (fs data) where_at units bind (view_at data)
  (NextChoice.links (fs data) (DirectManifest.owner [])) root (call_at data).

(** The adapter and the body have different entry points. A correct
    header cannot compensate for a missing body address. *)
Definition startup data := LocalStartup.check raw units bind (view_at data) [] (machine_at data).
Example startup_checks : startup contents = true /\ startup erased = false /\ startup tagged = false /\
  startup (write_at S64 contents 41472 0) = false.
Proof. vm_compute. repeat split. Qed.

Lemma preserved : LocalStartup.preserved raw units bind V [] (machine_at contents).
Proof.
  assert (Slots : LocalStartup.slots raw units bind V [] = [41056;41048;41472]) by (vm_compute; reflexivity).
  intros a Slot v t (_ & Fix & _). rewrite Slots in Slot. simpl in Slot.
  apply (read_fixed_at v a Fix); lia.
Qed.
Local Opaque Resolution.resolve.
Theorem safe : conclusion contents.
Proof.
  destruct (common contents (or_introl eq_refl)) as (R & P & Pr & I & C & L & S & H & A & O & G & St & M & Lo & X & J & Test & Keep & Rt & Su).
  pose proof (LocalStartup.sound raw units bind V [] (machine_at contents) (proj1 startup_checks) preserved) as Words.
  unfold conclusion.
  refine (LocalSafety.supplied_image_at_label (extra:=[]) T 0 source text points 1 LocalTable.build choose LocalTable.runtime
    (fun _ => 0%nat) patches [] (view_at contents) [] (fun _ _ => None) (fun _ _ => false) (fun _ => false) root (call_at contents)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
  exact R. exact P. exact Pr. exact I. exact C. exact Words. exact L. exact S. exact H. exact A.
  exact O. exact G. exact St. exact M. exact Lo. exact X. exact J. exact Test. exact Keep. exact Rt. exact Su.
Qed.
Theorem refused : (inputs erased /\ ~ loaded_at erased) /\ (inputs tagged /\ ~ loaded_at tagged).
Proof.
  destruct difference as (_ & E & T0). split; split; try assumption; apply common; auto.
Qed.
