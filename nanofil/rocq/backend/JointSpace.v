(** The worker needs space for a local object. Changes in its arena must
    preserve the low addresses that describe the global and the packet. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics Validate Runtime ExternalCalls ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow Amd64Checks Amd64Aux
  Gimso SelectRep SelectFootprint SelectRuntime SelectLocalSpace SelectTerms ImageViews.
From Backend Require PacketRoot ImageExtended LockHeap LockReady SelectImportedExample DirectGrants BufferedOrigin.
From Backend Require Import JointWorld.
Import ListNotations PublishedData.
Local Open Scope Z_scope.

Lemma initial : history JointFiles.s memory.
Proof.
  assert (Same : forall x, 48 <= x < 80 -> bytes JointFiles.s x = bytes SelectImportedExample.cold x).
  { assert (Check : forallb (fun k => bytes JointFiles.s (Z.of_nat k) =? bytes SelectImportedExample.cold (Z.of_nat k)) (seq 48 32) = true)
      by (vm_compute; reflexivity).
    intros x X. apply forallb_forall with (x:=Z.to_nat x) in Check; [rewrite Z2Nat.id in Check by lia; now apply Z.eqb_eq|apply in_seq; lia]. }
  constructor; [auto| |intros; apply Same; lia|reflexivity| |].
  - intros x X. change ((x <? 2^47-16) = true). apply Z.ltb_lt. unfold area in X. lia.
  - intros i r At. left. exact (proj1 (SelectGetterExample.only_object i r At)).
  - intros x [X|X]. 2: {
      assert (Check : forallb (fun k => bytes JointFiles.s (81920+Z.of_nat k) =? 0) (seq 0 16) = true) by (vm_compute; reflexivity).
      apply forallb_forall with (x:=Z.to_nat (x-81920)) in Check; [rewrite Z2Nat.id in Check by lia; apply Z.eqb_eq in Check|apply in_seq; lia].
      replace (81920+(x-81920)) with x in Check by lia.
      change (bytes JointFiles.s x = 0 /\ 0 <= 0 < 256 /\ CNone = CNone /\ @None Z = None). auto with zarith. }
    rewrite Same by lia. split; [exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 LockReady.initial))))) x X)|].
    change (0 <= 0 < 256 /\ CNone = CNone /\ @None Z = None). auto with zarith.
Qed.

Lemma stable_history v m t : history v m -> local_change arena m t -> history v t.
Proof.
  intros [Fix Low Head Global High Data] Change.
  constructor; [exact Fix|exact Low|exact Head| | |].
  - destruct Change as [b n Lo Hi Pos End Fresh|b e t Lo Hi At Eq Outside|b e rs Lo Hi Pos End At Repl]; cbn [arena fst snd] in *.
    + cbn [allocated m_regions object_region r_id]. destruct (oid_eqb (new_id m b) (global_id 64)) eqn:E.
      * apply oid_eqb_eq in E. apply (f_equal addr) in E. change (b = 64) in E. lia.
      * rewrite lookup_retire,Global. reflexivity.
    + now rewrite Eq.
    + cbn [m_regions]. rewrite (object_region_replace _ _ _ _ _ Repl eq_refl).
      destruct (oid_eqb (global_id 64) b) eqn:E; [|exact Global]. apply oid_eqb_eq in E. subst b. change (2^47 <= 64) in Lo. lia.
  - destruct Change as [b n Lo Hi Pos End Fresh|b e t Lo Hi At Eq Outside|b e rs Lo Hi Pos End At Repl];
      cbn [arena fst snd] in *; intros i r F.
    + cbn [allocated m_regions object_region r_id] in F. destruct (oid_eqb (new_id m b) i) eqn:E.
      * apply oid_eqb_eq in E. subst i. right. left. exact Lo.
      * rewrite lookup_retire in F. destruct (object_region i _) as [s|] eqn:Old; [|discriminate]. change (Some s = Some r) in F. injection F as <-. exact (High _ _ Old).
    + rewrite Eq in F. exact (High _ _ F).
    + cbn [m_regions] in F. rewrite (object_region_replace _ _ _ _ i Repl eq_refl) in F.
      destruct (oid_eqb i b) eqn:E; [|exact (High _ _ F)]. apply oid_eqb_eq in E. subst i. right. now left.
  - destruct Change as [b n Lo Hi Pos End Fresh|b e t Lo Hi At Eq Outside|b e rs Lo Hi Pos End At Repl];
      cbn [arena fst snd] in *; intros x X; unfold data in X.
    + cbn [allocated m_bytes m_aux atomic_address]. rewrite (proj2 (Z.leb_gt b x) ltac:(lia)). exact (Data x X).
    + destruct (Outside x ltac:(lia)) as (B & A & T). rewrite B,A,T. exact (Data x X).
    + exact (Data x X).
Qed.

Lemma stack_law : PacketRoot.stack_space (at_file V JointFiles.root) JointFiles.first.
Proof.
  intros v m Hist K ro arr Heap NoneIssued x [Lo _]. change (98304 <= x) in Lo. split.
  - intros b r Kept At. destruct (retained _ _ _ _ _ _ _ Hist Heap Kept At) as (Zero & Shape).
    split; [right; destruct Shape as [[-> ->]|[-> ->]]; [change (80 <= x)|change (81936 <= x)]; lia|]. split; [intros [Bad _]; contradiction|].
    intros a q (z & _ & _ & Bad & _). contradiction.
  - split; [|intros (k & i & Held & _); contradiction (NoneIssued k i Held)].
    intros lw cap (b & r & a & Kept & At & _ & Bad & _). exfalso. apply Bad.
    exact (proj1 (retained _ _ _ _ _ _ _ Hist Heap Kept At)).
Qed.

Lemma view_law (available : bool) i : ImageExtended.view_laws (files available) V i.
Proof. split; intro Has; [apply Z.le_refl|exact stable_history]. Qed.
