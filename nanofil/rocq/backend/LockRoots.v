(** The prologue gives the collector one frame with no parent.
    The consumer has no pointer to the object until the [[getter]]
    publishes the cache pair. *)
From Stdlib Require Import List Bool String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64File Amd64Checks Located Gimso SelectTerms SelectRep SelectRuntime SelectRetained SelectHelper
  SelectImportedExample ViewFiles ViewReady ViewCold LockHeap LockHelpers LockReady.
From Backend Require SelectCold.
Import ListNotations PublishedData.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Definition point := mkLConfig (mkLFrame (fn src) (fun _ => CCap CNone) [] None
  (match fn_blocks (fn src) with b::_ => Exec (b_label b) (b_insts b) (b_jump b) | [] => Enter key None end)) [] memory 1.
Lemma private_stores : private_change cold cold before.
Proof.
  intros x Outside. split; [|reflexivity].
  change (~ (98304 <= x < 131400 \/ 144 <= x < 152 \/ 256 <= x < 768)) in Outside.
  change (write_at S64 (write_at S64 (write_at S64 (write_at S64 (write_at S64
    (write_at S64 (bytes cold) 131392 0) 131384 128) 131368 0) 131352 0) 131360 35072) 144 131352 x = bytes cold x).
  unfold write_at. repeat rewrite write_bytes_outside by (cbn; lia). reflexivity.
Qed.
Lemma retained : retained_on caller_world (md src) origin point before none (fun _ => false) (arrays_of cold).
Proof.
  apply retained_change with (v:=cold); [exact admitted| |reflexivity|exact private_stores].
  constructor.
  - exact initial.
  - apply clean.
  - intros g Bad. contradiction.
  - apply local_heap; [exact above|exact initial|intros Bad; contradiction|exact none_unissued].
  - exact empty_cache.
  - apply (apart _ _ _ _ _ _ (fun _ => false)); [exact above|exact initial|intros Bad; contradiction].
  - apply (rules _ _ _ _ _ (fun _ => false)); [exact initial|intros Bad; contradiction|exact none_unissued].
  - intros x X. split; reflexivity.
  - constructor; [intros x X|intros p cap Bad|intros x Bad|intros p o Link|intros i Bad|intros b Bad|intros k i Bad];
      try contradiction; repeat split; reflexivity.
  - intros b Bad. contradiction.
Qed.
Lemma one p o : linked_frame before (passed before) p o -> p = top before /\ o = passed before.
Proof. intro Link. induction Link as [H|p o Link [-> ->] NZ]; [auto|contradiction NZ; reflexivity]. Qed.
Lemma roots : SelectCold.entry_roots caller_world origin point none before.
Proof.
  split; [reflexivity|]. split; [reflexivity|]. split; [vm_compute; easy|]. split; [vm_compute; easy|].
  split.
  { intros p o Link. pose proof (proj1 (one p o Link)) as P. clear Link. subst p.
    change (131344 <= 131352 /\ 0 <> 131352). lia. }
  split; [split; [vm_compute; easy|split; [vm_compute; easy|split; [vm_compute; easy|now exists []]]]|].
  split; [|split; [exact none_unissued|split; [intros k i Bad|intros b r Bad]; contradiction]].
  split; [left; reflexivity|].
  intros p o Link. destruct (one p o Link) as [P O]. clear Link. subst p o. split; [apply Z.le_refl|].
  split; [eexists; now left|]. intros i Index. change (1 < 2^32-1 /\ 0+0 <= 1 /\ 1-0-0 <= i < 1-0) in Index. lia.
Qed.
