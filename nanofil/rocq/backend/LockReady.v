(** The consumer can start with no roots even though the loader has
    installed the global object. Neither cache word names it yet. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Abi Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64File Amd64Poll
  Amd64Compiled Amd64AuditCompiler Amd64AuditInterface Amd64AuditWorld Amd64Checks
  Amd64GetterCache SelectTerms SelectRep Gimso SelectHeap SelectFootprint SelectRuntime SelectCall
  SelectGetterExample SelectImportedExample ViewFiles ViewHonest ViewReady ViewCold LockHeap LockHelpers.
From Backend Require LocatedMemory.
Import ListNotations PublishedData.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Definition caller_world := W src empty_frame.
Definition none := plain (fun _ => False).
Lemma none_unissued : no_handles none.
Proof. intros k i Bad. contradiction. Qed.
Lemma above : high cold.
Proof. vm_compute. easy. Qed.
Lemma initial : history cold memory.
Proof.
  split; [reflexivity|]. split; [reflexivity|]. do 3 (split; [reflexivity|]).
  split; [intro x; change (0 <= 0 < 256); lia|]. intros x Range.
  change ((if x =? 130 then 2 else if x =? 8 then 64 else if x <? 128 then arena_byte x else sample_byte x) = 0).
  destruct (Z.ltb_spec x 128); [|lia]. unfold arena_byte.
  repeat match goal with |- context [x =? ?z] => destruct (Z.eqb_spec x z); [lia|] end. reflexivity.
Qed.
Lemma empty_cache : cache_state caller_world none memory (fun _ => false) cold.
Proof.
  intros n g flag E. change (data_cache (w src) n = Some (g,flag)) in E.
  destruct (keys _ _ _ E) as [->|[->|[->| ->]]]; vm_compute in E; injection E as <- <-;
    (split; [reflexivity|split; [reflexivity|intros Bad; exfalso; apply Bad; reflexivity]]).
Qed.
Lemma admitted : ready caller_world (md src) origin.
Proof.
  pose proof (hit_ready src) as Hit.
  constructor.
  - apply ready_admitted. split; [|exact (proj2 (initial_call _ _ _ Hit))].
    split; [now left|].
    exists spec1,(Amd64AuditWorld.World cold memory (fun _ => false) (fun _ => CNone)).
    split; [vm_compute; reflexivity|]. do 3 (split; [reflexivity|]).
    split; [|split; [reflexivity|split; [intros i Member; contradiction|exact I]]].
    split.
    + constructor; [vm_compute; easy|reflexivity|vm_compute; easy|vm_compute; easy|left; vm_compute; easy|intros r Bad; contradiction].
    + split; [|split; [vm_compute; easy|split; [vm_compute; easy|split; [left; vm_compute; easy|reflexivity]]]].
      exists none. split; [apply local_heap; [exact above|exact initial|intros Bad; contradiction|exact none_unissued]|].
      split; [intros x Range b r Bad; contradiction|].
      split.
      { apply no_frames; [reflexivity|]. split; [exact none_unissued|].
        split; [intros k i Bad|intros b r Bad]; contradiction. }
      split; [intros n; exact I|]. split; [exact empty_cache|].
      split.
      { split.
        - intros f E which Kind. apply member in E. subst f.
          destruct Kind as [<-|[<-|[]]]; eexists; eexists; (split;
            [first [left; reflexivity|right; left; reflexivity]|intros pl Lower; vm_compute in Lower; injection Lower as Eq; subst pl; repeat split]).
        - split; [intros o info (k & E); destruct E as [E|[E|[E|[E|[]]]]]; injection E as A B C; subst; vm_compute; easy|].
          intros x Meta. split; [reflexivity|]. pose proof (metadata_high false src empty_frame x Meta).
          change (~ (98304 <= x < 131400+8 \/ 128 <= x < 128+24 \/ 256 <= x < 768)). lia. }
      split; [apply (rules _ _ _ _ _ (fun _ => false)); [exact initial|intros Bad; contradiction|exact none_unissued]|].
      split; [apply (apart _ _ _ _ _ _ (fun _ => false)); [exact above|exact initial|intros Bad; contradiction]|apply empty_registration].
  - exact initial.
  - intros n b x Bad. discriminate.
  - exact (initial_bytes _ _ _ Hit).
  - exact (initial_regions _ _ _ Hit).
  - reflexivity.
  - exact (initial_data _ _ _ Hit).
  - exact (initial_functions _ _ _ Hit).
  - exact (initial_fast _ _ _ Hit).
  - exact (initial_import _ _ _ Hit).
  - exact (initial_imported_value _ _ _ Hit).
  - intros v t m. apply stable,above.
  - intros v t m K ro arrays b r a z value (Map & Head & Regions & Aux & Atomic & Bound & Data) _ _ Found _ Lo Hi Same Write.
    rewrite Regions in Found. destruct (only_object _ _ Found) as [-> ->]. change (64 <= a) in Lo.
    split.
    + split; [now rewrite Same|]. split; [intros x X; rewrite Write; unfold write_at; rewrite write_bytes_outside by lia; now apply Head|].
      split; [exact Regions|]. split; [exact Aux|]. split; [exact Atomic|]. split; [now apply LocatedMemory.store_bound|].
      intros x X. rewrite Write, <- write_at_store_bytes. unfold write_at,write_bytes. now rewrite Data by assumption.
    + change (generation (bytes t) 128 = generation (bytes v) 128). unfold generation,lock. rewrite Write. unfold write_at. rewrite write_bytes_outside by lia. reflexivity.
  - intros v t m K ro arrays b r a p lw Hist Heap Auth Keep Found _ _ NZ.
    pose proof (shape _ _ _ _ _ Hist Heap) as S. destruct Hist as (_ & _ & Regions & _).
    rewrite Regions in Found. destruct (only_object _ _ Found) as [-> ->]. contradiction NZ. exact (proj2 (S Keep)).
  - apply flat_locals; [reflexivity|]. intros g E. apply member in E. subst g. reflexivity.
  - apply sample_inline; reflexivity.
  - apply empty_confined.
Qed.
