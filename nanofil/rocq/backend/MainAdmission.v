(** A linked caller holds the main function and its argument vector.
    The vector contains a pointer to itself and a null terminator.
    This example needs only ordinary objects. A libc caller can also
    keep a thread [[handle]] and a jump buffer alive. *)
From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine Runtime.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64File
  SelectRep SelectRuntime SelectTerms SelectHeap SelectCrossEdge.
From Backend Require BufferedOrigin FixedActivation BufferBody BufferEntry EntryTarget EntryFinite EntryCore MainHonest.
From Backend Require Import MainFiles MainReplay MainCells MainRoots MainSpace MainHeap MainTables MainLaws MainProtected.
Local Open Scope Z_scope.

Lemma register : BufferBody.registration (registered_frame W0) W0 first keep writable.
Proof.
  split; [intros x Bad; contradiction|]. exact (proj2 (empty_registration W0 first keep writable)).
Qed.
Lemma body : BufferBody.body W0 (source O) first.
Proof.
  constructor.
  - exact start.
  - apply EntryFinite.canonical.
  - split; intros i r At; destruct (only mem0 _ _ eq_refl At) as [-> ->]; [vm_compute;easy|discriminate].
  - reflexivity.
  - intros n y x E X. rewrite (BufferEntry.buffer_loan first eq_refl).
    exact (proj2 (proj2 (proj2 tables) x (or_intror (or_intror (or_introl (ex_intro _ n (ex_intro _ y (conj E X)))))))).
  - split; [intros n lk a items l flags [Bad|[]];discriminate|intros;discriminate].
  - exact tables.
  - exists keep,writable. exact register.
  - apply flat_locals; [reflexivity|]. intros g [E|[]]. injection E as <-. reflexivity.
  - split; [vm_compute;easy|]. intros x X. change (256 <= x < 768) in X. split.
    + change ((x <? 2^47-16) = true). apply Z.ltb_lt. lia.
    + change (~ 98304 <= x < 132432). lia.
  - intros x X. change (98304 <= x < 132432) in X. change ((x <? 2^47-16) = true). apply Z.ltb_lt. lia.
Qed.
Theorem admitted_start : FixedActivation.admission W0 (files root) first.
Proof.
  unfold FixedActivation.admission. change (BufferedOrigin.fixed_buffer first) with true. cbn iota.
  split.
  { apply (proj1 (EntryTarget.checked raw V providers root first (MainHonest.runtime root empty_frame) start eq_refl)).
    vm_compute. reflexivity. }
  split.
  { apply (EntryCore.laws W0 (source O) first keep writable writes); [vm_compute; reflexivity|intros; discriminate|].
    intros n g flag _ _ Bad. discriminate. }
  split; [change (131072 <= 132424);lia|].
  exists site,sent. split; [|reflexivity].
  split; [now left|]. split; [reflexivity|]. split; [reflexivity|].
  split; [exact body|]. split; [exact prior|]. split; [exact link|].
  split; [reflexivity|]. split; [vm_compute;easy|]. split.
  { exists initial. split; [apply Z.le_refl|intros x Bad; contradiction]. }
  exists None,keep,writable. eexists. split; [exact (proj1 seeded)|]. split; [reflexivity|].
  split.
  - split; [vm_compute;easy|]. split; [left;vm_compute;easy|]. intros x X.
    change (98304 <= x < 132432 \/ 128 <= x < 152) in X. change ((x <? 2^47-16) = true). apply Z.ltb_lt. lia.
  - split; [exact MainHeap.private|]. split.
    + intros x X i r Ki At. destruct (apart x (protect_reserved _ _ _ _ _ _ _ X) i r Ki At) as [D [A _]]. now split.
    + split; [exact (proj2 seeded)|]. split; [intros;discriminate|].
      split; [exact rules|]. split; [exact apart|exact register].
Qed.
