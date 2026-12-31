(** The caller keeps the function object in its first ordinary slot
    and the argument vector in its second. The collector reaches
    the same vector that the adapter reads from the packet. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine SelectRep SelectRuntime SelectTerms ImageViews.
From Backend Require BufferEntry BufferedOrigin SelectStack PlainHandles.
From Backend Require Import MainFiles MainReplay MainCells.
Import ListNotations.
Local Open Scope Z_scope.
Definition W0 := at_file V root.
Lemma one p o : linked_frame initial (saved_origin initial) p o -> p = 132504 /\ o = 3200.
Proof.
  unfold linked_frame. induction 1 as [|p o L IH NZ]; [now split|].
  destruct IH as [-> ->]. exfalso. apply NZ. reflexivity.
Qed.
Lemma listed0 : listed W0 3200 (word_at initial 3200).
Proof. exists None. now left. Qed.
Lemma slot0 i : ordinary initial (word_at initial 3200) i -> i = 0 \/ i = 1.
Proof. change (0 <= i < 2 - 0 - 0 -> i = 0 \/ i = 1). lia. Qed.
Lemma traced0 : traced_slot W0 initial (saved_origin initial) 12288.
Proof.
  exists 132504,3200. split; [apply current; discriminate|]. split; [lia|].
  split; [exact listed0|]. exists 1. split; [change (0 <= 1 < 2 - 0 - 0);lia|now split].
Qed.
Theorem seeded : BufferEntry.cells W0 (BufferedOrigin.with_arguments first sent) keep writable site (call_arguments first) None /\
  caller_roots W0 keep initial mem0.
Proof.
  split; [apply cells|]. split; [exists [132504]; split; [reflexivity|split; [lia|reflexivity]]|].
  split.
  - intros p o Link. destruct (one _ _ Link) as [-> ->].
    do 2 (split; [reflexivity|]). split; [lia|]. split; [reflexivity|]. split; [exact listed0|].
    split; [change (132424+8 <= 132504); lia|]. cbn zeta. split.
    + unfold frame_apart,frame_apart_at. change (tls initial) with 128. unfold cc_at.
      split; [split; [right;lia|intros;lia]|]. intros i I. apply slot0 in I. split; [right;lia|intros;lia].
    + do 3 (split; [reflexivity|]). split; [change (0+0<=2);lia|].
      intros i I. destruct (slot0 i I) as [->| ->]; reflexivity.
  - split; [apply PlainHandles.plain_roots; intros b obj -> _; apply direct; exact traced0|]. split.
    + intros p o Link. destruct (one _ _ Link) as [-> ->]. cbn zeta. split; [change (0 <> 0 -> 2 < 2^32-1);lia|].
      intros i (_ & _ & Range). change (2-0-0 <= i < 2-0) in Range. lia.
    + intros b (p & o & Link & _ & _ & i & I & _ & <-) _. destruct (one _ _ Link) as [-> ->].
      destruct (slot0 i I) as [->| ->].
      * right. left. exists (fn_name main). reflexivity.
      * left. exists argv,region0. now repeat split.
Qed.
