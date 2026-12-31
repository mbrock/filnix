(** A store can change a word of the argument vector or its shadow.
    All possible lowers lie below the compiler's stack loan. *)
From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Checks Amd64NativeHeap
  SelectRep SelectRuntime SelectTerms SelectFootprint.
From Backend Require BufferedOrigin SelectRetained.
From Backend Require Import MainFiles MainReplay MainCells MainRoots MainSpace MainTables.
Local Open Scope Z_scope.

Lemma low K m ro v lw c : history v m -> authorized W0 K -> home_lower W0 K m ro v lw c ->
  lw mod 2 = 0 /\ 0 <= lw < 98304.
Proof.
  intros Hist Auth [[[Root _]|(i & r & At & Dead & _)]|[(n & _ & Row & _)|(k & i & _ & _ & Held)]].
  - destruct Root as [|i r At]; [vm_compute;easy|].
    destruct (only _ _ _ (region_list _ _ Hist) At) as [-> _]. vm_compute. easy.
  - destruct (only _ _ _ (region_list _ _ Hist) At) as [_ ->]. discriminate.
  - destruct (pin _ _ Row) as [->|[->| ->]]; vm_compute; easy.
  - contradiction (Auth k i Held).
Qed.
Lemma stable v t m : history v m -> private_change initial v t -> history t m.
Proof.
  intros [Fix Regions Tags] Change.
  assert (Same : forall x, 1024 <= x < 98304 \/ 32 <= x < 36 -> bytes t x = bytes v x /\ mapped t x = mapped v x).
  { intros x X. apply Change. change (~ (98304 <= x < 132424 \/ 144 <= x < 152 \/ 256 <= x < 768)). lia. }
  constructor; [|exact Regions|].
  - intros x X. destruct (Same x ltac:(unfold fixed in X;lia)) as [B M]. rewrite B,M. now apply Fix.
  - intros x X. rewrite (read_at_agree S64 (bytes t) (bytes v) x); [now apply Tags|].
    intros j J. change (0 <= j < 8) in J. apply Same. lia.
Qed.
Lemma prior : SelectRetained.preservation W0 (source O) first.
Proof.
  constructor.
  - exists keep. exact (proj2 seeded).
  - intros p c Bad. contradiction.
  - intros x Bad. contradiction.
  - exact tables.
  - intros; discriminate.
  - intros v t m H P. split; [exact (stable _ _ _ H P)|reflexivity].
Qed.
Lemma laws : BufferedOrigin.laws W0 (source O) first.
Proof.
  constructor.
  - intros n g sig [[C _] _]. contradiction (no_copy n C).
  - intros n [(f & bl & d & args & [E|[]] & Block & Call) _]. injection E as <-.
    destruct Block as [<-|[<-|[]]]; repeat destruct Call as [E|Call]; try contradiction;
      injection E as <- <- <-; (split; [reflexivity|eexists;reflexivity]).
  - intros n [C _]. contradiction (no_copy n C).
  - intros v t m K ro arr i r a z value Hist Heap Ki At _ Lo Hi Map Write. split; [|reflexivity].
    destruct (retained _ _ _ _ _ _ _ Hist Heap Ki At) as (-> & -> & _).
    change (12288 <= a) in Lo. change (a + Z.of_nat (size_bytes z) <= 12304) in Hi.
    destruct Hist as [Fix Regions Tags]. constructor; [|exact Regions|].
    + intros x X. rewrite Map,Write. unfold write_at. rewrite write_bytes_outside by (unfold fixed in X;lia). now apply Fix.
    + intros x X. rewrite (read_at_agree S64 (bytes t) (bytes v) x); [now apply Tags|].
      intros j J. change (0 <= j < 8) in J. rewrite Write. unfold write_at. apply write_bytes_outside. lia.
  - intros v t m K ro arr i r a p lw Hist Heap Auth Ki At _ P _ _ _ Home _ Map Write. split; [|reflexivity].
    destruct (retained _ _ _ _ _ _ _ Hist Heap Ki At) as (-> & -> & Arr).
    pose proof (positions _ P) as A. destruct (low _ _ _ _ _ _ Hist Auth Home) as [Even Bounds].
    rewrite Arr in Write. change (addr argv) with 12288 in Write. destruct Hist as [Fix Regions Tags].
    constructor; [|exact Regions|].
    + intros x X. rewrite Map,Write. unfold write_at. rewrite !write_bytes_outside by (change (Z.of_nat (size_bytes S64)) with 8; unfold fixed in X;lia). now apply Fix.
    + intros x X. assert (Eq : read_at S64 (bytes t) x = read_at S64 (write_at S64 (bytes v) (12416+(a-12288)) lw) x).
      { apply read_at_agree. intros j J. change (0 <= j < 8) in J. rewrite Write.
        unfold write_at at 1. apply write_bytes_outside. change (Z.of_nat (size_bytes S64)) with 8. lia. }
      rewrite Eq. destruct (Z.eq_dec x (12416+(a-12288))) as [->|N].
      * rewrite read_write_at_same,wrap_small by (change (0 <= lw < 2^64);lia). lia.
      * rewrite read_write_at_apart by (change (Z.of_nat (size_bytes S64)) with 8;lia). now apply Tags.
Qed.
