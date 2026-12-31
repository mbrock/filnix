(** The runtime can keep the global and a promoted packet in the heap
    at the same time. Their headers determine which objects a collection
    can retain while the worker allocates in a separate high arena. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics Validate Runtime ExternalCalls ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow Amd64Checks Amd64Aux
  Gimso SelectRep SelectFootprint SelectRuntime SelectLocalSpace SelectTerms ImageViews.
From Backend Require PacketRoot ImageExtended LockHeap LockReady ViewCold SelectImportedExample DirectGrants BufferedOrigin.
From Backend Require JointFiles.
Import ListNotations PublishedData.
Local Open Scope Z_scope.

Definition arena := (2^47,2^48).
Definition fixed x := 32 <= x < 36 \/ 1024 <= x < 81904 \/ 2^47-16 <= x.
Definition area x := 0 <= x < 80 \/ 81904 <= x < 81936.
Definition data x := 64 <= x < 80 \/ 81920 <= x < 81936.
Definition sid := Oid 81920 O.
Definition snap := mkRegion sid 81936 Heap Live.
Definition stamped v := forall x, 81904 <= x < 81920 -> bytes v x = JointFiles.stamp x.
Definition high s := 98304 <= limit s - stack_slack /\ tls s = 128 /\ 98304 <= stack s.
Definition high_frame D := forall x, private D x -> 98304 <= x.
Definition permission (n:string) (v:machine) := LockHeap.permit n v \/ n = "filc_promote_args_to_heap"%string.
Definition borrowing c (_:string) (_:machine) := high (call_machine c).
Record history (v:machine) (m:Memory.mem) : Prop := {
  fixed_bytes : forall x, fixed x -> bytes v x = bytes JointFiles.s x /\ mapped v x = mapped JointFiles.s x;
  low : forall x, area x -> mapped v x = true;
  head_bytes : forall x, 48 <= x < 64 -> bytes v x = bytes SelectImportedExample.cold x;
  global : object_region (global_id 64) (m_regions m) = Some obj;
  regions : forall i r, object_region i (m_regions m) = Some r -> i = global_id 64 \/ 2^47 <= addr i \/ i = sid /\ r = snap /\ stamped v;
  payload : forall x, data x -> bytes v x = m_bytes m x /\ 0 <= m_bytes m x < 256 /\
    m_aux m x = CNone /\ atomic_address m x = None
}.
Definition V := JointFiles.V history permission borrowing.
Definition files := JointFiles.files history permission borrowing.

Lemma retained v m K ro arr b r : history v m -> heap_on K m ro arr v -> K b ->
  object_region b (m_regions m) = Some r -> arr b = 0 /\ ((b = global_id 64 /\ r = obj) \/ (b = sid /\ r = snap)).
Proof.
  intros H Heap Kept At. destruct (regions _ _ H _ _ At) as [->|[High|(-> & -> & Stamp)]].
  - rewrite (global _ _ H) in At. injection At as <-. split; [|now left].
    rewrite <- (proj2 (array_on _ _ _ _ _ Heap _ _ Kept (global _ _ H))).
    change (read_at S64 (bytes v) 56 mod 2^48 = 0).
    transitivity (read_at S64 (bytes SelectImportedExample.cold) 56 mod 2^48); [|reflexivity]. f_equal.
    apply read_at_agree. intros i I. change (0 <= i < 8) in I. apply (head_bytes _ _ H). lia.
  - pose proof (end_mapped _ _ _ _ (headers_on _ _ _ _ _ Heap b r Kept At)) as Read.
    change (accessible S64 (addr b-16) v = true) in Read.
    pose proof (proj1 (all_mapped_spec _ _ _) Read 0 ltac:(change (0 <= 0 < 8); lia)) as M.
    assert (Range : fixed (addr b-16)) by (right; right; lia).
    rewrite Z.add_0_r, (proj2 (fixed_bytes _ _ H _ Range)) in M.
    change ((addr b - 16 <? 2^47-16) = true) in M. apply Z.ltb_lt in M. lia.
  - split; [|now right]. rewrite <- (proj2 (array_on _ _ _ _ _ Heap _ _ Kept At)).
    change (read_at S64 (bytes v) 81912 mod 2^48 = 0).
    transitivity (read_at S64 JointFiles.stamp 81912 mod 2^48); [|reflexivity]. f_equal.
    apply read_at_agree. intros i I. change (0 <= i < 8) in I. apply Stamp. lia.
Qed.
