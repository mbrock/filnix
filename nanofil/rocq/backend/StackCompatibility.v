(** The two calling conventions supply different stack endpoints.
    Neither changes the old obligation when the loader issues no
    handles or when a proof uses only ordinary objects. *)
From Stdlib Require Import ZArith.
From Nanofil Require Import Values Memory.
From Backend Require Import Amd64Machine SelectHeap SelectFootprint SelectRuntime SelectTerms SelectRep SelectCrossProtect.
From Backend Require PacketRoot.
Local Open Scope Z_scope.

Definition objects K m arr v x :=
  (forall b obj, members K b -> object_region b (m_regions m) = Some obj ->
    (x < addr b-16 \/ Z.max (addr b) (r_end obj) <= x) /\ ~ in_array arr b obj x /\
    forall a q, box_at m arr v b a q -> x < q \/ q+16 <= x).
Definition references K m arr v x :=
  (forall lw cap, shadow_ref K m arr v lw cap -> ~ (lw-16 <= x < lw)).
Definition old_row K m arr v x := objects K m arr v x /\ references K m arr v x.

Definition old_space w lo hi :=
  forall v m, represents_memory w v m -> forall P ro arr, heap_on (plain P) m ro arr v ->
    forall x, lo <= x < hi -> old_row (plain P) m arr v x.

Definition space w lo hi :=
  forall v m, represents_memory w v m -> forall K ro arr, heap_on K m ro arr v -> authorized w K ->
    forall x, lo <= x < hi -> objects K m arr v x /\ references K m arr v x /\ ~ handle_word K x.

(** An empty issuance table rules out a special lower in every retained
    shadow. Bytes that merely look like a handle cannot add a root. *)
Lemma forget_handles K m ro arr v : (forall k i, ~ handles K k i) ->
  heap_on K m ro arr v -> heap_on (plain (members K)) m ro arr v.
Proof.
  intros Empty [Headers Disjoint Payload Mapped Array Space Shadows Ends Boxes _ _ _].
  constructor; try assumption.
  - intros b obj B Found a Pos. specialize (Shadows _ _ B Found _ Pos).
    unfold shadow_on in *. destruct (arr b =? 0); [exact Shadows|].
    destruct Shadows as (Lo & Hi & Map & Pair & Even & [Data|[Fn|(k & i & _ & _ & Held)]]).
    + exact (conj Lo (conj Hi (conj Map (conj Pair (conj Even (or_introl Data)))))).
    + exact (conj Lo (conj Hi (conj Map (conj Pair (conj Even (or_intror (or_introl Fn))))))).
    + contradiction (Empty k i).
  - intros k i Bad. contradiction.
  - intros k i h j Bad. contradiction.
  - intros x (k & i & Bad & _). contradiction.
Qed.

Lemma no_issuance w lo hi : (forall k i, ~ issued w k i) ->
  (space w lo hi <-> old_space w lo hi).
Proof.
  intros Empty. split.
  - intros H v m Rep P ro arr Heap x X.
    destruct (H v m Rep (plain P) ro arr Heap ltac:(intros k i Bad; contradiction) x X) as (O & R & _). now split.
  - intros H v m Rep K ro arr Heap Auth x X.
    assert (NoneHeld : forall k i, ~ handles K k i) by (intros k i Held; exact (Empty k i (Auth k i Held))).
    destruct (H v m Rep (members K) ro arr (forget_handles _ _ _ _ _ NoneHeld Heap) x X) as [O R].
    split; [exact O|]. split; [exact R|]. intros (k & i & Held & _). exact (NoneHeld k i Held).
Qed.

Lemma fixed w o : (forall k i, ~ issued w k i) ->
  (stack_space w o <-> old_space w (limit (call_machine o)-stack_slack) (stack_end o)).
Proof. apply no_issuance. Qed.

Lemma packet w o : (forall k i, ~ issued w k i) ->
  (PacketRoot.stack_space w o <-> old_space w (limit (call_machine o)-stack_slack) (PacketRoot.stack_end o)).
Proof. apply no_issuance. Qed.
