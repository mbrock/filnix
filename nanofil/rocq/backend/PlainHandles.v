(** An ordinary footprint never names a handle. These lemmas isolate
    the obligations that disappear for a caller with no handles. *)
From Stdlib Require Import ZArith.
From Nanofil Require Import Term Maps Values Memory.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Checks SelectTerms
  SelectHeap SelectFootprint SelectRep SelectRuntime.
Local Open Scope Z_scope.

Lemma plain_word K x : ~ handle_word (plain K) x.
Proof. intros (k & i & Bad & _). contradiction. Qed.

Lemma plain_authorized w K : authorized w (plain K).
Proof. intros k i Bad. contradiction. Qed.

Lemma empty_callers w v m : top v = 0 -> caller_roots w (plain (fun _ => False)) v m.
Proof.
  intro Top. apply no_frames; [exact Top|].
  split; [apply plain_authorized|]. split; intros; contradiction.
Qed.

Lemma empty_shadows w s m arr v : shadow_rules w s (plain (fun _ => False)) m arr v.
Proof.
  split; [|split; [|split]].
  4: { split; [apply plain_authorized|]. intros x H. now elim (plain_word _ _ H). }
  1: intros lw b flag.
  2,3: intros lw n.
  all: intros (d & r & a & Bad & _); contradiction.
Qed.

Lemma plain_roots w K v o m : rooted w (plain K) v o m <->
  forall b obj, K b -> object_region b (m_regions m) = Some obj -> traced w (plain K) v o m b.
Proof.
  split; [intros (_ & _ & R); exact R|]. intro R. split; [apply plain_authorized|].
  split; [intros k i Bad; contradiction|exact R].
Qed.

Lemma plain_separated F K m arr v : separated F (plain K) m arr v <->
  forall x, private F x -> forall b obj, K b -> object_region b (m_regions m) = Some obj ->
    (x < addr b \/ r_end obj <= x) /\ ~ in_array arr b obj x /\
    forall a q, box_at m arr v b a q -> x < q \/ q+16 <= x.
Proof.
  split; intros H x X; [exact (proj2 (H x X))|split; [apply plain_word|exact (H x X)]].
Qed.

Lemma plain_shadow w s K m arr v : shadow_rules w s (plain K) m arr v <->
  (forall lw b flag, shadow_ref (plain K) m arr v lw (object_cap b flag) ->
    (lw <> addr b -> lw = singleton w) /\
    (lw = addr b -> accessible S64 (addr b-8) v = true /\
      (forall x, addr b-16 <= x < addr b -> ~ protected_word w s (plain (fun _ => False)) m arr v x) /\
      (forall d cap, shadow_ref (plain K) m arr v d cap -> addr b <> d -> addr b <= d-16 \/ d <= addr b-16) /\
      (forall d obj, K d -> object_region d (m_regions m) = Some obj -> addr d = lw -> d = b) /\
      (forall d flag', shadow_ref (plain K) m arr v lw (object_cap d flag') -> addr d = lw -> d = b))) /\
  (forall lw n, shadow_ref (plain K) m arr v lw (Fn n) -> function_lower w n = Some lw) /\
  (forall lw b, shadow_ref (plain K) m arr v lw (OpaqueFn b) -> lw = b /\ outside_function w b).
Proof.
  split.
  - intros (Old & Fn & Opaque & _). split; [|exact (conj Fn Opaque)]. intros lw b flag Ref.
    destruct (Old _ _ _ Ref) as [R D]. split; [exact R|]. intro E.
    destruct (D E) as (A & P & _ & Rest). exact (conj A (conj P Rest)).
  - intros (Old & Fn & Opaque). split.
    + intros lw b flag Ref. destruct (Old _ _ _ Ref) as [R D]. split; [exact R|]. intro E.
      destruct (D E) as (A & P & Rest). split; [exact A|]. split; [exact P|].
      split; [intros; apply plain_word|exact Rest].
    + split; [exact Fn|]. split; [exact Opaque|]. split; [apply plain_authorized|]. intros x Word. now elim (plain_word _ _ Word).
Qed.

Lemma plain_preserved K J v t : forall k i, handles (plain K) k i -> handles J k i /\
  header_target t (addr i) = header_target v (addr i).
Proof. intros k i Bad. contradiction. Qed.

Lemma plain_headers K m arr v :
  (forall k i, handles (plain K) k i -> handle_header v k (addr i)) /\
  (forall k i h j, handles (plain K) k i -> handles (plain K) h j -> addr i = addr j -> k = h /\ i = j) /\
  (forall x, handle_word (plain K) x -> forall b obj, K b -> object_region b (m_regions m) = Some obj ->
    (x < addr b-16 \/ Z.max (addr b) (r_end obj) <= x) /\ ~ in_array arr b obj x /\
    forall a q, box_at m arr v b a q -> x < q \/ q+16 <= x).
Proof.
  split; [intros k i Bad; contradiction|]. split; [intros k i h j Bad; contradiction|].
  intros x Word. now elim (plain_word _ _ Word).
Qed.

Lemma no_special_read f pt e p n need :
  (forall q a k i, checked_operand f pt = Some q -> lookup q e <> Some (WPtr (mkPtr a (Special k i)))) ->
  (forall q a b, checked_operand f pt = Some q -> lookup q e <> Some (WPtr (mkPtr a (OpaqueFn b)))) ->
  ~ operand_header f pt e p n need.
Proof.
  intros NoHandle NoOpaque (_ & q & a & cap & b & Q & V & Kind & _).
  destruct Kind as [(k & i & -> & _)| ->]; [exact (NoHandle q a k i Q V)|exact (NoOpaque q a b Q V)].
Qed.
