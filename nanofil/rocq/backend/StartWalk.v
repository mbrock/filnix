(** A retained row needs a path from an ordinary slot or a published
    cache pair. We read each successive edge from IR memory and require
    its source to belong to the same footprint throughout the walk. *)
From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Values Memory.
From Backend Require Import Amd64Published.
From Backend Require Import SelectFootprint.
From Backend Require Import HeapCheck Frozen.
Import ListNotations.
Open Scope Z_scope.

Definition edges m b := match object_region b (m_regions m) with
  | None => []
  | Some obj => flat_map (fun n => let a := addr b + 8*Z.of_nat n in
      if (a+8 <=? r_end obj) && (a mod 8 =? 0) then [aux_at m a] else [])
      (seq 0 (Z.to_nat ((r_end obj - addr b)/8))) end.
Lemma edge m b c : In c (edges m b) -> exists obj a,
  object_region b (m_regions m) = Some obj /\ pointer_position (addr b) obj a /\ aux_at m a = c.
Proof.
  unfold edges. destruct (object_region _ _) as [obj|] eqn:F; [|contradiction].
  rewrite in_flat_map. intros (n & _ & H). cbn zeta in H.
  destruct (_ && _) eqn:E; [|contradiction]. apply andb_true_iff in E as [U A].
  apply Z.leb_le in U. apply Z.eqb_eq in A. destruct H as [<-|[]].
  exists obj,(addr b+8*Z.of_nat n). unfold pointer_position. intuition lia.
Qed.
Definition live m d := match object_region d (m_regions m) with
  | Some obj => match r_life obj with Live => true | _ => false end | None => false end.
Definition oid_eq_dec (a b : oid) : {a = b} + {a <> b}.
Proof. destruct (oid_eqb a b) eqn:E; [left; now apply oid_eqb_eq|right; now apply oid_eqb_neq]. Defined.
Definition advance m (ks : keys) seen := filter (fun b => existsb (oid_eqb b) (fst ks))
  (nodup oid_eq_dec (seen ++ flat_map (fun c => match c with
    | Obj d | Ro d => if live m d then [d] else [] | _ => [] end) (flat_map (edges m) seen))).
Definition seed (ks : keys) xs := filter (fun b => existsb (Z.eqb (addr b)) xs) (fst ks).

(** Each round follows one more pointer. A shortest path never visits
    the same object twice, so the number of objects bounds its length. *)
Definition walk ks m xs := Nat.iter (length (fst ks)) (advance m ks) (seed ks xs).
Definition reached ks m xs := let seen := walk ks m xs in
  forallb (fun b => existsb (oid_eqb b) seen) (fst ks) &&
  forallb (fun '(k,i) => existsb (cap_eqb (Special k i)) (flat_map (edges m) seen)) (snd ks).

Lemma special_eq k i c : cap_eqb (Special k i) c = true -> c = Special k i.
Proof.
  destruct c; try discriminate. cbn [cap_eqb].
  rewrite andb_true_iff,special_kind_eqb_eq,oid_eqb_eq. now intros [<- <-].
Qed.
Section Paths.
Variable ks : keys.
Variable m : mem.
Variable xs : list Z.
Variable path : oid -> Prop.
Hypothesis start : forall b, keep ks b -> In (addr b) xs -> path b.
Hypothesis through : forall b obj a d target, path b -> keep ks b ->
  object_region b (m_regions m) = Some obj -> pointer_position (addr b) obj a ->
  (aux_at m a = Obj d \/ aux_at m a = Ro d) ->
  object_region d (m_regions m) = Some target -> r_life target = Live -> path d.

Lemma follows n b : In b (Nat.iter n (advance m ks) (seed ks xs)) -> keep ks b /\ path b.
Proof.
  revert b. induction n as [|n IH]; intros b I.
  - apply filter_In in I as [B R]. split; [exact B|]. apply start; [exact B|].
    apply existsb_exists in R as [x [X E]]. apply Z.eqb_eq in E. now rewrite E.
  - apply filter_In in I as [I B]. apply existsb_exists in B as [d [D E]].
    apply oid_eqb_eq in E. subst d. split; [exact D|]. apply nodup_In in I.
    apply in_app_iff in I as [Old|New]; [exact (proj2 (IH b Old))|].
    apply in_flat_map in New as (c & Src & Test). apply in_flat_map in Src as (p & Seen & Edge).
    destruct (IH p Seen) as [P Trace]. destruct (edge _ _ _ Edge) as (obj & a & F & Pos & Read).
    destruct c; try contradiction; match type of Test with context [live m ?d] =>
      unfold live in Test; destruct (object_region d (m_regions m)) as [target|] eqn:T; [|contradiction];
      destruct (r_life target) eqn:L; [|contradiction]; destruct Test as [<-|[]];
      eapply through; [exact Trace|exact P|exact F|exact Pos|now auto|exact T|exact L] end.
Qed.

Theorem all_paths : reached ks m xs = true ->
  (forall b, keep ks b -> path b) /\
  forall k i, handles (keep ks) k i -> exists b obj a, path b /\ keep ks b /\
    object_region b (m_regions m) = Some obj /\ pointer_position (addr b) obj a /\ aux_at m a = Special k i.
Proof.
  unfold reached. rewrite andb_true_iff,!forallb_forall. intros [Data SpecialPath]. split.
  - intros b B. specialize (Data b B). apply existsb_exists in Data as [d [Seen E]].
    apply oid_eqb_eq in E. subst d. exact (proj2 (follows _ b Seen)).
  - intros k i I. specialize (SpecialPath (k,i) I). cbn beta iota in SpecialPath.
    apply existsb_exists in SpecialPath as [c [Edges E]]. apply special_eq in E. subst c.
    apply in_flat_map in Edges as (b & Seen & Edge). destruct (follows _ b Seen) as [B Trace].
    destruct (edge _ _ _ Edge) as (obj & a & F & Pos & Read). exists b,obj,a.
    exact (conj Trace (conj B (conj F (conj Pos Read)))).
Qed.
End Paths.
