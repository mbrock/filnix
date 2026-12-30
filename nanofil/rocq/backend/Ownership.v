(** When the linker keeps one copy of a [[thunk]], several files can
    look up the same address. We choose the first file in input order
    and check that every other match belongs to a shared body. *)
From Stdlib Require Import List String ZArith Bool Lia FMapPositive.
From Stdlib Require Fin.
From Backend Require Import ImageLines.
Import ListNotations.
Local Open Scope Z_scope.
Definition span := (nat * nat * nat * nat * nat * string)%type.
Section Image.
Variable count : nat.
Variable points : nat -> ImageLines.rows.
Variable pairs : list span.
Local Abbreviation id := (Fin.t count).
Definition number (i : id) := proj1_sig (Fin.to_nat i).
Fixpoint enumerate n : list (Fin.t n) := match n with
  | O => [] | S m => Fin.F1 :: map Fin.FS (enumerate m) end.
Definition indices := list (id * PositiveMap.t Z).
Definition ix i := index (points (number i)) 0.
Definition all := map (fun i => (i,ix i)) (enumerate count).
Fixpoint owner (ls : indices) x := match ls with
  | [] => None
  | (i,t)::rest => match PositiveMap.find x t with
    | Some q => Some (i,q) | None => owner rest x end end.
Definition locate bias x := match x - bias with
  | Z.pos a => option_map (fun iq => (fst iq,Z.to_nat (snd iq))) (owner all a)
  | _ => None end.

Definition within i p j q (r : span) := let '(u,a,v,b,n,_) := r in
  if Nat.eqb i u && Nat.eqb j v then let d := p - Z.of_nat a in
    (0 <=? d) && (d <? Z.of_nat n) && (q =? Z.of_nat b + d) else false.
Definition classified ls i (e : positive * Z) := let '(x,p) := e in
  match owner ls x with
  | Some (j,q) => if Fin.eqb i j then true else existsb (within (number i) p (number j) q) pairs
  | None => false end.
Definition covered (ls : indices) := forallb (fun '(i,t) =>
  forallb (classified ls i) (PositiveMap.elements t)) ls.

(** A shared body can contain several labels at one address. Only the
    line chosen by the caller's lookup has to lead to the owner. *)
Definition selected ls (r : span) := let '(i,a,j,b,n,_) := r in
  let xs := points i in let t := index xs 0 in
  forallb (fun k => let p := (a+k)%nat in
    let x := fst (nth p xs (1%positive,false)) in
    match PositiveMap.find x t with
    | None => true
    | Some q => negb (q =? Z.of_nat p) ||
      match owner ls x with
      | Some (v,w) => Nat.eqb (number v) j && (w =? Z.of_nat (b+k))
      | None => false end end) (seq 0 n).
Hypothesis hits : covered all = true.
Hypothesis choices : forallb (selected all) pairs = true.
Lemma full n (i : Fin.t n) : In i (enumerate n).
Proof.
  induction n; [exact (Fin.case0 _ i)|].
  refine (Fin.caseS' i (fun v => In v (enumerate (S n))) _ _).
  - now left.
  - intro v. right. apply in_map. apply IHn.
Qed.
Lemma found ls x j q : owner ls x = Some (j,q) ->
  exists t, In (j,t) ls /\ PositiveMap.find x t = Some q.
Proof.
  induction ls as [|[i t] rest IH]; [discriminate|]. cbn [owner].
  destruct (PositiveMap.find x t) eqn:F.
  - intros [= -> ->]. exists t. split; [now left|exact F].
  - intro E. destruct (IH E) as (u & H & G). exists u. split; [now right|exact G].
Qed.
Lemma valid x j q : owner all x = Some (j,q) -> PositiveMap.find x (ix j) = Some q.
Proof.
  intro E. destruct (found _ _ _ _ E) as (t & H & F).
  apply in_map_iff in H as (i & P & _). injection P as -> <-. exact F.
Qed.
Local Opaque all.
Lemma sound b x j q : locate b x = Some (j,q) -> lookup (points (number j)) (x-b) = Some q.
Proof.
  unfold locate,lookup. destruct (x-b) as [|a|]; [discriminate| |discriminate].
  destruct (owner all a) as [[i z]|] eqn:F; [|discriminate].
  cbn [option_map fst snd]. intros [= <- <-]. pose proof (valid _ _ _ F) as H.
  unfold ix in H. now rewrite H.
Qed.
Local Transparent all.
Lemma classified_at i a p : PositiveMap.find a (ix i) = Some p -> classified all i (a,p) = true.
Proof.
  intro F. pose proof hits as H. unfold covered in H.
  apply forallb_forall with (x:=(i,ix i)) in H.
  - apply forallb_forall with (x:=(a,p)) in H; [exact H|now apply PositiveMap.elements_correct].
  - unfold all. apply in_map_iff. exists i. split; [reflexivity|apply full].
Qed.
Local Opaque all.
Lemma covered_at r x i p : lookup (points (number i)) (x-r) = Some p ->
  locate r x = Some (i,p) \/ exists j a b n name d,
    In (number i,a,number j,b,n,name) pairs /\ (d<n)%nat /\ p = (a+d)%nat /\
    locate r x = Some (j,(b+d)%nat).
Proof.
  unfold lookup,locate. destruct (x-r) as [|k|]; [discriminate| |discriminate].
  fold (ix i).
  destruct (PositiveMap.find k (ix i)) as [z|] eqn:F; [|discriminate].
  intros [= <-]. pose proof (classified_at _ _ _ F) as C. unfold classified in C.
  destruct (owner all k) as [[j w]|] eqn:E; [|discriminate].
  destruct (Fin.eqb i j) eqn:Same.
  - apply Fin.eqb_eq in Same. subst j. pose proof (valid _ _ _ E) as G.
    rewrite F in G. injection G as ->. now left.
  - right. apply existsb_exists in C as ([[[[[u a] v] b] n] name] & P & C).
    unfold within in C. destruct (Nat.eqb (number i) u && Nat.eqb (number j) v) eqn:T; [|discriminate].
    rewrite andb_true_iff, !Nat.eqb_eq in T. destruct T as [<- <-].
    rewrite !andb_true_iff, Z.leb_le, Z.ltb_lt, Z.eqb_eq in C.
    destruct C as [[Lo Hi] Eq]. exists j, a, b, n, name, (Z.to_nat (z-Z.of_nat a)).
    split; [exact P|]. split; [lia|]. split; [lia|]. cbn [option_map fst snd]. f_equal. f_equal. lia.
Qed.
Lemma canonical r i a j b n name : In (number i,a,number j,b,n,name) pairs ->
  forall k, (k<n)%nat -> let p := (a+k)%nat in let x := offset (points (number i)) p in
  lookup (points (number i)) x = Some p -> locate r (r+x) = Some (j,(b+k)%nat).
Proof.
  intros P k K p x F. pose proof choices as C.
  apply forallb_forall with (x:=(number i,a,number j,b,n,name)) in C; [|exact P].
  unfold selected in C. apply forallb_forall with (x:=k) in C; [|apply in_seq; lia].
  unfold locate. replace (r+x-r) with x by lia. unfold x,offset,lookup in *.
  cbn beta iota zeta in C. fold p in C.
  destruct (PositiveMap.find _ _) as [z|] eqn:G in F; [|discriminate].
  rewrite G in C. injection F as D. destruct (origin _ _ _ _ G) as (m & _ & _ & M).
  replace z with (Z.of_nat p) in C by lia. rewrite Z.eqb_refl in C. cbn [negb orb] in C.
  destruct (owner all _) as [[v w]|] eqn:E in C; [|discriminate].
  apply andb_true_iff in C as [J W]. apply Nat.eqb_eq in J. apply Fin.to_nat_inj in J.
  apply Z.eqb_eq in W. subst v w. rewrite E. cbn [option_map fst snd]. now rewrite Nat2Z.id.
Qed.
End Image.
