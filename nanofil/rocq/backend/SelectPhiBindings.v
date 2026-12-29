(** A [[phi]] reads its inputs before any result changes. When all
    inputs on the edge are constants, no move needs another move's
    destination. We check that the destinations are distinct and
    that the emitted lines write every word, including each pointer's
    [[lower]]. *)

From Stdlib Require Import List String ZArith Bool Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import Asm Plan Layout Emit Regs Located LocatedAllocation LocatedCuts LocatedNeed
  Amd64Machine Amd64AllocatedHome Amd64StaticUsesLines Gimso SelectRep SelectFragment SelectMoves
  SelectDriver SelectInv SelectLet SelectPhi SelectPhiLiteral SelectFlightInputs SelectMemoryALU.
From Backend Require SelectHomes.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition assignments pm p ph := let '(Phi d k pairs) := ph in
  match lookup p pairs with
  | Some (Const z) => (pm_home pm d, Word (class_eqb k W) z) ::
      match k with P => [(pm_lower pm d,NullLower)] | _ => [] end
  | _ => [] end.

Definition constants pm p ph := let '(Phi d k pairs) := ph in
  match lookup p pairs with
  | Some (Const _) => match k with W | L | P =>
      existsb (fun nk => name_eqb d (fst nk) && class_eqb k (snd nk)) (pm_temps pm)
    | _ => false end
  | _ => false end.

Definition pointers ps := flat_map (fun ph => match ph with Phi d P _ => [d] | _ => [] end) ps.

Fixpoint separate (hs : list home) := match hs with
  | [] => true
  | HGhost _ _ :: _ => false
  | h :: tail => negb (existsb (SelectHomes.same_home h) tail) && separate tail end.

Lemma separate_ok hs : separate hs = true -> NoDup hs /\ forall n b, ~ In (HGhost n b) hs.
Proof.
  induction hs as [|h tail IH]; [split; [constructor|intros n b []]|].
  assert (Distinct : forall g, negb (existsb (SelectHomes.same_home g) tail) = true -> ~ In g tail).
  { intros g Test InG. apply negb_true_iff in Test. assert (Bad : existsb (SelectHomes.same_home g) tail = true).
    { apply existsb_exists. exists g. split; [exact InG|]. destruct g as [r|d|n b]; [destruct r; reflexivity|apply Z.eqb_refl|].
      cbn [SelectHomes.same_home]. apply andb_true_iff. split; [now apply name_eqb_true|now apply Bool.eqb_true_iff]. }
    congruence. }
  destruct h; try discriminate; intros H; apply andb_true_iff in H as [Test Rest]; destruct (IH Rest) as [N G].
  all: split; [constructor; [now apply Distinct|exact N]|intros n b [E|E]; [discriminate|exact (G n b E)]].
Qed.

Section Bindings.
Context (pm : placement) (p : name) (ps : list phi) (All : forallb (constants pm p) ps = true).
Let ops := flat_map (assignments pm p) ps.

Lemma declared d k pairs : In (Phi d k pairs) ps -> exists z, lookup p pairs = Some (Const z) /\
  (k = W \/ k = L \/ k = P) /\ In (d,k) (pm_temps pm) /\
  In (pm_home pm d, Word (class_eqb k W) z) ops /\ (k = P -> In (pm_lower pm d,NullLower) ops).
Proof.
  intro Member. pose proof (proj1 (forallb_forall _ _) All _ Member) as H. unfold constants in H.
  destruct (lookup p pairs) as [[|z|]|] eqn:E; try discriminate. exists z. split; [reflexivity|].
  assert (Incl : forall op, In op (assignments pm p (Phi d k pairs)) -> In op ops).
  { intros op I. apply in_flat_map. now exists (Phi d k pairs). }
  unfold assignments in Incl. rewrite E in Incl. destruct k; try discriminate.
  all: split; [auto|]; split; [now apply member_class|]; split; [apply Incl;now left|intro K;try discriminate;apply Incl;right;now left].
Qed.

Lemma owner h : In h (map fst ops) -> exists d k, In d (map Single.phi_name ps) /\
  In (d,k) (pm_temps pm) /\ occupies pm d k h.
Proof.
  intros H. apply in_map_iff in H as ([g x] & <- & M). apply in_flat_map in M as ([d k pairs] & Member & I).
  destruct (declared _ _ _ Member) as (z & E & K & T & _). exists d,k. split; [apply in_map_iff;now exists (Phi d k pairs)|].
  split; [exact T|]. unfold assignments in I. rewrite E in I. destruct I as [A|A].
  - injection A as <- <-. now left.
  - destruct k; try contradiction. destruct A as [A|[]]. injection A as <- <-. now right.
Qed.

Lemma literal_homes sy f pl rc s u : allocated_context sy f pl = Some rc ->
  pm = allocated_placement f pl rc -> frame_slots pm rc s u -> separate (map fst ops) = true ->
  forall h, In h (map fst ops) -> available rc s u h.
Proof.
  intros Ctx Place Free Sep h Hit. destruct (owner h Hit) as (d & k & _ & T & Occ).
  destruct h as [r|off|n b]; [|exact (Free d k off T Occ)|now elim (proj2 (separate_ok _ Sep) n b)].
  rewrite Place in Occ. destruct Occ as [H|[_ H]].
  - cbn [allocated_placement pm_home] in H. unfold temp_home,key_pm_loc in H. destruct (has_home _ _ _); [|discriminate].
    destruct (nm_find d _) as [q|] eqn:R; [injection H as <-; exact (saved_destination _ _ _ _ _ _ Ctx R)|].
    destruct (slot _ _); discriminate.
  - cbn [allocated_placement pm_lower] in H. unfold lower_home in H. destruct (has_home _ _ _); [|discriminate].
    destruct (slot _ _); discriminate.
Qed.

Lemma constant_writes ge s st last u v : NoDup (map fst (pm_temps pm)) -> written s st last u v ops ->
  exists e, phis_env ge ps (Some p) (view pm st) = Some e /\ writes pm (map Single.phi_name ps) (view pm st) e st last.
Proof.
  intros Unique [Hit Miss]. destruct (bind_all ge pm st last p ps) as (e & End & Bound).
  - intros d k pairs Member. destruct (declared _ _ _ Member) as (z & Pair & K & T & H & Low).
    pose proof (proj1 (Hit _ _ H)) as Addr. exists (Const z). destruct K as [->|[->| ->]].
    all: eexists; split; [exact Pair|]; split; [reflexivity|]; intros j J; rewrite (unique_class _ _ _ _ Unique J T);
      unfold read_temp; rewrite Addr; try reflexivity. now rewrite (proj1 (Hit _ _ (Low eq_refl))).
  - exists e. split; [exact End|]. split.
    + intros n k T Write. destruct (Bound n k T) as [R|[Absent Same]]; tauto.
    + intros h Free. refine (proj1 (Miss h _)). intro H. destruct (owner h H) as (d & k & D & T & Occ).
      exact (Free d k T (or_introl D) Occ).
Qed.

Lemma constant_flow lo s l st last u v : lo_place lo (lf_fn (lc_frame l)) = pm -> written s st last u v ops ->
  inherits st last /\ slot_flow lo s l u last v (pointers ps).
Proof.
  intros Place [Hit Miss]. split.
  - intros h cap Cell Nonnull. destruct (in_dec home_dec h (map fst ops)) as [InH|Free].
    + apply in_map_iff in InH as ([g x] & Eq & I). cbn [fst] in Eq. subst h. rewrite (proj1 (Hit _ _ I)) in Cell.
      destruct x as [[|] z|]; try discriminate. injection Cell as <-. contradiction.
    + exists h. now rewrite <- (proj1 (Miss h Free)).
  - split.
    { intros d Al Away. rewrite Place in Away |- *.
      destruct (in_dec home_dec (HSlot d) (map fst ops)) as [InH|Free]; [|left; exact (proj2 (Miss _ Free) d Al eq_refl)].
      apply in_map_iff in InH as ([h x] & Eq & I). cbn [fst] in Eq. subst h.
      pose proof (proj1 (Hit _ _ I)) as Cell.
      apply in_flat_map in I as ([dst kind xs] & M & Op). destruct (declared _ _ _ M) as (z & E & _ & Decl & _).
      unfold assignments in Op. rewrite E in Op. destruct Op as [A|A].
      - injection A as A _. now elim (Away dst kind Decl A).
      - destruct kind; try contradiction. destruct A as [A|[]]. injection A as A <-. right. now exists dst,CNone. }
    intros n d cap Lower Al Cell. rewrite Place in Lower. destruct (in_dec home_dec (HSlot d) (map fst ops)) as [InH|Free].
    + apply in_map_iff in InH as ([g x] & Eq & I). cbn [fst] in Eq. subst g.
      destruct (Hit _ _ I) as [Read Bytes]. rewrite Read in Cell. destruct x as [[|] z|]; try discriminate.
      injection Cell as <-. right. right. split; [reflexivity|exact (Bytes d Al eq_refl)].
    + left. split; [|exact (proj2 (Miss _ Free) d Al eq_refl)]. intros Def.
      apply in_flat_map in Def as ([dst k pairs] & Member & InD). destruct k; try contradiction. destruct InD as [->|[]].
      destruct (declared _ _ _ Member) as (z & _ & _ & _ & _ & L). apply Free. rewrite <- Lower. exact (in_map fst _ _ (L eq_refl)).
Qed.
End Bindings.
