(** Two temporaries can use a common spill slot only when their
    live ranges are disjoint. We follow the first-fit allocator
    and show that it reserves separate slots for every temporary
    live at a given instruction. *)

From Stdlib Require Import ZArith List Bool Lia.
From Nanofil Require Import Term Syntax.
From Backend Require Import Order Plan FrameSlots.
From Backend Require CheckGuardProof.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Tracking a pool

    The allocator keeps the end of the last range for each slot.
    A slot that already covers a point stays reserved through
    that point even after the allocator reuses it. *)

Local Definition ordered (ps : pool_state) :=
  NoDup (map fst (fst ps)) /\
  forall i, In i (map fst (fst ps)) -> i < snd ps.

Local Definition reserved (ps : pool_state) i x :=
  i < snd ps /\ forall t, In (i,t) (fst ps) -> x <= t.

Local Lemma reuse_reserves ss n s e :
  ordered (ss,n) -> s <= e ->
  let '(ps,i) := reuse_slot ss s e n in
  ordered ps /\ reserved ps i e /\
  (forall j x, reserved (ss,n) j x -> reserved ps j x /\ (j = i -> x < s)) /\
  (forall j, In j (map fst (fst ps)) -> In j (map fst ss) \/ j = n).
Proof.
  unfold ordered, reserved. cbn [fst snd].
  induction ss as [|[k last] ss IH]; intros [Unique Bound] Span.
  - cbn [reuse_slot fst snd map In]. split.
    + split; [repeat constructor; simpl; tauto|]. intros i [<-|[]]. lia.
    + split.
      * split; [lia|]. intros t [Eq|[]]. injection Eq as <-. lia.
      * split.
        -- intros j x [J _]. split; [split; [lia|]|lia].
           intros t [Eq|[]]. injection Eq as <- _. lia.
        -- intros j [<-|[]]. now right.
  - cbn [map fst] in *. inversion Unique as [|? ? Fresh NoDupTail]; subst.
    assert (K := Bound k (or_introl eq_refl)).
    cbn [reuse_slot]. destruct (last <? s) eqn:Free.
    + apply Z.ltb_lt in Free. cbn [fst snd map].
      split; [now split|]. split.
      * split; [exact K|]. intros t [Eq|InTail].
        -- injection Eq as <-. lia.
        -- exfalso. apply Fresh. apply in_map_iff. exists (k,t). auto.
      * split; [|auto]. intros j x [J R].
        assert (Hit : j = k -> x < s).
        { intros ->. pose proof (R last (or_introl eq_refl)). lia. }
        split; [|exact Hit]. split; [exact J|]. intros t [Eq|Tail].
        -- injection Eq as <- <-. specialize (Hit eq_refl). lia.
        -- apply R. now right.
    + destruct (reuse_slot ss s e n) as [[ss' m] i].
      destruct IH as [[Distinct Limit] [[I New] [Keep Origins]]].
      { split; [exact NoDupTail|]. intros j InTail. apply Bound. now right. }
      { exact Span. }
      cbn [fst snd] in Distinct, Limit, I, New, Keep, Origins.
      assert (Vacant : forall t, In (k,t) ss -> s <= t).
      { intros t H. exfalso. apply Fresh. exact (in_map fst ss (k,t) H). }
      destruct (Keep k s (conj K Vacant)) as [[KM _] Miss].
      cbn [fst snd map]. split.
      * split.
        -- constructor; [|exact Distinct]. intro Seen.
           destruct (Origins k Seen); [contradiction|lia].
        -- intros j [<-|Tail]; [|now apply Limit].
           exact KM.
      * split.
        -- split; [exact I|]. intros t [Eq|Tail]; [|now apply New].
           injection Eq as E _. specialize (Miss E). lia.
        -- split.
           ++ intros j x [J R].
              destruct (Keep j x (conj J (fun t H => R t (or_intror H))))
                as [[JM KeepJ] Hit].
              split; [|exact Hit]. split; [exact JM|].
              intros t [Eq|Tail]; [apply R; now left|now apply KeepJ].
           ++ intros j [<-|Tail]; [left; now left|].
              destruct (Origins j Tail); [left; now right|now right].
Qed.

(** ## Assigning a live range

    We fix an instruction point. Every slot already assigned to
    a temporary live there ends at that point or later. A new
    temporary live there starts too early to take such a slot. *)

Local Definition pools sc pt wd p : pool_state :=
  match p with
  | PoolScalar => sc
  | PoolPointer => pt
  | PoolWide => wd
  end.

Definition separate_at (live : name -> Prop) (aliases : list (name * (pool * Z))) :=
  forall n m p i, live n -> live m ->
    In (n,(p,i)) aliases -> In (m,(p,i)) aliases -> n = m.

Local Definition protected x (live : name -> Prop) (get : pool -> pool_state) aliases :=
  (forall n p i, live n -> In (n,(p,i)) aliases -> reserved (get p) i x) /\
  separate_at live aliases.

Local Lemma protect_next x live get get' acc r i :
  protected x live get acc ->
  (live (rg_name r) -> rg_start r <= x <= rg_stop r) ->
  reserved (get' (rg_pool r)) i (rg_stop r) ->
  (forall p j, reserved (get p) j x -> reserved (get' p) j x) ->
  (reserved (get (rg_pool r)) i x -> x < rg_start r) ->
  protected x live get' ((rg_name r,(rg_pool r,i)) :: acc).
Proof.
  intros [Old Apart] Span [I New] Keep Free.
  assert (Fresh : forall n, live (rg_name r) -> live n ->
    In (n,(rg_pool r,i)) acc -> False).
  { intros n Here There Seen. specialize (Span Here).
    specialize (Free (Old _ _ _ There Seen)). lia. }
  split.
  - intros n p j Here [Eq|Seen].
    + injection Eq as <- <- <-. split; [exact I|].
      intros t H. specialize (New t H). specialize (Span Here). lia.
    + now apply Keep, (Old n).
  - intros n m p j L R [A|A] [B|B].
    + congruence.
    + injection A as <- <- <-. contradiction (Fresh m L R B).
    + injection B as <- <- <-. contradiction (Fresh n R L A).
    + exact (Apart _ _ _ _ L R A B).
Qed.

Local Definition allocation := (pool_state * pool_state * pool_state *
                               list (name * (pool * Z)))%type.

Local Definition safe x live (st : allocation) :=
  let '(sc,pt,wd,acc) := st in
  ordered sc /\ ordered pt /\ ordered wd /\ protected x live (pools sc pt wd) acc.

Local Lemma assign x live (step : allocation -> range -> allocation) rs :
  (forall st r, safe x live st -> rg_start r <= rg_stop r ->
     (live (rg_name r) -> rg_start r <= x <= rg_stop r) ->
     safe x live (step st r)) ->
  (forall r, In r rs -> rg_start r <= rg_stop r) ->
  (forall r, In r rs -> live (rg_name r) -> rg_start r <= x <= rg_stop r) ->
  forall st, safe x live st -> safe x live (fold_left step rs st).
Proof.
  intro Step. induction rs as [|r rs IH]; intros Ordered Active st Safe; [exact Safe|].
  apply IH.
  - intros r' Here. apply Ordered. now right.
  - intros r' Here. apply Active. now right.
  - apply Step; [exact Safe|apply Ordered|apply Active]; now left.
Qed.

(** This result concerns one point at a time. It allows unrelated
    temporaries to share a slot even if they occur in the same
    block. *)
Theorem allocated_ranges_separate rs x (live : name -> Prop) :
  (forall r, In r rs -> rg_start r <= rg_stop r) ->
  (forall r, In r rs -> live (rg_name r) -> rg_start r <= x <= rg_stop r) ->
  separate_at live (sl_aliases (allocate rs)).
Proof.
  intros Ordered Active. unfold allocate.
  match goal with
  | |- context[fold_left ?step rs ?init] =>
      pose proof (assign x live step rs) as Assign
  end.
  match type of Assign with ?P -> _ => assert (Update : P) end.
  { intros [[[sc pt] wd] acc] [start stop p m] [S [T [W Old]]] Span Here.
    cbn [rg_name rg_start rg_stop rg_pool] in Span, Here |- *.
    destruct p;
    [ pose proof (reuse_reserves (fst sc) (snd sc) start stop S Span) as Used;
      destruct (reuse_slot (fst sc) start stop (snd sc)) as [[ss size] i]
    | pose proof (reuse_reserves (fst pt) (snd pt) start stop T Span) as Used;
      destruct (reuse_slot (fst pt) start stop (snd pt)) as [[ss size] i]
    | pose proof (reuse_reserves (fst wd) (snd wd) start stop W Span) as Used;
      destruct (reuse_slot (fst wd) start stop (snd wd)) as [[ss size] i] ].
    all: destruct Used as [Ok [New [Keep _]]]; cbn [safe];
      repeat first [assumption | split; [assumption|]].
    all: eapply protect_next with (r := mkRange start stop _ m);
      [exact Old|exact Here|exact New| |].
    all: try (intros [| |] j H; first [exact H | exact (proj1 (Keep j x H))]).
    all: intro H; exact (proj2 (Keep i x H) eq_refl). }
  assert (Empty : ordered ([],0)).
  { split; [constructor|intros i []]. }
  assert (Init : safe x live (([],0),([],0),([],0),[])).
  { split; [exact Empty|]. split; [exact Empty|]. split; [exact Empty|].
    split; [intros n p i _ []|intros n m p i _ _ []]. }
  pose proof (Assign Update Ordered Active _ Init) as Result.
  destruct (fold_left _ rs _) as [[[sc pt] wd] acc].
  destruct Result as [_ [_ [_ [_ Apart]]]].
  intros n m p i N M A B.
  apply CheckGuardProof.sort_members in A, B.
  exact (Apart _ _ _ _ N M A B).
Qed.
