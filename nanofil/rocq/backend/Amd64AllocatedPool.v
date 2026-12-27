(** The frame allocator can reuse a slot after a temporary dies.
    We show that it assigns a slot to each live range and that the
    index fits in the pool the frame reserves for it. *)

From Stdlib Require Import ZArith List Bool Lia Sorting.Permutation.
From Nanofil Require Import Term Syntax.
From Backend Require Import Order Plan FrameSlots.
From Backend Require CheckRenewProof CheckGuardProof OrderProof.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Sorting the names

    The backend removes duplicates whenever it sorts the names.
    The term order only identifies equal names, so this step
    always keeps a record for each temporary. *)

Lemma sort_names {A} cmp (key : A -> name) xs n :
  (forall x y, cmp x y = Datatypes.Eq ->
               term_compare (key x) (key y) = Datatypes.Eq) ->
  In n (map key xs) -> In n (map key (sort cmp xs)).
Proof.
  intros Same Present. unfold sort.
  apply (Permutation_in _ (Permutation_map key (Permutation_sym
           (CheckRenewProof.msort_perm cmp xs)))) in Present.
  revert Present. generalize (msort cmp xs).
  induction l as [|x l IH]; [auto|]. destruct l as [|y l]; [auto|].
  change ((key x = n \/ In n (map key (y :: l))) -> In n (map key (match cmp x y with
    | Datatypes.Eq => dedup cmp (y :: l)
    | _ => x :: dedup cmp (y :: l)
    end))).
  destruct (cmp x y) eqn:Eq.
  - intros [<-|Rest]; apply IH; [left; symmetry; apply OrderProof.term_compare_eq, Same, Eq|exact Rest].
  - intros [<-|Rest]; [now left|right; now apply IH].
  - intros [<-|Rest]; [now left|right; now apply IH].
Qed.

(** ## Reusing slots

    Each pool records the slots that have already served a temporary.
    Reuse keeps the same upper bound on the indices, and taking a
    fresh slot increases that bound by one. *)

Local Definition valid_pool (ps : pool_state) :=
  0 <= snd ps /\ forall i stop, In (i,stop) (fst ps) -> 0 <= i < snd ps.

Local Lemma use_slot ps start stop :
  valid_pool ps ->
  let '(ps',i) := reuse_slot (fst ps) start stop (snd ps) in
  valid_pool ps' /\ snd ps <= snd ps' /\ 0 <= i < snd ps'.
Proof.
  destruct ps as [slots n].
  unfold valid_pool. cbn [fst snd]. induction slots as [|[j e] slots IH].
  - intros [N _]. cbn [reuse_slot fst snd]. split; [split|]; try lia.
    intros i t [Eq|[]]. injection Eq as <- _. lia.
  - intros [N Valid]. cbn [reuse_slot]. destruct (e <? start).
    + cbn [fst snd]. pose proof (Valid _ _ (or_introl eq_refl)) as J.
      split; [split|]; try lia.
      intros i t [Eq|Here]; [injection Eq as <- _; lia|].
      apply (Valid i t). now right.
    + destruct (reuse_slot slots start stop n) as [[ss m] k].
      cbn [fst snd] in IH |- *. destruct IH as [[M Bounds] [Le K]].
      { split; [exact N|]. intros i t Here. apply (Valid i t). now right. }
      split; [split|]; try lia.
      intros i t [Eq|Here]; [injection Eq as <- _|now apply (Bounds i t)].
      pose proof (Valid j e (or_introl eq_refl)). lia.
Qed.

Local Definition pool_limit (sc pt wd : pool_state) p :=
  match p with
  | PoolScalar => snd sc
  | PoolPointer => snd pt
  | PoolWide => snd wd
  end.

Local Definition allocation := (pool_state * pool_state * pool_state *
                               list (name * (pool * Z)))%type.

Local Definition covers rs n p :=
  exists r, In r rs /\ rg_name r = n /\ rg_pool r = p.

Local Definition valid_allocation rs (st : allocation) :=
  let '(sc,pt,wd,acc) := st in
  valid_pool sc /\ valid_pool pt /\ valid_pool wd /\
  forall n p i, In (n,(p,i)) acc ->
    0 <= i < pool_limit sc pt wd p /\ covers rs n p.

Local Definition assigned (st : allocation) n :=
  In n (map fst (snd st)).

(** The allocator adds the new alias at the head of the list.
    All previous aliases stay in range because none of the pools
    can shrink. *)
Local Lemma allocate_ranges (step : allocation -> range -> allocation) rs :
  (forall st r, In r rs -> valid_allocation rs st ->
    valid_allocation rs (step st r) /\
    forall n, assigned st n \/ rg_name r = n -> assigned (step st r) n) ->
  forall todo st, incl todo rs -> valid_allocation rs st ->
    valid_allocation rs (fold_left step todo st) /\
    forall n, assigned st n \/ In n (map rg_name todo) -> assigned (fold_left step todo st) n.
Proof.
  intro Step. induction todo as [|r todo IH]; intros st Inc Valid.
  - split; [exact Valid|]. intros n [Here|[]]. exact Here.
  - apply incl_cons_inv in Inc as [Here Tail].
    destruct (Step st r Here Valid) as [Ok Add].
    destruct (IH _ Tail Ok) as [Done All]. split; [exact Done|].
    intros n [Old|[Now|Later]]; apply All; auto.
Qed.

(** The final sort keeps at least one slot for each name.
    Every alias still points into the pool of one of that
    name's ranges, including aliases used to share roots. *)
Theorem allocated_pool_spec rs :
  let sl := allocate rs in
  incl (map rg_name rs) (map fst (sl_aliases sl)) /\
  forall n p i, In (n,(p,i)) (sl_aliases sl) ->
    0 <= i < match p with
             | PoolScalar => sl_scalars sl
             | PoolPointer => sl_pointers sl
             | PoolWide => sl_wides sl
             end /\
    exists r, In r rs /\ rg_name r = n /\ rg_pool r = p.
Proof.
  unfold allocate.
  match goal with
  | |- context[fold_left ?step rs ?init] =>
      pose proof (allocate_ranges step rs) as Ranges
  end.
  match type of Ranges with ?P -> _ => assert (Update : P) end.
  { intros [[[sc pt] wd] acc] [start stop p m] Here [S [T [W Bounds]]].
    cbn [rg_name rg_start rg_stop rg_pool]. destruct p;
    [ pose proof (use_slot sc start stop S) as Used;
      destruct (reuse_slot (fst sc) start stop (snd sc)) as [[ss size] i]
    | pose proof (use_slot pt start stop T) as Used;
      destruct (reuse_slot (fst pt) start stop (snd pt)) as [[ss size] i]
    | pose proof (use_slot wd start stop W) as Used;
      destruct (reuse_slot (fst wd) start stop (snd wd)) as [[ss size] i] ].
    all: destruct Used as [Ok [Le Index]]; split;
      [cbn [valid_allocation]; repeat first [assumption | split; [assumption|]]
      |intros n [Old|Eq]; [right; exact Old|left; exact Eq]].
    all: intros x q j [Eq|Old]; [injection Eq as <- <- <-; split; [exact Index|unfold covers; eauto 6]|].
    all: destruct (Bounds x q j Old) as [Limit Source]; split; [|exact Source]; destruct q;
      cbn [pool_limit snd] in Limit, Le |- *; lia. }
  specialize (Ranges Update rs (([],0),([],0),([],0),[]) (incl_refl _)).
  assert (Empty : valid_pool ([],0)).
  { split; [cbn [snd]; lia|intros i t []]. }
  assert (Init : valid_allocation rs (([],0),([],0),([],0),[])).
  { split; [exact Empty|]. split; [exact Empty|]. split; [exact Empty|].
    intros x p i []. }
  destruct (Ranges Init) as [Valid Present].
  destruct (fold_left _ rs _) as [[[sc pt] wd] acc].
  destruct Valid as [_ [_ [_ Bounds]]]. split.
  - intros n Here. apply sort_names; [exact (fun _ _ Eq => Eq)|].
    apply Present. now right.
  - intros n p i Alias. apply CheckGuardProof.sort_members in Alias.
    specialize (Bounds n p i Alias). destruct p; exact Bounds.
Qed.

(** Each temporary with a range has a slot within the final size of
    its pool, even when several ranges use that slot. *)
Theorem allocated_pool rs n :
  In n (map rg_name rs) ->
  let sl := allocate rs in
  exists p i, In (n,(p,i)) (sl_aliases sl) /\
    0 <= i < match p with
             | PoolScalar => sl_scalars sl
             | PoolPointer => sl_pointers sl
             | PoolWide => sl_wides sl
             end.
Proof.
  intro Here. destruct (allocated_pool_spec rs) as [Present Bounds].
  specialize (Present n Here). apply in_map_iff in Present as [[m [p i]] [Eq Alias]].
  cbn [fst] in Eq. subst m. exists p,i. split; [exact Alias|].
  exact (proj1 (Bounds n p i Alias)).
Qed.
