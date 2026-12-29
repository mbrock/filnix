(** When two paths meet, a program can use a different pointer on
    each path. The processor must copy both the address and the
    [[lower]] of the pointer that the [[phi]] selects. If several
    pointers share a slot and all need zero there, one write suffices. *)

From Stdlib Require Import List Bool ZArith.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import Regs Amd64Word Located LocatedAllocation LocatedNeed LocatedCuts Gimso SelectRep
  SelectFragment SelectPhi SelectPhiLiteral SelectPhiBindings SelectMoveSchedule SelectMoveCells.
From Backend Require SelectHomes.
Import ListNotations.

Definition typed pm n k := existsb (fun nk => name_eqb n (fst nk) && class_eqb k (snd nk)) (pm_temps pm).
Definition supports pm p ph := let '(Phi d k pairs) := ph in
  typed pm d k && match k with W | L | P | Single | Double => true | _ => false end &&
  match lookup p pairs with
  | Some (Tmp n) => (typed pm n k || (class_eqb k W && typed pm n L)) && physical_home (pm_home pm n) &&
      match k with P => match pm_lower pm n with HSlot _ => true | _ => false end | _ => true end
  | Some (Const _) => true
  | _ => false end.

Definition requests pm p ph := let '(Phi d k pairs) := ph in
  let half := class_eqb k W in
  let pair := fun x y => (pm_home pm d,x) :: match k with P => [(pm_lower pm d,y)] | _ => [] end in
  match lookup p pairs with
  | Some (Tmp n) => pair (if typed pm n k then primary k (pm_home pm n) else LowWord (pm_home pm n))
      (Source false (pm_lower pm n))
  | Some (Const z) => pair (match k with Single => SingleConstant z | _ => Literal (Word half z) end) (Literal NullLower)
  | _ => [] end.

Definition same_request (a b : home * origin) : {a = b} + {a <> b}.
Proof.
  assert (Homes : forall h g : home, {h = g} + {h <> g}).
  { intros h g. destruct (SelectHomes.same_home h g) eqn:E; [left;now apply SelectHomes.same_home_eq|].
    right. intros ->. destruct g as [r|d|n flag]; [destruct r;discriminate|cbn in E;now rewrite Z.eqb_refl in E|].
    cbn [SelectHomes.same_home] in E. assert (N : name_eqb n n = true) by now apply name_eqb_true.
    rewrite N in E. destruct flag;discriminate. }
  repeat first [apply Homes|apply Bool.bool_dec|apply Z.eq_dec|decide equality].
Defined.

Definition operations pm p ps := nodup same_request (flat_map (requests pm p) ps).

Section Bindings.
Context (pm : placement) (p : name) (ps : list phi) (All : forallb (supports pm p) ps = true)
  (ge : genv) (st : store) (Unique : NoDup (map fst (pm_temps pm))).
Let ops := operations pm p ps.

Lemma request_in op : In op ops <-> exists ph, In ph ps /\ In op (requests pm p ph).
Proof. unfold ops,operations. now rewrite nodup_In,in_flat_map. Qed.

Lemma pointer_results n : In n (pointers ps) -> In (pm_lower pm n) (map fst ops).
Proof.
  intros H. apply in_flat_map in H as ([d k pairs] & Member & I). destruct k; try contradiction. destruct I as [->|[]].
  pose proof (proj1 (forallb_forall _ _) All _ Member) as Ok. unfold supports in Ok.
  apply in_map_iff. destruct (lookup p pairs) as [[q|z|]|] eqn:E; try (rewrite andb_false_r in Ok;discriminate).
  all: eexists (_, _); split; [reflexivity|apply request_in; exists (Phi n P pairs);split; [exact Member|]];
    unfold requests; rewrite E; right; now left.
Qed.

Hypothesis inputs : forall d k pairs n j, In (Phi d k pairs) ps -> lookup p pairs = Some (Tmp n) ->
  In (n,j) (pm_temps pm) -> exists x, read_temp pm st n j = Some x /\ lookup n (view pm st) = Some x /\ word_at_class j x = Some x.
Context (rc : rctx) (s u : Amd64Machine.machine) (Rep : body pm rc s st u).

(** A long integer can also denote a snapshot of a limit in the IR.
    The encoding of a physical home rules out that case before we
    take the low 32 bits. *)
Lemma long_input d pairs n : In (Phi d W pairs) ps -> lookup p pairs = Some (Tmp n) ->
  typed pm n L = true -> physical_home (pm_home pm n) = true ->
  exists i, st (pm_home pm n) = CWord (WInt i) /\ lookup n (view pm st) = Some (WInt i) /\
    SelectMoves.bits s u (pm_home pm n) = i.
Proof.
  intros Member E T Real. apply member_class in T.
  destruct (inputs _ _ _ _ _ Member E T) as (x & R & V & _).
  pose proof (encoding _ _ _ _ _ _ _ _ Rep T (or_introl eq_refl) Real) as Enc.
  unfold read_temp in R. destruct (st (pm_home pm n)) as [[i| |]| |]; try discriminate; try contradiction.
  injection R as <-. now exists i.
Qed.

Lemma simultaneous last : installed st last ops -> exists e, phis_env ge ps (Some p) (view pm st) = Some e /\
  writes pm (map Single.phi_name ps) (view pm st) e st last.
Proof.
  intros [Hit Miss]. destruct (bind_all ge pm st last p ps) as (e & End & Bound).
  - intros d k pairs Member. pose proof (proj1 (forallb_forall _ _) All _ Member) as Ok.
    unfold supports in Ok. rewrite !andb_true_iff in Ok. destruct Ok as [[D K] Src]. apply member_class in D.
    assert (Put : forall h o, In (h,o) (requests pm p (Phi d k pairs)) -> last h = copied st o).
    { intros h o I. apply Hit, request_in. now exists (Phi d k pairs). }
    unfold requests in Put. destruct (lookup p pairs) as [[n|z|]|] eqn:E; try discriminate.
    + rewrite !andb_true_iff in Src. destruct Src as [[T Real] Low]. destruct (typed pm n k) eqn:Same.
      2: { apply andb_true_iff in T as [K0 Long]. destruct k; try discriminate.
           destruct (long_input _ _ _ Member E Long Real) as (i & Cell & V & _).
           exists (Tmp n),(WInt (wrap S32 i)). split; [reflexivity|]. split; [unfold value_x;now rewrite V|].
           intros j J. rewrite (unique_class _ _ _ _ Unique J D). unfold read_temp.
           rewrite (Put _ _ (or_introl eq_refl)). cbn [copied]. now rewrite Cell. }
      destruct (inputs _ _ _ _ _ Member E (member_class _ _ _ Same)) as (x & R & V & Class).
      exists (Tmp n),x. split; [reflexivity|]. split; [unfold value_x;now rewrite V|]. intros j J. rewrite (unique_class _ _ _ _ Unique J D).
      unfold read_temp in *. destruct k; try discriminate; rewrite (Put _ _ (or_introl eq_refl)); try exact R.
      rewrite (Put _ _ (or_intror (or_introl eq_refl))). exact R.
    + exists (Const z). destruct k; try discriminate.
      all: eexists; split; [reflexivity|]; split; [reflexivity|];
        intros j J; rewrite (unique_class _ _ _ _ Unique J D); unfold read_temp; rewrite (Put _ _ (or_introl eq_refl)); try reflexivity.
      now rewrite (Put _ _ (or_intror (or_introl eq_refl))).
  - exists e. split; [exact End|]. split.
    + intros n k T Write. destruct (Bound n k T) as [R|[Absent Same]]; tauto.
    + intros h Free. apply Miss. intros InH. apply in_map_iff in InH as ([g o] & Eq & I). cbn [fst] in Eq. subst g.
      apply request_in in I as ([d k pairs] & Member & I). pose proof (proj1 (forallb_forall _ _) All _ Member) as Ok.
      unfold supports in Ok. rewrite !andb_true_iff in Ok. apply (Free d k (member_class _ _ _ (proj1 (proj1 Ok))));
        [left;apply in_map_iff;now exists (Phi d k pairs)|].
      unfold requests in I. destruct (lookup p pairs) as [[n|z|]|]; try contradiction.
      all: destruct I as [A|A]; [injection A as <- <-;now left|destruct k;try contradiction;destruct A as [A|[]]; injection A as <- <-;now right].
Qed.

Lemma request_target h o : In (h,o) ops -> (exists n k, In (n,k) (pm_temps pm) /\ pm_home pm n = h) \/
  exists n cap, pm_lower pm n = h /\ copied st o = CCap cap.
Proof.
  intro I. apply request_in in I as ([d k pairs] & Member & I).
  pose proof (proj1 (forallb_forall _ _) All _ Member) as Ok.
  unfold supports in Ok. rewrite !andb_true_iff in Ok. destruct Ok as [[D _] Src]. apply member_class in D.
  unfold requests in I. destruct (lookup p pairs) as [[n|z|]|] eqn:E; try contradiction.
  all: destruct I as [A|A]; [injection A as <- <-; left; now exists d,k|].
  all: destruct k; try contradiction; destruct A as [A|[]]; injection A as <- <-; right.
  - rewrite !andb_true_iff in Src. destruct Src as [[T _] _]. cbn [class_eqb andb] in T. rewrite orb_false_r in T.
    destruct (inputs _ _ _ _ _ Member E (member_class _ _ _ T)) as (x & Read & _).
    unfold read_temp in Read. destruct (st (pm_home pm n)) as [[addr| |]| |]; try discriminate.
    destruct (st (pm_lower pm n)) as [| |cap] eqn:C; try discriminate. exists d,cap. now split.
  - now exists d,CNone.
Qed.

Lemma licensed_inputs l :
  (forall d pairs n off, In (Phi d P pairs) ps -> lookup p pairs = Some (Tmp n) -> In (n,P) (pm_temps pm) ->
    pm_lower pm n = HSlot off -> needed (lf_fn (lc_frame l)) (lf_at (lc_frame l)) n) ->
  forall h o, In (h,o) ops -> licensed pm l s st u o.
Proof.
  intros Need h o I. apply request_in in I as ([d k pairs] & Member & I).
  pose proof (proj1 (forallb_forall _ _) All _ Member) as Ok. unfold supports in Ok. apply andb_true_iff in Ok as [_ Src].
  unfold requests in I. destruct (lookup p pairs) as [[n|z|]|] eqn:E; try contradiction.
  - rewrite !andb_true_iff in Src. destruct Src as [[T Real] Low]. destruct (typed pm n k) eqn:Same.
    2: { apply andb_true_iff in T as [K Long]. destruct k; try discriminate.
         destruct (long_input _ _ _ Member E Long Real) as (i & Cell & _ & Bits).
         destruct I as [A|[]]. injection A as <- <-. split; [|discriminate].
         intros g. cbn [copied incoming encodes]. now rewrite Cell,Bits,wrap_wrap. }
    apply member_class in Same. destruct (inputs _ _ _ _ _ Member E Same) as (x & R & V & Class). destruct I as [A|A].
    + injection A as <- <-. exact (primary_ok _ _ _ _ _ _ _ _ _ Rep Same Real R Class).
    + destruct k; try contradiction. destruct A as [A|[]]. injection A as <- <-.
      destruct (pm_lower pm n) as [|off|] eqn:L; try discriminate. pose proof R as Cell. unfold read_temp in Cell. rewrite L in Cell.
      destruct (st (pm_home pm n)) as [[addr| |]| |]; try discriminate. destruct (st (HSlot off)) as [| |cap] eqn:C; try discriminate.
      injection Cell as <-. split; [intros g;cbn [copied];now rewrite C|]. intros b B. cbn [copied] in B. rewrite C in B.
      injection B as <-. right. exists n,(mkPtr addr cap),off. split; [reflexivity|]. split; [exact Same|]. split; [eapply Need;eassumption|auto].
  - destruct I as [A|A].
    + injection A as <- <-. destruct k; try apply literal_ok. split; [reflexivity|discriminate].
    + destruct k;try contradiction. destruct A as [A|[]]. injection A as <- <-. apply literal_ok.
Qed.
End Bindings.
