(** A signature mismatch can change the class of the result even
    when the caller and callee each use one word. A pointer supplies
    its address to an integer caller. An integer supplies no
    [[capability]] to a pointer caller. *)

From Stdlib Require Import List ZArith.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import Amd64Word Located LocatedAllocation SelectStack SelectCall SelectAdapterFrame.
Import ListNotations.
Local Open Scope Z_scope.

Definition body_value ge e f j x cap :=
  match fn_ret f, j with
  | RVoid, JRetVoid => x = 0 /\ cap = CNone
  | RClass P, JRet src => value_x ge e P src = Some (WPtr (mkPtr x cap))
  | RClass (W as k), JRet src | RClass (L as k), JRet src | RClass (Double as k), JRet src =>
      value_x ge e k src = Some (WInt x) /\ cap = CNone
  | _, _ => False end.

Definition receive k x cap := match k with
  | P => WPtr (mkPtr x cap)
  | W => WInt (wrap S32 x)
  | _ => WInt (wrap S64 x) end.

Section Return.
Context (ge : genv) (sy : Abi.symbols) (f : func) (st : store) (b : name) (j : jump)
  (lf : lframe) (cs : list (lframe * pending)) (m : mem) (fuel x : Z) (cap : Values.cap).
Let lo := allocated_layout sy.
Let pm := lo_place lo (lf_fn lf).
Let old := view pm (lf_store lf).
Let start r := mkLConfig (mkLFrame f st [] None (Exec b [] j))
  ((lf,converted_pending r (fn_ret f))::cs) m fuel.
Let finish e := mkConfig (Semantics.mkFrame (lf_fn lf) e (lf_locals lf) (lf_doomed lf) (lf_at lf))
  (callers_of lo cs) m fuel.

Lemma converted_step r : body_value ge (view (lo_place lo f) st) f j x cap ->
  r = CVoid \/ (exists d k, r = CResult d k /\ In k [W;L;P;Double]) ->
  let e := match r with CResult d k => put d (receive k x cap) old | _ => old end in
  step ge (config_of lo (start r)) = Next (finish e).
Proof.
  unfold body_value,start. destruct (fn_ret f) as [k| | |] eqn:Ret; try destruct k;
    destruct j; try contradiction; intro Value;
    try match type of Value with _ /\ _ => destruct Value as [V E]; rewrite E end;
    cbn -[value_x view return_step converted_pending]; try rewrite Ret;
    cbn -[value_x view return_step converted_pending] in *; first [rewrite V|rewrite Value];
    intros [->|(d & k & -> & [<-|[<-|[<-|[<-|[]]]]])]; try reflexivity.
  all: first [change (Next (finish (put d (WInt (wrap S32 (wrap S32 x))) old)) = Next (finish (put d (WInt (wrap S32 x)) old)))
             |change (Next (finish (put d (WInt (wrap S64 (wrap S64 x))) old)) = Next (finish (put d (WInt (wrap S64 x)) old)))];
    now rewrite wrap_wrap.
Qed.

(** The located caller forgets the two scratch registers whether or
    not it reads the result. Every other home keeps its old value
    unless the caller uses it for the destination. *)
Lemma bind_converted d k v out :
  body_value ge (view (lo_place lo f) st) f j x cap -> In k [W;L;P;Double] ->
  In (d,k) (pm_temps pm) -> (forall t, In (d,t) (pm_temps pm) -> t = k) ->
  read_temp pm out d k = Some (receive k x cap) ->
  (forall h, ~ occupies pm d k h -> out h = refresh (lf_store lf) v h) ->
  lstep ge lo (start (CResult d k)) (mkLConfig (with_store lf out) cs m fuel).
Proof.
  intros Value Kind Member Unique Read Other.
  eapply lstep_return with (s1:=refresh (lf_store lf) v) (c':=finish (put d (receive k x cap) old));
    [apply step_next|reflexivity|apply refresh_loses|].
  - apply (converted_step (CResult d k) Value). right. now exists d,k.
  - change (writes pm [d] old (put d (receive k x cap) old) (refresh (lf_store lf) v) out).
    split; [|intros h Free; apply Other; exact (Free d k Member (or_introl (or_introl eq_refl)))].
    intros n t InT Write. rewrite lookup_put_name in *. destruct (name_eqb n d) eqn:Eq.
    + apply name_eqb_true in Eq. subst n. now rewrite (Unique t InT).
    + apply name_eqb_false in Eq. destruct Write as [[->|[]]|Changed]; congruence.
Qed.

Lemma discard_converted v : body_value ge (view (lo_place lo f) st) f j x cap ->
  lstep ge lo (start CVoid) (mkLConfig (with_store lf (refresh (lf_store lf) v)) cs m fuel).
Proof.
  intro Value. eapply lstep_return with (s1:=refresh (lf_store lf) v) (c':=finish old);
    [apply step_next|reflexivity|apply refresh_loses|].
  - exact (converted_step CVoid Value (or_introl eq_refl)).
  - split; [intros n t InT [Bad|Changed]; [contradiction|elim Changed; reflexivity]|intros; reflexivity].
Qed.
End Return.
