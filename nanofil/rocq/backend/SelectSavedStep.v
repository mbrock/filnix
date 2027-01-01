(** The machine writes result words one at a time. The located return
    binds every name at once. A shared destination is harmless when
    all its writers agree, as two copies of one lower can do. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Nanofil Require Single Validate.
From Backend Require Import Abi Amd64Word Amd64Memory Located LocatedAllocation SelectRep SelectStack
  SelectTerms SelectFragment SelectBuffer.
From Backend Require LocatedCuts LocatedNeed LocatedBindings Amd64ByteOpenLookup SelectSavedCopies SelectSavedLayout.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Module C := SelectSavedCopies.
Module L := SelectSavedLayout.

Definition agree (hs : list home) (xs : list cell) := forall h x y,
  In (h,x) (combine hs xs) -> In (h,y) (combine hs xs) -> x = y.

Lemma separate hs xs : NoDup hs -> agree hs xs.
Proof.
  intro ND. revert xs. induction ND as [|d ds Fresh Unique IH]; intros [|x xs] h u v U V; try contradiction.
  destruct U as [E|U], V as [F|V]; [congruence| | |exact (IH xs h u v U V)].
  - injection E as <- <-. exfalso. apply Fresh. now apply in_combine_l in V.
  - injection F as <- <-. exfalso. apply Fresh. now apply in_combine_l in U.
Qed.

Lemma installed hs xs st h x : agree hs xs -> In (h,x) (combine hs xs) -> C.install st hs xs h = x.
Proof.
  intros Same Member. specialize (Same h x). assert (All : forall y, In (h,y) (combine hs xs) -> x = y) by auto.
  assert (Keep : st h = x \/ In (h,x) (combine hs xs)) by auto. clear Same Member.
  revert xs st All Keep. induction hs as [|d ds IH]; intros [|y ys] st All Keep;
    try solve [destruct Keep; [assumption|contradiction]].
  apply IH; [intros z Z; apply All; now right|]. unfold C.put. destruct (home_dec h d) as [->|Ne].
  - left. symmetry. apply All. now left.
  - destruct Keep as [E|[E|E]]; [now left|congruence|now right].
Qed.

Lemma untouched hs xs st h : ~ In h hs -> C.install st hs xs h = st h.
Proof.
  revert xs st. induction hs as [|d ds IH]; intros [|y ys] st Away; try reflexivity.
  cbn [C.install]. rewrite IH by (intro InH; apply Away; now right).
  unfold C.put. destruct (home_dec h d); [exfalso; apply Away; now left|reflexivity].
Qed.

(** The callee's return expression and the caller's binding are
    separate facts. Neither depends on the way the compiler chooses
    registers or on the number of words that cross the call. *)
Lemma step ge sy child caller cs res m m' fuel xs e t st :
  let lo := allocated_layout sy in let pm := lo_place lo (lf_fn caller) in
  let l := mkLConfig child ((caller,mkPending res None)::cs) m fuel in
  Semantics.step ge (config_of lo l) = return_step (config_of lo l) (Rets xs) ->
  invalidate_locals (lf_locals child) m = Some m' ->
  returned_env res (Rets xs) (view pm (lf_store caller)) = Some e ->
  writes pm (Single.result_names res) (view pm (lf_store caller)) e (refresh (lf_store caller) t) st ->
  lstep ge lo l (mkLConfig (with_store caller st) cs m' fuel).
Proof.
  intros lo pm l Return Free Bind Writes.
  eapply lstep_return with (s1:=refresh (lf_store caller) t)
    (c':=mkConfig (Semantics.mkFrame (lf_fn caller) e (lf_locals caller) (lf_doomed caller) (lf_at caller))
      (callers_of lo cs) m' fuel); [apply step_next|reflexivity|apply refresh_loses|exact Writes].
  fold l. rewrite Return. unfold return_step.
  cbn -[invalidate_locals returned_env view lo_place]. rewrite Free. fold pm. now rewrite Bind.
Qed.

Lemma pair pm e st next x y i j u v :
  NoDup (map fst (pm_temps pm)) -> In (x,i) (pm_temps pm) -> In (y,j) (pm_temps pm) ->
  read_temp pm next x i = Some u -> read_temp pm next y j = Some v ->
  (forall h, ~ occupies pm x i h -> ~ occupies pm y j h -> next h = st h) ->
  writes pm [x;y] e (put y v (put x u e)) st next.
Proof.
  intros Unique X Y First Last Other. split.
  - intros d k D Write. rewrite !lookup_put_name in *.
    destruct (name_eqb d y) eqn:B.
    + apply name_eqb_true in B. subst d. now rewrite (LocatedCuts.unique_class _ _ _ _ Unique D Y).
    + destruct (name_eqb d x) eqn:A.
      * apply name_eqb_true in A. subst d. now rewrite (LocatedCuts.unique_class _ _ _ _ Unique D X).
      * apply name_eqb_false in A,B. destruct Write as [[E|[E|[]]]|Changed]; congruence.
  - intros h Away. apply Other; [apply (Away _ _ X)|apply (Away _ _ Y)]; left; now auto using in_eq,in_cons.
Qed.

(** The reply contains full machine words. Reading a long at its IR
    class leaves those bits unchanged. A pointer keeps its capability
    even though the machine copied a lower word rather than a tag. *)
Theorem bind pm e st x y i j T K ro m c n t xs :
  let res := CTuple [(x,i);(y,j)] in let hs := L.homes_for pm res in let words := C.cells (Rets xs) in
  fn_ret (call_function c) = RTuple [i;j] -> payload T K ro m c n t (Rets xs) ->
  NoDup (map fst (pm_temps pm)) -> In (x,i) (pm_temps pm) -> In (y,j) (pm_temps pm) ->
  agree hs words -> exists e', returned_env res (Rets xs) e = Some e' /\
    writes pm (Single.result_names res) e e' st (C.install st hs words).
Proof.
  intros res hs words Ret Payload Unique X Y Same.
  pose proof (fun h z => installed hs words st h z Same) as Get.
  subst hs words res.
  unfold payload in Payload. rewrite Ret in Payload. cbv zeta in Payload.
  repeat match type of Payload with match ?v with _ => _ end => destruct v; try contradiction end.
  all: destruct Payload as (_ & A & B);
    cbn [L.homes_for LocatedBindings.destinations C.cells flat_map fst snd app combine] in *.
  all: try match goal with H : read_at S64 _ _ = ?z |- _ =>
    assert (Range : z mod 2^64 = z) by (rewrite <- H; apply Z.mod_small,read_at_range) end.
  all: cbn [returned_env List.length combine fold_left fst snd word_at_class Nat.eqb negb];
    try rewrite Range; eexists; split; [reflexivity|].
  all: eapply pair; [exact Unique|exact X|exact Y| | |].
  all: try match goal with
    | |- read_temp _ _ ?d P = Some (WPtr ?p) =>
      unfold read_temp; rewrite (Get (pm_home pm d) (CWord (WInt (ptr_addr p)))),
        (Get (pm_lower pm d) (CCap (ptr_cap p))); [destruct p; reflexivity|cbn; auto|cbn; auto]
    | |- read_temp _ _ ?d L = Some ?z =>
      unfold read_temp; rewrite (Get (pm_home pm d) (CWord z)); [reflexivity|cbn; auto]
    end.
  all: intros h NX NY; apply untouched; cbn; unfold occupies in *; intuition congruence.
Qed.

(** The saved call supplies the names, and the callee supplies the
    values. Validation connects the two class lists. The caller keeps
    its old locals, while the return invalidates the child's locals. *)
Lemma tuple md f rs args b m T K ro c n t xs :
  let g := call_function c in let res := CTuple rs in
  Validate.valid md = Some true -> In (IFunc f) md -> In (IFunc g) md ->
  In b (fn_blocks f) -> In (Call res (Global (fn_name g)) args) (b_insts b) ->
  payload T K ro m c n t (Rets xs) -> exists x y i j,
    rs = [(x,i);(y,j)] /\ fn_ret g = RTuple [i;j] /\ incl rs (function_temps f).
Proof.
  intros g res V F G Block CallIn Payload.
  pose proof (proj1 (forallb_forall _ _) (proj1 (proj2 (LocatedBindings.block_checks _ _ _ V F Block)))
    _ CallIn) as Ok.
  pose proof (LocatedBindings.direct_signature (fn_name g) md) as Sig.
  rewrite (Amd64ByteOpenLookup.valid_member_direct _ _ V G) in Sig.
  cbn [Validate.valid_inst] in Ok. unfold Validate.func_sig in Ok. rewrite Sig in Ok.
  apply andb_prop in Ok as [Ok _]. apply andb_prop in Ok as [_ Ok]. apply andb_prop in Ok as [_ Ok].
  cbn [LocatedBindings.signature Validate.sig_ret] in Ok. unfold Validate.call_result_ok in Ok.
  assert (Two : exists i j, fn_ret g = RTuple [i;j]).
  { unfold payload in Payload. fold g in Payload. cbv zeta in Payload.
    repeat match type of Payload with match ?v with _ => _ end => destruct v; try contradiction end;
      do 2 eexists; reflexivity. }
  destruct Two as (i & j & Ret). rewrite Ret in Ok. apply Bool.orb_true_iff in Ok as [Bad|Ok]; [discriminate|].
  unfold res in Ok. apply term_eqb_eq in Ok. injection Ok as Eq. rewrite <- (map_map snd Validate.eclass rs) in Eq.
  apply (LocatedBindings.classes_equal [i;j] (map snd rs)) in Eq.
  destruct rs as [|[x a] [|[y d] [|z zs]]]; try discriminate.
  cbn in Eq. injection Eq as <- <-.
  exists x,y,i,j. split; [reflexivity|]. split; [exact Ret|].
  intros p D. apply LocatedBindings.inventory_in. apply in_or_app. right.
    apply in_flat_map. exists b. split; [exact Block|]. apply in_or_app. right.
    apply in_flat_map. eexists. split; [exact CallIn|exact D].
Qed.

Theorem returned md ge child caller cs rs args b m m' fuel T K ro c n t xs :
  let f := lf_fn caller in let g := call_function c in let res := CTuple rs in
  let lo := allocated_layout (module_symbols md) in let pm := lo_place lo f in
  let hs := L.homes_for pm res in let words := C.cells (Rets xs) in
  let l := mkLConfig child ((caller,mkPending res None)::cs) m fuel in
  Validate.valid md = Some true -> In (IFunc f) md -> In (IFunc g) md ->
  In b (fn_blocks f) -> In (Call res (Global (fn_name g)) args) (b_insts b) ->
  Semantics.step ge (config_of lo l) = return_step (config_of lo l) (Rets xs) ->
  invalidate_locals (lf_locals child) m = Some m' -> payload T K ro m c n t (Rets xs) -> agree hs words ->
  lstep ge lo l (mkLConfig (with_store caller (C.install (refresh (lf_store caller) t) hs words)) cs m' fuel).
Proof.
  intros f g res lo pm hs words l V F G Block CallIn Return Free Payload Same.
  destruct (tuple md f rs args b m T K ro c n t xs V F G Block CallIn Payload) as (x & y & i & j & -> & Ret & Defs).
  assert (Inv : pm_temps pm = function_temps f) by apply LocatedNeed.allocated_inventory.
  rewrite <- Inv in Defs.
  destruct (bind pm (view pm (lf_store caller)) (refresh (lf_store caller) t) x y i j T K ro m c n t xs
    Ret Payload ltac:(rewrite Inv; exact (valid_function_temps _ _ V F)) (Defs _ (or_introl eq_refl))
    (Defs _ (or_intror (or_introl eq_refl))) Same) as (e & Bind & Writes).
  exact (step _ _ _ _ _ _ _ _ _ _ _ _ _ Return Free Bind Writes).
Qed.
