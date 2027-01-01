(** A scalar store writes the same bytes at two different addresses.
    We compare each byte by its offset in the payload. Neither the
    count nor the [[aux]] array changes. *)
From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import Plan Abi Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64StaticUsesLines
  Located Gimso SelectCopy SelectRep SelectLocalPayload SelectLocalFrame SelectLocalInit
  SelectLocalPrefix SelectLocalState SelectLocalApart SelectLocalSpace.
From Backend Require SelectRuntime.
Import ListNotations.
Local Open Scope Z_scope.

Lemma written space f pl rc s u v m x n b obj root off width val :
  let start := at_slot s (ls_payload obj) in
  layout_ok f pl rc x n = true -> storage rc x = Some (obj,root) ->
  0 <= off -> off+width <= n ->
  (forall a, bytes v a = write_bytes width (bytes u) (start+off) val a) ->
  installed space rc s u m x n b -> installed space rc s v (store_bytes m (Values.addr b+off) width val) x n b.
Proof.
  intros start Test X Low High Store (Lo & Hi & Al & Reg & Ex & o & r & Obj & Size & Root & Ptr & Count & Data).
  unfold layout_ok in Test. rewrite X in Test. unfold storage in X. rewrite Obj,Root in X. injection X as -> ->.
  rewrite !andb_true_iff,!Z.leb_le,!Z.eqb_eq in Test.
  destruct Test as [[[[[[[[[[Pos Len] Fit] Pad] Order] _] Apart] _] _] _] _].
  cbn [separate forallb fst snd] in Apart. rewrite !andb_true_r,orb_true_iff,!Z.leb_le in Apart.
  assert (Keep : forall a, a < start \/ start+n <= a -> bytes v a = bytes u a).
  { intros a Range. rewrite Store. apply write_bytes_outside. lia. }
  split; [exact Lo|]. split; [exact Hi|]. split; [exact Al|]. split; [exact Reg|]. split; [exact Ex|].
  exists obj,root. split; [exact Obj|]. split; [exact Size|]. split; [exact Root|].
  split; [rewrite <- Ptr; apply bytes_agree; intros i I; change (0 <= i < 8) in I; rewrite Keep; [reflexivity|unfold start,at_slot; lia]|].
  split; [rewrite <- Count; apply bytes_agree; intros i I; change (0 <= i < 8) in I; rewrite Keep; [reflexivity|unfold start,at_slot; lia]|].
  intros i I. change (bytes v (start+i) mod 256 = m_bytes (store_bytes m (Values.addr b+off) width val) (Values.addr b+i) mod 256). rewrite Store.
  cbn [store_bytes m_bytes]. destruct (_ && _) eqn:Inside.
  2: { rewrite andb_false_iff,Z.leb_gt,Z.ltb_ge in Inside. rewrite write_bytes_outside by lia. exact (Data i I). }
  rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in Inside.
  replace (start+i) with (start+off+(i-off)) by lia. rewrite write_bytes_inside by lia.
  now replace (Values.addr b+i-(Values.addr b+off)) with (i-off) by lia.
Qed.

Lemma elsewhere space rc s u m x n b base off width val :
  b <> base -> access_res m (Values.addr base+off) (Obj base) width Write 1 = Some ok ->
  installed space rc s u m x n b -> installed space rc s u (store_bytes m (Values.addr base+off) width val) x n b.
Proof.
  intros Ne Access (Lo & Hi & Al & Reg & Ex & o & r & Obj & Size & Root & Ptr & Count & Data).
  split; [exact Lo|]. split; [exact Hi|]. split; [exact Al|]. split; [exact Reg|]. split; [exact Ex|].
  exists o,r. split; [exact Obj|]. split; [exact Size|]. split; [exact Root|].
  split; [exact Ptr|]. split; [exact Count|].
  intros i I. cbn [store_bytes m_bytes m_aux]. destruct (_ && _) eqn:Inside; [|now apply Data].
  rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in Inside.
  pose proof (write_owner _ _ _ _ _ _ _ (Ex i I) Access Inside). congruence.
Qed.

(** The layout separates the machine ranges of two locals. Freshness
    separates their IR bases, even if both locals have the same size. *)
Lemma after_write w md c f pl rc st last locals cs b ins rest j m fuel s u v x n base obj root off width val :
  let next := store_bytes m (Values.addr base+off) width val in
  get_reg S64 RBP u = stack s - 8 -> get_reg S64 RBP v = stack s - 8 ->
  lower_function (module_symbols md) f = Some pl -> allocated_context (module_symbols md) f pl = Some rc ->
  live w md c (at_inst f st locals cs b ins j m fuel) u -> declarations ins = declarations rest ->
  In (x,n) (local_objects f) -> lookup x locals = Some (Some base) ->
  storage rc x = Some (obj,root) -> 0 <= off -> off+width <= n ->
  access_res m (Values.addr base+off) (Obj base) width Write 1 = Some ok ->
  (forall a, bytes v a = write_bytes width (bytes u) (at_slot s (ls_payload obj)+off) val a) ->
  live w md c (at_inst f last locals cs b rest j next fuel) v.
Proof.
  intros next BP BP' Plan Context Live Pending Member At X Low High Access Store.
  unfold live in *. rewrite BP in Live. rewrite BP'. cbn [used_to at_inst lc_frame lc_callers lc_mem lf_fn lf_at lf_locals remaining] in *.
  rewrite Pending in Live. intro Objects.
  destruct (Live Objects) as (Kind & Fn & Once & Unique & L & Span & H & Room & All).
  split; [exact Kind|]. split; [exact Fn|]. split; [exact Once|]. split; [exact Unique|].
  split; [exact L|]. split; [exact Span|]. split; [exact H|]. split; [exact Room|].
  intros pl' rc' P C y k Other. rewrite Plan in P. injection P as <-. rewrite Context in C. injection C as <-.
  pose proof (proj1 (All pl rc Plan Context x n Member)) as Test.
  destruct (All pl rc Plan Context y k Other) as [Layout Value]. split; [exact Layout|].
  destruct (existsb _ (declarations rest)).
  { split; [exact (proj1 Value)|]. eapply pending_root; [exact Test|exact X|exact Other| |exact (proj2 Value)].
    intros a Outside. rewrite Store. apply write_bytes_outside.
    unfold layout_ok in Test. rewrite X in Test. rewrite !andb_true_iff,!Z.leb_le,!Z.eqb_eq in Test.
    unfold at_slot in *. lia. }
  destruct Value as (p & Place & Old). exists p. split; [exact Place|].
  destruct (name_eqb x y) eqn:Eq.
  - apply name_eqb_true in Eq. subst y. rewrite At in Place. injection Place as <-.
    assert (k = n) by (unfold layout_ok in Test,Layout; rewrite X in Test,Layout; rewrite !andb_true_iff,!Z.eqb_eq in Test,Layout; lia).
    subst k. exact (written _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout X Low High Store Old).
  - apply name_eqb_false in Eq. apply elsewhere with (s:=s); [intro E; subst p; exact (Eq (proj1 Unique _ _ _ _ _ Member Other At Place))|exact Access|].
    pose proof Old as (_ & _ & _ & _ & _ & o & r & Obj & _ & Root & _).
    assert (Y : storage rc y = Some (o,r)) by (unfold storage; now rewrite Obj,Root).
    eapply unchanged_local; [exact Layout|exact Y| |exact Old].
    intros a Inside. rewrite Store. apply write_bytes_outside.
    pose proof (apart s _ _ _ _ _ _ _ _ _ _ _ Test X Other Eq Y a Inside) as Outside.
    unfold layout_ok in Test. rewrite X in Test. rewrite !andb_true_iff,!Z.leb_le,!Z.eqb_eq in Test.
    unfold occupies,at_slot in *. lia.
Qed.
