(** Storing a pointer in a local variable takes two writes. The first
    saves the address without touching the [[aux]] array. The second
    updates one array element without changing the element count. *)
From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import Plan Abi Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64StaticUsesLines
  Located Gimso SelectCopy SelectRep SelectLocalPayload SelectLocalFrame SelectLocalInit
  SelectLocalPrefix SelectLocalState SelectLocalApart SelectLocalSpace SelectLocalHomes SelectRetained.
From Backend Require SelectRuntime.
Import ListNotations.
Local Open Scope Z_scope.

Lemma shadow_live w md c f pl rc last locals cs b rest j m fuel s u v x n obj root off a tag :
  let h := at_slot s (ls_aux obj)+8+off in
  get_reg S64 RBP u = stack s - 8 -> get_reg S64 RBP v = stack s - 8 ->
  lower_function (module_symbols md) f = Some pl -> allocated_context (module_symbols md) f pl = Some rc ->
  live w md c (at_inst f last locals cs b rest j m fuel) u ->
  layout_ok f pl rc x n = true -> storage rc x = Some (obj,root) -> 0 <= off -> off+8 <= n ->
  (forall z, z < h \/ h+8 <= z -> bytes v z = bytes u z) ->
  live w md c (at_inst f last locals cs b rest j (store_aux m a tag) fuel) v.
Proof.
  intros h BP BP' Plan Ctx Live Test X Low High Same.
  unfold live in *. rewrite BP in Live. rewrite BP'. cbn [at_inst lc_frame lc_callers lc_mem lf_fn lf_at lf_locals remaining] in *.
  intro Any. destruct (Live Any) as (Kind & Fn & Once & Unique & Lo0 & Span & Upper & Room & All).
  split; [exact Kind|]. split; [exact Fn|]. split; [exact Once|]. split; [exact Unique|]. split; [exact Lo0|]. split; [exact Span|]. split; [exact Upper|]. split; [exact Room|].
  intros pl' rc' P C y k Other. rewrite Plan in P. injection P as <-. rewrite Ctx in C. injection C as <-.
  destruct (All pl rc Plan Ctx y k Other) as [Layout Value]. split; [exact Layout|].
  destruct (existsb _ (declarations rest)).
  { split; [exact (proj1 Value)|]. eapply pending_root; [exact Test|exact X|exact Other| |exact (proj2 Value)].
    intros z Outside. apply Same.
    unfold layout_ok in Test. rewrite X in Test. rewrite !andb_true_iff,!Z.leb_le,!Z.eqb_eq in Test.
    unfold h,at_slot in *. lia. }
  destruct Value as (base & Place & Old). exists base. split; [exact Place|].
  destruct (name_eqb x y) eqn:Eq.
  - apply name_eqb_true in Eq. subst y.
    destruct Old as (Lo & Hi & Al & Reg & Ex & o & r & Obj & Size & Root & Ptr & Count & Data).
    unfold layout_ok in Test. rewrite X in Test. unfold storage in X. rewrite Obj,Root in X. injection X as -> ->.
    rewrite !andb_true_iff,!Z.leb_le,!Z.eqb_eq in Test.
    destruct Test as [[[[[[[[[[Pos Len] Fit] Pad] Order] _] Apart] _] _] _] _].
    cbn [separate forallb fst snd] in Apart. rewrite !andb_true_r,orb_true_iff,!Z.leb_le in Apart.
    split; [exact Lo|]. split; [exact Hi|]. split; [exact Al|]. split; [exact Reg|]. split; [exact Ex|].
    exists obj,root. split; [exact Obj|]. split; [exact Size|]. split; [exact Root|].
    split; [rewrite <- Ptr; apply bytes_agree; intros i I; change (0 <= i < 8) in I; rewrite Same; [reflexivity|unfold h,at_slot; lia]|].
    split; [rewrite <- Count; apply bytes_agree; intros i I; change (0 <= i < 8) in I; rewrite Same; [reflexivity|unfold h,at_slot; lia]|].
    intros i I. rewrite Same; [now apply Data|unfold h,at_slot; lia].
  - pose proof Old as (_ & _ & _ & _ & _ & o & r & Obj & _ & Root & _).
    assert (Y : storage rc y = Some (o,r)) by (unfold storage; now rewrite Obj,Root).
    eapply unchanged_local; [exact Layout|exact Y| |exact Old].
    intros z Inside. apply Same. pose proof (apart s _ _ _ _ _ _ _ _ _ _ _ Test X Other (proj1 (name_eqb_false _ _) Eq) Y z Inside).
    unfold layout_ok in Test. rewrite X in Test. rewrite !andb_true_iff,!Z.leb_le,!Z.eqb_eq in Test.
    unfold occupies,h in *. lia.
Qed.

Lemma shadow_homes w md c f pl rc st last locals cs b ins rest j m fuel s u v x n base obj root off addr tag lw K ro :
  let h := at_slot s (ls_aux obj)+8+off in let p := at_slot s (ls_payload obj)+off in
  let next := store_aux (store_bytes m (Values.addr base+off) 8 addr) (Values.addr base+off) tag in
  get_reg S64 RBP u = stack s - 8 -> get_reg S64 RBP v = stack s - 8 ->
  lower_function (module_symbols md) f = Some pl -> allocated_context (module_symbols md) f pl = Some rc ->
  live w md c (at_inst f st locals cs b ins j m fuel) u ->
  local_homes w md c (at_inst f st locals cs b ins j m fuel) u K ro ->
  In (x,n) (local_objects f) -> lookup x locals = Some (Some base) ->
  layout_ok f pl rc x n = true -> storage rc x = Some (obj,root) -> 0 <= off -> off+8 <= n -> off mod 8 = 0 ->
  access_res m (Values.addr base+off) (Obj base) 8 Write 8 = Some ok ->
  SelectRuntime.home_lower w K m ro u lw tag -> read_at S64 (bytes v) h = lw ->
  (forall z, (z < h \/ h+8 <= z) -> (z < p \/ p+8 <= z) -> bytes v z = bytes u z) ->
  SelectRuntime.metadata_kept w u v -> local_homes w md c (at_inst f last locals cs b rest j next fuel) v K ro.
Proof.
  intros h p next BP BP' Plan Ctx Live Homes Member Lookup Test X Low High Align Access Root Written Same Meta pl' rc' P C F y k d o r Y At Layout Found i I.
  cbn [at_inst lc_frame lf_fn lf_locals] in P,C,Y,At,Layout. rewrite Plan in P. injection P as <-. rewrite Ctx in C. injection C as <-.
  specialize (Homes pl rc Plan Ctx F y k d o r Y At Layout Found i I).
  assert (Any : local_objects f <> []) by (intro Bad; now rewrite Bad in Member).
  destruct (Live Any) as (_ & _ & _ & [Unique _] & _ & _ & _ & _ & All). specialize (All pl rc Plan Ctx y k Y).
  cbn [at_inst lc_frame lf_at remaining lf_locals lc_mem] in All.
  destruct (existsb _ (declarations ins)); [destruct All as (_ & D & _); congruence|].
  destruct All as (_ & d' & D & Installed).
  rewrite At in D. injection D as <-. pose proof Installed as (_ & _ & _ & _ & Own & _).
  assert (Fit : k <= ls_padded o /\ ls_aux o = ls_payload o + ls_padded o + 8).
  { unfold layout_ok in Layout. rewrite Found in Layout. rewrite !andb_true_iff,!Z.leb_le,!Z.eqb_eq in Layout. lia. }
  pose proof (Z.div_mod (ls_padded o) 8 ltac:(lia)). pose proof (Z.mod_pos_bound (ls_padded o) 8 ltac:(lia)).
  assert (Other : x <> y -> contents s v (ls_aux o-8-8*i) = contents s u (ls_aux o-8-8*i)).
  { intro Different. apply read_at_agree. intros z Z. change (0 <= z < 8) in Z.
    pose proof (apart s _ _ _ _ _ _ _ _ _ _ _ Test X Y Different Found (at_slot s (ls_aux o-8-8*i)+z) ltac:(left; unfold at_slot; lia)).
    unfold layout_ok in Test. rewrite X in Test. rewrite !andb_true_iff,!Z.leb_le,!Z.eqb_eq in Test. apply Same; unfold occupies,p,h,at_slot in *; lia. }
  cbn [at_inst lc_mem]. rewrite BP in Homes. rewrite BP'. change (SelectRuntime.home_lower w K next ro v (contents s v (ls_aux o-8-8*i)) (local_cap next d k i)). unfold local_cap,next. cbn [store_aux store_bytes m_aux].
  destruct (Z.eqb_spec (Values.addr d+8*i) (Values.addr base+off)) as [E|Ne].
  - destruct (8*i+8 <=? k) eqn:Full.
    + apply Z.leb_le in Full. pose proof (write_owner _ _ _ _ _ _ _ (Own (8*i) ltac:(lia)) Access ltac:(lia)) as Eq.
      injection Eq as Eq. subst d. specialize (Unique x n y k base Member Y Lookup At). subst y.
      rewrite X in Found. injection Found as <- <-. unfold contents. replace (at_slot s (ls_aux obj-8-8*i)) with h by (unfold h,at_slot; lia).
      rewrite Written. eapply home_change; [exact Root|reflexivity|auto|auto|auto|exact Meta].
    + apply Z.leb_gt in Full. assert (Different : x <> y).
      { intro Eq. subst y. rewrite X in Found. injection Found as <- <-. rewrite Lookup in At. injection At as <-.
        unfold layout_ok in Test,Layout. rewrite X in Test,Layout. rewrite !andb_true_iff,!Z.eqb_eq in Test,Layout. lia. }
      rewrite (Other Different). unfold local_cap in Homes. rewrite (proj2 (Z.leb_gt _ _) Full) in Homes. eapply home_change; [exact Homes|reflexivity|auto|auto|auto|exact Meta].
  - assert (Eq : contents s v (ls_aux o-8-8*i) = contents s u (ls_aux o-8-8*i)).
    { destruct (name_eqb x y) eqn:E.
      - apply name_eqb_true in E. subst y. rewrite X in Found. injection Found as <- <-. rewrite Lookup in At. injection At as <-.
        apply read_at_agree. intros z Z. change (0 <= z < 8) in Z. pose proof (Z.div_mod off 8 ltac:(lia)). apply Same; unfold p,h,at_slot; lia.
      - apply Other. now apply name_eqb_false. }
    rewrite Eq. eapply home_change; [exact Homes|reflexivity|auto|auto|auto|exact Meta].
Qed.
