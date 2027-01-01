(** Before a call crosses into another file, we need to know which
    globals survived and which local objects the caller leaves behind.
    We follow the caller from its entry to the call instruction. *)
From Stdlib Require Import List ZArith Bool Lia Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Semantics Validate ExternalMachine.
From Backend Require Import SelectTerms LocatedLive InitialCaps SelectCrossEdge Gimso SelectDriver Located
  ImageViews ImageExtended.
From Backend Require BufferedOrigin LinkedRows PacketRun LocalPath SelectLiveness SelectImportRoots
  DirectManifest NextChoice LinkedIR JointFamilies JointInvariant LiveReturn LiveCut FlatSlots JointPolicy
  SelectImport SelectInv SelectReserved PrivateHeap PrivateCalls SendCut.
Import ListNotations.

(** The source facts about an argument depend on its binding and memory,
    even in a [[doomed|doomed frame]]. We inspect the same bindings
    without asserting a step from that frame. *)
Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Image.
Context {count:nat}.
Context {arms : JointFamilies.tests count}.
Variable raw : Fin.t count -> file.
Variable V : @views count.
Variable providers : list (name * Fin.t count).
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Variable i : Fin.t count.
Let A := files i.
Let ge := env A.
Let md := program A.
Definition cut D how c l site xs := let w := active_world V i D in
  JointPolicy.path (private:=extra) raw V providers i how (JointInvariant.initial raw V providers i c) l /\
  SelectImport.indirect_site ge (config_of (layout_of md) l) site /\
  map_option (arg_x ge (fr_env (c_frame (config_of (layout_of md) l)))) (site_args site) = Some xs /\
  SelectInv.balance w true c (lc_frame l) (lc_callers l) (lc_mem l) /\
  SelectReserved.local_rows w (lc_mem l) (LiveReturn.waiting l).
Theorem live_with {loader} locate units relocate root first D c how l site xs :
  SendCut.image_with (extra:=extra) (loader:=loader) raw V providers locate units relocate root first ->
  JointInvariant.entry_with (extra:=extra) (loader:=loader) raw locate units relocate V providers root first i D c how ->
  cut D how c l site xs -> is_free_name (site_name site) = false ->
  globals files V (lc_mem l) /\
  ((forall f, In (IFunc f) md -> local_objects f = []) -> LiveReturn.waiting l = []) /\
  LiveReturn.suspended (extra:=extra) raw V providers i D c l site xs.
Proof.
  intros (Good & _ & Envs & Targets & _ & _ & Free)
    (_ & Account & Src & _ & _ & _ & _ & _ & _ & _ & Roots) ((initial & (fr & st & fuel & _ & F & Load & ->) & Path) & Call & Args & Bank & Rows) Target.
  destruct (Good i) as (Valid & (Plain & Reads) & _ & Env).
  destruct (environment_base _ _ _ Env) as [Module Canon].
  destruct (LiveCut.inputs _ _ _ _ Valid (proj1 Src)) as (M & Bytes & Empty & Typed).
  assert (Frame : packet_frame (call_function c) (LiveCut.args_of how c) = Some fr) by (destruct how; exact F).
  destruct (PacketRun.packet_run _ _ Valid Plain Reads _ _ _ _ _ _ _ Module M Frame Load _ Path)
    as (d & Run & Inv & _).
  assert (Sub : LinkedRows.preserves (LinkedIR.E_link_roots extra L)).
    { intros a s ys b o t [n Eff]. exact (LinkedRows.nested_roots extra L n Envs _ _ _ _ _ _ Eff). }
    assert (B : LinkedRows.book (call_memory c) (call_memory c) [fr_locals fr]).
    { eapply LinkedRows.enter_book; [apply LinkedRows.begin_book; [exact Empty|intros b (? & [] & _)]|exact Frame]. }
    destruct (LinkedRows.path_book _ _ (call_memory c) _ _ Sub (Free i) Canon Run (conj Bytes B)) as [_ End].
  split.
  { intros j n g flag t Value No Row. destruct (proj2 (proj1 Account) j n g flag Value No Row) as (r & Found & Kind & Live).
    destruct Inv. exists r. split; [apply (LinkedRows.untouched _ _ _ End _ _ Found); left; congruence|auto]. }
  split.
  { intro Flat. eapply FlatSlots.waiting; [exact Inv|]. eapply FlatSlots.path; [|exact Run|].
    - rewrite Module. exact Flat.
    - constructor; [exact (FlatSlots.enter _ _ _ (Flat _ M) Frame)|constructor]. }
  constructor; [exact Bank|exact Rows| | |].
  3: { destruct Inv. exact (PrivateHeap.retained _ _ _ (LinkedRows.kept_ids _ _ _ End) Roots). }
  - intro Need.
    assert (Valid' : valid (ge_module ge) = Some true) by (unfold ge,A,files,owner; rewrite Module; exact Valid).
    assert (M' : In (IFunc (call_function c)) (ge_module ge)) by (unfold ge,A,files,owner; rewrite Module; exact M).
    pose proof (LiveCut.start raw V providers i _ _ _ fuel _ Valid' M' Bytes Empty Typed Frame Account Need) as Initial.
    destruct (PrivateCalls.reached files L extra _ _ _ _ Targets Valid' (Free i) Canon
      (proj1 (proj2 Initial)) Roots Initial Run) as [State _].
    destruct Inv as [f e store ls why pt cs ds m ticks defs Member Stack R Cov Agree].
    destruct Call as (Doom & q & ptr & At & Value & Fn & Check & Absent).
    cbn [config_of frame_of c_frame fr_at fr_doomed lc_frame lf_at lf_doomed] in At,Doom. subst pt why.
    pose proof (SelectLiveness.needed_layout _ Valid Plain Reads) as Layout.
    assert (Same : agree (fun n => In n (value_temps (Tmp q :: map arg_value (site_args site)))) e
      (view (lo_place (layout_of md) f) store)).
    { intros n U. apply Agree. split; [exact (operands _ _ _ _ Valid Member R n U)|exact (proj1 (reads _ _ _ Layout _ _ _ Member R) n U)]. }
    refine (LocalPath.site_input files ge _ site xs _ Valid' State _ _).
    + right. apply SelectImport.ordinary_site. split; [|exact Target]. split; [reflexivity|]. exists q,ptr.
      split; [reflexivity|]. split; [|auto]. exact (eq_trans (LocatedLive.values ge _ _ _ Same _ (or_introl eq_refl) Syntax.F) Value).
    + exact (eq_trans (LocatedLive.arguments ge _ _ _ _ Same) Args).
  - intros b (k & lf & pd & x & n & At & Decl & _).
    apply (ImageExtended.own _ _ i (lf_fn lf)); [|intros E; rewrite E in Decl; contradiction].
    apply nth_error_In in At. destruct Inv as [f e store ls why pt cs ds m ticks defs Member Stack R Cov Agree].
    destruct At as [Eq|Tail].
    + injection Eq as <- <-. exact Member.
    + exact (LiveCut.members _ _ _ _ Stack _ (in_map (fun p => (frame_of (layout_of md) (fst p), snd p)) ds (lf,pd) Tail)).
Qed.

Definition live_named_with {loader} locate units relocate library provide marks root first D c how l site xs
    (G : SendCut.named_with (extra:=extra) (loader:=loader) (arms:=arms) raw V providers locate units relocate library provide marks root first) :=
  live_with locate units relocate root first D c how l site xs (SendCut.named_image_with raw V providers _ _ _ _ _ _ _ _ G).
Definition live_named := @live_named_with None.

Theorem live locate units relocate library provide marks root first D c how l site xs :
  JointFamilies.BeforeRows (extra:=extra) arms raw locate units relocate V providers library provide marks root first ->
  JointInvariant.entry (extra:=extra) raw locate units relocate V providers root first i D c how ->
  cut D how c l site xs -> is_free_name (site_name site) = false ->
  globals files V (lc_mem l) /\
  ((forall f, In (IFunc f) md -> local_objects f = []) -> LiveReturn.waiting l = []) /\
  LiveReturn.suspended (extra:=extra) raw V providers i D c l site xs.
Proof.
  intro G. exact (live_named _ _ _ _ _ _ _ _ _ _ _ _ _ _ (SendCut.named_before raw V providers _ _ _ _ _ _ _ _ G)).
Qed.
Lemma reached_named_with {loader} locate units relocate library provide marks root first D c how l site xs :
  SendCut.named_with (loader:=loader) (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks root first ->
  JointInvariant.entry_with (loader:=loader) (extra:=extra) raw locate units relocate V providers root first i D c how ->
  cut D how c l site xs -> exists cfg,
  BufferedOrigin.reaches_from how (LinkedIR.E_link_roots extra L) ge c cfg /\
  SelectImport.indirect_site ge cfg site /\ map_option (arg_x ge (fr_env (c_frame cfg))) (site_args site) = Some xs /\ c_mem cfg = lc_mem l /\
  exists h block tmp, In (IFunc h) md /\ In block (fn_blocks h) /\ In (RawCall (site_result site) (Tmp tmp) (site_args site)) (b_insts block).
Proof.
  intros (Good & _) (_ & _ & Src & _) ((initial & (fr & st & fuel & Neg & F & Load & ->) & Path) & Call & Args & _).
  destruct (Good i) as (Valid & (Plain & Reads) & _ & Env).
  destruct (environment_base _ _ _ Env) as [Module Canon].
  destruct (LiveCut.inputs _ _ _ _ Valid (proj1 Src)) as (M & _).
  assert (Frame : packet_frame (call_function c) (LiveCut.args_of how c) = Some fr) by (destruct how; exact F).
  destruct (PacketRun.packet_run _ _ Valid Plain Reads _ _ _ _ _ _ _ Module M Frame Load _ Path) as (d & Run & Inv & _).
  exists d. split; [exists fr,fuel; auto|].
  destruct Inv as [f e store ls why pt cs ds m ticks defs Member Stack R Cov Agree].
  destruct Call as (Doom & q & ptr & At & Value & Fn & Check & Absent).
  cbn [config_of frame_of c_frame fr_at fr_doomed lc_frame lf_at lf_doomed] in At,Doom. subst pt why.
  pose proof (SelectLiveness.needed_layout _ Valid Plain Reads) as Layout.
  assert (Same : agree (fun n => In n (value_temps (Tmp q :: map arg_value (site_args site)))) e
    (view (lo_place (layout_of md) f) store)).
  { intros n U. apply Agree. split; [exact (operands _ _ _ _ Valid Member R n U)|exact (proj1 (reads _ _ _ Layout _ _ _ Member R) n U)]. }
  split.
  2: { split; [exact (eq_trans (LocatedLive.arguments ge _ _ _ _ Same) Args)|]. split; [reflexivity|].
       inversion R as [| |block k ins B Reach Skip Bound Scope]; subst.
       exists f,block,q. split; [exact Member|]. split; [exact (proj1 (Walk.find_block_in _ _ _ B))|].
       rewrite <- (firstn_skipn k (b_insts block)),Skip. apply in_or_app. right. now left. }
  split; [reflexivity|]. exists q,ptr. split; [reflexivity|]. split; [|auto].
  exact (eq_trans (LocatedLive.values ge _ _ _ Same _ (or_introl eq_refl) Syntax.F) Value).
Qed.
Definition reached_named := @reached_named_with None.
Lemma reached locate units relocate library provide marks root first D c how l site xs :
  JointFamilies.BeforeRows (extra:=extra) arms raw locate units relocate V providers library provide marks root first ->
  JointInvariant.entry (extra:=extra) raw locate units relocate V providers root first i D c how ->
  cut D how c l site xs -> exists cfg,
  BufferedOrigin.reaches_from how (LinkedIR.E_link_roots extra L) ge c cfg /\
  SelectImport.indirect_site ge cfg site /\ map_option (arg_x ge (fr_env (c_frame cfg))) (site_args site) = Some xs /\ c_mem cfg = lc_mem l /\
  exists h block tmp, In (IFunc h) md /\ In block (fn_blocks h) /\ In (RawCall (site_result site) (Tmp tmp) (site_args site)) (b_insts block).
Proof.
  intro G. exact (reached_named _ _ _ _ _ _ _ _ _ _ _ _ _ _ (SendCut.named_before raw V providers _ _ _ _ _ _ _ _ G)).
Qed.
Lemma outside_named_with {loader} locate units relocate library provide marks root first D c how l site xs :
  SendCut.named_with (loader:=loader) (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks root first ->
  JointInvariant.entry_with (loader:=loader) (extra:=extra) raw locate units relocate V providers root first i D c how ->
  cut D how c l site xs -> is_free_name (site_name site) = false -> forall b,
  SelectProjection.saved_row (SelectImportRoots.waiting_calls l site) b ->
  InitialCaps.sources_ok ge (map WPtr extra ++ xs)%list (lc_mem l).
Proof.
  intros G E C Ordinary b Saved.
  destruct (live_named_with _ _ _ _ _ _ _ _ _ _ _ _ _ _ G E C Ordinary) as (_ & _ & [_ _ Src Need Registered]).
  destruct (Src (Need b Saved)) as (_ & _ & _ & Good & _).
  exact (PrivateHeap.sources _ _ _ _ Registered Good).
Qed.
Definition outside_named := @outside_named_with None.
Definition outside locate units relocate library provide marks root first D c how l site xs
    (G : JointFamilies.BeforeRows (extra:=extra) arms raw locate units relocate V providers library provide marks root first) :=
  outside_named locate units relocate library provide marks root first D c how l site xs
    (SendCut.named_before raw V providers _ _ _ _ _ _ _ _ G).
End Image.
End PrivateRoots.
