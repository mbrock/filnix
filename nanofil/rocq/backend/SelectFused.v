(** A fused comparison sets the processor flags and branches without
    storing a Boolean. The located machine still binds the result and
    reads it at the jump. We put that bit in a ghost home so the
    edge sees the same physical registers as the comparison. *)

From Stdlib Require Import String List Bool ZArith Relations Lia.
From Nanofil Require Import Term Syntax Maps Values Memory Ops Semantics Dominance.
From Backend Require Import Asm Plan Layout Emit EmitOps Regs Amd64Word Amd64Machine Amd64Step
  Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64AuditDecode
  Amd64Labels Amd64File Amd64AllocatedHome Amd64StaticUsesLines Amd64Survives Located LocatedAllocation
  LocatedTyped LocatedNeed Gimso SelectRep SelectFile SelectCompare SelectJump SelectFragment
  SelectMoves SelectLayout SelectEdges SelectWindows SelectDriver SelectRoutes SelectFlight Fuse Amd64AuditCompiler.
From Backend Require LocatedLive LocatedCuts LocatedBranch Amd64EmitFusion.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma compare_suffix pl b eb gs cc k x y t f : aligned pl b eb gs ->
  eb_jump eb = EJumpCmp cc k x y t f ->
  exists d, b_jump b = JBranch (Tmp d) t f /\ prepared_insts (residual b gs) = [Let d W (Cmp cc k) [x;y]].
Proof.
  intros (_ & _ & _ & _ & _ & End & _) Jump. unfold ending in End. rewrite Jump in End.
  destruct End as (hidden & Cover & Shape). inversion Shape as [|es i d c j left right a other Full Branch|]; subst.
  exists d. split.
  - destruct (b_jump b); cbn [Abi.lower_jump] in Branch;
      repeat match type of Branch with context [match ?v with _ => _ end] => destruct v end; congruence.
  - assert (Eq : hidden = [EPlain i (PInst (FPlain (Let d W (Cmp cc k) [x;y])))]).
    { apply (f_equal (@rev einst)) in Full. cbn [rev] in Full. rewrite !rev_involutive in Full. now apply app_inv_head in Full. }
    subst hidden. inversion Cover as [|xs e rest es Pick More Source]; subst.
    inversion More; subst. rewrite app_nil_r. now apply plain_chunk in Pick.
Qed.

Lemma skip_prefix ge lo f st locals cs b xs j m fuel d k o args :
  (k = W \/ k = L) -> prepared_insts xs = [Let d k o args] ->
  exists tail, prepared_insts tail = [] /\ lreachable ge lo (cursor f st locals cs b xs j m fuel)
    (cursor f st locals cs b (Let d k o args :: tail) j m fuel).
Proof.
  intros Width One. destruct (split_locations xs) as (locs & rest & -> & Empty & Head).
  unfold prepared_insts in One,Empty. rewrite flat_map_app,Empty in One.
  destruct (single_source _ _ _ _ _ Head Width One) as (tail & -> & Skip).
  exists tail. split; [exact Skip|now apply skip_locations].
Qed.

(** Updating a ghost changes the located store, but no register or
    stack word. A subsequent branch can read the result at its declared
    width, and the collector sees no new capability. *)
Lemma hidden_let md ge f st locals cs b locs rest j m fuel d k o args x rc s u :
  let lo := layout_of md in let pm := lo_place lo f in
  let i := Let d k o args in let l := cursor f st locals cs b (i :: locs ++ rest) j m fuel in
  prepared_insts locs = [] -> (k = W \/ k = L) -> NoDup (map fst (pm_temps pm)) ->
  In (d,k) (pm_temps pm) -> pm_home pm d = HGhost d false -> body pm rc s st u ->
  inst_step ge (frame_of lo (lc_frame l)) m i = Some (IContinue (put d (WInt x) (view pm st)) locals m) ->
  exists last, lreachable ge lo l (cursor f last locals cs b rest j m fuel) /\
    lookup d (view pm last) = Some (WInt x) /\ body pm rc s last u /\ inherits st last.
Proof.
  intros lo pm i l Empty Width Unique Member Ghost [Homes Frame] Eval.
  destruct (replace_cell st (pm_home pm d) (integer_cell k x)) as (last & Other & Cell).
  assert (Class : forall t, In (d,t) (pm_temps pm) -> t = k) by
    (intros t T; exact (LocatedCuts.unique_class _ _ _ _ Unique T Member)).
  exists last. split.
  - exact (result_step md ge f st locals cs b locs rest j m fuel d k o args x last Empty Width Member Class Other Cell Eval).
  - split.
    + apply LocatedLive.view_read; [exact (in_map fst _ _ Member)|]. intros t T. rewrite (Class t T).
      destruct Width as [->| ->]; unfold read_temp; now rewrite Cell.
    + split; [|exact (integer_inherits _ _ _ _ _ Other Cell)]. constructor; [|exact Frame].
      intros n t h M H. specialize (Homes n t h M H). rewrite Ghost in Other.
      destruct h; [rewrite Other by discriminate|rewrite Other by discriminate|]; assumption.
Qed.

Lemma branch_bit ge lo fn st locals cs b d t f m fuel (take : bool) :
  lookup d (view (lo_place lo fn) st) = Some (WInt (if take then 1 else 0)) ->
  lreachable ge lo (cursor fn st locals cs b [] (JBranch (Tmp d) t f) m fuel)
    (mkLConfig (mkLFrame fn st locals None (Enter (edge_label (if take then t else f)) (Some b))) cs m fuel).
Proof.
  intro Read. apply rt_step. eapply lstep_local with (s0:=st) (s1:=st) (s2:=st)
    (c':=mkConfig (Semantics.mkFrame fn (view (lo_place lo fn) st) locals None
      (Enter (edge_label (if take then t else f)) (Some b))) (callers_of lo cs) m fuel);
    try apply loses_same; try reflexivity; [|apply writes_same].
  apply step_next. cbn -[lookup view edge_step lo_place]. rewrite Read. destruct take; [destruct t|destruct f]; reflexivity.
Qed.

(** The comparison has one machine step and two located steps. We
    advance the located branch before the conditional jump so that
    both arms can start their moves from a block entry. *)
Lemma compare_route md c {rt code} (a : addresses rt code) hs ge cut inv pc rc s fn st locals cs b locs d t f m fuel
    half cc suffix n y u left op src next jt jf :
  let lo := layout_of md in let pm := lo_place lo fn in
  let i := Let d W (Cmp cc (int_class half)) [Tmp n;y] in
  let l := cursor fn st locals cs b (i::locs) (JBranch (Tmp d) t f) m fuel in
  let lines := rselected_branch rc cc t f b next in
  let dst := fun target last => mkLConfig (mkLFrame fn last locals None (Enter (edge_label target) (Some b))) cs m fuel in
  unique_labels code = true -> prepared_insts locs = [] -> cond_code cc = Some suffix ->
  nm_find n (rc_reg rc) = Some left -> rhs rc half y = Some (op,src) ->
  NoDup (map fst (pm_temps pm)) -> In (d,W) (pm_temps pm) -> pm_home pm d = HGhost d false ->
  body pm rc s st u ->
  (forall q, In (Tmp q) [Tmp n;y] -> forall r, nm_find q (rc_reg rc) = Some r ->
    value_x ge (view pm st) (int_class half) (Tmp q) = Some (WInt (get_reg (width half) (home_register r) u))) ->
  placed_at code pc (rcompare_flags rc (int_class half) (Tmp n) y ++ lines) -> cut (S pc) = false ->
  label_pc code (edge_name rc t) = Some jt -> label_pc code (edge_name rc f) = Some jf ->
  (forall (take : bool) last v, let target := if take then t else f in
    lreachable ge lo l (dst target last) -> body pm rc s last v -> inherits st last ->
    bytes v = bytes u -> mapped v = mapped u ->
    arm a hs ge lo cut inv c (dst target last) (S pc) (S pc + List.length lines)%nat v
      (redge_moves rc b target (if take then "t" else "f")) (edge_name rc target)
      (if take then jt else jf) (to_next target next)) ->
  segment FileCall.owned FileCall.result a hs ge lo cut inv c false l pc u.
Proof.
  intros lo pm i l lines dst Unique Skip Code Left Right Names Member Ghost Body Input Here Open T F End.
  destruct (direct_rhs rc half y op src ge (view pm st) u Right
    (fun q Eq => Input q (or_intror (or_introl Eq)))) as (Direct & Y & Decode).
  set (cmp := ins "cmp" (class_suffix half) [op;reg (hreg_at left half)]).
  assert (Emit : rcompare_flags rc (int_class half) (Tmp n) y = [cmp]).
  { unfold cmp,int_class. destruct half; cbn [rcompare_flags]; rewrite Left; unfold rcompare_with_reg; now rewrite Direct. }
  rewrite Emit in Here. destruct (placed_cons _ _ _ _ Here) as [At Tail].
  set (z := width half).
  set (compare := fun h v => set_flags h (binary_flags BCmp z (get_reg z (home_register left) v) (source_value z src v)) v).
  assert (Line : register_line a cmp compare).
  { apply ordinary_register with (i:=IBinary BCmp z src (home_register left)); try reflexivity.
    - destruct op,half; reflexivity.
    - apply Decode. }
  eapply line_rule; [exact At|apply Line|]. intro h. unfold cmp,ins in Line. rewrite (proj1 (proj2 Line h pc u)),Open.
  set (take := condition_holds (test_for cc) (flags (compare h u))).
  assert (Eval : inst_step ge (frame_of lo (lc_frame l)) m i =
    Some (IContinue (put d (WInt (if take then 1 else 0)) (view pm st)) locals m)).
  { pose proof (Input n (or_introl eq_refl) left Left) as X.
    assert (Bit : cond_bit cc (int_class half) (get_reg z (home_register left) u) (source_value z src u) =
      Some (if take then 1 else 0)).
    { apply (compare_bit half cc suffix _ _ h u Code); [apply wrap_range|destruct src; apply wrap_range]. }
    unfold l,i,pm,z in *. destruct half; cbn -[value_x view cond_bit lo_place source_value get_reg take] in X,Y,Bit |- *;
      rewrite X,Y; cbn -[cond_bit source_value get_reg take]; rewrite Bit; reflexivity. }
  unfold l in Eval. rewrite <- (app_nil_r locs) in Eval.
  destruct (hidden_let md ge fn st locals cs b locs [] _ m fuel d W _ _ _ rc s u Skip (or_introl eq_refl)
    Names Member Ghost Body Eval) as (last & Path & Read & New & Keep).
  rewrite app_nil_r in Path.
  assert (Reach : lreachable ge lo l (dst (if take then t else f) last)).
  { eapply rt_trans; [exact Path|]. now apply branch_bit. }
  exists (dst (if take then t else f) last). split; [exact Reach|].
  specialize (End take last (compare h u) Reach (flags_body _ _ _ _ _ _ _ New) Keep eq_refl eq_refl).
  eapply route; [exact Unique|exact Code|exact Tail|exact T|exact F| |];
    fold take; intro Taken; rewrite Taken in End |- *; exact End.
Qed.

(** ## Finding the comparison in the source

    The emitter keeps the comparison's operands but drops its result
    name. The original block still names that result in its branch.
    We check its ghost home and recover its definition at the cut. *)

Definition hidden_result pm blocks n := match nth_error blocks n with
  | Some b => match b_jump b with
    | JBranch (Tmp d) _ _ => match pm_home pm d with
      | HGhost q false => name_eqb q d && existsb (fun nk => name_eqb d (fst nk) && class_eqb W (snd nk)) (pm_temps pm)
      | _ => false end
    | _ => false end
  | _ => false end.

Lemma fused_site os md x l pc n eb cc k a y t f pm :
  action x = Terminator n eb -> eb_jump eb = EJumpCmp cc k a y t f -> site os md x l pc ->
  hidden_result pm (fn_blocks (fn x)) n = true ->
  exists b gs d xs, pc = start os x /\ nth_error (allocated_blocks (lowered x)) n = Some eb /\
    aligned (lowered x) b eb gs /\ placed_at (output_lines os) pc (emitted x) /\
    lf_at (lc_frame l) = Exec (eb_label eb) xs (JBranch (Tmp d) t f) /\
    prepared_insts xs = [Let d W (Cmp cc k) [a;y]] /\ pm_home pm d = HGhost d false /\ In (d,W) (pm_temps pm).
Proof.
  intros Act Jump (_ & _ & Listed & Match) Check. unfold matches in Match. rewrite Act in Match.
  destruct (lf_at (lc_frame l)) as [|name [pred|]|]; try contradiction.
  destruct Match as (-> & b & pre & post & B & E & Aligned & Prefix & Empty & Point).
  destruct (compare_suffix _ _ _ _ _ _ _ _ _ _ Aligned Jump) as (d & Branch & Tail).
  pose proof Aligned as (Name & _ & _ & Body & _ & _ & Groups).
  exists b,(pre ++ post),d,(flat_map source post ++ residual b (pre ++ post)).
  split; [reflexivity|]. split; [exact E|]. split; [exact Aligned|]. split.
  - destruct (terminator _ _ _ _ _ Listed _ _ _ _ B E Aligned) as (_ & Here & _).
    unfold jump_pc,group_lines,jump_lines in Here. rewrite length_app, <- Body,Name in Here.
    cbn [List.length] in Here. rewrite Nat.add_succ_r in Here. unfold start,emitted. rewrite Act. exact Here.
  - split; [now rewrite Point,Name,Branch|]. split.
    + apply Forall_app in Groups as [_ Groups]. apply intervals_cover in Groups. rewrite Empty in Groups.
      unfold prepared_insts in *. rewrite flat_map_app,Tail. inversion Groups. reflexivity.
    + unfold hidden_result in Check. rewrite B,Branch in Check. destruct (pm_home pm d) as [| |q [|]]; try discriminate.
      apply andb_true_iff in Check as [Eq Check]. apply name_eqb_true in Eq. subst q. split; [reflexivity|].
      apply existsb_exists in Check as ([r kind] & Member & Test). apply andb_true_iff in Test as [R J].
      cbn [fst snd] in R,J. apply name_eqb_true in R. subst r. destruct kind; try discriminate; exact Member.
Qed.
