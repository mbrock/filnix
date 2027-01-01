(** Fusion removes the flight result but preserves the raw access.
    We follow the two instructions through the compiler's groups to
    recover the original definition and the validator's byte bound. *)
From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Semantics Validate Dominance Evidence Walk.
From Backend Require Import Asm Plan Fuse Abi Layout Emit EmitInst Regs Amd64Survives
  Amd64StaticUsesLines Amd64EmitAllocation Amd64Lowering Amd64Compiled Located LocatedAllocation
  SelectDriver SelectLayout SelectWindows SelectOperands SelectAccessSource SelectLoadForm.
From Backend Require SelectFusedChecks SelectOrigin Amd64FullCheck Amd64ReusePosition Amd64ReuseCursor
  Amd64EmitExpand LocatedBindings.
Import ListNotations.
Local Open Scope Z_scope.

Lemma chunk_names xs e : selected_chunk xs e -> incl (einst_defs e) (SelectFusedChecks.names xs).
Proof.
  intro Pick. destruct Pick as [ys i p P|ys zs reads i p q e P Q Fuse]; [now apply SelectFusedChecks.planned_names|].
  unfold SelectFusedChecks.names. rewrite flat_map_app,map_app. apply incl_appr.
  apply incl_tran with (pinst_defs q); [|now apply SelectFusedChecks.planned_names].
  unfold try_fuse_flight in Fuse. repeat match type of Fuse with
  | (match ?v with _ => _ end) = _ => destruct v
  end; try discriminate; injection Fuse as <-; apply incl_refl.
Qed.

(** Splitting the cover at the selected instruction lets us account
    for all the other definitions without counting the flight itself. *)
Lemma split xs es e : covers selected_chunk xs es -> In e es ->
  exists pre body post, xs = pre ++ body ++ post /\ selected_chunk body e /\
    incl (flat_map einst_defs es) (SelectFusedChecks.names pre ++ einst_defs e ++ SelectFusedChecks.names post).
Proof.
  intro Cover. induction Cover as [|ys a tail rest Pick More IH]; [contradiction|].
  intros [->|InRest].
  - exists [],ys,tail. split; [reflexivity|]. split; [exact Pick|]. cbn [SelectFusedChecks.names flat_map map app].
    apply incl_app_app; [apply incl_refl|]. clear -More. induction More; [apply incl_refl|].
    unfold SelectFusedChecks.names. cbn [flat_map]. rewrite flat_map_app,map_app.
    apply incl_app_app; [now apply chunk_names|assumption].
  - destruct (IH InRest) as (pre & body & post & -> & Here & Names).
    exists (ys ++ pre),body,post. split; [now rewrite app_assoc|]. split; [exact Here|].
    unfold SelectFusedChecks.names. cbn [flat_map]. rewrite flat_map_app,map_app,<- app_assoc.
    apply incl_app_app; [now apply chunk_names|exact Names].
Qed.

Lemma source md sy f pl eb e : valid md = Some true -> In (IFunc f) md ->
  lower_function sy f = Some pl -> In eb (allocated_blocks pl) -> In e (eb_insts eb) ->
  exists b pre xs post, In b (fn_blocks f) /\ prepared_insts (b_insts b) = pre ++ xs ++ post /\
    selected_chunk xs e /\ (forall d rest, SelectFusedChecks.names xs = d :: rest ->
      incl (einst_defs e) rest -> ~ In d (materialized f (allocated_blocks pl))).
Proof.
  intros V M Low B I. pose proof (lower_aligned _ _ _ Low) as A. unfold aligned_function in A.
  apply in_split in B as (before & after & Eq). rewrite Eq in A.
  apply Forall2_app_inv_r in A as (bs & tail & Left & Rest & Src).
  inversion Rest as [|b block more blocks [gs Al] Right]; subst.
  destruct Al as (_ & Ph & Body & Code & _ & _ & Groups).
  rewrite Code in I. destruct (split _ _ _ (intervals_cover gs Groups) I) as (pre & xs & post & Chunks & Pick & Names).
  exists b,pre,xs,(post ++ prepared_insts (residual b gs)). split; [rewrite Src; apply in_or_app; right; now left|].
  split; [rewrite Body; unfold prepared_insts in *; rewrite flat_map_app,Chunks, !app_assoc; reflexivity|].
  split; [exact Pick|]. intros d rest D Sub. pose proof (valid_function_temps _ _ V M) as Unique.
  change (NoDup (map fst (map (fun p => (snd p,fst p)) (body_params f) ++ flat_map SelectFusedChecks.original (fn_blocks f)))) in Unique.
  rewrite Src,flat_map_app in Unique. cbn [flat_map] in Unique. unfold SelectFusedChecks.original at 2 in Unique.
  rewrite Ph,Body,flat_map_app,!map_app,SelectFusedChecks.phis,map_map in Unique.
  change (map fst (flat_map inst_temp_defs (flat_map source gs))) with (SelectFusedChecks.names (flat_map source gs)) in Unique.
  rewrite <- SelectFusedChecks.prepared_names,Chunks in Unique.
  unfold SelectFusedChecks.names in Unique,D,Names. rewrite !flat_map_app,!map_app,D,<- !app_assoc in Unique.
  cbn [app] in Unique. repeat rewrite app_assoc in Unique. apply NoDup_remove_2 in Unique.
  rewrite Eq. change (~ In d (map snd (body_params f) ++ flat_map SelectFusedChecks.written (before ++ eb :: after))).
  rewrite flat_map_app. cbn [flat_map]. unfold SelectFusedChecks.written at 2. unfold after_defs. rewrite Code.
  pose proof (SelectFusedChecks.other_blocks _ _ _ Left d). pose proof (SelectFusedChecks.other_blocks _ _ _ Right d).
  specialize (Names d). specialize (Sub d). cbn [fst] in Unique.
  repeat rewrite in_app_iff in Unique. rewrite !in_app_iff in Names. repeat rewrite in_app_iff. tauto.
Qed.

(** ## The original check

    Preparation can widen a scheduled check and turn a renewal into
    a full check. The first access still fits. The validator consumes
    it together with the check, before the compiler removes locations. *)
Lemma guard md classes i q p side n r al old :
  prepared_check i = prepared_guard q (Tmp p) side n r al old -> valid_inst md classes i = true ->
  valid_use classes P (Tmp p) = true /\ checked_inst i = true /\ pass_special i = true /\
  check_fact i = Some (mkFact q (Tmp p) 0 n r al) /\
  exists own, own <= n /\ access_fact i = Some (mkFact q (Tmp p) 0 own r al).
Proof.
  intros Eq V. assert (Span : exists own, own <= n /\ access_fact i = Some (mkFact q (Tmp p) 0 own r al)).
  { destruct side; [|exact (Amd64EmitExpand.expanded_range _ _ _ _ _ _ _ _ _ V Eq)].
    destruct (Amd64FullCheck.prepared_cases i) as [Same|(d & lo & hi & s & a & args & Full & _)];
      [rewrite Same in Eq; subst i; exists n; split; [lia|reflexivity]|rewrite Full in Eq; discriminate]. }
  rewrite <- Amd64FullCheck.prepared_fact,Eq. destruct side; cbn [prepared_guard] in Eq |- *;
    destruct (Amd64FullCheck.prepared_cases i) as [Same|(d & lo & hi & s & a & args & Full & Kind)];
    [rewrite Same in Eq; subst i|rewrite Full in Eq; discriminate|rewrite Same in Eq; subst i|
      rewrite Full in Eq; injection Eq; intros; subst; inversion Kind; subst].
  all: cbn [valid_inst op_arg_classes combine forallb fst snd] in V; repeat rewrite andb_true_iff in V;
    split; [tauto|repeat split; exact Span].
Qed.

(** The validator checks alignment against the raw operation. The
    emitter can widen the byte range but preserves that alignment. *)
Lemma coverage md f b pre q p side n r al old raw post x need :
  valid md = Some true -> In (IFunc f) md -> In b (fn_blocks f) ->
  prepared_insts (b_insts b) = pre ++ prepared_guard q (Tmp p) side n r al old :: raw :: post ->
  Validate.raw_access raw = Some (q,x,0,need) ->
  valid_use (temp_defs f) P (Tmp p) = true /\ fst (access_size_align x) <= n /\ rights_allow r need = true /\
  al mod snd (access_size_align x) = 0.
Proof.
  intros V M B Eq Access. destruct (prepared_split _ _ _ Eq) as (before & rest & Body & _ & Tail).
  destruct (split_locations rest) as (locs & [|i rest'] & -> & Empty & Head);
    unfold prepared_insts in Tail,Empty; rewrite flat_map_app,Empty in Tail; [discriminate|].
  assert (One : prepared_insts (i :: rest') = prepared_check i :: prepared_insts rest')
    by (destruct i; try contradiction; reflexivity).
  change (prepared_insts (i::rest') = prepared_guard q (Tmp p) side n r al old :: raw :: post) in Tail.
  rewrite One in Tail. injection Tail as Check Next.
  assert (Here : In i (b_insts b)) by (rewrite Body; apply in_or_app; right; apply in_or_app; right; now left).
  destruct (guard _ _ _ _ _ _ _ _ _ _ Check (validated_inst _ _ _ _ V M B Here))
    as (Ptr & Checked & Special & Fact & own & Bound & A). split; [exact Ptr|].
  assert (Valid : checked_module md).
  { split; [exact V|]. apply existsb_exists. exists (IFunc f). split; [exact M|].
    apply existsb_exists. exists b. split; [exact B|]. apply orb_true_iff. left. apply existsb_exists. now exists i. }
  assert (At : skipn (length (before ++ locs)) (b_insts b) = i :: rest').
  { rewrite Body,app_assoc,skipn_app,Nat.sub_diag,skipn_all. reflexivity. }
  assert (Step : exists live out, checked_inst_rest (fn_src md f) i rest' live = Some out).
  { pose proof (Amd64ReuseCursor.position_step _ _ _ _ _ _ Valid M B At) as Scan.
    inversion Scan; subst; try solve [eauto].
    match goal with H : checked_inst_rest _ _ (i :: rest') _ = _ |- _ =>
      pose proof (Amd64ReusePosition.checked_width _ _ _ _ _ _ H) as Width end.
    destruct (pass_special test); [destruct Width as (a & Eq' & No); congruence|].
    apply (f_equal (@length _)) in Width. cbn in Width. lia. }
  destruct Step as (live & [tail after] & Step).
  destruct (checked_inst_rest_check _ _ _ _ _ _ _ _ Fact A Step) as (a & -> & Use & _).
  change (proof_use a q 0 own r al = true) in Use.
  assert (Same : a = raw).
  { assert (E : prepared_check a = raw) by (destruct a; try discriminate Use; now injection Next).
    destruct (Amd64FullCheck.prepared_cases a) as [Same|(d & lo & hi & s & align & args & Full & _)];
      [congruence|rewrite <- E,Full in Access; discriminate]. }
  subst a. assert (Cover : covered_access raw q 0 own r al = true).
  { destruct raw; try discriminate Access; now apply andb_true_iff in Use as [U _]. }
  unfold covered_access in Cover. rewrite Access in Cover. destruct (access_size_align x) as [size align].
  rewrite !andb_true_iff,!Z.leb_le,!Z.eqb_eq in Cover. cbn [fst snd]. intuition lia.
Qed.

Lemma span md f b pre q p side n r al old raw post x need :
  valid md = Some true -> In (IFunc f) md -> In b (fn_blocks f) ->
  prepared_insts (b_insts b) = pre ++ prepared_guard q (Tmp p) side n r al old :: raw :: post ->
  Validate.raw_access raw = Some (q,x,0,need) ->
  valid_use (temp_defs f) P (Tmp p) = true /\ fst (access_size_align x) <= n /\ rights_allow r need = true.
Proof.
  intros V M B Eq Access. destruct (coverage _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ V M B Eq Access)
    as (Use & Size & Permit & _). now repeat split.
Qed.
