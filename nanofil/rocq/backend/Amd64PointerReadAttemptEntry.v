(** The [[aux|shadow array]] lookup can jump over parts of
    its own code. We check that no outside branch or entry
    label leads into the middle of the lookup. Then each
    arrival at a read has a corresponding entry into this
    particular execution of the load.

    The first possible destination of a jump lies after all
    the metadata reads. An attempt to read metadata therefore
    needs no hypothesis about incoming branches. *)

From Stdlib Require Import String List ZArith Bool Lia.
From Nanofil Require Import Term Syntax.
From Backend Require Import Asm Plan Layout EmitInst Amd64Machine Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64LoopPredecessor Amd64LoopGuard Amd64LoopAttempt
  Amd64LoopPointerEntry Amd64LoopPointerPath Amd64LoopPointerLoad
  Amd64PointerReadAttemptState Amd64PointerReadAttemptStep.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The two local labels

    The lookup ends at the instruction that reads the address
    through [%rax]. The processor can enter after a label only
    at the instruction that clears a missing lower bound or
    at the address read itself. *)

Definition read_region cx b index :=
  shadow_prefix cx b index ++ [read_instruction AddressPart].

Lemma region_line code first cx b index j l :
  placed_at code first (read_region cx b index) ->
  j < 16 -> nth_error code (first+j) = Some l ->
  nth_error (read_region cx b index) j = Some l.
Proof.
  intros Here Range Line.
  destruct (nth_error (read_region cx b index) j) as [m|] eqn:At.
  - now rewrite (Here j m At) in Line.
  - apply nth_error_None in At. change (16 <= j) in At. lia.
Qed.

Lemma region_target code first cx b index name pc :
  placed_at code first (read_region cx b index) ->
  label_pc code name = Some pc -> first < pc < first+16 ->
  (name = local_label cx b index "nolower" /\ pc = first+13) \/
  (name = local_label cx b index "have" /\ pc = first+15).
Proof.
  intros Here Label Range. destruct (label_pc_source _ _ _ Label) as (pos & -> & Line).
  assert (Eq : pos = first + (pos-first)) by lia.
  rewrite Eq in Line.
  pose proof (region_line _ _ _ _ _ (pos-first) _ Here ltac:(lia) Line) as At.
  remember (pos-first) as j. clear Line Label.
  unfold read_region, shadow_prefix, pointer_load_effect, aux_of_lower in At.
  cbn [app] in At.
  repeat match type of At with
  | nth_error (_ :: _) ?k = _ =>
      destruct k as [|k]; [first [discriminate At|injection At as <-]|cbn [nth_error] in At]
  end.
  all: first [left; split; [reflexivity|lia]|right; split; [reflexivity|lia]|lia].
Qed.

(** The check over the whole function looks at branch targets
    as well as definitions. Distinct label definitions do not
    rule out an outside branch to an internal label. *)
Definition private_read_labels code entry first cx b index :=
  forall name,
    name = local_label cx b index "nolower" \/ name = local_label cx b index "have" ->
    entry <> name /\
    forall pc l, nth_error code pc = Some l -> branch_target l = Some name ->
      first <= pc < first + 16.

Local Lemma all_edges code lo hi src lines :
  (forall j l name, nth_error lines j = Some l -> branch_target l = Some name ->
     enters_inside code lo hi name = true -> lo <= src + j < hi) ->
  check_edges code lo hi src lines = true.
Proof.
  revert src. induction lines as [|l lines IH]; intros src All; [reflexivity|].
  cbn [check_edges]. apply andb_true_iff. split.
  - destruct (branch_target l) as [name|] eqn:Target; [|reflexivity].
    destruct (enters_inside code lo hi name) eqn:Inside.
    + specialize (All 0 l name eq_refl Target Inside).
      rewrite orb_false_r, andb_true_iff, Nat.leb_le, Nat.ltb_lt. lia.
    + apply orb_true_r.
  - apply IH. intros j op name Line Target Inside.
    specialize (All (S j) _ _ Line Target Inside). lia.
Qed.

Lemma enters_read code first cx b index name limit :
  placed_at code first (read_region cx b index) ->
  limit <= 16 -> enters_inside code first (first+limit) name = true ->
  13 < limit /\
  (name = local_label cx b index "nolower" \/ name = local_label cx b index "have").
Proof.
  intros Here Size Inside. unfold enters_inside in Inside.
  destruct (label_pc code name) as [pc|] eqn:Label; [|discriminate].
  unfold interior in Inside. rewrite andb_true_iff, !Nat.ltb_lt in Inside.
  destruct (region_target _ _ _ _ _ _ _ Here Label ltac:(lia))
    as [[-> Position]|[-> Position]]; split; [lia|auto|lia|auto].
Qed.

Theorem private_read_entry code entry first cx b index :
  placed_at code first (read_region cx b index) ->
  private_read_labels code entry first cx b index ->
  single_entry code entry first (first+16) = true.
Proof.
  intros Here Private.
  pose proof (Here 0 (read_instruction HeaderPart) eq_refl) as At.
  rewrite Nat.add_0_r in At. unfold single_entry. rewrite At.
  apply andb_true_iff. split.
  - apply negb_true_iff. destruct (enters_inside _ _ _ _) eqn:Inside; [|reflexivity].
    destruct (enters_read _ _ _ _ _ _ _ Here (le_n _) Inside) as [_ Name].
    exact (False_rect _ (proj1 (Private _ Name) eq_refl)).
  - apply all_edges. intros j l name Line Target Inside.
    destruct (enters_read _ _ _ _ _ _ _ Here (le_n _) Inside) as [_ Name].
    exact (proj2 (Private _ Name) _ _ Line Target).
Qed.

Lemma metadata_entry code entry first cx b index :
  placed_at code first (read_region cx b index) ->
  single_entry code entry first (first+11) = true.
Proof.
  intro Here. pose proof (Here 0 (read_instruction HeaderPart) eq_refl) as At.
  rewrite Nat.add_0_r in At. unfold single_entry. rewrite At.
  assert (No : forall name, enters_inside code first (first+11) name = false).
  { intro name. destruct (enters_inside _ _ _ _) eqn:Inside; [|reflexivity].
    destruct (enters_read _ _ _ _ _ _ 11 Here ltac:(lia) Inside) as [Size _]. lia. }
  apply andb_true_iff. split; [now rewrite No|].
  apply all_edges. intros j l name Line Target Inside. rewrite No in Inside. discriminate.
Qed.

(** ## Tracking a visit

    We start at an arbitrary arrival in the protected region.
    Each incoming step either starts inside the region or
    reaches its first line. An internal step that ends inside
    must precede the address read. *)

Local Lemma inside_read_step rt h code first cx b index limit i l v dst t j w :
  placed_at code first (read_region cx b index) ->
  limit <= 16 ->
  first <= i < first+limit -> first < j < first+limit ->
  nth_error code i = Some l ->
  procedure_step rt h l v = Some (Continue dst,t) ->
  next_pc code i dst = Some j ->
  load_input v = load_input w -> read_stage (i-first) w v ->
  load_input t = load_input w /\ read_stage (j-first) w t.
Proof.
  intros Here Size Before After Line Step Next Input Stage.
  assert (At : nth_error (read_region cx b index) (i-first) = Some l).
  { apply (region_line code first); [exact Here|lia|]. now replace (first+(i-first)) with i by lia. }
  assert (Early : i-first < 15).
  { destruct (Nat.lt_ge_cases (i-first) 15); [assumption|].
    replace (i-first) with 15 in At by lia. injection At as <-.
    destruct dst as [name|].
    - apply procedure_target in Step. discriminate.
    - injection Next as <-. lia. }
  unfold read_region in At. rewrite nth_error_app1 in At by exact Early.
  pose proof (lookup_keeps cx b index) as Same. rewrite Forall_forall in Same.
  split.
  - rewrite (Same _ (nth_error_In _ _ At) _ _ _ _ _ Step). exact Input.
  - eapply read_stage_step; [exact At|exact Step| |exact Input|exact Stage].
    destruct dst as [name|].
    + destruct (region_target _ _ _ _ _ name j Here Next ltac:(lia))
        as [[-> Eq]|[-> Eq]]; unfold read_successor; [left|right]; split; [reflexivity|lia|reflexivity|lia].
    + injection Next as <-. unfold read_successor. lia.
Qed.

Lemma read_arrival rt hs entry code s first cx b index limit n pc v :
  placed_at code first (read_region cx b index) ->
  limit <= 16 -> single_entry code entry first (first+limit) = true ->
  arrives rt hs entry code s n pc v -> first <= pc < first+limit ->
  exists k w, k <= n /\ arrives rt hs entry code s k first w /\
    load_input v = load_input w /\ read_stage (pc-first) w v.
Proof.
  intros Here Size Single Seen.
  pose proof (Here 0 (read_instruction HeaderPart) eq_refl) as At.
  rewrite Nat.add_0_r in At. unfold single_entry in Single. rewrite At in Single.
  apply andb_true_iff in Single as [Start Edges].
  apply negb_true_iff in Start. unfold enters_inside in Start.
  induction Seen as [pc Entry|n pc v name Prev IH LabelAt
    |n pc v op suffix args dst t next Prev IH Line Step Next]; intro Inside.
  - rewrite Entry in Start. unfold interior in Start.
    destruct (Nat.eq_dec first pc) as [->|Other].
    + exists 0,s. rewrite Nat.sub_diag. split; [lia|]. split; [now constructor|now split].
    + rewrite andb_false_iff, !Nat.ltb_ge in Start. lia.
  - destruct (Nat.eq_dec first (S pc)) as [->|Other].
    { exists n,v. rewrite Nat.sub_diag. split; [lia|]. split; [|now split].
      eapply ArriveLabel; eassumption. }
    destruct (IH ltac:(lia)) as (k & w & N & Init & Input & Stage).
    exists k,w. split; [exact N|]. split; [exact Init|].
    exact (inside_read_step rt (hs n pc) _ _ _ _ _ _ pc _ v None v (S pc) w
      Here Size ltac:(lia) ltac:(lia) LabelAt eq_refl eq_refl Input Stage).
  - destruct (Nat.eq_dec first next) as [->|Other].
    + exists (S n),t. rewrite Nat.sub_diag. split; [lia|]. split; [|now split].
      eapply ArriveNext; eassumption.
    + assert (After : first < next < first+limit) by lia.
      pose proof (interior_predecessor _ _ _ _ _ _ _ _ _ _ _ Edges Line Step Next After) as Before.
      destruct (IH Before) as (k & w & N & Init & Input & Stage).
      exists k,w. split; [lia|]. split; [exact Init|].
      exact (inside_read_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        Here Size Before After Line Step Next Input Stage).
Qed.
