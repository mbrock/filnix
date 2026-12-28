(** A [[half_check|half check]] omits one comparison.
    It names an earlier check whose range justifies
    that omission. We recover the range at the site
    that needs it, even when the ordinary list of
    live permissions has lost the original check. *)

From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg Validate Evidence Walk Sites Single.
From Nanofil Require Renew.
From Backend Require Import Amd64EmitHistory.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Remembering earlier checks

    We collect just the checks from the instruction
    history. The compiler can skip looking up the
    dominators when the function has no half checks. *)

Definition is_half i :=
  match i with Let _ A (HalfCheck _ _ _ _ _) _ => true | _ => false end.

Definition uses_halves f :=
  existsb (fun b => existsb is_half (b_insts b)) (fn_blocks f).

Definition recorded ins :=
  flat_map (fun i => match check_fact i with Some fa => [fa] | None => [] end) ins.

Definition inherited f :=
  if uses_halves f then
    let doms := fn_doms f in
    fun l => recorded (earlier_instructions doms (fn_blocks f) l)
  else fun _ => [].

Definition history_at f l pre := inherited f l ++ recorded pre.

Lemma recorded_spec ins fa :
  In fa (recorded ins) <-> exists i, In i ins /\ check_fact i = Some fa.
Proof.
  unfold recorded. rewrite in_flat_map. split.
  - intros (i & At & Here). destruct (check_fact i) eqn:Fact; [|contradiction].
    destruct Here as [<-|[]]. now exists i.
  - intros (i & At & Fact). exists i. split; [exact At|rewrite Fact; now left].
Qed.

Lemma history_start f l : history_at f l [] = inherited f l.
Proof. unfold history_at. now rewrite app_nil_r. Qed.

Lemma history_same f l pre i :
  check_fact i = None -> history_at f l (pre ++ [i]) = history_at f l pre.
Proof.
  intro Plain. unfold history_at, recorded.
  rewrite flat_map_app. cbn [flat_map]. now rewrite Plain, app_nil_r.
Qed.

Lemma history_next f l pre i j fa :
  check_fact i = Some fa -> check_fact j = None ->
  history_at f l (pre ++ [i;j]) = history_at f l pre ++ [fa].
Proof.
  intros Fact Plain. unfold history_at, recorded.
  rewrite flat_map_app, <- app_assoc. cbn [flat_map]. now rewrite Fact, Plain.
Qed.

Lemma inherited_entry md f e bs :
  valid md = Some true -> In (IFunc f) md -> fn_blocks f = e :: bs ->
  inherited f (b_label e) = [].
Proof.
  intros Valid Fn First. unfold inherited. destruct (uses_halves f); [|reflexivity].
  change (recorded (previous f (b_label e)) = []).
  now rewrite (previous_entry _ _ _ _ Valid Fn First).
Qed.

Lemma inherited_edge md f b t :
  valid md = Some true -> In (IFunc f) md -> In b (fn_blocks f) ->
  In t (jump_targets (b_jump b)) ->
  incl (inherited f (edge_label t)) (history_at f (b_label b) (b_insts b)).
Proof.
  intros Valid Fn Member Target fa Here. unfold history_at, inherited in *.
  destruct (uses_halves f); [|contradiction].
  unfold recorded. rewrite <- flat_map_app. apply recorded_spec in Here as (i & At & Fact).
  apply recorded_spec. exists i. split; [|exact Fact].
  exact (previous_edge _ _ _ _ Valid Fn Member Target i At).
Qed.


(** ## The omitted comparison

    Validation checks the signed displacement from
    the earlier pointer and the bound it supplies.
    We retain this exact displacement. A later proof
    can then relate the two native addresses. *)

Definition half_site q side lo hi r al earlier p :=
  Let q A (HalfCheck side lo hi r al) [Tmp earlier; p].

Lemma half_enabled f b pre rest q side lo hi r al earlier p :
  In b (fn_blocks f) -> b_insts b = pre ++ half_site q side lo hi r al earlier p :: rest ->
  uses_halves f = true.
Proof.
  intros Member Body. apply existsb_exists. exists b. split; [exact Member|].
  apply existsb_exists. exists (half_site q side lo hi r al earlier p).
  split; [rewrite Body; apply in_or_app; right; now left|reflexivity].
Qed.

Theorem half_history md f b pre rest q side lo hi r al earlier p live tail after :
  valid md = Some true -> In (IFunc f) md -> In b (fn_blocks f) ->
  b_insts b = pre ++ half_site q side lo hi r al earlier p :: rest ->
  checked_inst_rest (fn_src md f) (half_site q side lo hi r al earlier p) rest live =
    Some (tail,after) ->
  exists fa d, In fa (history_at f (b_label b) pre) /\
    f_q fa = earlier /\
    pointer_distance (s_once (fn_src md f)) p (f_p fa) = Some d /\
    half_known side lo hi d (f_lo fa) (f_hi fa) = true.
Proof.
  intros Valid Fn Member Body Step.
  unfold half_site, checked_inst_rest in Step. cbn beta iota zeta in Step.
  destruct (lookup earlier (s_renews (fn_src md f)))
    as [[[[p1 low] high] align]|] eqn:Source; [|discriminate].
  destruct (pointer_distance (s_once (fn_src md f)) p (Tmp p1))
    as [d|] eqn:Distance; [|discriminate].
  destruct (half_known side lo hi d low high) eqn:Known; [|discriminate].
  destruct (Renew.renew_source_def _ _ _ _ _ _ _ Source) as (i & right & Once & Fact & _).
  exists (mkFact earlier (Tmp p1) low high right align),d. split.
  - unfold history_at, inherited. rewrite (half_enabled _ _ _ _ _ _ _ _ _ _ _ _ Member Body).
    unfold recorded. rewrite <- flat_map_app. apply recorded_spec.
    exists i. split; [|exact Fact].
    refine (single_history _ _ _ _ _ _ _ _ Valid Fn Member Body _ Once). now left.
  - split; [reflexivity|]. exact (conj Distance Known).
Qed.
