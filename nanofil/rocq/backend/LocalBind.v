(** An instruction can bind a checked address as well as an ordinary
    pointer. Neither result may give the callee access to a local in
    an older frame. *)
From Stdlib Require Import List ZArith Bool Lia Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Ops Semantics Machine Validate Cfg Identity ExternalCalls ExternalMachine Steps Dominance Sites Walk Invariant Evidence Single.
From Backend Require Import LocatedAllocation LocatedSharedCaps LocatedLive LocatedCuts OpenIR LinkedIR LocatedMemory LocatedResult LocatedBindings InitialCaps SelectTerms SelectCrossEdge LocalNested LocalPush LocalPath. Require Backend.LinkedExact.
From Backend Require LinkedRows InitialStep SelectLocalFrame SelectRetained Marked BufferedOrigin SelectTyped.
Import ListNotations.
From Backend Require Import SelectLocalFrame.
Local Open Scope Z_scope.
From Backend Require Import LocalWrite.
(** A successful [[renew]] returns the original pointer. *)
Lemma renewed r p m q : renew_res r p m = Some (RVal (WPtr q)) -> p = q.
Proof. unfold renew_res. intro H. cases H; congruence. Qed.
(** An operation producing a checked address cannot invent the hidden identity. *)
Lemma address o m xs b p t : op_result_ok o A = true -> Forall (away b) xs ->
  op_res o A xs m = Some (OpRes (RVal (WPtr p)) t) -> apart b (ptr_cap p).
Proof.
  intros OK X E. destruct o; try discriminate OK;
    try solve [destruct k; discriminate OK]; try solve [destruct t0; discriminate OK];
    unfold op_res,op_res_int,checked_res,half_res in E; cases E; inversion E; subst.
  all: try match goal with H : renew_res _ _ _ = Some _ |- _ => apply renewed in H; subst end.
  all: apply Forall_forall with (x:=WPtr p) in X; [exact (X _ eq_refl)|simpl; auto].
Qed.
Section AtRow.
Context (b:oid) (ge:genv) (fr:frame) (m:Memory.mem) (r:region).
Hypothesis V : valid (ge_module ge) = Some true.
Hypothesis M : In (IFunc (fr_fn fr)) (ge_module ge).
Hypothesis K : r_kind r = Stack.
Hypothesis At : object_region b (m_regions m) = Some r.
Hypothesis No : ~ In (Some b) (map snd (fr_locals fr)).
Hypothesis S : sources_ok ge [] m.
Hypothesis Env : avoids b (fr_env fr).
(** The destination class tells us which exclusion argument to use. *)
Lemma bind d k o args e ls t : In (d,k) (temp_defs (fr_fn fr)) ->
  valid_inst (ge_module ge) (temp_defs (fr_fn fr)) (Let d k o args) = true ->
  inst_step ge fr m (Let d k o args) = Some (IContinue e ls t) ->
  Marked.safe_env LocalNested.clear (fr_fn fr) t e -> object_region b (m_regions t) = Some r ->
  protected b m t /\ avoids b e.
Proof.
  intros Def U E New Later.
  assert (SetX : forall x, e = put d x (fr_env fr) -> k <> A -> avoids b e).
  { intros x EqX NK n p L. subst e. rewrite lookup_put_name in L. destruct (name_eqb n d) eqn:Eq; [|exact (Env _ _ L)].
    apply name_eqb_true in Eq. subst n. destruct (New d p ltac:(rewrite lookup_put_name,name_eqb_refl; exact L)) as [Proof|Clean].
    - contradiction (NK (unique_class _ _ _ _ (valid_temp_names _ _ V M) Def Proof)).
    - exact (clean_away _ _ _ (WPtr p) Later K Clean p eq_refl). }
  destruct (special_let o) eqn:Special.
  - destruct o; try discriminate Special; unfold inst_step,bind_res,checked_res in E; cases E; inversion E; subst.
    all: split; [intros a _; now split|try solve [eapply SetX; [reflexivity|discriminate]]].
    all: apply put_away; [exact Env|]; intros pp HH; subst x0; destruct r1; try discriminate; injection Heqr2 as <-.
    all: match goal with L : lookup _ (fr_locals fr) = Some (Some _) |- _ =>
      destruct (lookup_some_in _ _ _ _ L) as (n & _ & I); split; intro Bad; try discriminate; injection Bad as ->; apply No; exact (in_map (@snd name (option oid)) _ _ I) end.
  - rewrite (inst_step_let _ _ _ _ _ _ _ Special) in E. destruct (op_arg_classes _ _) as [cs|] eqn:C; [|discriminate].
    pose proof (proj1 (let_checks _ _ _ _ _ _ _ U C)) as OK.
    cbv beta iota zeta in E. destruct (map2_option _ _ _) eqn:X; [|discriminate].
    destruct (op_res _ _ _ _) as [[[x| |] m1| |]|] eqn:Y; try discriminate. injection E as <- _ <-.
    pose proof (args_away _ _ _ _ _ _ _ Env S (ex_intro _ r (conj At K)) X) as All.
    split; [exact (op_write _ _ _ _ _ _ _ All Y)|]. destruct k; try solve [eapply SetX; [reflexivity|discriminate]].
    apply put_away; [exact Env|]. intros p ->. exact (address _ _ _ _ _ _ OK All Y).
Qed.
End AtRow.
