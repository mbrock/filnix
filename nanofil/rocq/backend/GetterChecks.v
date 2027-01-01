(** The check passes can remove a check, change its proof or insert
    a guard. None of these edits changes which symbols a function
    copies. We record the names in order, including repeated copies. *)
From Stdlib Require Import List Bool.
From Nanofil Require Import Term Syntax.
From Backend Require Import Checks CheckReuse CheckRenew CheckGuard CheckHoist Schedule HalfCheck.
From Backend Require CheckReuseProof CheckRenewProof CheckGuardProof CheckHoistProof ScheduleProof HalfCheckProof.
Import ListNotations.

Definition copy i := match i with Let _ P Copy [Global n] => [n] | _ => [] end.
Definition reads b := flat_map copy (b_insts b).
Definition body f := (fn_name f, flat_map reads (fn_blocks f)).
Definition symbols it := match it with
  | IFunc f => body f
  | IAlias n _ _ | IData n _ _ _ | IOutside n _ => (n,[])
  end.

Lemma pairs {X} (R : X -> X -> Prop) (test : X -> list name) xs ys :
  (forall x y, R x y -> test y = test x) -> Forall2 R xs ys -> flat_map test ys = flat_map test xs.
Proof. intros Step Rel. induction Rel; [reflexivity|]. cbn. now rewrite (Step _ _ H),IHRel. Qed.

Lemma paired R f g : (forall i t, R i t -> copy t = copy i) ->
  ScheduleProof.paired_func R f g -> body g = body f.
Proof.
  intros Step (N & _ & _ & _ & B). unfold body. rewrite N. f_equal.
  refine (pairs _ _ _ _ _ B). intros b c (_ & _ & _ & I). exact (pairs _ _ _ _ Step I).
Qed.

Lemma reuse md mode f : body (reuse_checks_func md mode f) = body f.
Proof.
  destruct (CheckReuseProof.function_layout md mode f) as (N & _ & _ & _ & B).
  unfold body. rewrite N. f_equal. refine (pairs _ _ _ _ _ B).
  intros b c (_ & _ & _ & m & once & rep & info & st & fs & Scan).
  refine (CheckReuseProof.scan_flat_map _ _ _ _ _ _ _ _ copy Scan _).
  intros fa acc q d A. destruct (CheckReuseProof.reusable_shapes _ _ _ A) as
    [(dst & cls & t & off & ->)|[(dst & off & eff & ->)|(w & off & v & ->)]];
    try reflexivity; destruct cls; reflexivity.
Qed.

Lemma renewal i t : CheckRenewProof.shape i t -> copy t = copy i.
Proof. intros [->|(q & h & lo & hi & r & al & a & p & -> & ->)]; [reflexivity|destruct a; reflexivity]. Qed.

Lemma renew dist f : body (renew_checks_func dist f) = body f.
Proof. exact (paired _ _ _ renewal (CheckRenewProof.func_shape dist f)). Qed.

Lemma half f : body (half_checks_func f) = body f.
Proof.
  pose proof (HalfCheckProof.half_checks_refines [IFunc f]) as H. inversion H as [|x y xs ys E]; subst.
  refine (paired half_refines_inst _ _ _ E). intros i t [->|(? & ? & ? & ? & ? & ? & ? & ? & -> & ->)]; reflexivity.
Qed.

Lemma guard f : body (guard_checks_func f) = body f.
Proof.
  destruct (CheckGuardProof.function_plan f) as [->|(d & sites & gs & _ & _ & _ & _ & ->)]; [reflexivity|].
  unfold body. f_equal. refine (CheckGuardProof.observe_function f sites gs copy copy _ _).
  - intros i t _ [->|(? & ? & ? & ? & ? & ? & ? & -> & ->)]; reflexivity.
  - reflexivity.
Qed.

Lemma hoist f : body (hoist_checks_func f) = body f.
Proof.
  destruct (CheckHoistProof.function_plan f) as [->|(d & sites & gs & _ & _ & _ & _ & ->)]; [reflexivity|].
  unfold body. f_equal. refine (CheckHoistProof.observe_function f sites gs copy copy _ _).
  - intros i t _ [->|(? & ? & ? & ? & ? & ? & ? & -> & ->)]; reflexivity.
  - reflexivity.
Qed.

(** The scheduler may restore an earlier check after it tries to
    renew it. The old and new instructions agree on copies either way. *)
Lemma restore bad fuel moved bs cs : Forall2 (ScheduleProof.paired_block CheckRenewProof.shape) bs cs ->
  flat_map reads (repointed_or_restored_blocks bad fuel moved bs cs) = flat_map reads bs.
Proof.
  intro Rel. induction Rel as [|b c bs cs (_ & _ & _ & I) _ IH]; [reflexivity|].
  cbn [repointed_or_restored_blocks flat_map]. rewrite IH. f_equal. unfold reads. cbn [b_insts].
  induction I as [|i t xs ys H _ Step]; [reflexivity|].
  change (copy (ScheduleProof.restored_point bad fuel moved i t) ++
    flat_map copy (repointed_or_restored_insts bad fuel moved xs ys) = copy i ++ flat_map copy xs).
  rewrite Step. destruct (ScheduleProof.restored_choice bad fuel moved i t) as [-> | ->]; [reflexivity|].
  rewrite <- (renewal _ _ H). destruct t; try reflexivity. destruct k; try reflexivity.
  destruct o; try reflexivity. destruct args as [|[] [|? [|]]]; reflexivity.
Qed.

Lemma schedule f : body (schedule_checks_func f) = body f.
Proof.
  transitivity (body (widened_func f)).
  - unfold schedule_checks_func. set (g := widened_func f).
    destruct (CheckRenewProof.func_shape RNAny g) as (N & _ & _ & _ & B).
    unfold repointed_func. destruct (moved_pairs_blocks _ _); [apply renew|].
    unfold body. cbn [fn_name fn_blocks]. rewrite <- N. f_equal. now apply restore.
  - refine (paired _ _ _ _ (ScheduleProof.widened_layout f)).
    intros i t [->|(? & ? & ? & ? & ? & ? & ? & -> & -> & _)]; reflexivity.
Qed.

Theorem checks mode md : map symbols (checks_module mode md) = map symbols md.
Proof.
  destruct mode; unfold checks_module,combined_module,forwarded_module,renewed_module,reused_module,
    half_checks_module,renew_checks_module,reuse_checks_module,guard_checks_module,hoist_checks_module,
    schedule_checks_module; repeat rewrite map_map; apply map_ext; intros [f| | |]; try reflexivity.
  all: cbn [symbols half_checks_item renew_checks_item reuse_checks_item guard_checks_item hoist_checks_item
    schedule_checks_item]; now rewrite ?half,?schedule,?guard,?hoist,?renew,?reuse.
Qed.
