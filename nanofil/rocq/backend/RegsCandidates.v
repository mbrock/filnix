(** The allocator ranks temporaries and limits how
    many it will try to place in registers. We prove
    that every temporary it assigns belongs to the
    selected set and has an eligible class. The proof
    works for every weight map and every cutoff. *)

From Stdlib Require Import List Bool ZArith Lia Sorting.Permutation.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Order Plan Regs RegsProof RegsGenKill RegsColorSafe.
From Backend Require CheckRenewProof.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition natural_keys (cm : ZMap.t class) :=
  forall z k, ZMap.find z cm = Some k -> (0 <= z)%Z.

Definition eligible (cm : ZMap.t class) t :=
  exists k, zmap_find_nat t cm = Some k /\ eligible_class k = true.

Lemma weighted_from entries va wm acc x :
  In x (collect_eligible_weighted entries va wm acc) ->
  In x acc \/
  exists z k, In (z,k) entries /\ eligible_class k = true /\ snd x = Z.to_nat z.
Proof.
  revert acc. induction entries as [|[key cl] entries IH]; intro acc.
  - intro Here. now left.
  - assert (Later : forall prefix,
      (forall y, In y prefix -> In y acc \/ (eligible_class cl = true /\ snd y = Z.to_nat key)) ->
      In x (collect_eligible_weighted entries va wm prefix) ->
      In x acc \/ exists z k, In (z,k) ((key,cl) :: entries) /\
        eligible_class k = true /\ snd x = Z.to_nat z).
    { intros prefix Start Member. destruct (IH _ Member) as [First|(z & k & InTail & Ok & Eq)].
      - destruct (Start _ First) as [Old|New]; [now left|].
        right. exists key,cl. split; [now left|exact New].
      - right. exists z,k. split; [now right|auto]. }
    cbn [collect_eligible_weighted]. destruct (eligible_class cl && _) eqn:Test.
    + apply andb_true_iff in Test as [Good _].
      destruct (Z.gtb _ 0); apply Later.
      * intros y [<-|Old]; [right; now split|now left].
      * intros y Old. now left.
    + apply Later. intros y Old. now left.
Qed.

Definition weighted cm va wm :=
  msort weighted_tid_cmp (collect_eligible_weighted (ZMap.elements cm) va wm []).

Lemma weighted_eligible cm va wm x :
  natural_keys cm -> In x (weighted cm va wm) -> eligible cm (snd x).
Proof.
  intros Keys Here. unfold weighted in Here.
  apply (Permutation_in _ (CheckRenewProof.msort_perm _ _)) in Here.
  destruct (weighted_from _ _ _ _ _ Here) as [[]|(z & k & Source & Class & Number)].
  apply zmap_find_in_elements in Source. exists k. split; [|exact Class].
  unfold zmap_find_nat. rewrite Number, Z2Nat.id by (exact (Keys _ _ Source)). exact Source.
Qed.

(** ## The selected list and its map

    The allocator visits candidates in list order.
    Its interval builder uses a map to restrict liveness
    to those candidates. They stay in step as each
    candidate is added. *)

Definition pool cm va wm cap :=
  take_candidates_acc cap (weighted cm va wm) (ZMap.empty unit) [].

Lemma keep_after km i t :
  kept (Some (zmap_add_nat i tt km)) t <-> t = i \/ kept (Some km) t.
Proof.
  unfold kept, keep_pred, zmap_find_nat, zmap_add_nat.
  destruct (Nat.eq_dec t i) as [->|Other].
  - rewrite ZF.add_eq_o by reflexivity. tauto.
  - rewrite ZF.add_neq_o by lia. tauto.
Qed.

Definition valid_candidates cm km cands :=
  forall t, In t cands -> kept (Some km) t /\ eligible cm t.

Lemma candidate_list cm xs cap km acc :
  (forall x, In x xs -> eligible cm (snd x)) ->
  valid_candidates cm km acc ->
  let '(chosen,ids) := take_candidates_acc cap xs km acc in
  valid_candidates cm chosen ids.
Proof.
  revert xs km acc.
  assert (Reverse : forall km acc, valid_candidates cm km acc -> valid_candidates cm km (rev' acc)).
  { intros km acc Good t Member. unfold rev' in Member. rewrite <- rev_alt, <- in_rev in Member.
    now apply Good. }
  induction cap as [|cap IH]; intros [|[weight i] xs] km acc All Start; try now apply Reverse.
  cbn [take_candidates_acc]. apply IH.
  - intros x Member. apply All. now right.
  - intros t Member. rewrite keep_after.
    destruct Member as [<-|Old].
    + split; [now left|]. exact (All (weight,i) (or_introl eq_refl)).
    + destruct (Start t Old). auto.
Qed.

Theorem pool_valid cm va wm cap km cands :
  natural_keys cm -> pool cm va wm cap = (km,cands) ->
  valid_candidates cm km cands.
Proof.
  intros Keys Result. unfold pool in Result.
  pose proof (candidate_list cm (weighted cm va wm) cap (ZMap.empty unit) []
    (fun x => weighted_eligible cm va wm x Keys) (fun _ H => False_rect _ H)) as Ok.
  now rewrite Result in Ok.
Qed.


(** ## The final map

    The validator checks the class of every assigned
    temporary. The interval proof also needs to know
    that the allocator considered each assigned value
    during its first liveness pass. *)

Definition in_assignment (rm : assignment) t := zmap_find_nat t rm <> None.

Lemma in_assignment_spec rm t : kept (Some (rm_dom_map rm)) t <-> in_assignment rm t.
Proof.
  unfold in_assignment. rewrite <- rm_dom_find. unfold kept, keep_pred.
  destruct (zmap_find_nat _ _) as [[]|]; intuition discriminate.
Qed.

Record selected cm keep (rm : assignment) : Prop := {
  checked_classes : classes_eligible (ZMap.elements rm) cm = true;
  among_candidates : forall t, in_assignment rm t -> kept keep t
}.

Lemma verify_classes cm (els : list (Z * hreg)) :
  (forall z h, In (z,h) els ->
    exists k, ZMap.find z cm = Some k /\ eligible_class k = true) ->
  classes_eligible els cm = true.
Proof.
  induction els as [|[z h] els IH]; intro All; [reflexivity|].
  destruct (All z h (or_introl eq_refl)) as (k & Class & Good).
  assert (Tail : classes_eligible els cm = true).
  { apply IH. intros key r Member. apply All with r. now right. }
  cbn [classes_eligible]. rewrite Class. now destruct k.
Qed.

Theorem selected_map cm km cands ivm calls polls partners :
  valid_candidates cm km cands ->
  selected cm (Some km) (chosen_registers cands ivm calls polls partners).
Proof.
  intro Pool. constructor.
  - apply verify_classes. intros z h Member. apply zmap_find_in_elements in Member.
    destruct (colored_candidate _ _ _ _ _ _ _ Member) as (t & -> & Here).
    exact (proj2 (Pool _ Here)).
  - intros t Assigned. unfold in_assignment, zmap_find_nat in Assigned.
    destruct (ZMap.find _ _) as [h|] eqn:Found; [|contradiction].
    destruct (colored_candidate _ _ _ _ _ _ _ Found) as (i & Eq & Here).
    apply Nat2Z.inj in Eq. subst i. exact (proj1 (Pool _ Here)).
Qed.
