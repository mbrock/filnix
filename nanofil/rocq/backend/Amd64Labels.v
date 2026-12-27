(** Two distinct block names in the IR can still cause a collision
    in assembly. For example, the block `.fail.8.0.8` in function
    `f` gets the label `.Lf..fail.8.0.8`. The backend gives the
    same label to the block that reports a failed aligned read of
    eight bytes.

    We check the symbolic labels of the emitted function. When each
    label has a single definition, a branch to a failure block must
    skip the remaining body of the function. *)

From Stdlib Require Import String ZArith List Bool.
From Nanofil Require Import Term Syntax Maps Values Memory.
From Backend Require Import Asm Plan Layout EmitInst Emit Amd64Memory
  Amd64Frame Amd64Layout Amd64Flight Amd64Checks Amd64Access Amd64Flow
  Amd64Failure Amd64FailAccess.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Checking all symbolic labels

    The execution model resolves jumps by the spelling of the
    symbolic label. We use a [[name-map|name map]] to collect those
    spellings in one walk over the lines, ignoring numeric labels
    just as [seek] does. *)

Fixpoint fresh_labels (seen : nmap unit) (xs : list line) : bool :=
  match xs with
  | [] => true
  | Label (LSym x) :: rest =>
      negb (nm_mem (TAtom x) seen) && fresh_labels (nm_add (TAtom x) tt seen) rest
  | _ :: rest => fresh_labels seen rest
  end.

Definition unique_labels (xs : list line) := fresh_labels nm_empty xs.

(** The specification lists every symbolic definition, including
    repeats, in the order in which the assembler sees them. *)
Fixpoint symbolic_labels (xs : list line) : list string :=
  match xs with
  | [] => []
  | Label (LSym x) :: rest => x :: symbolic_labels rest
  | _ :: rest => symbolic_labels rest
  end.

(** Starting from a nonempty map additionally rules out collisions
    with definitions that preceded the current suffix. *)
Local Lemma fresh_labels_spec seen xs :
  fresh_labels seen xs = true <->
  NoDup (symbolic_labels xs) /\
  forall name, In name (symbolic_labels xs) -> nm_mem (TAtom name) seen = false.
Proof.
  revert seen. induction xs as [|l xs IH]; intro seen.
  - cbn [fresh_labels symbolic_labels]. split; [intros _; split|intros _]; auto.
    constructor. intros name H. contradiction.
  - destruct l as [[|x]| | |]; try apply IH.
    cbn [fresh_labels symbolic_labels].
    rewrite andb_true_iff, negb_true_iff, IH, NoDup_cons_iff.
    split.
    + intros [X [N H]]. split.
      * split; [|exact N]. intro Present. specialize (H x Present).
        rewrite nm_mem_add, term_eqb_refl in H. discriminate.
      * intros y [<-|Y]; [exact X|]. specialize (H y Y).
        rewrite nm_mem_add, orb_false_iff in H. exact (proj2 H).
    + intros [[Absent N] H]. split; [apply H; now left|].
      split; [exact N|]. intros y Y. rewrite nm_mem_add, orb_false_iff.
      split; [|apply H; now right].
      change (String.eqb y x = false). apply String.eqb_neq. congruence.
Qed.

(** The test accepts exactly the outputs in which no two symbolic
    labels have the same spelling. *)
Theorem unique_labels_spec xs :
  unique_labels xs = true <-> NoDup (symbolic_labels xs).
Proof.
  unfold unique_labels. rewrite fresh_labels_spec.
  split; [apply proj1|]. intro H. split; [exact H|].
  intros name _. unfold nm_mem. now rewrite nm_find_empty.
Qed.

Lemma symbolic_labels_app xs ys :
  symbolic_labels (xs ++ ys) = symbolic_labels xs ++ symbolic_labels ys.
Proof.
  induction xs as [|l xs IH]; [reflexivity|].
  destruct l as [[]| | |]; cbn [app symbolic_labels]; now rewrite IH.
Qed.

(** A jump skips all of a segment exactly when that segment has no
    definition of the target. *)
Lemma avoids_labels dst xs :
  avoids dst xs = true <-> ~ In dst (symbolic_labels xs).
Proof.
  unfold avoids. induction xs as [|l xs IH]; [cbn; tauto|].
  destruct l as [[|x]| | |]; try exact IH.
  cbn [symbolic_labels forallb In].
  rewrite andb_true_iff, negb_true_iff, String.eqb_neq, IH. tauto.
Qed.

(** A target defined in the suffix cannot occur in the prefix.
    This argument applies to the register allocator's output too. *)
Theorem unique_target dst pre post :
  unique_labels (pre ++ post) = true ->
  In dst (symbolic_labels post) -> avoids dst pre = true.
Proof.
  rewrite unique_labels_spec, symbolic_labels_app, avoids_labels.
  intros Unique Present. apply in_split in Present as [xs [ys Eq]].
  rewrite Eq, app_assoc in Unique.
  apply NoDup_remove_2 in Unique. intro H. apply Unique.
  apply in_or_app. left. apply in_or_app. now left.
Qed.

(** ## Certifying a failed check

    The backend emits the failure label for every check kind in
    the plan. Uniqueness of the labels in the emitted function
    discharges the condition on the code between the check and
    its failure block. *)

Lemma failure_label_present cx k ks :
  In k ks ->
  In (check_fail_label cx k) (symbolic_labels (flat_map (check_fail_block cx) ks)).
Proof.
  intro H. apply in_split in H as [left [right ->]].
  rewrite flat_map_app, symbolic_labels_app. apply in_or_app. right.
  cbn [flat_map]. rewrite symbolic_labels_app. apply in_or_app. left. now left.
Qed.

(** The certificate applies to the actual emitted lines. A single
    successful test justifies the jump from any instruction in the
    plan, regardless of its position in the function. *)
Theorem certified_failure rt hs f b before next pre rest s m p a base c side z
    rights al why ac origin :
  let cx := plan_ctx f in
  let i := Z.of_nat (List.length pre) in
  let n := Z.of_nat (size_bytes z) in
  let k := mkKind n (rights_write rights) al in
  let pi := PInst (FFused (aligned_check side n rights al) ac) in
  let gap := failure_gap cx b i rest next (pl_return f) in
  pl_blocks f = before ++ b :: next -> pb_insts b = pre ++ pi :: rest ->
  supported_check n al -> access_place ac = AtValue (Tmp p) ->
  locals_sized f -> frame_encodable cx -> frame_placed cx s ->
  pointer_slot cx s p a base -> heap_operand cx s m a n base c side ->
  access_res m a c n rights al = Some (RTrap why) ->
  unique_labels (function_lines f) = true -> failure_origin rt cx k origin ->
  exists start tail call,
    let code := inst_lines cx (pb_label b) i pi ++ gap ++
      flat_map (check_fail_block cx) (access_check_kinds (pl_blocks f)) ++ tail in
    function_lines f = start ++ code /\
    reaches_reporter rt hs code None s call /\ reporter_args s call a base origin.
Proof.
  intros cx i n k pi gap Blocks Inst N Place Locals E F Ptr Obj Trap Unique Link.
  apply (planned_failure rt hs f b before next pre rest s m p a base c side z rights al why
           ac origin Blocks Inst N Place (plan_slots_laid_out f Locals) E F Ptr Obj Trap);
    [|exact Link].
  destruct (emitted_suffix _ _ _ _ _ _ _ Blocks Inst) as [start [tail Code]].
  rewrite Code, unique_labels_spec, !symbolic_labels_app in Unique.
  apply NoDup_app_remove_l in Unique. apply NoDup_app_remove_l in Unique.
  eapply unique_target with
    (post := flat_map (check_fail_block cx) (access_check_kinds (pl_blocks f)) ++ tail).
  - rewrite unique_labels_spec, !symbolic_labels_app. exact Unique.
  - rewrite symbolic_labels_app. apply in_or_app. left. apply failure_label_present.
    apply (check_kind_present _ b pi).
    + rewrite Blocks. apply in_or_app. right. now left.
    + rewrite Inst. apply in_or_app. right. now left.
    + unfold pi. destruct side; reflexivity.
Qed.
