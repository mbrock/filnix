(** The register allocator can change the order of instructions and
    introduce new labels. We check the resulting assembly using the
    same test as the stack backend. We show that a branch to a
    failure block cannot land in the body of a function that passes
    this test. *)

From Stdlib Require Import String ZArith List Bool.
From Nanofil Require Import Term Syntax Maps.
From Nanofil Require Validate IRNotation.
From Backend Require Import Asm Plan Abi Layout EmitInst Emit Regs
  Amd64Flow Amd64Failure Amd64Labels.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The register allocator's output

    The register allocator can omit the usual frame link when the
    function cannot reach a safepoint. The failure block then links
    the frame itself. In both cases the label comes first. *)

Local Lemma allocated_label_present rc k ks :
  In k ks ->
  In (check_fail_label (rc_cx rc) k)
     (symbolic_labels (flat_map (rcheck_fail_block rc) ks)).
Proof.
  intro H. apply in_split in H as [left [right ->]].
  rewrite flat_map_app, symbolic_labels_app. apply in_or_app. right.
  cbn [flat_map]. rewrite symbolic_labels_app. apply in_or_app. left. now left.
Qed.

(** Sharing roots changes the slots of some pointer temporaries.
    It leaves the blocks that supply the failure kinds alone. *)
Local Lemma shared_blocks params p :
  pl_blocks (share_param_lowers params p) = pl_blocks p.
Proof.
  unfold share_param_lowers.
  destruct (fold_left _ _ _); reflexivity.
Qed.

(** The function contains a group of shared failure blocks for the
    check kinds of the original plan. They follow the exception exit. *)
Local Lemma allocated_parts sy f p code :
  function_code_allocated sy f p = Some code ->
  exists rc pre post,
    code = pre ++ flat_map (rcheck_fail_block rc) (access_check_kinds (pl_blocks p)) ++ post.
Proof.
  unfold function_code_allocated. cbn zeta.
  destruct (number_func_blocks _ _) as [[[tmap cmap] names] count].
  destruct (allocate_regs _ _ _ _) as [rm|]; [|discriminate].
  destruct (if lines_reach_safepoint _ then _ else _) as [rc body].
  assert (Get : forall xs ys : list line, Some xs = Some ys -> xs = ys) by congruence.
  intro Run. apply Get in Run. subst code. rewrite shared_blocks.
  exists rc. rewrite !app_assoc.
  match goal with
  | |- context [?start ++ flat_map (rcheck_fail_block rc) _] =>
      exists start; generalize start
  end.
  intro start. rewrite <- !app_assoc. eexists. reflexivity.
Qed.

(** No symbolic label before the shared failure blocks can capture
    the jump. This result concerns label placement. It does not
    describe the contents of the allocated registers at a trap. *)
Theorem allocated_failure_labels sy f p code b pi k :
  function_code_allocated sy f p = Some code ->
  unique_labels code = true ->
  In b (pl_blocks p) -> In pi (pb_insts b) -> inst_check_kind pi = Some k ->
  exists rc pre post,
    code = pre ++ flat_map (rcheck_fail_block rc) (access_check_kinds (pl_blocks p)) ++ post /\
    avoids (check_fail_label (rc_cx rc) k) pre = true.
Proof.
  intros Run Unique B I K.
  destruct (allocated_parts _ _ _ _ Run) as [rc [pre [post Eq]]].
  exists rc, pre, post. split; [exact Eq|]. rewrite Eq in Unique.
  eapply unique_target; [exact Unique|].
  rewrite symbolic_labels_app. apply in_or_app. left.
  apply allocated_label_present. exact (check_kind_present _ _ _ _ B I K).
Qed.

(** ## A collision between two different names

    A function reads a pointer and continues in a block whose name
    we vary. The two IR blocks have different names in both cases.
    Only one choice collides with the label of the failure block
    that the compiler introduces. *)

Import IRNotation.

Definition label_example (next : string) : func :=
  ir_fn{ "local" "f"(P %"p") -> (RClass P) {
    @"entry":
      %"q" : A = (Check 0 8 Read 8) %"p";
      %"v" : P = (RawLoadPointer 0 load_effects) %"q"
      => goto next;
    @next:
      => ret %"v"
  } }.

(** We lower the checked IR once, then test both the stack and
    register versions of the same plan. *)
Definition label_results (next : string) : option (bool * bool) :=
  let f := label_example next in
  let sy := module_symbols [IFunc f] in
  match lower_function sy f with
  | None => None
  | Some p =>
      match function_code_allocated sy f p with
      | None => None
      | Some code => Some (unique_labels (function_lines p), unique_labels code)
      end
  end.

(** Both versions have unique labels for an ordinary block name. *)
Example ordinary_label :
  Validate.valid [IFunc (label_example "done")] = Some true /\
  label_results "done" = Some (true, true).
Proof. vm_compute. split; reflexivity. Qed.

(** The validator also accepts the second name. The two emitters
    both produce duplicate labels, which the certificate rejects. *)
Example colliding_label :
  Validate.valid [IFunc (label_example ".fail.8.0.8")] = Some true /\
  label_results ".fail.8.0.8" = Some (false, false).
Proof. vm_compute. split; reflexivity. Qed.
