(** Which instructions still need a selection proof after validation?
    The validator settles the classes and destinations. The allocator
    supplies each live operand. Together these facts settle integer
    choices and both plain and comparison branches whose edges need
    neither moves nor polls. When a branch also computes the left
    operand, its arithmetic can still need an instruction selection check. *)
From Stdlib Require Import List String Bool.
From Nanofil Require Import Term Maps Syntax Semantics Validate Walk Invariant.
From Backend Require Import Asm Plan Fuse Abi Layout Emit Regs Amd64StaticUsesLines
  Amd64Survives Amd64Compiled SelectDriver SelectFamilies SelectJumpInput
  SelectResidual SelectDischarge SelectValidExit.
From Backend Require LocatedLive SelectDataChecks SelectUnreachable SelectBranchChecks SelectFusedChecks
  SelectPairChecks SelectChoiceItems SelectObligations.
Import ListNotations.
Local Open Scope string_scope.

Definition pending f t := match t with
  | Poll _ => true
  | To l => match find_block l (fn_blocks f) with
    | Some b => match b_phis b with [] => false | _ => true end
    | None => false end end.

Lemma direct md f t : valid md = Some true -> In (IFunc f) md ->
  Validate.mem (edge_label t) (labels f) = true -> pending f t = false ->
  exists l, t = To l /\ empty_target f l.
Proof.
  intros V M Target Free. destruct t as [l|l]; [|discriminate]. exists l. split; [reflexivity|].
  destruct (LocatedLive.facts _ _ V M) as (_ & _ & _ & _ & Unique & _).
  assert (Found : exists b, find_block l (fn_blocks f) = Some b).
  { unfold labels in Target. cbn [edge_label] in Target. clear -Target.
    induction (fn_blocks f) as [|b bs IH]; [discriminate|]. cbn [find_block].
    destruct (name_eqb (b_label b) l) eqn:E; [eexists; reflexivity|].
    apply IH. cbn [Validate.mem map existsb] in Target. rewrite name_eqb_sym,E in Target. exact Target. }
  split; [exact Found|]. destruct Found as [b B]. intros c I Name.
  rewrite (find_block_unique _ _ _ _ Unique B I Name). unfold pending in Free. rewrite B in Free.
  destruct (b_phis b); discriminate || reflexivity.
Qed.

Lemma arm md sy x eb t tag : valid md = Some true -> In (IFunc (fn x)) md ->
  lower_function sy (fn x) = Some (lowered x) -> allocated_context sy (fn x) (lowered x) = Some (context x) ->
  Validate.mem (edge_label t) (labels (fn x)) = true ->
  (pending (fn x) t = true -> checked_edge x eb t tag = true) -> checked_edge x eb t tag = true.
Proof.
  intros V M Low C Target Need. destruct (pending (fn x) t) eqn:T; [now apply Need|].
  destruct (direct _ _ t V M Target T) as (l & -> & Empty).
  unfold checked_edge. now rewrite (simple sy x eb l tag Low C Empty).
Qed.

Section File.
Context (borrowed enabled : bool) (md : Syntax.module).
Let check := family_with borrowed enabled md.

Definition pending_edges x eb t u :=
  (pending (fn x) t = true -> checked_edge x eb t "t" = true) /\
  (pending (fn x) u = true -> checked_edge x eb u "f" = true).

Definition rest x eb j := match j with
  | EJumpPlain (PJump (JGoto t)) => pending (fn x) t = true -> check x = true
  | EJumpPlain (PJump (JBranch _ t u)) | EJumpCmp _ _ _ _ t u => pending_edges x eb t u
  | EJumpLetCmp _ h o args _ _ _ t u => SelectPairChecks.remaining (context x) h o args /\ pending_edges x eb t u
  | EJumpPlain (PReturnBuffer _) => False
  | EJumpPlain _ => True end.

(** The current family has no rule for a return through a buffer.
    No choice of entry policy changes this rejection. *)
Lemma buffer i f pl rc n eb ws : eb_jump eb = EJumpPlain (PReturnBuffer ws) ->
  check (Item i f pl rc (Terminator n eb)) = false.
Proof.
  destruct eb as [label phis ops j]. cbn [eb_jump]. intros ->. reflexivity.
Qed.

Lemma selected x : fam_return x = true \/ fam_jump x = true \/ fam_branch x = true \/
  fam_data x = true \/ SelectUnreachable.fam_unreachable x = true -> check x = true.
Proof.
  unfold check,family_with. intros [H|[H|[H|[H|H]]]]; rewrite H; repeat rewrite orb_true_r; reflexivity.
Qed.

Lemma terminator sy i f pl rc n eb : valid md = Some true -> In (IFunc f) md ->
  lower_function sy f = Some pl -> allocated_context sy f pl = Some rc -> nth_error (allocated_blocks pl) n = Some eb ->
  let x := Item i f pl rc (Terminator n eb) in rest x eb (eb_jump eb) -> check x = true.
Proof.
  intros V M Low C B x Need. destruct (eb_jump eb) as [j|c k q y t u|q h o args c k y t u] eqn:J.
  3: {
    destruct (SelectPairChecks.checks md sy i f pl rc n eb q h o args c k y t u V M Low C B J)
      as (Width & [code Cond] & Ghost & Run & Yes & No & [Pair _]).
    destruct Need as [Prefix [T U]]. specialize (Pair Prefix). fold x in Ghost,Run,Pair.
    pose proof (arm md sy x eb t "t" V M Low C Yes T) as TrueEdge.
    pose proof (arm md sy x eb u "f" V M Low C No U) as FalseEdge.
    assert (OK : SelectPair.fam_pair checked_edge x = true).
    { unfold SelectPair.fam_pair. change (action x) with (Terminator n eb). cbn iota. rewrite J.
      destruct Width as [->| ->]; unfold SelectPair.accepts_pair; rewrite Cond; fold (placement_of x);
        change (fn x) with f; change (context x) with rc; now rewrite Ghost,Pair,TrueEdge,FalseEdge,Run. }
    unfold check,family_with. rewrite OK,orb_true_r. reflexivity. }
  2: {
    destruct (SelectFusedChecks.checks md sy i f pl rc n eb c k q y t u V M Low C B J)
      as (Width & [code Cond] & Ghost & Left & Right & Run & Yes & No).
    destruct Need as [T U]. fold x in Ghost,Left,Right,Run.
    pose proof (arm md sy x eb t "t" V M Low C Yes T) as TrueEdge.
    pose proof (arm md sy x eb u "f" V M Low C No U) as FalseEdge.
    assert (OK : fam_fused x = true).
    { unfold fam_fused. change (action x) with (Terminator n eb). cbn iota. rewrite J.
      destruct Width as [->| ->]; unfold fused_ok; rewrite Cond; cbn [SelectCompare.int_class];
        change (fn x) with f; now rewrite Ghost,Left,Right,TrueEdge,FalseEdge,Run. }
    unfold check,family_with. rewrite OK,orb_true_r. reflexivity. }
  apply nth_error_In in B.
  destruct (SelectJumpInput.origin md sy x V M Low C eb j B J) as (src & Eq & Protocol & Good & Use).
  change (fn x) with f in *. change (lowered x) with pl in *. subst j.
  destruct src as [t|v t u|v|vs| |].
  - change (pending f t = true -> check x = true) in Need.
    destruct (pending f t) eqn:T; [now apply Need|].
    destruct (direct _ _ t V M Good T) as (l & -> & Empty).
    apply selected. right. left. unfold fam_jump. change (action x) with (Terminator n eb). cbn iota.
    rewrite J. exact (simple sy x eb l "j" Low C Empty).
  - cbn [valid_jump] in Good. rewrite !andb_true_iff in Good. destruct Good as [[Test Target] Other].
    specialize (Use v W (incl_refl _) Test). apply selected. right. right. left.
    destruct Need as [T U]. unfold fam_branch. change (action x) with (Terminator n eb). cbn iota.
    change (integer_source x W v = true) in Use. rewrite J. cbn [lower_jump].
    rewrite Use,(arm md sy x eb t "t" V M Low C Target T),(arm md sy x eb u "f" V M Low C Other U).
    exact (SelectBranchChecks.runtime i f pl rc n eb v t u J).
  - cbn [valid_jump] in Good. destruct (fn_ret f) as [k| |ks|] eqn:R; try discriminate.
    + specialize (Use v k (incl_refl _) Good). apply selected. left. unfold fam_return.
      change (action x) with (Terminator n eb). cbn iota. rewrite J. unfold exit_ok,wide_exit.
      change (fn x) with f. rewrite R. destruct k; try discriminate; injection Protocol as Ret;
        rewrite <- Ret; apply orb_true_iff; [left|left|left|right|right]; exact Use.
    + injection Protocol as Ret. rewrite <- Ret in J. apply selected. right. right. right. left.
      exact (SelectDataChecks.checked sy i f pl rc n eb v C B J R (Use v P (incl_refl _) Good)).
  - assert (Tuple : exists ks, fn_ret f = RTuple ks).
    { cbn [valid_jump] in Good. destruct (fn_ret f); try discriminate. now eexists. }
    destruct Tuple as [ks R]. rewrite R in Protocol,J,Need.
    pose proof (lanes md x ks vs _ V M R Protocol Good Use) as Wide.
    apply selected. left. unfold fam_return. change (action x) with (Terminator n eb). cbn iota. rewrite J.
    apply orb_true_iff. right. destruct (lower_jump _ _ _); exact Wide || contradiction.
  - cbn [valid_jump] in Good. destruct (fn_ret f) eqn:R; try discriminate. injection Protocol as Ret.
    apply selected. left. unfold fam_return. change (action x) with (Terminator n eb). cbn iota. rewrite J.
    unfold exit_ok. change (fn x) with f. now rewrite R, <- Ret.
  - apply selected. right. right. right. right. exact (unreachable md sy i f pl rc n eb V M Low C B J).
Qed.

(** We recognize the operation alone. Validation and allocation must
    establish the operand count, widths and homes for every such item. *)
Definition simple_instruction op := match op with
  | EPlain _ (PInst (FPlain (Let _ _ Select _))) => true
  | _ => false end.

Lemma instruction os x n eb off op : valid md = Some true ->
  force_pieces (module_code_allocated md) = Some os -> In x (items md) ->
  action x = Instruction n eb off op -> simple_instruction op = true -> check x = true.
Proof.
  intros V Built Here Act Simple.
  destruct op as [idx [[i| | |]|]|]; try discriminate.
  destruct i; try discriminate.
  match type of Simple with context [Let _ _ ?o _] => destruct o end; try discriminate.
  pose proof (SelectChoiceItems.enumerated _ _ _ _ _ _ _ _ _ _ V Built Here Act) as H.
  unfold check,family_with. rewrite H. repeat rewrite orb_true_r. reflexivity.
Qed.

Definition remaining i f pl rc :=
  setjmp_func f = false /\ check (Item i f pl rc Entry) = true /\
  forall n eb, nth_error (allocated_blocks pl) n = Some eb ->
    (forall k op, nth_error (eb_insts eb) k = Some op ->
      let x := Item i f pl rc (Instruction n eb k op) in
      SelectFence.fam_fence x = false -> simple_instruction op = false -> check x = true) /\
    rest (Item i f pl rc (Terminator n eb)) eb (eb_jump eb).

Theorem complete os : valid md = Some true -> force_pieces (module_code_allocated md) = Some os ->
  (forall i f pl rc, nth_error md i = Some (IFunc f) -> lower_function (module_symbols md) f = Some pl ->
    allocated_context (module_symbols md) f pl = Some rc -> remaining i f pl rc) ->
  all_in_family (family_with borrowed enabled) md = true.
Proof.
  intros V Built Rest. apply (SelectDischarge.complete _ _ _ _ Built). intros i f pl rc At L C.
  destruct (Rest i f pl rc At L C) as (Plain & EntryOK & Blocks). split; [exact Plain|]. split; [exact EntryOK|].
  intros n eb B. destruct (Blocks n eb B) as [Ops Need]. split.
  - intros k op Op x Fence. destruct (simple_instruction op) eqn:Simple; [|exact (Ops k op Op Fence Simple)].
    refine (instruction os x n eb k op V Built _ eq_refl Simple).
    apply item_origin. exists i,f,pl,rc. split; [exact At|]. split; [exact Plain|]. split; [exact L|]. split; [exact C|].
    apply SelectObligations.actions. exists (Instruction n eb k op). split; [reflexivity|].
    right. right. exists n,eb. split; [exact B|]. right. left. exists k,op. now split.
  - intro _Auto. exact (terminator _ i f pl rc n eb V (nth_error_In _ _ At) L C B Need).
Qed.
End File.
