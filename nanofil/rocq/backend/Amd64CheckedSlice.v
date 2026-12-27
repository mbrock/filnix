(** We start with the position of a [[check]] and its access in a
    validated function. The code generator returns a list of assembly
    lines. We locate the lines for the access and keep the allocation
    that gave those lines their meaning.

    The allocator sometimes folds a pointer calculation into the check.
    In that case the lines implement three steps of the IR. When the
    allocator keeps the calculation separate, the lines implement
    just the check and the raw access. *)

From Stdlib Require Import List ZArith Bool.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Walk.
From Nanofil Require Validate.
From Backend Require Import Asm Plan Layout Abi Regs EmitInst Amd64Machine Amd64Frame
  Amd64Layout Amd64Checks Amd64Access Amd64Flow Amd64IR Amd64Pair Amd64Covering
  Amd64ReusedCheck Amd64Survives Amd64AllocatedChoice Amd64AllocatedSlice
  Amd64FlightIndex Amd64FlightSub Amd64FlightPair Amd64SelectedAccess.
From Backend Require Fuse.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The chosen lines

    The result records how the selector used the check. It includes
    both the instruction in the selected block and the lines in the
    final function. The execution property can depend on the exact
    registers, spill slots and roots chosen by the allocator. *)

Definition at_access sy f pl code b side n rights al ac
    (spec : rctx -> einst -> list line -> Prop) :=
  let test := aligned_check side n rights al in
  exists pb ei rc pre post,
    let eb := build_eblock (plan_reads pl) pb in
    let lines := reinst_lines rc (b_label b) ei in
    In pb (pl_blocks pl) /\ pb_label pb = b_label b /\
    In eb (allocated_blocks pl) /\ In ei (eb_insts eb) /\
    access_choice (plan_reads pl) (pb_insts pb) test ac ei /\
    context_selection sy f pl rc /\ accepted_homes f pl rc /\
    code = pre ++ lines ++ post /\ spec rc ei lines.

Theorem checked_slice sy md f pl code b k raw rest p q earlier side n rights al ac x need spec :
  let test := aligned_test p q earlier side n rights al in
  checked_module md -> In (IFunc f) md -> In b (fn_blocks f) ->
  skipn k (b_insts b) = test :: raw :: rest ->
  Validate.raw_access raw = Some (q,x,0,need) ->
  Fuse.proven_access Fuse.Heap raw q (AtValue (Tmp p)) = Some ac ->
  Fuse.access_offset ac = 0 ->
  lower_function sy f = Some pl -> function_code_allocated sy f pl = Some code ->
  (forall rc body ei,
    context_selection sy f pl rc -> slots_laid_out (rc_cx rc) -> origin_layout (rc_cx rc) ->
    supported_check n al -> covers_operand x need n rights al ->
    access_choice (plan_reads pl) body (aligned_check side n rights al) ac ei ->
    spec rc ei (reinst_lines rc (b_label b) ei)) ->
  supported_check n al /\ covers_operand x need n rights al /\
  at_access sy f pl code b side n rights al ac spec.
Proof.
  intros test Md Fn Block At Raw Access Zero Lower Emit Prove.
  destruct (compiled_choice sy md f pl b k raw rest p q earlier side n rights al ac x need
    Md Fn Block At Raw Access Zero Lower) as [Size [Span [Cover
      [pb [ei [InPlan [Label [_ [Selected [Name [Seen Choice]]]]]]]]]]].
  destruct (allocated_body_choice _ _ _ _ Emit)
    as [rc [pre [gap [post [Context [Body [Layout _]]]]]]].
  destruct (emitted_instruction rc _ [] _ _ Selected Seen) as [before [after Lines]].
  rewrite Lines, Name in Body. cbn [rev app] in Body.
  split; [exact Span|]. split; [exact Cover|].
  exists pb, ei, rc, (pre ++ rentry_lines rc (entry_plan f pl) ++ before).
  rewrite <- !app_assoc in Body. eexists.
  split; [exact InPlan|]. split; [exact Label|]. split; [exact Selected|].
  split; [exact Seen|]. split; [exact Choice|]. split; [exact Context|].
  split; [exact (selected_homes _ _ _ _ Lower Context)|].
  split; [rewrite <- !app_assoc; exact Body|].
  destruct (Layout Size) as [Slots Origin].
  exact (Prove _ _ _ Context Slots Origin Span Cover Choice).
Qed.

(** ## Fused pointer calculations

    The execution theorem for a pointer calculation runs the selector
    on the three IR instructions. Once we know its decision, we can
    state that theorem directly about the lines in the function. *)

Lemma selected_form ge cfg b rest j e m src p form q n rights al raw ac
    rt hs rc reads i s verdict failure out m' post :
  single_flight_use reads p -> supported_check n al ->
  Fuse.proven_access Fuse.Heap raw q (AtValue (Tmp p)) = Some ac ->
  Fuse.access_offset ac = 0 -> access_place ac = AtValue (Tmp p) ->
  access_call ac = RCallNone ->
  let flight := form_flight src p form in
  let test := flight_test p q n rights al in
  let ei := EFlightFused i (i+1) p (form_op form) (form_args src form) (LowerOf (Tmp src))
              (mkKind n (rights_write rights) al) ac in
  flight_agrees ge cfg b rest j e m flight test raw rt hs rc reads i s
    verdict failure out m' post ->
  agree verdict (three_steps ge (at_code cfg b (flight :: test :: raw :: rest) j e m))
    (run_flow rt hs (reinst_lines rc b ei) s) s failure (at_code cfg b rest j out m') post.
Proof.
  intros Once Span Select Zero Place Call flight test ei Triple.
  specialize (Triple nm_empty Fuse.proofs_empty Fuse.proofs_empty).
  unfold flight, test in Triple.
  rewrite (select_form_flight _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Once Span Select Zero Place Call) in Triple.
  exact Triple.
Qed.
