(** A failed [[check]] leaves the address and its [[lower]] bound
    in registers. The allocated code jumps to a shared failure
    block. A function that kept its frame private until this point
    must link the frame before the runtime can report the failure.

    We locate the instruction and its handler in the same function.
    When its symbolic labels are unique, the jump skips the access
    and everything up to the matching handler. We follow the handler
    to the nonreturning call and identify its three arguments. *)

From Stdlib Require Import String ZArith List Bool.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Backend Require Import Text Asm Plan Abi Layout EmitInst Emit Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Frame Amd64Layout Amd64Checks Amd64Flight Amd64Access Amd64Flow
  Amd64Reload Amd64Origin Amd64IR Amd64Failure Amd64Labels Amd64AllocatedHome Amd64AllocatedCheck
  Amd64AllocatedLayout Amd64Survives Amd64AllocatedOrigin Amd64PanicLink.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Entering the failure block

    The handler needs the thread and the frame record only if
    the prologue omitted the link. In that case the origin in
    the frame and the descriptor passed to the reporter have
    different addresses in the emitted code. *)

Definition panic_ready rt rc s thread origin :=
  let cx := rc_cx rc in
  rc_framed rc = false ->
    origin_layout cx /\ thread_slot cx s thread /\
    call_origin rt cx origin /\ top_access cx s thread.

Definition panic_result rc s call a base thread origin descriptor :=
  exists linked,
    (rc_framed rc = true -> linked = s) /\
    (rc_framed rc = false -> linked_frame (rc_cx rc) s linked thread origin) /\
    reporter_args linked call a base descriptor.

Lemma panic_report rt hs rc k s thread origin descriptor tail :
  let cx := rc_cx rc in
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  panic_ready rt rc s thread origin -> failure_origin rt cx k descriptor ->
  exists call,
    reaches_reporter rt hs (rcheck_fail_block rc k ++ tail)
      (Some (check_fail_label cx k)) s call /\
    panic_result rc s call (get_reg S64 RAX s) (get_reg S64 RCX s) thread origin descriptor.
Proof.
  intros cx L E F Ready Link.
  set (lab := [label (check_fail_label cx k)]).
  destruct (rpanic_link_correct rt (advance hs lab) rc s thread origin
      (fun H => conj L (conj E (conj F (Ready H)))))
    as [t [Run [A [C Publish]]]].
  exists (reporter_state t descriptor). split.
  - change (rcheck_fail_block rc k) with (lab ++ rpanic_link rc ++ reporter_lines cx k).
    rewrite <- !app_assoc.
    eapply reporter_continue with (dst := None) (t := s).
    + unfold lab. cbn [forward seek label]. now rewrite String.eqb_refl.
    + eapply reporter_continue; [exact Run|]. now apply reporter_moves.
  - exists t. split.
    + intro Frame. unfold rpanic_link in Run. rewrite Frame in Run. now injection Run.
    + split; [exact Publish|]. rewrite <- A, <- C. now apply reporter_state_args, Link.
Qed.

(** The check changes scratch registers. It leaves the thread
    pointer, the top of the frame chain and the stack address from
    which the handler computes its record untouched. *)
Lemma panic_ready_checked rt rc s u thread origin :
  scratch_only s u -> bytes u = bytes s ->
  panic_ready rt rc s thread origin -> panic_ready rt rc u thread origin.
Proof.
  intros [M G] B. unfold panic_ready, thread_slot, slot_address, top_access, accessible.
  now rewrite M, B, (G RBP) by discriminate.
Qed.

Lemma panic_checked rc s u call a base thread origin descriptor :
  scratch_only s u -> bytes u = bytes s ->
  panic_result rc u call a base thread origin descriptor ->
  panic_result rc s call a base thread origin descriptor.
Proof.
  intros [M G] B [t [Same [Publish Args]]].
  assert (BP : regs u RBP = regs s RBP) by (apply G; discriminate).
  assert (SP : regs u RSP = regs s RSP) by (apply G; discriminate).
  destruct (rc_framed rc) eqn:Frame.
  - rewrite (Same eq_refl) in Args. unfold reporter_args in Args.
    rewrite M, B, BP, SP in Args. exists s. split; [reflexivity|].
    split; [congruence|exact Args].
  - specialize (Publish eq_refl).
    unfold linked_frame, link_bytes, origin_address, record_address in Publish.
    rewrite M, B, BP in Publish. exists t. split; [congruence|].
    split; [intros _; exact Publish|exact Args].
Qed.

(** ## The instruction and the handler

    The function emitter places every failure block after the
    body. A label that belongs to the handler cannot occur between
    the instruction and that handler if the function passes the
    label check. This also accounts for the labels of the access
    itself. *)

Lemma skips_to_handler rc k before gap post :
  unique_labels (before ++ gap ++ rcheck_fail_block rc k ++ post) = true ->
  avoids (check_fail_label (rc_cx rc) k) gap = true.
Proof.
  intro Unique. rewrite app_assoc in Unique.
  pose proof (unique_target (check_fail_label (rc_cx rc) k) _ _ Unique
    (or_introl eq_refl)) as Skip.
  unfold avoids in Skip. rewrite forallb_app, andb_true_iff in Skip. exact (proj2 Skip).
Qed.

Theorem allocated_handler_site sy f p code eb ei k :
  function_code_allocated sy f p = Some code -> unique_labels code = true ->
  In eb (allocated_blocks p) -> In ei (eb_insts eb) ->
  In k (access_check_kinds (pl_blocks p)) ->
  exists rc pre gap post,
    let cx := rc_cx rc in
    let inst := reinst_lines rc (eb_label eb) ei in
    code = pre ++ inst ++ gap ++ rcheck_fail_block rc k ++ post /\
    avoids (check_fail_label cx k) (inst ++ gap) = true /\
    (locals_sized p -> slots_laid_out cx /\ origin_layout cx).
Proof.
  intros Run Unique B I K.
  destruct (allocated_body_survives _ _ _ _ Run)
    as [rc [start [exit [tail [Eq [Layout _]]]]]].
  destruct (emitted_instruction rc _ [] _ _ B I) as [before [after Body]].
  apply in_split in K as [xs [ys K]]. rewrite Body, K, flat_map_app in Eq.
  cbn [flat_map] in Eq.
  set (pre := start ++ rentry_lines rc (entry_plan f p) ++ before).
  set (gap := after ++ exit ++ flat_map (rcheck_fail_block rc) xs).
  set (post := flat_map (rcheck_fail_block rc) ys ++ tail).
  set (inst := reinst_lines rc (eb_label eb) ei).
  assert (Site : code = pre ++ inst ++ gap ++ rcheck_fail_block rc k ++ post).
  { unfold pre, gap, post. rewrite Eq. now rewrite !app_assoc. }
  exists rc, pre, gap, post. split; [exact Site|]. split; [|exact Layout].
  apply (skips_to_handler rc k pre _ post). fold inst. rewrite <- app_assoc, <- Site. exact Unique.
Qed.

(** ## Rejecting an access

    We state the result at the start of the selected instruction.
    On a trap the IR takes one step. The native execution follows
    the jump past the entire access, including any calls the
    access could have made. *)

Definition reports_check rt hs rc lines s thread origin descriptor m ptr a base c
    side n rights al why :=
  let cx := rc_cx rc in
  let k := mkKind n (rights_write rights) al in
  frame_encodable cx -> frame_placed cx s ->
  allocated_pointer rc s ptr a base -> heap_operand cx s m a n base c side ->
  access_res m a c n rights al = Some (RTrap why) ->
  (rc_framed rc = false ->
    thread_slot cx s thread /\ call_origin rt cx origin /\ top_access cx s thread) ->
  failure_origin rt cx k descriptor ->
  (forall ge cfg b rest j e q earlier,
    test_inputs e ptr earlier side a c ->
    Semantics.step ge (at_code cfg b (aligned_test ptr q earlier side n rights al :: rest) j e m) =
      Done (Trap why)) /\
  exists call, reaches_reporter rt hs lines None s call /\
    panic_result rc s call a base thread origin descriptor.

(** Both instruction forms reach this point with a pending jump
    and the rejected pointer in the same pair of registers. *)
Lemma handler_from_prefix rt hs rc k s u prefix after tail thread origin descriptor a base :
  let cx := rc_cx rc in
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s -> origin_layout cx ->
  avoids (check_fail_label cx k) after = true ->
  (rc_framed rc = false ->
    thread_slot cx s thread /\ call_origin rt cx origin /\ top_access cx s thread) ->
  failure_origin rt cx k descriptor ->
  scratch_only s u -> bytes u = bytes s ->
  get_reg S64 RAX u = a -> get_reg S64 RCX u = base ->
  run_flow rt hs prefix s = Some (Some (check_fail_label cx k),u,[]) ->
  exists call, reaches_reporter rt hs
      (prefix ++ after ++ rcheck_fail_block rc k ++ tail) None s call /\
    panic_result rc s call a base thread origin descriptor.
Proof.
  intros cx L E F Layout Skip Thread Link Keep B A C Jump.
  assert (Ready : panic_ready rt rc s thread origin).
  { intros Frame. exact (conj Layout (Thread Frame)). }
  pose proof (panic_ready_checked _ _ _ _ _ _ Keep B Ready) as U.
  assert (BP : regs u RBP = regs s RBP) by (apply (proj2 Keep); discriminate).
  pose proof (frame_placed_preserved cx s u F BP (proj1 Keep)) as Placed.
  destruct (panic_report rt (advance (advance hs prefix) after) rc k u thread origin
    descriptor tail L E Placed U Link) as [call [Run Args]].
  exists call. split.
  - eapply reporter_continue; [exact Jump|].
    eapply reporter_continue; [apply forward_avoids; exact Skip|exact Run].
  - rewrite A, C in Args. eapply panic_checked; eassumption.
Qed.

Lemma checked_handler rc ptr side n rights al after tail :
  let cx := rc_cx rc in
  let k := mkKind n (rights_write rights) al in
  let prefix := allocated_prefix rc ptr side n rights al in
  supported_check n al -> slots_laid_out cx -> origin_layout cx ->
  avoids (check_fail_label cx k) after = true ->
  forall rt hs s thread origin descriptor m a base c why,
    reports_check rt hs rc (prefix ++ after ++ rcheck_fail_block rc k ++ tail)
      s thread origin descriptor m ptr a base c side n rights al why.
Proof.
  intros cx k prefix N L Layout Skip rt hs s thread origin descriptor m a base c why.
  intros E F Ptr Heap TrapHandler Thread Link. split.
  - intros ge cfg b rest j e q earlier Env.
    exact (test_step ge cfg b rest j e m ptr q earlier side a c n rights al _
      Env (allocated_address_exact _ _ _ _ _ Ptr) (proj1 (proj1 N))
      (operand_prior _ _ _ _ _ _ _ _ Heap) TrapHandler).
  - destruct (allocated_checked_span rc s m ptr a base c side n rights al hs N L E F Ptr Heap)
      as [u [Keep [B [A [C Exit]]]]]. rewrite TrapHandler in Exit.
    eapply (handler_from_prefix rt hs rc k s u prefix after tail thread origin
      descriptor a base L E F Layout Skip Thread Link Keep B A C).
    exact (checked_exit rt _ _ _ _ _ Exit (avoids_allocated_prefix _ _ _ _ _ _ _ N)).
Qed.

(** Selection can combine a pointer addition with a following
    check. Here the checked instruction remains on its own. We
    use the block chosen by the allocator to identify its lines. *)
Definition selected_block p b :=
  build_eblock (plan_read_counts_acc (pl_blocks p) nm_empty) b.

Theorem allocated_rejected_access sy f p code b i side n rights al ac ptr :
  let pi := PInst (FFused (aligned_check side n rights al) ac) in
  let ei := EPlain i pi in
  let eb := selected_block p b in
  function_code_allocated sy f p = Some code -> unique_labels code = true ->
  locals_sized p -> In b (pl_blocks p) -> In pi (pb_insts b) ->
  In ei (eb_insts eb) -> access_place ac = AtValue (Tmp ptr) -> supported_check n al ->
  exists rc pre suffix,
    let lines := reinst_lines rc (eb_label eb) ei ++ suffix in
    code = pre ++ lines /\
    forall rt hs s thread origin descriptor m a base c why,
      reports_check rt hs rc lines s thread origin descriptor m ptr a base c
        side n rights al why.
Proof.
  intros pi ei eb Run Unique Size B I At Place N.
  set (k := mkKind n (rights_write rights) al).
  assert (K : In k (access_check_kinds (pl_blocks p))).
  { apply (check_kind_present _ b pi k B I). unfold pi, k. destruct side; reflexivity. }
  destruct (allocated_handler_site sy f p code eb ei k Run Unique (selected_block_in p b B) At K)
    as [rc [pre [gap [tail [Eq [Skip Layout]]]]]].
  destruct (Layout Size) as [L O].
  exists rc, pre, (gap ++ rcheck_fail_block rc k ++ tail).
  split; [exact Eq|]. unfold ei, pi in Skip |- *.
  rewrite (allocated_access_lines _ _ _ _ _ _ _ _ _ Place) in Skip |- *.
  rewrite <- app_assoc in Skip. unfold avoids in Skip.
  rewrite forallb_app, andb_true_iff in Skip.
  rewrite <- app_assoc, (app_assoc _ gap _).
  exact (checked_handler rc ptr side n rights al _ tail N L O (proj2 Skip)).
Qed.

(** Both kinds of pointer store can call the runtime. The allocator
    therefore leaves the store as a separate instruction. The plan
    alone supplies its occurrence in the selected block. *)
Corollary allocated_rejected_store sy f p code b side n rights al ptr v effects :
  let ac := AStorePointer 0 v (AtValue (Tmp ptr)) effects in
  let pi := PInst (FFused (aligned_check side n rights al) ac) in
  function_code_allocated sy f p = Some code -> unique_labels code = true ->
  locals_sized p -> In b (pl_blocks p) -> In pi (pb_insts b) -> supported_check n al ->
  exists rc i pre suffix,
    let lines := reinst_lines rc (pb_label b) (EPlain i pi) ++ suffix in
    code = pre ++ lines /\
    forall rt hs s thread origin descriptor m a base c why,
      reports_check rt hs rc lines s thread origin descriptor m ptr a base c
        side n rights al why.
Proof.
  intros ac pi Run Unique Size B I N.
  destruct (kept_block_instruction (plan_read_counts_acc (pl_blocks p) nm_empty)
    b pi eq_refl I) as [i [Label At]].
  destruct (allocated_rejected_access sy f p code b i side n rights al ac ptr
    Run Unique Size B I At eq_refl N) as [rc [pre [suffix Result]]].
  exists rc, i, pre, suffix. unfold selected_block in Result. now rewrite Label in Result.
Qed.
