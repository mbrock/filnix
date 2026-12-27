(** A function can copy a pointer, add an offset or subtract
    one before checking the result. A constant or a live
    integer can supply the offset. The failure
    reporter must receive the computed address, including any
    wrap at the word boundary, and the original [[lower]] bound.
    We follow the failing branch in the allocated function. *)

From Stdlib Require Import String ZArith List Bool.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Backend Require Import Text Asm Plan Abi Layout EmitInst Emit Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Frame Amd64Layout Amd64Checks Amd64Flight Amd64Access Amd64Flow
  Amd64Reload Amd64Origin Amd64IR Amd64Failure Amd64Labels Amd64AllocatedHome
  Amd64Survives Amd64AllocatedOrigin Amd64AllocatedFailure Amd64FlightAdd
  Amd64FlightIndex Amd64FlightSub Amd64FlightPair.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Computing the rejected address

    The IR first binds the new pointer. Its second step tests
    that pointer and traps before it can bind the proof name. *)

Lemma form_rejected ge cfg b rest j e m p d form delta q a c n rights al why :
  lookup p e = Some (WPtr (mkPtr a c)) -> offset_value e (form_offset form) delta ->
  supported_check n al ->
  access_res m (raw_address a (form_delta form delta)) c n rights al = Some (RTrap why) ->
  two_steps ge (at_code cfg b (form_flight p d form :: flight_test d q n rights al :: rest)
    j e m) = Done (Trap why).
Proof.
  intros Env Value N Stop. unfold two_steps.
  rewrite (form_step _ _ _ _ _ _ _ _ _ _ _ _ _ Env Value).
  set (addr := raw_address a (form_delta form delta)).
  set (e' := put d (WPtr (mkPtr addr c)) e).
  assert (Input : test_inputs e' d d None addr c).
  { split; [|exact I]. unfold e'. rewrite lookup_put_name.
    unfold name_eqb. now rewrite term_eqb_refl. }
  exact (test_step ge cfg b rest j e' m d q d None addr c n rights al _
    Input (flight_add_exact a (form_delta form delta)) (proj1 (proj1 N)) I Stop).
Qed.

(** ## Following the jump

    The function emitter scans the plan for the check kinds that
    need handlers. Folding the calculation into the check changes
    its instructions but preserves the kind that selects the
    handler. *)

Theorem allocated_rejected_form sy f pl code b i p d form n rights al ac :
  let k := mkKind n (rights_write rights) al in
  let pi := PInst (FFused (aligned_check None n rights al) ac) in
  let ei := EFlightFused i (i+1) d (form_op form) (form_args p form) (LowerOf (Tmp p)) k ac in
  let eb := selected_block pl b in
  function_code_allocated sy f pl = Some code -> unique_labels code = true ->
  locals_sized pl -> In b (pl_blocks pl) -> In pi (pb_insts b) ->
  In ei (eb_insts eb) -> supported_check n al ->
  exists rc pre suffix,
    let cx := rc_cx rc in
    let lines := reinst_lines rc (eb_label eb) ei ++ suffix in
    code = pre ++ lines /\
    forall rt hs s thread origin descriptor m a base c delta why,
      let addr := raw_address a (form_delta form delta) in
      frame_encodable cx -> frame_placed cx s -> offset_home rc s (form_offset form) delta ->
      allocated_pointer rc s p a base -> heap_operand cx s m addr n base c None ->
      access_res m addr c n rights al = Some (RTrap why) ->
      (rc_framed rc = false ->
        thread_slot cx s thread /\ call_origin rt cx origin /\ top_access cx s thread) ->
      failure_origin rt cx k descriptor ->
      (forall ge cfg label rest j e q,
        lookup p e = Some (WPtr (mkPtr a c)) -> offset_value e (form_offset form) delta ->
        two_steps ge (at_code cfg label (form_flight p d form ::
          flight_test d q n rights al :: rest) j e m) = Done (Trap why)) /\
      exists call, reaches_reporter rt hs lines None s call /\
        panic_result rc s call addr base thread origin descriptor.
Proof.
  intros k pi ei eb Run Unique Size B I At N.
  pose proof (check_kind_present _ b pi k B I eq_refl) as K.
  destruct (allocated_handler_site sy f pl code eb ei k Run Unique (selected_block_in pl b B) At K)
    as [rc [pre [gap [tail [Eq [Skip Layout]]]]]].
  destruct (Layout Size) as [L O].
  exists rc, pre, (gap ++ rcheck_fail_block rc k ++ tail).
  intros cx lines. split; [exact Eq|].
  intros rt hs s thread origin descriptor m a base c delta why addr E F Index [Ptr Root] Obj
    TrapHandler Thread Link. split.
  - intros ge cfg label rest j e q Env Value.
    now apply form_rejected with (a := a) (c := c) (delta := delta).
  - set (add := rflight_addr_into rc (form_op form) (form_args p form) None "rax").
    set (test := flight_check rc p n rights al).
    set (body := rraw_access rc (eb_label eb) (decimal (i+1)) ac).
    assert (Code : reinst_lines rc (eb_label eb) ei = (add ++ test) ++ body).
    { unfold add, test, flight_check, body, ei. cbn [reinst_lines]. now rewrite !app_assoc. }
    rewrite Code, <- app_assoc in Skip. unfold avoids in Skip.
    rewrite forallb_app, andb_true_iff in Skip.
    destruct (flight_form_address rt hs rc s p a form delta L E F Ptr Index)
      as [mid [Start [A [Bytes Keep]]]].
    destruct (flight_checked_span rc (advance hs add) s mid m p addr base c n rights al
      N L E F Root Obj Keep Bytes A) as [u [Next [B' [X [Y Exit]]]]].
    rewrite TrapHandler in Exit.
    unfold lines. rewrite Code, <- app_assoc, (app_assoc _ gap _).
    eapply (handler_from_prefix rt hs rc k s u (add ++ test) (body ++ gap) tail
      thread origin descriptor addr base L E F O (proj2 Skip) Thread Link
      (scratch_trans _ _ _ Keep Next) (eq_trans B' Bytes) X Y).
    eapply flow_continue with (t := mid) (events := []) (more := []); [exact Start|].
    exact (checked_exit rt _ _ _ _ _ Exit (avoids_flight_check _ _ _ _ _ _ N)).
Qed.

Definition flight_rejected ge cfg b rest j e m p d offset :=
  form_rejected ge cfg b rest j e m p d (AddOffset offset).

Definition allocated_rejected_flight sy f pl code b i p d offset :=
  allocated_rejected_form sy f pl code b i p d (AddOffset offset).
