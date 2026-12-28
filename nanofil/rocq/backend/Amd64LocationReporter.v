(** We run the failure block when the caller's store
    would trap. Its spill slots and the link in the
    thread record are mapped by the entry contract.
    The linker supplies the addresses of the origin
    and check records.

    We reach the access reporter with the original
    pointer in its argument registers. The terminal
    event records the call and its state. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Labels Amd64Procedure Amd64ProcedureLoop Amd64LoopTrace Amd64LoopAttempt
  Amd64AuditState Amd64AuditWorld Amd64AuditClaims Amd64AuditFacts Amd64AuditSpans
  Amd64AuditDecode Amd64AuditDecodedRange Amd64AuditCheck Amd64CursorProgress
  Amd64ByteFamily Amd64ByteCertificate Amd64LocationByte Amd64LocationPermission
  Amd64LocationDecision Amd64LocationEntry.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The instructions after a failed check

    The procedure pushes an origin onto the thread's
    chain of calls. It then prepares the arguments and
    calls the runtime. *)

Definition byte_origin := ".Lread_byte..origin_c".
Definition byte_descriptor := ".Lread_byte..chk.8.1.1".
Definition byte_reporter := Ins "call" None [OPlt (LSym "filc_optimized_access_check_fail")].

(** The frame location and both symbol names come from the
    emitter. Different functions share the same sequence of
    memory operations and moves. *)
Definition report_ops depth origin_name descriptor_name :=
  [Ordinary (ILoad S64 (mkAddress RBP (-8)) RSI);
   Ordinary (ILoad S64 (mkAddress RSI 16) RDX);
   Ordinary (IStore S64 RDX (mkAddress RBP (- depth)));
   Rip origin_name RDX;
   Ordinary (IStore S64 RDX (mkAddress RBP (8 - depth)));
   Lea (mkAddress RBP (- depth)) RDX;
   Ordinary (IStore S64 RDX (mkAddress RSI 16));
   Ordinary (IMov S64 (SReg RAX) RDI);
   Ordinary (IMov S64 (SReg RCX) RSI);
   Rip descriptor_name RDX].

Definition byte_failure_ops := report_ops 48 byte_origin byte_descriptor.

Definition report_row form d :=
  match nth_error (byte_certificate form d) (byte_failure_pc form) with
  | Some (Some k) =>
      has_origin (Origin RSP (-8)) (known_reg (words k) RBP) &&
      has_origin (Origin RDI 0) (known_slot (words k) (-16)) &&
      has_origin (Origin RDX 0) (known_reg (words k) RAX) &&
      has_origin (Origin RCX 0) (known_reg (words k) RCX)
  | _ => false
  end.

Lemma byte_reporting form d :
  let code := byte_template form d in
  let pc := byte_failure_pc form in
  0 <= d < 8 ->
  unique_labels code = true /\ decoded_range code pc byte_failure_ops /\
  nth_error code (pc + 10) = Some byte_reporter /\ report_row form d = true.
Proof.
  intros code pc Range. subst code pc.
  destruct form as [i|i]; each_byte d Range; vm_compute; now repeat split.
Qed.


Definition report_inputs w v :=
  byte_frame w v /\
  read_at S64 (bytes v) (effective_address (mkAddress RBP (-8)) v) = thread w /\
  get_reg S64 RAX v = get_reg S64 RDX (initial w) /\
  get_reg S64 RCX v = get_reg S64 RCX (initial w).

Lemma failure_inputs n d w rt hs tick v :
  0 <= d < 8 -> well_placed byte_bounds w -> poll_contract byte_bounds w rt ->
  arrives rt hs byte_entry (byte_template (choose_store n) d) (initial w) tick
    (byte_failure_pc (choose_store n)) v ->
  report_inputs w v.
Proof.
  intros Range Layout Poll Seen.
  destruct (byte_claim_table _ _ Range _ _ _ Layout Poll _ _ _ Seen)
    as (k & At & Intact & Valid & _).
  destruct (byte_reporting (choose_store n) _ Range) as (_ & _ & _ & Row).
  unfold report_row in Row. rewrite At in Row.
  rewrite !andb_true_iff, !has_origin_eq in Row.
  destruct Row as [[[Base Thread] Address] Lower].
  destruct (byte_stack_range _ Layout) as (Lo & Hi).
  assert (Frame : get_reg S64 RBP v = sp w - 8).
  { rewrite (holds_reg _ _ _ Valid _ _ Base).
    change (wrap S64 (sp w + -8) = sp w - 8). rewrite wrap_small by lia. lia. }
  split; [exact (conj (proj1 (keep_headers _ _ _ _ Intact)) Frame)|].
  split.
  - unfold effective_address. cbn [address_base address_displacement].
    rewrite Frame, wrap_small by lia.
    replace (sp w - 8 + -8) with (get_reg S64 RSP (initial w) + -16) by (unfold sp; lia).
    rewrite (known_slot_sound _ _ _ _ _ Valid Thread), input_word. reflexivity.
  - rewrite (holds_reg _ _ _ Valid _ _ Address), (holds_reg _ _ _ Valid _ _ Lower), !input_word.
    now split.
Qed.


(** ## Building the report

    The procedure reads and writes the same thread
    field. Both operations use the pointer reloaded
    from the spill slot. The final moves put the address,
    the lower word and the check record in call order. *)

Definition reported_pointer addr root descriptor t :=
  get_reg S64 RDI t = addr /\
  get_reg S64 RSI t = root /\
  get_reg S64 RDX t = wrap S64 descriptor.

Definition byte_report_arguments w :=
  reported_pointer (get_reg S64 RDX (initial w)) (get_reg S64 RCX (initial w)).

Lemma link_access w s :
  well_placed byte_bounds w -> byte_ready w ->
  mapped s = mapped (initial w) -> get_reg S64 RSI s = thread w ->
  accessible S64 (effective_address (mkAddress RSI 16) s) s = true.
Proof.
  intros Layout Ready Map Thread.
  pose proof (thread_top _ _ Layout). assert (0 <= thread w) by apply get_reg_range.
  unfold effective_address. cbn [address_base address_displacement].
  rewrite Thread, wrap_small by lia. apply (thread_mapped _ _ _ Ready Map); lia.
Qed.

Lemma report_pointer addr root rt hs tick pc v descriptor_name descriptor :
  get_reg S64 RAX v = addr ->
  get_reg S64 RCX v = root ->
  symbol_address rt descriptor_name = Some descriptor ->
  exists t, advances rt hs tick pc
    [Ordinary (IMov S64 (SReg RAX) RDI);
     Ordinary (IMov S64 (SReg RCX) RSI);
     Rip descriptor_name RDX] v t /\ reported_pointer addr root descriptor t.
Proof.
  intros Addr Root Descriptor.
  eapply advance_cons; [reflexivity|]. eapply advance_cons; [reflexivity|].
  eapply advance_cons; [cbn [audit_step]; rewrite Descriptor; reflexivity|].
  eexists. split; [reflexivity|]. unfold reported_pointer. repeat split.
  - rewrite !get_set_reg_other by discriminate. rewrite get_set_reg_same by reflexivity.
    cbn [source_value]. rewrite wrap_small by apply get_reg_range. exact Addr.
  - rewrite get_set_reg_other by discriminate. rewrite get_set_reg_same by reflexivity.
    cbn [source_value]. rewrite get_set_reg_other by discriminate.
    rewrite wrap_small by apply get_reg_range. exact Root.
  - apply get_set_reg_same. reflexivity.
Qed.

Lemma report_moves w rt hs tick pc v descriptor_name descriptor :
  get_reg S64 RAX v = get_reg S64 RDX (initial w) ->
  get_reg S64 RCX v = get_reg S64 RCX (initial w) ->
  symbol_address rt descriptor_name = Some descriptor ->
  exists t, advances rt hs tick pc
    [Ordinary (IMov S64 (SReg RAX) RDI);
     Ordinary (IMov S64 (SReg RCX) RSI);
     Rip descriptor_name RDX] v t /\ byte_report_arguments w descriptor t.
Proof.
  exact (report_pointer (get_reg S64 RDX (initial w)) (get_reg S64 RCX (initial w))
    rt hs tick pc v descriptor_name descriptor).
Qed.

Lemma report_sequence w rt hs tick pc v depth origin_name descriptor_name origin descriptor :
  8 <= depth <= 64 ->
  well_placed byte_bounds w -> byte_ready w -> report_inputs w v ->
  symbol_address rt origin_name = Some origin ->
  symbol_address rt descriptor_name = Some descriptor ->
  exists t, advances rt hs tick pc (report_ops depth origin_name descriptor_name) v t /\ byte_report_arguments w descriptor t.
Proof.
  intros Fits Layout Ready (Frame & Saved & Addr & Root) Origin Descriptor.
  unfold report_ops.
  eapply advance_cons; [cbn [audit_step step];
    rewrite (frame_slot_mapped _ _ (-8) Layout Ready Frame ltac:(lia)); reflexivity|].
  match goal with
  | |- exists t, advances _ _ _ _ _ ?state t /\ _ => set (u := state)
  end.
  assert (Thread : get_reg S64 RSI u = thread w).
  { unfold u. rewrite get_set_reg_same by reflexivity.
    rewrite Saved. apply wrap_small, get_reg_range. }
  assert (Link : accessible S64 (effective_address (mkAddress RSI 16) u) u = true).
  { apply (link_access _ u Layout Ready (proj1 Frame) Thread). }
  eapply advance_cons; [cbn [audit_step step]; rewrite Link; reflexivity|].
  eapply advance_cons.
  - cbn [audit_step step].
    match goal with
    | |- context [accessible _ _ ?state] =>
        rewrite (frame_slot_mapped _ state (- depth) Layout Ready Frame ltac:(lia))
    end. reflexivity.
  - eapply advance_cons; [cbn [audit_step]; rewrite Origin; reflexivity|].
    eapply advance_cons.
    + cbn [audit_step step].
      match goal with
      | |- context [accessible _ _ ?state] =>
          rewrite (frame_slot_mapped _ state (8 - depth) Layout Ready Frame ltac:(lia))
      end. reflexivity.
    + eapply advance_cons; [reflexivity|].
      eapply advance_cons.
      * cbn [audit_step step].
        match goal with
        | |- context [accessible _ _ ?state] =>
            rewrite (link_access _ state Layout Ready (proj1 Frame) Thread)
        end. reflexivity.
      * apply report_moves; [exact Addr|exact Root|exact Descriptor].
Qed.

Lemma report_runs w rt hs tick pc v origin descriptor :
  well_placed byte_bounds w -> byte_ready w -> report_inputs w v ->
  symbol_address rt byte_origin = Some origin ->
  symbol_address rt byte_descriptor = Some descriptor ->
  exists t, advances rt hs tick pc byte_failure_ops v t /\ byte_report_arguments w descriptor t.
Proof. apply report_sequence. lia. Qed.

(** ## The complete failed run

    An event at either payload instruction would give
    an arrival there. The failed IR check excludes such
    arrivals, even on a prefix that ends before the
    reporter. *)

Definition no_byte_payload form (tr : procedure_trace) :=
  forall tick v,
    nth_error tr tick <> Some (Z.of_nat (byte_store_pc form),v) /\
    nth_error tr tick <> Some (Z.of_nat (S (byte_reuse_pc form)),v).

Lemma rejected_trace n d w rt hs reason tr :
  0 <= d < 8 -> well_placed byte_bounds w -> poll_contract byte_bounds w rt ->
  argument_result w = Some (RTrap reason) ->
  loop_trace rt hs byte_entry (byte_template (choose_store n) d) (initial w) tr ->
  no_byte_payload (choose_store n) tr.
Proof.
  intros Range Layout Poll Trap Trace tick v. split; intro Event.
  - exact (proj1 (byte_rejected n d _ _ hs _ Range Layout Poll Trap tick _)
      (visit_arrives _ _ _ _ _ _ _ _ _ Trace Event)).
  - exact (proj2 (byte_rejected n d _ _ hs _ Range Layout Poll Trap tick _)
      (visit_arrives _ _ _ _ _ _ _ _ _ Trace Event)).
Qed.

Theorem byte_access_failure n d w rt hs reason origin descriptor :
  let form := choose_store n in
  0 <= d < 8 -> well_placed byte_bounds w -> poll_contract byte_bounds w rt ->
  byte_ready w -> argument_result w = Some (RTrap reason) ->
  symbol_address rt byte_origin = Some origin ->
  symbol_address rt byte_descriptor = Some descriptor ->
  exists fuel t before,
    let tr := before ++ [(Z.of_nat (byte_failure_pc form + 10),t)] in
    run_loop fuel rt hs byte_entry (byte_template form d) (initial w) =
      Some (AccessFailure,t,tr) /\
    byte_report_arguments w descriptor t /\ no_byte_payload form tr.
Proof.
  intros form Range Layout Poll Ready Trap Origin Descriptor.
  destruct (byte_failure_reached n _ _ _ hs _ Range Layout Poll Ready Trap) as (tick & v & Seen).
  pose proof (failure_inputs _ _ _ _ _ _ _ Range Layout Poll Seen) as Inputs.
  destruct (byte_reporting form _ Range) as (Unique & Decode & Call & _).
  destruct (report_runs _ _ hs tick (byte_failure_pc form) _ _ _ Layout Ready Inputs
    Origin Descriptor) as (t & Run & Args).
  pose proof (decoded_progress _ _ _ _ _ _ _ _ _ _ (decoded_range_at _ _ _ Decode)
    Seen Run) as Last.
  destruct (arrival_stop _ _ _ _ _ _ _ _ _ AccessFailure t Unique Last Call eq_refl)
    as (fuel & before & _ & Stop).
  exists fuel,t,before. split; [exact Stop|]. split; [exact Args|].
  exact (rejected_trace _ _ _ _ _ _ _ Range Layout Poll Trap
    (finished_trace _ _ _ _ _ _ _ _ _ Stop)).
Qed.
