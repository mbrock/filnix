(** We check the procedure emitted by the ordinary register
    allocator. A payload operand must use a capability that
    came from an argument or from a successful allocation
    earlier on this execution. We recover the actual helper
    arguments, its result and the exact address and width
    of the operand.

    The proof also covers a visit in the complete file.
    We translate both the operand and its earlier allocation
    call to their positions in that file. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax.
From Backend Require Import Asm Plan Abi Layout Regs Compile Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Flow Amd64Procedure Amd64LoopAttempt Amd64Poll
  Amd64Labels Amd64Compiled Amd64CompiledMemory Amd64AuditWorld
  Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditEffect Amd64AuditEffectProof
  Amd64AuditPermit Amd64AuditCheck Amd64AuditControl Amd64AuditInterface
  Amd64AuditSafety Amd64AuditPiece Amd64AuditModule Amd64AuditSelected
  Amd64AuditAlloc Amd64AuditAllocFresh Amd64AuditAllocOriginal Amd64AuditAllocCall
  Amd64AuditAllocStep Amd64AuditAllocRun.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The origin of a permission

    The before and after cases use the same instruction
    checker. In the second case the extra root can justify
    an access only inside the new object. Neither case
    allows an indexed shadow transfer. *)

Definition allocation_entry rounds p :=
  let spec := entry_spec p in
  audit_allocation rounds (bounds spec) (entry_code p) (symbol spec) (context spec).

Definition allocation_direct op :=
  forall addr index, touches op <> IndexedRead addr index /\ touches op <> IndexedWrite addr index.

Definition allocation_invocation a w v op :=
  forall name, op = Invoke name ->
    (name = poll_helper /\ get_reg S64 RDI v = thread w) \/
    allocation_arguments a w name v.

Lemma allocation_operands a w event v row op post :
  allocation_reason a w event v row op post ->
  allocation_direct op /\ allocation_invocation a w v op.
Proof.
  intros [k stack _ [Convention Permission] _ _ |name _ -> Args _].
  - split.
    + intros addr index. split; intro Eq; rewrite Eq in Permission; contradiction.
    + intros name ->. left. destruct event; exact Convention.
  - split; [intros addr index; split; discriminate|].
    intros helper Eq. injection Eq as <-. now right.
Qed.

Definition prior_grant rt hs entry code a w tick p n need alignment :=
  exists e, allocation_occurred rt hs entry code a w tick e /\
    allocated_access w e p n need alignment.

Lemma prior_grant_result rt hs entry code a w tick p n need alignment :
  prior_grant rt hs entry code a w tick p n need alignment ->
  allocated_grant a w p n need alignment.
Proof. intros (e & (_ & Done & _) & Access). exists e. now split. Qed.

Lemma allocation_permissions sy f spec w rt hs entry code tick event v row op post addr n need :
  function_interface sy f = Some spec -> well_placed (bounds spec) w ->
  ~ In RAX (root_registers (bounds spec)) ->
  phase_history rt hs entry code (bounds spec) w tick event ->
  allocation_reason (bounds spec) w event v row op post ->
  touches op = Operand addr n need ->
  let p := effective_address addr v in
  extended_allowed (bounds spec) w p n need /\
  (area_of addr = Payload ->
    granted_by_argument sy f (bounds spec) w p n need (alignment_of op) \/
    prior_grant rt hs entry code (bounds spec) w tick p n need (alignment_of op)).
Proof.
  intros Spec Layout Free Past Reason Touch p.
  destruct Reason as [k stack _ [_ Permission] _ _|name _ -> _ _]; [|discriminate].
  rewrite Touch in Permission. destruct Permission as (Permit & PayloadOk & _).
  destruct event as [e|].
  - pose proof (proj1 (proj2 Past)) as Done. split.
    + exact (allocation_allowed _ _ _ _ _ _ Layout Done Free Permit).
    + intro User. destruct (allocation_permission _ _ _ _ _ _ _ Layout Done Free
        (PayloadOk User)) as [Original|New].
      * left. exact (argument_permission _ _ _ _ _ _ _ _ Spec Original).
      * right. exists e. now split.
  - split; [now left|]. intro User. left.
    exact (argument_permission _ _ _ _ _ _ _ _ Spec (PayloadOk User)).
Qed.

(** ## Each visit to the procedure

    The memory guarantee applies before a faulting access
    and after every successful step. A return must recover
    the original target and callee-saved registers even if
    the allocator has mapped new memory. *)

Definition allocation_safe_entry sy f spec code :=
  forall w rt hs, well_placed (bounds spec) w -> poll_contract (bounds spec) w rt ->
  allocation_contract (bounds spec) w rt ->
  forall tick pc v, arrives rt hs (symbol spec) code (initial w) tick pc v ->
    extends_intact (bounds spec) w v /\
    forall name suffix args, nth_error code pc = Some (Ins name suffix args) ->
    exists op, audit_decode (Ins name suffix args) = Some op /\
      allocation_direct op /\ allocation_invocation (bounds spec) w v op /\
      (forall addr n need, touches op = Operand addr n need ->
        let p := effective_address addr v in
        extended_allowed (bounds spec) w p n need /\
        (area_of addr = Payload ->
          granted_by_argument sy f (bounds spec) w p n need (alignment_of op) \/
          prior_grant rt hs (symbol spec) code (bounds spec) w tick p n need (alignment_of op))) /\
      forall act t, procedure_step rt (hs tick pc) (Ins name suffix args) v = Some (act,t) ->
        instruction_effect v t op /\ extends_intact (bounds spec) w t /\
        forall target, act = Stop (Returned target) -> extends_restored (bounds spec) w target t.

Theorem allocation_entry_permissions sy f spec rounds code :
  function_interface sy f = Some spec ->
  audit_allocation rounds (bounds spec) code (symbol spec) (context spec) = true ->
  allocation_safe_entry sy f spec code.
Proof.
  intros InterfaceOf Checked w rt hs Layout Poll Handler tick pc v Seen.
  destruct (allocation_checked _ _ _ _ _ Checked) as [Free Table].
  destruct (allocation_reached _ _ _ _ _ _ _ _ Layout Poll Handler Free Table _ _ _ Seen)
    as (row & Holds & Certified).
  split; [exact (allocation_intact _ _ _ _ _ _ _ _ _ Layout Free Holds)|].
  intros name suffix args At.
  destruct (certified_instruction _ _ _ _ _ _ _ _ _ Certified At)
    as (op & post & Decode & Accepted & _).
  destruct (allocation_accepted _ _ _ _ _ _ _ _ _ _ _ _ _ Layout Poll Handler Free
    Seen Holds Accepted) as (event & Past & Known & Reason).
  destruct (allocation_operands _ _ _ _ _ _ _ Reason) as [Direct Calls].
  exists op. split; [exact Decode|]. split; [exact Direct|]. split; [exact Calls|]. split.
  - intros addr n need Touch.
    exact (allocation_permissions _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      InterfaceOf Layout Free Past Reason Touch).
  - intros act t Step. rewrite (audit_decode_sound rt _ _ _ _ Decode) in Step.
    split; [exact (audit_effect _ _ _ _ _ _ Step)|]. split.
    + pose proof (allocation_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        Layout Poll Handler Free Seen At Decode Past Known Reason Step) as After.
      exact (allocation_intact _ _ _ _ _ _ _ _ _ Layout Free After).
    + intros target ->.
      exact (allocation_return _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout Free Past Known Reason Step).
Qed.

(** ## The same execution in the complete file

    The earlier allocation need not be adjacent to the
    access. We translate the whole path up to that call,
    preserving the instruction count and each choice of
    undefined flags. *)

Lemma allocation_visit before code after rt hs entry s tick pc v :
  unique_labels (before ++ code ++ after) = true ->
  arrives rt (piece_choices before hs) entry code s tick pc v ->
  arrives rt hs entry (before ++ code ++ after) s tick (List.length before + pc) v.
Proof.
  intros Unique Visit. induction Visit as
    [pc Entry|tick pc u name Seen IH At|tick pc u name suffix args dst t next Seen IH At Step Next].
  - apply ArriveEntry. exact (piece_label _ _ _ _ _ Unique Entry).
  - rewrite Nat.add_succ_r. eapply ArriveLabel; [exact IH|].
    rewrite piece_line by (apply nth_error_Some; congruence). exact At.
  - eapply ArriveNext; [exact IH| |exact Step|exact (piece_successor _ _ _ _ _ _ Unique Next)].
    rewrite piece_line by (apply nth_error_Some; congruence). exact At.
Qed.

Lemma prior_grant_file before code after rt hs entry a w tick p n need alignment :
  unique_labels (before ++ code ++ after) = true ->
  prior_grant rt (piece_choices before hs) entry code a w tick p n need alignment ->
  prior_grant rt hs entry (before ++ code ++ after) a w tick p n need alignment.
Proof.
  intros Unique (e & (Event & Done & earlier & pc & l & Time & Seen & At & Decode & Step) & Access).
  exists e. split; [|exact Access]. split; [exact Event|]. split; [exact Done|].
  exists earlier,(List.length before + pc),l. split; [exact Time|].
  split; [exact (allocation_visit _ _ _ _ _ _ _ _ _ _ Unique Seen)|].
  rewrite piece_line by (apply nth_error_Some; congruence). now repeat split.
Qed.

Theorem allocation_control_sound rounds outputs item p sy :
  selected_control_for allocation_helpers outputs item p ->
  function_interface sy (entry_function p) = Some (entry_spec p) ->
  allocation_entry rounds p = true ->
  allocation_safe_entry sy (entry_function p) (entry_spec p) (entry_code p) /\
  allocation_safe_entry sy (entry_function p) (entry_spec p) (entry_file p).
Proof.
  intros (Whole & Unique & _ & Confined & _) InterfaceOf Checked.
  pose proof (allocation_entry_permissions _ _ _ _ _ InterfaceOf Checked) as Piece.
  split; [exact Piece|]. rewrite Whole in Unique |- *.
  intros w rt hs Layout Poll Handler tick pc v Seen.
  destruct (Confined _ _ _ _ _ _ Seen) as (off & -> & Inside & Here).
  destruct (Piece _ _ _ Layout Poll Handler _ _ _ Here) as (Safe & Instructions).
  split; [exact Safe|]. intros name suffix args At. rewrite piece_line in At by exact Inside.
  destruct (Instructions _ _ _ At) as (op & Decode & Direct & Calls & Permit & Effects).
  exists op. split; [exact Decode|]. split; [exact Direct|]. split; [exact Calls|].
  split; [|exact Effects]. intros addr n need Touch q.
  destruct (Permit _ _ _ Touch) as [Allowed Grants]. split; [exact Allowed|]. intro PayloadUse.
  destruct (Grants PayloadUse) as [Input|Prior]; [now left|].
  right. exact (prior_grant_file _ _ _ _ _ _ _ _ _ _ _ _ _ Unique Prior).
Qed.

(** ## From unchecked IR

    We retain the original compiler result, including the
    final IR guarantees and all the emitted pieces. The
    extra checker selects the requested procedure from
    those same pieces. *)

Definition compile_allocation rounds mode source item :=
  match compile_allocated_checks mode source with
  | Pieces ps =>
      match force_pieces ps, final_module mode source with
      | Some outputs, Some md => select_entry_for allocation_helpers rounds
          (allocation_entry rounds) md outputs item
      | _,_ => None
      end
  | _ => None
  end.

Theorem compile_allocation_sound rounds mode source item p :
  compile_allocation rounds mode source item = Some p ->
  exists md outputs, final_module mode source = Some md /\
    compile_allocated_checks mode source = Pieces (module_code_allocated md) /\
    force_pieces (module_code_allocated md) = Some outputs /\
    memory_guarantees md outputs /\
    selected_at md outputs item p /\ selected_control_for allocation_helpers outputs item p /\
    allocation_safe_entry (module_symbols md) (entry_function p) (entry_spec p) (entry_code p) /\
    allocation_safe_entry (module_symbols md) (entry_function p) (entry_spec p) (entry_file p).
Proof.
  unfold compile_allocation.
  destruct (compile_allocated_checks _ _) as [| |parts] eqn:Build; try discriminate.
  destruct (force_pieces parts) as [outputs|] eqn:Forced; [|discriminate].
  destruct (compiled_memory _ _ _ _ (or_introl Build) Forced) as (md & Final & Same & Proofs).
  rewrite Final. intro Selected.
  destruct (select_entry_for_sound _ _ _ _ _ _ _ Selected) as (At & Control & Good).
  exists md,outputs. split; [reflexivity|]. split; [now rewrite Same|].
  split; [now rewrite <- Same|]. split; [exact Proofs|]. split; [exact At|]. split; [exact Control|].
  exact (allocation_control_sound _ _ _ _ _ Control (proj1 (proj2 (proj2 At))) Good).
Qed.

(** The new header and payload fit in the machine address
    space. A store through the new root cannot overlap the
    saved return address because the allocation is disjoint
    from the caller's stack. *)

Local Open Scope Z_scope.

Lemma extended_operand_bounds a w p n need :
  well_placed a w -> 0 < n -> extended_allowed a w p n need ->
  0 <= p /\ p + n <= size_modulus S64 /\
  (need = Write -> p + n <= sp w \/ sp w + 8 <= p).
Proof.
  intros Layout Width [Original|(e & Done & Permission)].
  - destruct (in_address_space _ _ _ _ _ Layout Width Original) as [Lo Hi].
    split; [exact Lo|]. split; [exact Hi|]. intros ->.
    exact (allowed_write_return _ _ _ _ Layout Original).
  - pose proof (allocation_extent e). pose proof (alloc_address _ _ _ Done).
    pose proof (alloc_stack _ _ _ Done). pose proof (stack_extent _ _ Layout).
    change (size_modulus S64) with (2 ^ 64).
    destruct Permission as [(-> & Lo & Hi)|(al & Lo & Hi & Access)]; intuition lia.
Qed.
