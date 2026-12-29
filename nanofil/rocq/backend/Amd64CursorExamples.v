(** The compiled [read_byte] stores eight bytes with a checked
    pointer. In the next block it reads the fourth byte without
    another [[check]]. We inspect both words of the same pointer
    at the instruction that prepares this load. *)

From Stdlib Require Import String List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Abi Layout Regs Checks Compile Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Frame Amd64Checks Amd64Flow Amd64Procedure
  Amd64ProcedureFlow Amd64ProcedureLoop Amd64LoopTrace Amd64LoopGuard Amd64LoopOperand Amd64LoopAttempt
  Amd64NativeTransfer Amd64NativeReuseSetup Amd64NativeReuse Amd64NativeReuseSites
  Amd64StaticUsesMap Amd64RawAuthorityExamples Amd64ReuseAgreement Amd64ProcedureExamples
  Amd64LoopPredecessor Amd64NativeHeap Amd64AuditWorld Amd64AuditCheck Amd64Location
  Amd64CursorPermission Amd64CursorTransfer Amd64LocationPressure Amd64CursorByte
  Amd64CursorLocation Amd64CursorByteTransfer Amd64CursorPressure.
From Backend Require Amd64ByteFamily Amd64ByteSource.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## A visit through each layout

    The second program keeps seven integers live across
    the jump. Its larger frame holds a spill for the address
    and a separate slot for the lower word. We give both
    programs enough stack space for that frame. *)

Definition cursor_machine :=
  let s := read_back_machine 8192 2048 in
  mkMachine (regs s) (flags s) (bytes s)
    (fun p => ((3968 <=? p) && (p <? 4112)) || mapped s p).

Definition cursor_trace hs code := observe_at 72 byte_linkage hs code 0 5 cursor_machine.
Definition cursor_state hs code n := at_event cursor_machine (cursor_trace hs code) n.

Lemma cursor_arrival hs code n pc :
  label_pc code byte_entry = Some 5%nat ->
  option_map fst (nth_error (cursor_trace hs code) n) = Some (Z.of_nat pc) ->
  arrives byte_linkage hs byte_entry code cursor_machine n pc (cursor_state hs code n).
Proof.
  intros Start Event.
  assert (Trace : loop_trace byte_linkage hs byte_entry code cursor_machine (cursor_trace hs code)).
  { exists 5%nat. split; [exact Start|]. apply observe_at_path. }
  destruct (nth_error (cursor_trace hs code) n) as [[i u]|] eqn:Here; [|discriminate].
  injection Event as ->. exact (visit_arrives _ _ _ _ _ _ _ _ _ Trace Here).
Qed.

Definition cursor_world :=
  World cursor_machine (byte_heap (fun _ => 0)) (fun _ => false)
    (fun r => match r with RCX => Obj (global_id 8192) | _ => CNone end).

Local Lemma one_object base obj :
  object_region base (m_regions (objects cursor_world)) = Some obj ->
  base = global_id 8192 /\ obj = mkRegion (global_id 8192) 8208 Heap Live.
Proof.
  cbn [cursor_world objects byte_heap m_regions object_region r_id].
  destruct (oid_eqb (global_id 8192) base) eqn:Here; [|discriminate].
  apply oid_eqb_eq in Here. intro H. now injection H as <-.
Qed.

Lemma cursor_layout depth :
  8 <= depth <= 136 ->
  well_placed (CallBounds depth [RCX]) cursor_world.
Proof.
  intros Range. constructor.
  - change (8 <= depth <= 4104). lia.
  - vm_compute. discriminate.
  - vm_compute. discriminate.
  - right. vm_compute. discriminate.
  - intros base obj Here. destruct (one_object _ _ Here) as [-> ->].
    right. vm_compute. discriminate.
  - intros base obj Here. destruct (one_object _ _ Here) as [-> ->].
    right. vm_compute. discriminate.
  - intros base obj other reg Here There Different.
    destruct (one_object _ _ Here) as [-> _]. destruct (one_object _ _ There) as [-> _].
    contradiction.
  - intros base obj Here. destruct (one_object _ _ Here) as [-> ->]. vm_compute. discriminate.
  - intros base obj Here. destruct (one_object _ _ Here) as [-> ->].
    constructor; vm_compute; try split; try reflexivity; discriminate.
  - intros r [<-|[]]. exact (RegionRoot (objects cursor_world) (read_only cursor_world) (global_id 8192)
      (mkRegion (global_id 8192) 8208 Heap Live) eq_refl).
Qed.

(** ## The observed byte

    The model starts the machine with the argument at
    address 8192. We check that the load actually executes
    and writes eighteen to its destination. The two
    layouts use different destination registers. *)

Definition cursor_exercised a hs code first steps tick loc root dest :=
  let pc := (first + steps)%nat in
  let v := cursor_state hs code tick in
  arrives byte_linkage hs byte_entry code cursor_machine tick pc v /\
  effective_address (mkAddress RAX 0) v = 8195 /\
  exists u l t,
    arrives byte_linkage hs byte_entry code cursor_machine (tick-steps) first u /\
    location_word u loc = 8192 /\
    read_at S64 (bytes u) (get_reg S64 RBP u - root) = 8192 /\
    nth_error code pc = Some l /\
    cursor_payload a cursor_world byte_linkage (hs tick pc) l v RCX S8 (mkAddress RAX 0) Read 1 /\
    procedure_step byte_linkage (hs tick pc) l v = Some (Continue None,t) /\
    get_reg S64 dest t = 18.

Local Lemma sample_visit a hs code first steps tick loc root dest :
  let pc := (first + steps)%nat in
  let v := cursor_state hs code tick in
  well_placed a cursor_world ->
  caller_byte a byte_entry code first steps loc root 3 ->
  label_pc code byte_entry = Some 5%nat ->
  option_map fst (nth_error (cursor_trace hs code) tick) = Some (Z.of_nat pc) ->
  (match nth_error code pc with
   | Some l =>
      match procedure_step byte_linkage (hs tick pc) l v with
      | Some (Continue None,t) => get_reg S64 dest t = 18
      | _ => False
      end
   | None => False
   end) ->
  cursor_exercised a hs code first steps tick loc root dest.
Proof.
  intros pc v Layout All Start Event Step.
  pose proof (cursor_arrival _ _ _ _ Start Event) as Seen.
  assert (Poll : poll_contract a cursor_world byte_linkage) by (intros u t _; discriminate).
  destruct (All _ _ _ Layout Poll tick v Seen)
    as (_ & u & Before & Address & Lower & _ & _ & _ & Actual & _ & l & Line & Transfer).
  split; [exact Seen|]. split; [exact Actual|].
  fold pc in Line, Transfer. rewrite Line in Step.
  destruct (procedure_step _ _ _ _) as [[[ [target|] | why] t]|] eqn:Done;
    try contradiction.
  exists u,l,t. exact (conj Before (conj Address (conj Lower
    (conj Line (conj Transfer (conj Done Step)))))).
Qed.

Example register_byte_executes hs :
  cursor_exercised Amd64ByteFamily.byte_bounds hs emitted_byte_code 30 1 24
    (PmReg HR10) 32 R10.
Proof.
  eapply sample_visit.
  - apply cursor_layout. lia.
  - pose proof (byte_caller_transfer 305419896 3 ltac:(lia)) as All.
    assert (Code : Amd64ByteSource.byte_code 305419896 3 = emitted_byte_code)
      by (vm_compute; reflexivity).
    rewrite Code in All. exact All.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
Qed.

Example spill_byte_executes hs :
  cursor_exercised spill_bounds hs pressure_code 45 2 40 (PmSlot 16) 96 RAX.
Proof.
  eapply sample_visit.
  - apply cursor_layout. lia.
  - exact pressure_caller_transfer.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
Qed.
