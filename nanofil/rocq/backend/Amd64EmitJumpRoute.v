(** We turn each selected jump or void return into
    a certificate for its route through the emitted
    instructions. A branch test can use an allocated
    temporary in a register or on the stack. The
    stack case reads only the low four bytes of the
    slot into EAX. Neither path changes the tracked
    words needed by the two successors. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Layout EmitOps EmitInst Abi Emit Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64AuditWorld Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditDecode
  Amd64AuditAccess Amd64AuditPermit Amd64Poll Amd64AuditEffect Amd64AuditCheck Amd64AuditDirect
  Amd64AuditRegisters Amd64AuditSpans Amd64AuditTable Amd64AuditRun Amd64AuditABI
  Amd64AuditABIRun Amd64AuditWords Amd64EmitStable Amd64EmitReuse Amd64EmitLinear
  Amd64EmitTable Amd64EmitPath Amd64EmitLocal Amd64EmitChain
  Amd64Checks Amd64Guarded Amd64LoopGuard Amd64AuditGuard Amd64AuditFindGuard
  Amd64AuditOperand Amd64EmitSpan Amd64AuditArrival Amd64EmitBounds Amd64EmitHalf Amd64EmitPair Amd64EmitLinks
  Amd64EmitGraph Amd64EmitArrival Amd64EmitSequence Amd64EmitLayout
  Amd64AllocatedHome Amd64EmitFrame Amd64EmitBudget Amd64EmitStack RegsProof Amd64EmitHomes Amd64EmitSetup Amd64EmitSaves Amd64EmitHeader Amd64EmitInitialize Amd64EmitRestore Amd64EmitExit Amd64EmitFailure Amd64EmitPoll Amd64EmitRoute Amd64EmitJump Amd64EmitDestination Amd64EmitConditional.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition condition_lines rc x :=
  match nm_find x (rc_reg rc) with
  | Some h => [ins "test" "l" [reg (hreg32 h);reg (hreg32 h)]]
  | None => rload rc (Tmp x) W "a" ++ [ins "test" "l" [reg "eax";reg "eax"]]
  end.

Definition condition_rows rc x (k : knowledge) :=
  match nm_find x (rc_reg rc) with
  | Some _ => [Some k]
  | None => [Some k;Some k]
  end.

Lemma decode_condition_load d :
  fits_signed S32 (-d) = true ->
  audit_decode (ins "mov" "l" [mem (-d) "rbp";reg "eax"]) =
    Some (Ordinary (ILoad S32 (mkAddress RBP (-d)) RAX)).
Proof.
  intro Signed. lazy -[fits_signed Z.opp]. now rewrite Signed.
Qed.

Lemma condition_spill a code cx table pc k d :
  base_known k -> known_reg (words k) RAX = None -> fits_stack a d ->
  segment a code cx table pc k [ins "mov" "l" [mem (-d) "rbp";reg "eax"]]
    [Some k] (Some k).
Proof.
  intros Base Scratch [Positive [Bound Width]].
  set (op := Ordinary (ILoad S32 (mkAddress RBP (-d)) RAX)).
  assert (Safe : permission a k op = Some None).
  { change (check_operand a k op (mkAddress RBP (-d)) 4 Read = Some None).
    unfold check_operand. rewrite (stack_address _ _ Base).
    change (allow_frame a (stack_position d) 4 Read = Some None).
    unfold allow_frame, stack_position.
    assert (Lo : (-stack_depth a <=? -8 + -d) = true) by (apply Z.leb_le; lia).
    assert (Hi : (-8 + -d + 4 <=? 8) = true) by (apply Z.leb_le; lia).
    now rewrite Lo, Hi. }
  apply segment_next. eapply explain_less; [|exact (forget_scratch _ _ Scratch)].
  eapply (explain_instruction a code cx pc k k _ op);
    [exact (decode_condition_load _ Width)|apply learned_extends|].
  unfold local_transfer. now rewrite Safe.
Qed.

Theorem condition_test a code table rc n k x :
  active_frame a rc n -> usable_home rc x ->
  base_known k -> known_reg (words k) RAX = None ->
  sequence_ok a code (rc_cx rc) table k (condition_lines rc x) (condition_rows rc x k) (Some k).
Proof.
  intros Active Home Base Scratch. unfold condition_lines, condition_rows.
  unfold usable_home in Home. destruct (nm_find x (rc_reg rc)) as [h|] eqn:Place.
  - apply sequence_trailing; [exact I|]. destruct k as [[regs slots] cs]. destruct h; reflexivity.
  - destruct Home as (d & At & Valid). cbn [rload class_half]. rewrite Place.
    unfold with_slot. rewrite At. cbn [app].
    eapply (sequence_cons _ _ _ _ _ _ k); [exact I| |].
    + intro pc. exact (condition_spill _ _ _ _ _ _ _ Base Scratch (active_range _ _ _ _ Active (proj1 Valid))).
    + apply sequence_trailing; [exact I|]. destruct k as [[regs slots] cs]. reflexivity.
Qed.


(** ## The selected terminator

    A block can jump to a single destination, test
    a temporary or return without a result. We use
    the target's entry facts for each outgoing edge.
    The input row of a return must also supply the
    saved frame. *)

Inductive simple_jump rc : ejump -> Prop :=
| SimpleGoto t : simple_jump rc (EJumpPlain (PJump (JGoto t)))
| SimpleBranch x yes no : usable_home rc x ->
    simple_jump rc (EJumpPlain (PJump (JBranch (Tmp x) yes no)))
| SimpleReturn : simple_jump rc (EJumpPlain (PReturnVoid Plan.Registers)).

Definition jump_route rc from next ej (pre : knowledge) (dest : name -> knowledge) :=
  let cx := rc_cx rc in
  match ej with
  | EJumpPlain (PJump (JGoto t)) =>
      destination_route cx from t "j" next (dest (edge_label t))
  | EJumpPlain (PJump (JBranch (Tmp x) yes no)) =>
      before_route (condition_lines rc x) (condition_rows rc x pre)
        (branch_route cx from next yes no pre (dest (edge_label yes)) (dest (edge_label no)))
  | EJumpPlain (PReturnVoid Plan.Registers) =>
      straight_route (rframe_pop rc ++ rsuccess rc Plan.Registers) (exit_rows rc)
  | _ => straight_route [] []
  end.

Theorem jump_code rc from next ej pre dest :
  no_phis (rc_cx rc) -> simple_jump rc ej ->
  route_code (jump_route rc from next ej pre dest) = rejump_lines rc from next ej.
Proof.
  intros Empty Simple. destruct Simple; cbn [jump_route].
  - now rewrite destination_code.
  - rewrite before_code, branch_code by exact Empty. reflexivity.
  - rewrite straight_code. reflexivity.
Qed.

Definition ready_jump rc code table pre next out ej dest :=
  forall t, In t (ejump_targets ej) ->
    ready_destination rc code table pre next out t (dest (edge_label t)).

Theorem certified_jump a code table rc n pre from next out ej dest :
  active_frame a rc n -> simple_jump rc ej ->
  weaker pre (frame_state rc) = true -> known_reg (words pre) RAX = None ->
  ready_jump rc code table pre next out ej dest ->
  let r := jump_route rc from next ej pre dest in
  graph_edges code table (route_labels r) ->
  checked_route a code (rc_cx rc) table pre r out.
Proof.
  intros Active Simple Frame Scratch Edges. destruct Simple as [t|x yes no Home|].
  - intro r. exact (certified_destination _ _ _ _ _ _ from _ "j" _ _ _ Active
      (Edges _ (or_introl eq_refl))).
  - intros r Links. unfold r. cbn [jump_route]. eapply (route_before _ _ _ _ _ _ _ pre).
    + apply knowledge_order in Frame as [[Regs _] _].
      exact (condition_test _ _ _ _ _ _ _ Active Home (Regs RBP _ eq_refl) Scratch).
    + exact (certified_branch _ _ _ _ _ _ from _ _ _ _ _ _ Active
        (Edges _ (or_introl eq_refl)) (Edges _ (or_intror (or_introl eq_refl))) Links).
  - intros r _. apply route_straight. eapply sequence_enter; [|exact Frame].
    apply sequence_closed. exact (successful_exit _ _ _ _ _ Active).
Qed.


(** A local label identifies both the arm and its
    continuation. The same description works for
    every choice of the next block. *)
Definition local_input ej pre (dest : name -> knowledge) index :=
  match ej with
  | EJumpPlain (PJump (JGoto t)) => dest (edge_label t)
  | EJumpPlain (PJump (JBranch _ yes no)) =>
      if String.eqb index "t" then dest (edge_label yes)
      else if String.eqb index "f" then dest (edge_label no)
      else pre
  | _ => pre
  end.

Definition jump_index index := index = "j" \/ index = "t" \/ index = "f" \/ index = "jnz".

Lemma jump_locals rc from next ej pre dest f :
  simple_jump rc ej ->
  In f (route_labels (jump_route rc from next ej pre dest)) ->
  exists index tag, jump_index index /\ frag_name f = local_label (rc_cx rc) from index tag /\
    frag_start f = local_input ej pre dest index.
Proof.
  intro Simple. destruct Simple as [t|x yes no Home|]; [| |contradiction].
  - intro Here. exists "j", "poll". split; [now left|].
    exact (destination_local (rc_cx rc) from t "j" next (dest (edge_label t)) f Here).
  - intro Here. destruct (branch_locals (rc_cx rc) from next yes no pre
      (dest (edge_label yes)) (dest (edge_label no)) f Here) as [Y|[N|F]].
    + exists "t", "poll". split; [unfold jump_index; tauto|exact Y].
    + exists "f", "poll". split; [unfold jump_index; tauto|exact N].
    + exists "jnz", "false". split; [unfold jump_index; tauto|exact F].
Qed.
