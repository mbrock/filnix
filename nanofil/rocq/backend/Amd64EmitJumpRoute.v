(** We turn each selected jump or return into
    a certificate for the emitted instructions. A
    branch can test a constant, a register or the
    low four bytes of a stack slot. The result
    of an integer function goes to RDX before
    the emitter restores the caller's registers. *)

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
  Amd64AllocatedHome Amd64EmitFrame Amd64EmitBudget Amd64EmitStack RegsProof Amd64EmitHomes Amd64EmitSetup Amd64EmitSaves Amd64EmitHeader Amd64EmitInitialize Amd64EmitRestore Amd64EmitExit Amd64EmitFailure Amd64EmitPoll Amd64EmitRoute Amd64EmitJump Amd64EmitDestination Amd64EmitConditional Amd64EmitOperand.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition condition_register rc v :=
  match v with Tmp x => nm_find x (rc_reg rc) | _ => None end.

Definition condition_lines rc v :=
  match condition_register rc v with
  | Some h => [ins "test" "l" [reg (hreg32 h);reg (hreg32 h)]]
  | None => rload rc v W "a" ++ [ins "test" "l" [reg "eax";reg "eax"]]
  end.

Definition condition_rows rc v (k : knowledge) :=
  match condition_register rc v with
  | Some _ => [Some k]
  | None => [Some k;Some k]
  end.

Theorem condition_test a code table rc n k v :
  active_frame a rc n -> has_operand rc v ->
  base_known k -> known_reg (words k) RAX = None ->
  sequence_ok a code (rc_cx rc) table k (condition_lines rc v) (condition_rows rc v k) (Some k).
Proof.
  intros Active Home Base Scratch. unfold condition_lines, condition_rows.
  destruct (condition_register rc v) as [h|].
  - apply sequence_trailing; [exact I|]. destruct k as [[regs slots] cs]. destruct h; reflexivity.
  - refine (sequence_join _ _ _ _ _ _ [Some k] k _ [Some k] _ _ _).
    + exact (scalar_source _ _ _ _ _ _ _ _ "a" RAX Active Home (or_introl eq_refl)
        Base Scratch (conj eq_refl eq_refl)).
    + apply sequence_trailing; [exact I|]. destruct k as [[regs slots] cs]. reflexivity.
Qed.

Lemma result_lines rc k v :
  k = W \/ k = L -> rret_value rc (RClass k) v = rload rc v k "d".
Proof. intros [->| ->]; reflexivity. Qed.


(** ## The selected terminator

    A block can jump to a single destination, test
    an integer or return to its caller. We use
    the target's entry facts for each outgoing edge.
    The input row of a return must also supply the
    saved frame. *)

Inductive simple_jump rc : ejump -> Prop :=
| SimpleGoto t : simple_jump rc (EJumpPlain (PJump (JGoto t)))
| SimpleBranch v yes no : has_operand rc v ->
    simple_jump rc (EJumpPlain (PJump (JBranch v yes no)))
| SimpleValue k v : (k = W \/ k = L) -> has_operand rc v ->
    simple_jump rc (EJumpPlain (PReturnValue (RClass k) v Plan.Registers))
| SimpleReturn : simple_jump rc (EJumpPlain (PReturnVoid Plan.Registers)).

Definition jump_route rc from next ej (pre : knowledge) (dest : name -> knowledge) :=
  let cx := rc_cx rc in
  match ej with
  | EJumpPlain (PJump (JGoto t)) =>
      destination_route cx from t "j" next (dest (edge_label t))
  | EJumpPlain (PJump (JBranch v yes no)) =>
      before_route (condition_lines rc v) (condition_rows rc v pre)
        (branch_route cx from next yes no pre (dest (edge_label yes)) (dest (edge_label no)))
  | EJumpPlain (PReturnValue (RClass k) v Plan.Registers) =>
      straight_route (rret_value rc (RClass k) v ++ rframe_pop rc ++ rsuccess rc Plan.Registers)
        (Some (frame_state rc) :: exit_rows rc)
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
  - rewrite before_code, branch_code by exact Empty. now destruct v.
  - rewrite straight_code. reflexivity.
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
  intros Active Simple Frame Scratch Edges. destruct Simple as [t|v yes no Home|k v Kind Home|].
  - intro r. exact (certified_destination _ _ _ _ _ _ from _ "j" _ _ _ Active
      (Edges _ (or_introl eq_refl))).
  - intros r Links. unfold r. cbn [jump_route]. eapply (route_before _ _ _ _ _ _ _ pre).
    + apply knowledge_order in Frame as [[Regs _] _].
      exact (condition_test _ _ _ _ _ _ _ Active Home (Regs RBP _ eq_refl) Scratch).
    + exact (certified_branch _ _ _ _ _ _ from _ _ _ _ _ _ Active
        (Edges _ (or_introl eq_refl)) (Edges _ (or_intror (or_introl eq_refl))) Links).
  - intros r _. apply route_straight. eapply sequence_enter; [|exact Frame].
    rewrite result_lines by exact Kind.
    refine (sequence_join _ _ _ _ _ _ [Some (frame_state rc)] (frame_state rc) _ (exit_rows rc) _ _ _).
    + exact (scalar_source _ _ _ _ _ (frame_state rc) _ _ "d" RDX Active Home Kind
        eq_refl eq_refl (conj eq_refl eq_refl)).
    + apply sequence_closed. exact (successful_exit _ _ _ _ _ Active).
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
  intro Simple. destruct Simple as [t|v yes no Home|k v Kind Home|]; [| |contradiction|contradiction].
  - intro Here. exists "j", "poll". split; [now left|].
    exact (destination_local (rc_cx rc) from t "j" next (dest (edge_label t)) f Here).
  - intro Here. destruct (branch_locals (rc_cx rc) from next yes no pre
      (dest (edge_label yes)) (dest (edge_label no)) f Here) as [Y|[N|F]].
    + exists "t", "poll". split; [unfold jump_index; tauto|exact Y].
    + exists "f", "poll". split; [unfold jump_index; tauto|exact N].
    + exists "jnz", "false". split; [unfold jump_index; tauto|exact F].
Qed.
