(** We prove that the branch certificate follows
    the choices of the selected emitter. Either arm
    can fall through, and either can poll. When both
    arms poll, an extra label separates the two
    paths. *)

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
  Amd64AllocatedHome Amd64EmitFrame Amd64EmitBudget Amd64EmitStack RegsProof Amd64EmitHomes Amd64EmitSetup Amd64EmitSaves Amd64EmitHeader Amd64EmitInitialize Amd64EmitRestore Amd64EmitExit Amd64EmitFailure Amd64EmitPoll Amd64EmitRoute Amd64EmitJump Amd64EmitDestination.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


(** ## The emitter's choices

    A direct conditional jump needs an arm without
    moves or a poll. If both arms qualify the compiler
    prefers to fall through to the next block. When
    neither qualifies it emits both sequences. *)

Definition false_arm cx from := local_label cx from "jnz" "false".

Definition test_route cond name (pre : knowledge) tail :=
  before_route (jump_if cond name) [Some pre] tail.

Definition branch_route cx from next yes no pre ky kn :=
  let ty := negb (is_poll yes) in
  let tn := negb (is_poll no) in
  let to_false := test_route Eq (block_label cx (edge_label no)) pre
    (destination_route cx from yes "t" next ky) in
  let second := destination_route cx from no "f" next kn in
  if to_next yes next && ty && tn then to_false
  else if ty then test_route Ne (block_label cx (edge_label yes)) pre second
  else if tn then to_false
  else test_route Eq (false_arm cx from) pre
    (join_routes (destination_route cx from yes "t" None ky) (false_arm cx from) pre second).

Lemma branch_code rc from next yes no pre ky kn :
  no_phis (rc_cx rc) ->
  route_code (branch_route (rc_cx rc) from next yes no pre ky kn) =
    rselected_branch rc Ne yes no from next.
Proof.
  intro Empty. unfold rselected_branch, branch_route. rewrite !edge_plain by exact Empty.
  cbn [negated]. unfold test_route.
  destruct (to_next yes next && negb (is_poll yes) && negb (is_poll no)) eqn:First.
  - rewrite before_code, destination_code by exact Empty.
    rewrite !andb_true_iff, !negb_true_iff in First.
    destruct First as [[Next Plain] _]. unfold rselected_edge. rewrite Next.
    rewrite edge_moves by exact Empty. destruct yes; [now rewrite app_nil_r|discriminate].
  - destruct (negb (is_poll yes)) eqn:Ty.
    + rewrite before_code, destination_code by exact Empty. reflexivity.
    + destruct (negb (is_poll no)) eqn:Tn.
      * rewrite before_code, destination_code by exact Empty. reflexivity.
      * rewrite before_code, joined_code, !destination_code by exact Empty.
        unfold rselected_edge, redge, false_arm. cbn [to_next]. now rewrite <- !app_assoc.
Qed.

(** ## The outgoing edges

    A conditional jump must justify the requirements
    of the target. It keeps all the current facts on
    fallthrough, so a different arm can use them for
    its own path. *)

Lemma branch_taken a code cx table pre target c :
  (c = Eq \/ c = Ne) ->
  checked_edge weaker table pre (label_pc code target) = true ->
  sequence_ok a code cx table pre (jump_if c target) [Some pre] (Some pre).
Proof.
  intros Either Edge. destruct Either as [-> | ->]; apply sequence_one; try exact I;
    intro pc; apply (segment_test _ _ _ _ _ _ _ _ target);
    [destruct pre; apply explain_local; reflexivity|exact Edge
    |destruct pre; apply explain_local; reflexivity|exact Edge].
Qed.


Lemma test_destination a rc n code table pre from next out c t k tag other ko :
  active_frame a rc n -> (c = Eq \/ c = Ne) -> is_poll other = false ->
  ready_destination rc code table pre next out other ko ->
  ready_destination rc code table pre next out t k ->
  let r := test_route c (block_label (rc_cx rc) (edge_label other)) pre
    (destination_route (rc_cx rc) from t tag next k) in
  graph_edges code table (route_labels r) ->
  checked_route a code (rc_cx rc) table pre r out.
Proof.
  intros Active Cond Plain [Strong _ Target _] Dest r Links.
  apply route_before with (mid := pre).
  - exact (branch_taken _ _ _ _ _ _ _ Cond (stronger_edge _ _ _ _ Strong Target)).
  - exact (certified_destination _ _ _ _ _ _ from _ tag _ _ _ Active Dest Links).
Qed.

Theorem certified_branch a rc n code table pre from next out yes no ky kn :
  active_frame a rc n ->
  ready_destination rc code table pre next out yes ky ->
  ready_destination rc code table pre next out no kn ->
  let r := branch_route (rc_cx rc) from next yes no pre ky kn in
  graph_edges code table (route_labels r) ->
  checked_route a code (rc_cx rc) table pre r out.
Proof.
  intros Active TrueArm FalseArm r.
  unfold r, branch_route. destruct (is_poll yes) eqn:Ty, (is_poll no) eqn:Tn;
    cbn [negb]; rewrite ?andb_false_r, ?andb_true_r.
  - intro Links. apply joined_edges in Links as [Left [Here Right]].
    eapply (route_before _ _ _ _ _ _ _ pre).
    + exact (branch_taken _ _ _ _ _ _ _ (or_introl eq_refl) Here).
    + apply route_join.
      * exact (certified_destination _ _ _ _ _ _ from _ "t" _ _ _ Active
          (explicit_destination _ _ _ _ _ _ _ _ _ TrueArm) Left).
      * exact (certified_destination _ _ _ _ _ _ from _ "f" _ _ _ Active FalseArm Right).
  - exact (test_destination _ _ _ _ _ _ from _ _ _ _ _ "t" _ _
      Active (or_introl eq_refl) Tn FalseArm TrueArm).
  - exact (test_destination _ _ _ _ _ _ from _ _ _ _ _ "f" _ _
      Active (or_intror eq_refl) Ty TrueArm FalseArm).
  - destruct (to_next yes next).
    + exact (test_destination _ _ _ _ _ _ from _ _ _ _ _ "t" _ _
        Active (or_introl eq_refl) Tn FalseArm TrueArm).
    + exact (test_destination _ _ _ _ _ _ from _ _ _ _ _ "f" _ _
        Active (or_intror eq_refl) Ty TrueArm FalseArm).
Qed.


(** ## Local labels of a conditional

    Each poll has a continuation that asks for the
    facts of its own successor. The branch to the
    start of the false arm must retain all facts
    available before the test. *)

Lemma branch_locals cx from next yes no pre ky kn f :
  In f (route_labels (branch_route cx from next yes no pre ky kn)) ->
  (frag_name f = local_label cx from "t" "poll" /\ frag_start f = ky) \/
  (frag_name f = local_label cx from "f" "poll" /\ frag_start f = kn) \/
  (frag_name f = false_arm cx from /\ frag_start f = pre).
Proof.
  unfold branch_route.
  destruct (to_next yes next && negb (is_poll yes) && negb (is_poll no)).
  - intro Here. left. exact (destination_local cx from yes "t" next ky f Here).
  - destruct (negb (is_poll yes)).
    + intro Here. right. left. exact (destination_local cx from no "f" next kn f Here).
    + destruct (negb (is_poll no)).
      * intro Here. left. exact (destination_local cx from yes "t" next ky f Here).
      * cbn [test_route before_route route_labels join_routes].
        intro Here. apply in_app_or in Here as [Left|[<-|Right]].
        -- left. exact (destination_local cx from yes "t" None ky f Left).
        -- right. right. now split.
        -- right. left. exact (destination_local cx from no "f" next kn f Right).
Qed.
