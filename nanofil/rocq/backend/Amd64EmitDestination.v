(** We generate and check the route that the selected
    emitter takes to a successor. A poll adds a local
    label. If the destination comes next in the
    listing, the final jump disappears. Neither
    decision changes the facts needed there. *)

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
  Amd64AllocatedHome Amd64EmitFrame Amd64EmitBudget Amd64EmitStack RegsProof Amd64EmitHomes Amd64EmitSetup Amd64EmitSaves Amd64EmitHeader Amd64EmitInitialize Amd64EmitRestore Amd64EmitExit Amd64EmitFailure Amd64EmitPoll Amd64EmitRoute Amd64EmitJump.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


(** ## Edges without parallel moves

    A block without [[phi]] nodes does not require
    assignments on its incoming edges. The emitter
    consults a table of blocks, so we first recover
    this property from the table it built. *)

Definition no_phis cx :=
  forall l ps, block_phis cx l = Some ps -> ps = [].

Lemma empty_phis cx bs :
  cx_blocks cx = block_table bs 0 nm_empty ->
  Forall (fun b => pb_phis b = []) bs ->
  no_phis cx.
Proof.
  intros Table Empty l ps. unfold block_phis. rewrite Table.
  assert (Clean : forall i m,
    (forall j qs, nm_find l m = Some (j,qs) -> qs = []) ->
    forall j qs, nm_find l (block_table bs i m) = Some (j,qs) -> qs = []).
  { clear Table. induction Empty as [|b rest NoPhi Tail IH]; intros i m Good j qs.
    - apply Good.
    - cbn [block_table]. apply IH. intros k phis. rewrite nm_find_add.
      destruct (name_eqb l (pb_label b)); [intro Eq; injection Eq as _ <-; exact NoPhi|apply Good]. }
  destruct (nm_find _ _) as [[i qs]|] eqn:Here; [|discriminate].
  intro Hit. injection Hit as <-. refine (Clean _ _ _ _ _ Here).
  intros j more. rewrite nm_find_empty. discriminate.
Qed.

Lemma edge_moves rc from t tag :
  no_phis (rc_cx rc) ->
  redge_moves rc from t tag =
    match t with To _ => [] | Poll _ => rpollcheck (rc_cx rc) from tag end.
Proof.
  intro Empty. unfold redge_moves. destruct (block_phis _ _) as [ps|] eqn:Find; [|reflexivity].
  now rewrite (Empty _ _ Find).
Qed.

Lemma edge_plain rc from t tag :
  no_phis (rc_cx rc) ->
  (match redge_moves rc from t tag with [] => true | _ => false end) = negb (is_poll t).
Proof.
  intro Empty. rewrite edge_moves by exact Empty.
  destruct t; [reflexivity|]. unfold rpollcheck, slot_load, with_slot.
  destruct (slot (rc_cx rc) KThread); reflexivity.
Qed.

(** ## Emitting a route

    A fallthrough can have no instructions at all.
    After a poll, the local continuation label belongs
    to this route even when the following block starts
    immediately after that label. *)

Definition final_jump cx t next (k : knowledge) :=
  if to_next t next then straight_route [] []
  else straight_route [ins0 "jmp" [sym (block_label cx (edge_label t))]] [Some k].

Definition destination_route cx from t tag next k :=
  let finish := final_jump cx t next k in
  if is_poll t then
    let l := local_label cx from tag "poll" in
    join_routes (straight_route (poll_lines cx l) (poll_rows k)) l k finish
  else finish.

Lemma final_jump_code cx t next k :
  route_code (final_jump cx t next k) =
  if to_next t next then [] else [ins0 "jmp" [sym (block_label cx (edge_label t))]].
Proof. unfold final_jump. destruct (to_next t next); reflexivity. Qed.

Theorem destination_code rc from t tag next k :
  no_phis (rc_cx rc) ->
  route_code (destination_route (rc_cx rc) from t tag next k) =
    rselected_edge rc from t tag next.
Proof.
  intro Empty. unfold rselected_edge, redge, destination_route.
  rewrite (edge_moves _ _ _ _ Empty). destruct t as [l|l].
  - cbn [is_poll]. rewrite final_jump_code. now destruct (to_next _ _).
  - cbn [is_poll]. rewrite joined_code, straight_code, final_jump_code, poll_expansion.
    destruct (to_next _ _); [reflexivity|now rewrite <- app_assoc].
Qed.


(** ## Checking the route

    The destination supplies the requirement for
    every incoming path. On a poll edge this same
    requirement must survive the runtime call. A
    fallthrough must also agree with the position
    of the next label in the listing. *)

Record ready_destination rc code table pre next out t k : Prop := {
  edge_input : weaker pre k = true;
  edge_poll : is_poll t = true -> ready_poll rc k;
  edge_target : checked_edge weaker table k (label_pc code (block_label (rc_cx rc) (edge_label t))) = true;
  edge_fall : to_next t next = true -> out = Some k
}.

Lemma explicit_destination rc code table pre next out t k other :
  ready_destination rc code table pre next out t k ->
  ready_destination rc code table pre None other t k.
Proof.
  intros [Input Poll Target _]. constructor; [exact Input|exact Poll|exact Target|discriminate].
Qed.

Lemma jump_valid a rc code table pre next out t k :
  ready_destination rc code table pre next out t k ->
  checked_route a code (rc_cx rc) table k (final_jump (rc_cx rc) t next k) out.
Proof.
  intros [_ _ Target Falls]. unfold final_jump.
  destruct (to_next t next) eqn:Next; apply route_straight.
  - rewrite (Falls eq_refl). apply sequence_nil.
  - apply sequence_closed, sequence_one; [exact I|]. intro pc. now apply segment_jump.
Qed.

Theorem certified_destination a rc n code table pre from t tag next out k :
  active_frame a rc n ->
  ready_destination rc code table pre next out t k ->
  graph_edges code table (route_labels (destination_route (rc_cx rc) from t tag next k)) ->
  checked_route a code (rc_cx rc) table pre (destination_route (rc_cx rc) from t tag next k) out.
Proof.
  intros Active Ready Links.
  eapply route_enter; [|exact (edge_input _ _ _ _ _ _ _ _ Ready)].
  pose proof (jump_valid a _ _ _ _ _ _ _ _ Ready) as Last.
  unfold destination_route in *. destruct (is_poll t) eqn:Poll; [|exact Last].
  apply joined_edges in Links as [_ [Here _]].
  apply route_join; [|exact Last]. apply route_straight.
  exact (certified_poll _ _ _ _ _ _ _ Active (edge_poll _ _ _ _ _ _ _ _ Ready Poll) Here).
Qed.

Lemma destination_labels cx from t tag next k :
  route_labels (destination_route cx from t tag next k) =
  if is_poll t then label_route (local_label cx from tag "poll") k (final_jump cx t next k)
  else [].
Proof.
  unfold destination_route. destruct (is_poll t); [reflexivity|].
  unfold final_jump. now destruct (to_next _ _).
Qed.


Lemma destination_local cx from t tag next k f :
  In f (route_labels (destination_route cx from t tag next k)) ->
  frag_name f = local_label cx from tag "poll" /\ frag_start f = k.
Proof.
  rewrite destination_labels. destruct (is_poll t); [|contradiction].
  unfold final_jump. destruct (to_next _ _); intros [<-|[]]; now split.
Qed.
