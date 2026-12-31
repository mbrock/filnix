(** We prove that the argument moves establish the
    pointer representation for the selected body.
    RDX carries the address and RCX carries its
    lower bound. Integer arguments in R8 and R9
    must preserve both words of the pointer. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory.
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
  Amd64AllocatedHome Amd64EmitFrame Amd64EmitBudget Amd64EmitStack RegsProof Amd64EmitHomes Amd64EmitSetup Amd64EmitSaves Amd64EmitHeader Amd64EmitInitialize
  Amd64EmitEdges Amd64EmitLiveness Amd64EmitAllocation Amd64Survives Amd64AuditInterface
  Amd64WordSubset Amd64WordEvidence Amd64WordSelection Amd64WordContract Amd64WordState Amd64WordBody.
From Backend Require Import Amd64EmitOperand Amd64WordProbe.
From Backend Require Amd64Setjmp.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


(** ## Moving the pointer

    The address goes to its allocated register or
    spill slot. The lower bound always goes to a
    root slot. We can then forget any incoming
    registers that the body no longer needs. *)

Definition received_address rc p :=
  match nm_find p (rc_reg rc) with
  | Some h => track_register (incoming_frame rc) (home_register h) (Some address_origin_in)
  | None => saved_word (incoming_frame rc) (address_offset rc p) address_origin_in
  end.

Definition pointer_lines rc p :=
  rstore_key rc "rdx" (KTmp p) ++ slot_store (rc_cx rc) "rcx" (KLower (KTmp p)).

Definition pointer_rows rc p := [Some (incoming_frame rc); Some (received_address rc p)].

Lemma receive_address a code table rc n f p :
  placed_words a rc n f p ->
  sequence_ok a code (rc_cx rc) table (incoming_frame rc) (rstore_key rc "rdx" (KTmp p))
    [Some (incoming_frame rc)] (Some (received_address rc p)).
Proof.
  intros [Active Layout]. cbn [rstore_key]. unfold received_address.
  destruct (nm_find p (rc_reg rc)) as [h|] eqn:Place.
  - rewrite (proj2 (address_home _ _ _ Layout)).
    apply sequence_one; [exact I|]. intro pc.
    exact (full_move a code (rc_cx rc) table pc (incoming_frame rc) "rdx" _
      RDX _ eq_refl (home_spelling h)).
  - destruct (address_spilled _ _ _ Layout Place) as [Slot Valid].
    unfold slot_store, with_slot. rewrite Slot.
    apply sequence_one; [exact I|]. intro pc.
    exact (saved_write a code (rc_cx rc) table pc (incoming_frame rc) _ "rdx" RDX
      address_origin_in eq_refl (active_range _ _ _ _ Active (proj1 Valid)) eq_refl eq_refl
      (temporary_clear _ _ _ (active_ready _ _ _ Active) Valid)).
Qed.

Lemma received_slots rc p : slots (words (received_address rc p)) = address_slots rc p.
Proof. unfold received_address, address_slots. now destruct (nm_find p (rc_reg rc)). Qed.

Lemma received_register rc p r o :
  address_regs rc p true r = Some o -> known_reg (words (received_address rc p)) r = Some o.
Proof.
  pose proof (incoming_supplies rc) as Frame.
  apply knowledge_order in Frame as [[Regs _] _].
  unfold address_regs, received_address. destruct (nm_find p (rc_reg rc)) as [h|].
  - cbn [track_register words remember_reg known_reg].
    destruct (gpr_eqb r (home_register h)); [trivial|apply Regs].
  - apply Regs.
Qed.

Lemma completed_pointer rc p :
  weaker (saved_word (received_address rc p) (lower_offset rc p) lower_origin_in)
    (word_state rc p true []) = true.
Proof.
  apply knowledge_order. split; [split|intros c; contradiction].
  - intros r o Eq. exact (received_register _ _ _ _ Eq).
  - intros d o Hit. cbn [saved_word slots words]. rewrite received_slots. exact Hit.
Qed.

Lemma receive_pointer a code table rc n f p :
  placed_words a rc n f p ->
  sequence_ok a code (rc_cx rc) table (incoming_frame rc) (pointer_lines rc p)
    (pointer_rows rc p) (Some (word_state rc p true [])).
Proof.
  intro Placed.
  refine (sequence_join _ _ _ _ _ _ _ _ _ [Some (received_address rc p)] _
    (receive_address _ _ _ _ _ _ _ Placed) _).
  destruct Placed as [Active Layout]. unfold slot_store, with_slot. rewrite (lower_at _ _ _ Layout).
  apply sequence_one; [exact I|]. intro pc.
  eapply segment_weaken; [|apply completed_pointer].
  apply (saved_write _ _ _ _ _ _ _ _ RCX).
  - unfold base_known, received_address. destruct (nm_find p (rc_reg rc)) as [[]|]; reflexivity.
  - exact (active_range _ _ _ _ Active (proj1 (lower_valid _ _ _ Layout))).
  - reflexivity.
  - unfold received_address. destruct (nm_find p (rc_reg rc)) as [[]|]; reflexivity.
  - unfold clear_word. rewrite received_slots. exact (lower_fresh _ _ _ _ Layout (active_ready _ _ _ Active)).
Qed.


(** ## Moving the integer parameters

    A later parameter may never be read. Its incoming
    move still executes. The register validator
    separates its home from the pointer even in
    this case. *)

Definition argument_lines rc p ps :=
  pointer_lines rc p ++ integer_moves rc after_pointer (tl ps).

Definition argument_rows rc p ps :=
  pointer_rows rc p ++ incoming_rows (word_state rc p true []) (tl ps).

Theorem receive_arguments a code table rc n f p :
  placed_words a rc n f p -> word_parameters p (fn_params f) ->
  sequence_ok a code (rc_cx rc) table (incoming_frame rc) (argument_lines rc p (fn_params f))
    (argument_rows rc p (fn_params f)) (Some (word_state rc p true [])).
Proof.
  intros Placed Params. unfold argument_lines, argument_rows.
  eapply sequence_join; [exact (receive_pointer _ _ _ _ _ _ _ Placed)|].
  destruct Params as (tail & Shape & Fit). rewrite Shape. cbn [tl].
  eapply checked_integers; [exact (placed_activation _ _ _ _ _ Placed)|apply in_frame|
    exact after_pointer_registers|exact Fit|].
  intros c x Here. pose proof (proj1 Fit) as Args.
  apply Forall_forall with (x := (c,x)) in Args; [|exact Here].
  assert (Member : In (c,x) (fn_params f)) by (rewrite Shape; now right).
  assert (Scalar : scalar f x).
  { pose proof (parameter_def _ _ _ Member) as Typed. unfold integer_argument in Args.
    cbn [fst] in Args. destruct Args as [->| ->]; unfold scalar; auto. }
  apply (scalar_destination _ _ _ _ _ _ _ _ Placed Scalar).
  intros _. apply (input_register _ _ _ (placed_homes _ _ _ _ _ Placed) x Scalar).
  exact (in_map snd _ _ Member).
Qed.


(** ## The emitter's sequence at entry

    These signatures place every argument word in a
    register. A private entry needs no shim in this
    case. Both entry paths therefore reach the same
    moves after the frame is ready. *)

Lemma argument_moves rc p ps :
  word_parameters p ps ->
  let ws := fast_params ps in
  let '(ls,_,_) := typed_locations ws Plan.Registers in
  private_shim_acc ws ls [] = [] /\
  rtyped_incoming_acc rc true ws ls [] = [] /\
  rpublic_incoming_acc rc ws ls [] = argument_lines rc p ps /\
  rtyped_incoming_acc rc false ws ls [] = argument_lines rc p ps.
Proof.
  intros (tail & -> & Fit). exact (pointer_prologue rc p _ Fit).
Qed.


Definition word_entry p f pl :=
  word_parameters p (fn_params f) /\ pl_return pl = Plan.Registers /\
  pl_incoming pl = fast_params (fn_params f) /\ pl_sites pl = [].

Lemma validated_entry_plan md f p sy pl :
  Validate.valid md = Some true -> In (IFunc f) md -> supported_function p f ->
  lower_function sy f = Some pl -> word_entry p f (entry_plan f pl).
Proof.
  intros Valid Fn Sub Lower.
  pose proof (proj1 (word_plan _ _ _ _ _ Valid Fn Sub Lower)) as Ret.
  pose proof (lowered_words _ _ _ Lower) as Incoming.
  rewrite (proj2 (proj2 (supported_convention _ _ Sub))) in Incoming.
  pose proof (Amd64Setjmp.no_setjmp_sites _ _ _ Lower (proj1 (supported_convention _ _ Sub))) as Sites.
  unfold entry_plan, share_param_lowers. destruct (shared_flights f);
    exact (conj (proj1 Sub) (conj Ret (conj Incoming Sites))).
Qed.

Lemma word_shim (rc : rctx) p f pl :
  word_entry p f pl ->
  let '(ls,_,_) := typed_locations (pl_incoming pl) (pl_return pl) in
  private_shim_acc (pl_incoming pl) ls [] = [].
Proof.
  intros [Params [Ret [Ws _]]]. rewrite Ret, Ws.
  pose proof (argument_moves rc _ _ Params) as Moves.
  cbv zeta in Moves. destruct (typed_locations _ _) as [[ls _] _]. exact (proj1 Moves).
Qed.

Lemma incoming_lines rc p f pl :
  word_entry p f pl ->
  rentry_lines rc pl = opening_lines rc pl ++ argument_lines rc p (fn_params f).
Proof.
  intros [Params [Ret [Ws Sites]]].
  unfold rentry_lines, opening_lines, reservation_lines, initialize_lines, entry_snapshots.
  rewrite Ret, Ws, Sites. change (setjmp_snapshots _ _ (Liveness.nsort [])) with (@nil line). rewrite app_nil_r. pose proof (argument_moves rc _ _ Params) as Moves.
  cbv zeta in Moves. destruct (typed_locations _ _) as [[ls _] _].
  destruct Moves as [_ [Private [Public Direct]]].
  rewrite Private, Public, Direct. destruct (has_private_entry pl); rewrite <- !app_assoc; reflexivity.
Qed.

Definition entry_rows rc p f pl := opening_rows rc pl ++ argument_rows rc p (fn_params f).

Theorem word_prologue a code table rc p f pl :
  word_entry p f pl -> placed_words a rc (root_count pl) f p ->
  sequence_ok a code (rc_cx rc) table starts (rentry_lines rc pl) (entry_rows rc p f pl)
    (Some (word_state rc p true [])).
Proof.
  intros Convention Placed. rewrite (incoming_lines _ _ _ _ Convention).
  unfold entry_rows. eapply sequence_join.
  - exact (open_frame _ _ _ _ _ (placed_activation _ _ _ _ _ Placed)).
  - exact (receive_arguments _ _ _ _ _ _ _ Placed (proj1 Convention)).
Qed.
