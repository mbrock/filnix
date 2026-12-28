(** We prove that the argument moves establish the
    pointer representation for the selected body.
    RDX carries the address and RCX carries its
    lower bound. If a third word arrives in R8, its
    destination must preserve the pointer. *)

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


(** ## Moving the optional integer parameter

    The second parameter may never be read. Its
    incoming move still executes. The register
    validator separates the two homes at entry,
    including this case. *)

Lemma receive_integer a code table rc n f p x :
  placed_words a rc n f p -> In (L,x) (fn_params f) ->
  let k := word_state rc p true [] in
  sequence_ok a code (rc_cx rc) table k (rstore_key rc "r8" (KTmp x)) [Some k] (Some k).
Proof.
  intros [Active Layout] Param k.
  assert (Value : scalar f x) by (left; exact (parameter_def _ _ _ Param)).
  pose proof (scalar_home _ _ _ Layout _ Value) as Home.
  pose proof (scalar_input _ _ _ Layout _ Param) as Full.
  unfold usable_home in Home. cbn [rstore_key].
  destruct (nm_find x (rc_reg rc)) as [h|] eqn:Place.
  - rewrite Full. apply sequence_one; [exact I|]. intro pc.
    eapply segment_weaken.
    + exact (full_move a code (rc_cx rc) table pc k "r8" _ R8 _ eq_refl (home_spelling h)).
    + apply drop_register. apply written_scalar; [exact Home|].
      intros _. exact (input_register _ _ _ Layout _ Param _ Place).
  - destruct Home as (d & At & Valid). unfold slot_store, with_slot. rewrite At.
    apply sequence_one; [exact I|]. intro pc.
    exact (scratch_write a code (rc_cx rc) table pc k _ "r8" R8 (in_frame _ _ _ _)
      (active_range _ _ _ _ Active (proj1 Valid)) eq_refl
      (scalar_clear _ _ _ _ _ _ _ _ Layout (active_ready _ _ _ Active) Value At Valid)).
Qed.

Definition extra_argument (ps : list (class * name)) :=
  match ps with _ :: (_,x) :: _ => Some x | _ => None end.

Definition argument_lines rc p ps :=
  pointer_lines rc p ++
  match extra_argument ps with Some x => rstore_key rc "r8" (KTmp x) | None => [] end.

Definition argument_rows rc p ps :=
  pointer_rows rc p ++
  match extra_argument ps with Some _ => [Some (word_state rc p true [])] | None => [] end.

Theorem receive_arguments a code table rc n f p :
  placed_words a rc n f p -> word_parameters p (fn_params f) ->
  sequence_ok a code (rc_cx rc) table (incoming_frame rc) (argument_lines rc p (fn_params f))
    (argument_rows rc p (fn_params f)) (Some (word_state rc p true [])).
Proof.
  intros Placed Params. unfold argument_lines, argument_rows.
  eapply sequence_join; [exact (receive_pointer _ _ _ _ _ _ _ Placed)|].
  destruct Params as [->|[x Ps]]; [apply sequence_nil|].
  rewrite Ps. apply (receive_integer _ _ _ _ _ _ _ x Placed). rewrite Ps. right. now left.
Qed.


(** ## The emitter's sequence at entry

    These signatures place every argument word in a
    register. A private entry needs no shim in this
    case. Both entry paths therefore reach the same
    moves after the frame is ready. *)

Definition argument_acc rc p acc :=
  rev_append (slot_store (rc_cx rc) "rcx" (KLower (KTmp p)))
    (rev_append (rstore_key rc "rdx" (KTmp p)) acc).

Lemma reverse_move {A} (xs acc : list A) :
  rev' (rev_append xs acc) = rev' acc ++ xs.
Proof.
  unfold rev'. rewrite <- !rev_alt, rev_append_rev, rev_app_distr, rev_involutive. reflexivity.
Qed.

Lemma argument_moves rc p ps :
  word_parameters p ps ->
  let ws := fast_params ps in
  let '(ls,_,_) := typed_locations ws Plan.Registers in
  private_shim_acc ws ls [] = [] /\
  rtyped_incoming_acc rc true ws ls [] = [] /\
  rpublic_incoming_acc rc ws ls [] = argument_lines rc p ps /\
  rtyped_incoming_acc rc false ws ls [] = argument_lines rc p ps.
Proof.
  intros [->|[x ->]].
  - split; [reflexivity|]. split; [reflexivity|].
    assert (Moves : rev' (argument_acc rc p []) = argument_lines rc p [(P,p)]).
    { unfold argument_acc, argument_lines. rewrite !reverse_move. cbn [extra_argument].
      now rewrite app_nil_r. }
    now split.
  - split; [reflexivity|]. split; [reflexivity|].
    assert (Moves : rev' (rev_append (rstore_key rc "r8" (KTmp x)) (argument_acc rc p [])) =
      argument_lines rc p [(P,p);(L,x)]).
    { unfold argument_acc, argument_lines. now rewrite !reverse_move. }
    now split.
Qed.


Definition word_entry p f pl :=
  word_parameters p (fn_params f) /\ pl_return pl = Plan.Registers /\
  pl_incoming pl = fast_params (fn_params f).

Lemma validated_entry_plan md f p sy pl :
  Validate.valid md = Some true -> In (IFunc f) md -> supported_function p f ->
  lower_function sy f = Some pl -> word_entry p f (entry_plan f pl).
Proof.
  intros Valid Fn Sub Lower.
  pose proof (proj1 (word_plan _ _ _ _ _ Valid Fn Sub Lower)) as Ret.
  pose proof (lowered_words _ _ _ Lower) as Incoming.
  rewrite (proj2 (proj2 (supported_convention _ _ Sub))) in Incoming.
  unfold entry_plan, share_param_lowers. destruct (shared_flights f);
    exact (conj (proj1 Sub) (conj Ret Incoming)).
Qed.

Lemma word_shim p f pl :
  word_entry p f pl ->
  let '(ls,_,_) := typed_locations (pl_incoming pl) (pl_return pl) in
  private_shim_acc (pl_incoming pl) ls [] = [].
Proof.
  intros [Params [Ret Ws]]. rewrite Ret, Ws.
  now destruct Params as [->|[x ->]].
Qed.

Lemma incoming_lines rc p f pl :
  word_entry p f pl ->
  rentry_lines rc pl = opening_lines rc pl ++ argument_lines rc p (fn_params f).
Proof.
  intros [Params [Ret Ws]].
  unfold rentry_lines, opening_lines, reservation_lines, initialize_lines.
  rewrite Ret, Ws. pose proof (argument_moves rc _ _ Params) as Moves.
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
