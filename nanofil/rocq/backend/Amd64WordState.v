(** We turn a register assignment and the IR facts
    at a position into an AMD64 certificate row. A row
    records the pointer's two input words and the
    permissions established so far. We can drop the
    address register at its last use. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64AuditWorld Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditDecode
  Amd64AuditAccess Amd64AuditPermit Amd64Poll Amd64AuditEffect Amd64AuditCheck Amd64AuditDirect
  Amd64AuditRegisters Amd64AuditSpans Amd64AuditTable Amd64AuditRun Amd64AuditABI
  Amd64AuditABIRun Amd64AuditWords Amd64EmitStable Amd64EmitReuse Amd64EmitLinear
  Amd64EmitTable Amd64EmitPath Amd64EmitLocal Amd64EmitChain
  Amd64Checks Amd64Guarded Amd64LoopGuard Amd64AuditGuard Amd64AuditFindGuard
  Amd64AuditOperand Amd64EmitSpan Amd64AuditArrival Amd64EmitBounds Amd64EmitHalf Amd64EmitArrival
  Amd64AllocatedHome Amd64EmitFrame Amd64EmitBudget Amd64EmitStack RegsProof
  Amd64EmitHomes Amd64EmitEdges Amd64EmitLiveness Amd64EmitAllocation
  Amd64WordSubset Amd64WordEvidence Amd64WordSelection Amd64WordContract.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The address and the lower bound

    The incoming pointer occupies RDX and RCX. Its
    address moves to an allocated register or a spill
    slot. Its lower bound always has a [[root]] slot. *)

Definition address_origin_in := Origin RDX 0.
Definition lower_origin_in := Origin RCX 0.

Definition address_offset rc p :=
  match slot (rc_cx rc) (KTmp p) with Some d => d | None => 0 end.

Definition address_slots rc p :=
  match nm_find p (rc_reg rc) with
  | Some _ => frame_slots rc
  | None => stack_slot (address_offset rc p) address_origin_in :: frame_slots rc
  end.

Definition word_slots rc p :=
  stack_slot (lower_offset rc p) lower_origin_in :: address_slots rc p.

Definition address_regs rc p (keep : bool) r :=
  if keep then
    match nm_find p (rc_reg rc) with
    | Some h => if gpr_eqb r (home_register h) then Some address_origin_in else frame_register rc r
    | None => frame_register rc r
    end
  else frame_register rc r.

Definition word_state rc p keep cs :=
  Knowledge (Facts (address_regs rc p keep) (word_slots rc p)) cs.

Record placed_words a rc n f p : Prop := {
  placed_activation : active_frame a rc n;
  placed_homes : word_layout f p rc
}.

Lemma address_register rc p h cs :
  nm_find p (rc_reg rc) = Some h ->
  known_reg (words (word_state rc p true cs)) (home_register h) = Some address_origin_in.
Proof.
  intro Place. cbn [word_state words known_reg address_regs].
  now rewrite Place, gpr_eqb_refl.
Qed.

Lemma register_away rc p keep r :
  as_home r = None -> address_regs rc p keep r = frame_register rc r.
Proof.
  intro Outside. unfold address_regs.
  destruct keep; [|reflexivity]. destruct (nm_find p (rc_reg rc)) as [h|]; [|reflexivity].
  destruct (gpr_eqb r (home_register h)) eqn:Eq; [|reflexivity].
  apply gpr_eqb_eq in Eq. subst r. rewrite as_home_ok in Outside. discriminate.
Qed.

Lemma in_frame rc p keep cs :
  base_known (word_state rc p keep cs).
Proof. unfold base_known. cbn [word_state words known_reg]. now rewrite register_away. Qed.

Lemma scratch_register rc p keep cs r :
  as_home r = None -> In r caller_saved ->
  known_reg (words (word_state rc p keep cs)) r = None.
Proof.
  intros Away Scratch. cbn [word_state words known_reg].
  rewrite register_away by assumption. now apply across_call.
Qed.

Lemma written_scalar rc p keep cs h :
  writable_register rc h ->
  (keep = true -> nm_find p (rc_reg rc) <> Some h) ->
  known_reg (words (word_state rc p keep cs)) (home_register h) = None.
Proof.
  intros Ready Separate. cbn [word_state words known_reg]. unfold address_regs.
  rewrite (reserved_home _ _ Ready). destruct keep; [|reflexivity].
  destruct (nm_find p (rc_reg rc)) as [r|]; [|reflexivity].
  destruct (gpr_eqb (home_register h) (home_register r)) eqn:Eq; [|reflexivity].
  apply gpr_eqb_eq, home_register_injective in Eq. subst r. exfalso. now apply Separate.
Qed.


(** ## Retaining the argument through spills

    We need distinct locations for the pointer, the
    thread and the saved registers. A scalar spill can
    use any other temporary slot. We prove that it
    preserves the whole row. *)

Lemma address_spilled f rc p :
  word_layout f p rc -> nm_find p (rc_reg rc) = None ->
  slot (rc_cx rc) (KTmp p) = Some (address_offset rc p) /\
  temporary_slot rc (address_offset rc p).
Proof.
  intros Layout Missing.
  destruct (address_home _ _ _ Layout) as [Valid _]. unfold usable_home in Valid.
  rewrite Missing in Valid. destruct Valid as (d & Hit & Safe).
  unfold address_offset. now rewrite Hit.
Qed.

Lemma lower_fresh f rc p n :
  word_layout f p rc -> frame_ready rc n ->
  forall x, In x (address_slots rc p) ->
    separate_word (stack_position (lower_offset rc p)) 8 x = true.
Proof.
  intros Layout Ready. unfold address_slots.
  pose proof (lower_valid _ _ _ Layout) as Lower.
  destruct (nm_find p (rc_reg rc)) as [h|] eqn:Place.
  - exact (temporary_clear _ _ _ Ready Lower).
  - intros x [<-|Slot]; [|exact (temporary_clear _ _ _ Ready Lower x Slot)].
    destruct (address_spilled _ _ _ Layout Place) as [Hit Addr].
    apply aligned_apart; [exact (proj2 (proj1 Lower))|exact (proj2 (proj1 Addr))|].
    intro Eq. rewrite <- Eq in Hit. exact (lower_only _ _ _ Layout p Hit).
Qed.

Lemma distinct_words f rc p n :
  word_layout f p rc -> frame_ready rc n -> distinct_slots (word_slots rc p).
Proof.
  intros Layout Ready. apply next_fresh; [exact (lower_fresh _ _ _ _ Layout Ready)|].
  pose proof (frame_slots_unique _ _ Ready) as Saved.
  unfold address_slots. destruct (nm_find p (rc_reg rc)) as [h|] eqn:Place; [exact Saved|].
  apply next_fresh; [|exact Saved].
  exact (temporary_clear _ _ _ Ready (proj2 (address_spilled _ _ _ Layout Place))).
Qed.

Lemma spilled_origin f rc p n keep cs :
  word_layout f p rc -> frame_ready rc n -> nm_find p (rc_reg rc) = None ->
  known_slot (words (word_state rc p keep cs)) (stack_position (address_offset rc p)) =
    Some address_origin_in.
Proof.
  intros Layout Ready Place. apply slot_lookup; [exact (distinct_words _ _ _ _ Layout Ready)|].
  right. unfold address_slots. rewrite Place. now left.
Qed.

Lemma lower_origin f rc p n keep cs :
  word_layout f p rc -> frame_ready rc n ->
  known_slot (words (word_state rc p keep cs)) (stack_position (lower_offset rc p)) =
    Some lower_origin_in.
Proof.
  intros Layout Ready. apply slot_lookup; [exact (distinct_words _ _ _ _ Layout Ready)|now left].
Qed.

Lemma scalar_clear f rc p n keep cs v d :
  word_layout f p rc -> frame_ready rc n -> scalar f v ->
  slot (rc_cx rc) (KTmp v) = Some d -> temporary_slot rc d ->
  clear_word (word_state rc p keep cs) d.
Proof.
  intros Layout Ready Scalar At Valid x [<-|More].
  - apply aligned_apart; [exact (proj2 (proj1 Valid))| |].
    + exact (proj2 (proj1 (lower_valid _ _ _ Layout))).
    + intro Eq. subst d. exact (lower_only _ _ _ Layout v At).
  - unfold address_slots in More. destruct (nm_find p (rc_reg rc)) as [h|] eqn:Place.
    + exact (temporary_clear _ _ _ Ready Valid _ More).
    + destruct More as [<-|More]; [|exact (temporary_clear _ _ _ Ready Valid _ More)].
      destruct (address_spilled _ _ _ Layout Place) as [Ptr Addr].
      apply aligned_apart; [exact (proj2 (proj1 Valid))|exact (proj2 (proj1 Addr))|].
      intro Eq. subst d. exact (scalar_slot _ _ _ Layout v _ Scalar At Ptr).
Qed.


(** ## Changing the live set

    The destination may ask for fewer permissions than
    the current row supplies. It can also stop tracking
    the address. It always needs the saved frame, even
    on a path that calls the failure reporter. *)

Lemma keep_original f rc p keep r o :
  word_layout f p rc ->
  frame_register rc r = Some o -> address_regs rc p keep r = Some o.
Proof.
  intros Layout Old. unfold address_regs.
  destruct keep; [|exact Old]. destruct (nm_find p (rc_reg rc)) as [h|] eqn:Place; [|exact Old].
  destruct (gpr_eqb r (home_register h)) eqn:Same; [|exact Old].
  apply gpr_eqb_eq in Same. subst r.
  destruct (address_home _ _ _ Layout) as [Valid _]. unfold usable_home in Valid.
  rewrite Place in Valid. rewrite (reserved_home _ _ Valid) in Old. discriminate.
Qed.

Lemma includes_frame rc p : incl (frame_slots rc) (word_slots rc p).
Proof.
  intros x Hit. right. unfold address_slots. destruct (nm_find p (rc_reg rc)); [exact Hit|now right].
Qed.

Lemma keeps_frame f rc p keep cs :
  word_layout f p rc ->
  weaker (word_state rc p keep cs) (frame_state rc) = true.
Proof.
  intro Layout. apply knowledge_order. split; [split|intros x []].
  - intros r o. exact (keep_original _ _ _ _ _ _ Layout).
  - intros d o. apply includes_frame.
Qed.

Lemma smaller_state f rc p keep need cs ds :
  word_layout f p rc ->
  (need = true -> keep = true) -> incl ds cs ->
  weaker (word_state rc p keep cs) (word_state rc p need ds) = true.
Proof.
  intros Layout Live Claims. apply knowledge_order. split; [split|exact Claims].
  - intros r o Known. destruct need.
    + now rewrite (Live eq_refl).
    + exact (keep_original _ _ _ _ _ _ Layout Known).
  - intros d o. trivial.
Qed.

Lemma word_thread f rc p n keep cs :
  word_layout f p rc -> frame_ready rc n ->
  known_slot (words (word_state rc p keep cs)) (stack_position (thread_offset rc)) =
    Some (Origin RDI 0).
Proof.
  intros Layout Ready. apply slot_lookup; [exact (distinct_words _ _ _ _ Layout Ready)|].
  apply includes_frame. now left.
Qed.

Lemma header_skips_temporary rc d delta o :
  temporary_slot rc d -> cx_base (rc_cx rc) mod 8 = 0 ->
  (delta = 0 \/ delta = 8) ->
  separate_word (stack_position (header_offset rc delta)) 8 (stack_slot d o) = true.
Proof.
  intros [[Bound Mod] _] Aligned Which. unfold header_offset.
  apply aligned_apart; [|exact Mod|lia].
  destruct Which as [-> | ->]; rewrite Zminus_mod, Aligned; reflexivity.
Qed.

Lemma header_skips_words f rc p n keep cs delta :
  word_layout f p rc -> frame_ready rc n -> (delta = 0 \/ delta = 8) ->
  clear_word (word_state rc p keep cs) (header_offset rc delta).
Proof.
  intros Layout Ready Which x [<-|Other].
  - exact (header_skips_temporary _ _ _ _ (lower_valid _ _ _ Layout)
      (base_aligned _ _ Ready) Which).
  - unfold address_slots in Other. destruct (nm_find p (rc_reg rc)) as [h|] eqn:Place.
    + exact (header_clear _ _ _ Ready Which x Other).
    + destruct Other as [<-|More]; [|exact (header_clear _ _ _ Ready Which x More)].
      exact (header_skips_temporary _ _ _ _ (proj2 (address_spilled _ _ _ Layout Place))
        (base_aligned _ _ Ready) Which).
Qed.


(** A poll can change a caller-saved register. A live
    pointer in a register must have a callee-saved home.
    A spill needs no such condition. *)
Definition poll_home rc p (keep : bool) :=
  keep = true -> forall h, nm_find p (rc_reg rc) = Some h -> hreg_callee_saved h = true.

Lemma saved_away h :
  hreg_callee_saved h = true -> ~ In (home_register h) caller_saved.
Proof. destruct h; cbn [caller_saved In home_register hreg_callee_saved]; intuition discriminate. Qed.

Lemma word_after_call rc p keep cs :
  poll_home rc p keep ->
  forall r, In r caller_saved -> known_reg (words (word_state rc p keep cs)) r = None.
Proof.
  intros Safe r Caller. cbn [word_state words known_reg]. unfold address_regs.
  rewrite (across_call _ _ Caller). destruct keep; [|reflexivity].
  destruct (nm_find p (rc_reg rc)) as [h|] eqn:Place; [|reflexivity].
  destruct (gpr_eqb r (home_register h)) eqn:Same; [|reflexivity].
  apply gpr_eqb_eq in Same. subst r. exfalso.
  exact (saved_away _ (Safe eq_refl h Place) Caller).
Qed.
