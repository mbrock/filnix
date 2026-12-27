(** A write can stay inside the frame and still damage a
    saved register. We extend the procedure audit to check
    the calling convention at every return. We require each
    callee-saved register to hold its input word again.

    The leave instruction reloads the old frame pointer.
    We use the origin of the saved word only after proving
    that the machine reads the recorded slot. A write that
    hits even one byte can destroy this evidence. *)

From Stdlib Require Import List String ZArith Bool Lia.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64LoopAttempt Amd64AuditWorld Amd64AuditState
  Amd64AuditFacts Amd64AuditTransfer Amd64AuditDecode Amd64AuditRegisters
  Amd64AuditClaims Amd64AuditCheck Amd64AuditControl Amd64AuditRun.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Recovering the frame pointer

    The stack pointer changes during the pop. The memory
    operand uses the old frame pointer, so we look up its
    origin in the facts from before the step. *)

Definition saved_frame k := load_origin (words k) (mkAddress RBP 0).

Definition recover_frame op pre post :=
  match op with
  | Leave => Knowledge (remember_reg (words post) RBP (saved_frame pre)) (claims post)
  | _ => post
  end.

Lemma saved_frame_sound rt h a w pre v act t o :
  well_placed a w -> holds_all a w pre v ->
  audit_step rt h Leave v = Some (act,t) ->
  saved_frame pre = Some o -> get_reg S64 RBP t = word_of (initial w) o.
Proof.
  intros Layout (_ & Known & Inside & _) Step Found.
  pose proof (load_origin_sound _ _ _ (mkAddress RBP 0) _ _ Known Inside
    (proj2 (stack_extent _ _ Layout)) Found) as Saved.
  unfold effective_address in Saved. cbn [address_base address_displacement] in Saved.
  rewrite Z.add_0_r, wrap_small in Saved by apply get_reg_range.
  cbn [audit_step] in Step. destruct (accessible _ _ _); [|discriminate].
  injection Step as _ <-. rewrite get_set_reg_other by discriminate.
  rewrite get_set_reg_same by reflexivity.
  rewrite wrap_small by apply read_at_range. exact Saved.
Qed.

Lemma recover_frame_sound rt h a w op pre v act post t :
  well_placed a w -> holds_all a w pre v -> holds_all a w post t ->
  audit_step rt h op v = Some (act,t) -> holds_all a w (recover_frame op pre post) t.
Proof.
  intros Layout Pre Post Step. destruct op; try exact Post.
  destruct Post as (Safe & Regs & Inside & Claims).
  split; [exact Safe|]. split; [|exact (conj Inside Claims)].
  eapply remember_reg_sound; [exact Regs|intros; reflexivity|apply kept_slots_same; reflexivity|].
  intros o Known. exact (saved_frame_sound _ _ _ _ _ _ _ _ _ Layout Pre Step Known).
Qed.

(** ## Checking the return

    We test every register outside the list that the
    caller saves. That includes the stack pointer, which
    must point to the original return word before the pop. *)

Definition saves_restored k :=
  forallb (fun r => existsb (gpr_eqb r) caller_saved || at_input k r 0) all_regs.

Definition check_saves k op :=
  match op with Return => saves_restored k | _ => true end.

Definition with_saves (transfer : nat -> knowledge -> opcode -> option knowledge) pc k op :=
  if check_saves k op
  then option_map (recover_frame op k) (transfer pc k op)
  else None.

Lemma saves_restored_sound a w k v :
  holds_all a w k v -> saves_restored k = true -> kept_regs (initial w) v caller_saved.
Proof.
  intros (_ & Known & _) Test r Saved.
  unfold saves_restored in Test. rewrite forallb_forall in Test.
  specialize (Test r (all_regs_complete r)). apply orb_true_iff in Test as [Caller|Input].
  - apply existsb_exists in Caller as (q & Member & Eq).
    apply gpr_eqb_eq in Eq. subst q. contradiction.
  - exact (input_matches _ _ _ _ Known Input).
Qed.

Lemma with_saves_inv transfer pc k op post :
  with_saves transfer pc k op = Some post ->
  check_saves k op = true /\
  exists next, transfer pc k op = Some next /\ post = recover_frame op k next.
Proof.
  unfold with_saves. destruct (check_saves k op); [|discriminate].
  destruct (transfer pc k op) as [next|]; [|discriminate].
  intro Eq. injection Eq as <-. split; [reflexivity|]. exists next. now split.
Qed.

Theorem with_saves_preserves rt hs entry code a w transfer :
  well_placed a w ->
  transfer_preserves rt hs entry code (initial w) transfer (holds_all a w) ->
  transfer_preserves rt hs entry code (initial w) (with_saves transfer) (holds_all a w).
Proof.
  intros Layout Preserve n pc v pre l op post dst t Visit Line Decode Pre Transfer Step.
  destruct (with_saves_inv _ _ _ _ _ Transfer) as (_ & next & Next & ->).
  pose proof (Preserve _ _ _ _ _ _ _ _ _ Visit Line Decode Pre Next Step) as After.
  exact (recover_frame_sound _ _ _ _ _ _ _ _ _ _ Layout Pre After Step).
Qed.

(** ## The state seen by the caller

    A successful return pops the caller's return word.
    The stack pointer advances by eight in machine
    arithmetic and the other callee-saved registers
    retain their values from entry. *)

Record restored a w target t : Prop := {
  restored_memory : intact a w t;
  restored_target : target = read_at S64 (bytes (initial w)) (sp w);
  restored_stack : get_reg S64 RSP t = wrap S64 (sp w + 8);
  restored_registers : kept_regs (initial w) t (RSP :: caller_saved)
}.

Theorem checked_return rt h op a w pre v target t :
  holds_all a w pre v ->
  check_saves pre op = true ->
  audit_step rt h op v = Some (Stop (Returned target),t) ->
  restored a w target t.
Proof.
  intros Known Check Step.
  destruct (audit_ret _ _ _ _ _ _ Step) as [-> _].
  pose proof (saves_restored_sound _ _ _ _ Known Check) as Kept.
  assert (At : get_reg S64 RSP v = sp w).
  { apply Kept. cbn [caller_saved In]. intuition discriminate. }
  cbn [audit_step] in Step. rewrite At in Step.
  destruct (accessible _ _ _); [|discriminate]. injection Step as <- <-.
  constructor.
  - eapply preserves_trans; [exact (proj1 Known)|].
    apply preserves_same; reflexivity.
  - apply (intact_return _ _ _ (proj1 Known)).
  - apply get_set_reg_same. reflexivity.
  - intros r Saved. rewrite get_set_reg_other.
    + apply Kept. intro Member. apply Saved. now right.
    + intros ->. apply Saved. now left.
Qed.

Corollary callee_saved_values a w target t :
  restored a w target t ->
  forall r, In r [RBX; RBP; R12; R13; R14; R15] ->
    get_reg S64 r t = get_reg S64 r (initial w).
Proof.
  intros Restored r Saved. apply (restored_registers _ _ _ _ Restored).
  destruct Saved as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];
    cbn [caller_saved In]; intuition discriminate.
Qed.

(** If the address just above the return word fits in a
    register, the stack pointer holds that exact address. *)

Corollary restored_stack_exact a w target t :
  restored a w target t ->
  sp w + 8 < size_modulus S64 -> get_reg S64 RSP t = sp w + 8.
Proof.
  intros Restored Fits. rewrite (restored_stack _ _ _ _ Restored).
  apply wrap_small. unfold sp in *. pose proof (get_reg_range S64 RSP (initial w)). lia.
Qed.
