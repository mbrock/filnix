(** We check one native procedure from its entry label.
    The input is a list of assembly lines. The checker
    follows branches, records where words came from and
    recognizes the tests immediately preceding an instruction.

    If the checker accepts, every instruction that the
    procedure runner reaches has a known memory effect.
    The proof includes attempts that fault, every iteration
    of a loop and every choice of undefined flags. *)

From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate Runtime Coverage.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Checks Amd64Flow Amd64Procedure Amd64Access
  Amd64Guarded Amd64NativePolicy Amd64NativeHeader Amd64NativeObject Amd64NativeHeap Amd64AuditWorld
  Amd64AuditState Amd64AuditFacts Amd64AuditGuard
  Amd64AuditClaims Amd64NativeRenew Amd64AuditFindGuard Amd64LoopAttempt
  Amd64AuditSpans Amd64AuditEffect Amd64AuditDecode
  Amd64AuditAccess Amd64AuditRegisters
  Amd64AuditPermit Amd64AuditTransfer Amd64AuditEffectProof Amd64AuditWords Amd64Poll
  Amd64AuditCheck Amd64AuditDirect Amd64AuditControl Amd64AuditDecodeProof.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Checking all control flow edges

    The analysis proposes one set of facts per line. A
    separate pass checks the proposed table against the
    entry point and every possible successor. The number
    of inference rounds never limits the run of the program. *)

Definition audit_transfer a code cx pc pre op :=
  let k := learn a code pc cx pre in
  option_map (fun stack => propagate op stack k) (check_permission a code pc cx k op).

Definition check_table a code entry cx :=
  check_control code entry starts weaker (audit_transfer a code cx).

Definition propose rounds a code entry cx :=
  infer_table rounds code entry starts weaker (audit_transfer a code cx) common.

Definition audit rounds a code entry cx :=
  check_table a code entry cx (propose rounds a code entry cx).

Lemma approved_step_evidence a w code cx pc v pre op post :
  well_placed a w ->
  guard_evidence code pc v ->
  holds_all a w pre v ->
  audit_transfer a code cx pc pre op = Some post ->
  exists stack k, holds_all a w k v /\
    permitted a w v op stack /\ post = propagate op stack k.
Proof.
  intros Layout Seen Before Accepted.
  pose proof (learn_from_evidence _ _ _ _ _ cx _ Layout Seen Before) as Known.
  unfold audit_transfer in Accepted. cbv zeta in Accepted.
  destruct (check_permission a code pc cx (learn a code pc cx pre) op) as [stack|] eqn:Test;
    [|discriminate].
  injection Accepted as <-.
  exists stack,(learn a code pc cx pre).
  exact (conj Known (conj (check_from_evidence _ _ _ _ _ _ _ _ _ Layout Seen Known Test) eq_refl)).
Qed.

Lemma approved_step_from a w rt hs entry code cx n pc v pre op post s :
  well_placed a w ->
  arrives rt hs entry code s n pc v ->
  holds_all a w pre v ->
  audit_transfer a code cx pc pre op = Some post ->
  exists stack k, holds_all a w k v /\
    permitted a w v op stack /\ post = propagate op stack k.
Proof.
  intros Layout Seen. exact (approved_step_evidence a w code cx pc v pre op post
    Layout (arrival_evidence _ _ _ _ _ _ _ _ Seen)).
Qed.

Lemma approved_step a w rt hs entry code cx n pc v pre op post :
  well_placed a w ->
  arrives rt hs entry code (initial w) n pc v ->
  holds_all a w pre v ->
  audit_transfer a code cx pc pre op = Some post ->
  exists stack k, holds_all a w k v /\
    permitted a w v op stack /\ post = propagate op stack k.
Proof.
  exact (approved_step_from a w rt hs entry code cx n pc v pre op post (initial w)).
Qed.

Theorem edge_safe a w rt hs entry code cx :
  well_placed a w -> poll_contract a w rt ->
  transfer_preserves rt hs entry code (initial w) (audit_transfer a code cx) (holds_all a w).
Proof.
  intros Layout Contract n pc v pre l op post dst t Seen At Decode Known Ack Step.
  destruct (approved_step _ _ _ _ _ _ _ _ _ _ _ _ _ Layout Seen Known Ack)
    as (stack & k & All & Permit & ->).
  exact (propagate_sound _ _ _ _ _ _ _ _ _ _ Layout Contract All Permit Step).
Qed.

(** ## The last word

    An instruction that returns must find the original stack
    pointer. The return address has kept its entry value,
    even if a caller supplied that address as a pointer. *)

Lemma audit_ret rt h op v p t :
  audit_step rt h op v = Some (Stop (Returned p),t) ->
  op = Return /\ p = read_at S64 (bytes v) (get_reg S64 RSP v).
Proof.
  destruct op; cbn [audit_step]; try discriminate.
  all: match goal with
    | |- context [if ?c then _ else _] => destruct c
    | |- context [match ?r with _ => _ end] => destruct r
    | |- context [option_map _ ?r] => destruct r
    end; try discriminate.
  intro Step. injection Step as <- <-. now split.
Qed.

Lemma return_matches rt h op a w v stack p t :
  intact a w v -> permitted a w v op stack ->
  audit_step rt h op v = Some (Stop (Returned p),t) ->
  p = read_at S64 (bytes (initial w)) (sp w).
Proof.
  intros Safe [Convention _] Out.
  destruct (audit_ret _ _ _ _ _ _ Out) as [-> ->].
  cbn [respects] in Convention. rewrite Convention. now apply (intact_return a).
Qed.

(** ## Every attempted instruction

    The decoder supplies the actual base register, displacement
    and width. We can therefore ask about a payload address
    without assuming a corresponding IR state at this point.
    Neither the heap bytes nor the pointer addresses must be
    valid for the checker to establish this result. *)

Definition safe_attempt rt h a w l v :=
  exists op stack,
    audit_decode l = Some op /\ permitted a w v op stack /\
    (forall addr n need, touches op = Operand addr n need ->
      let p := effective_address addr v in
      allowed a w p n need /\ 0 < n /\ 0 <= p /\ p + n <= size_modulus S64 /\
      (area_of addr = Payload ->
        admitted_payload a w p n need (alignment_of op)) /\
      (all_mapped (Z.to_nat n) (mapped v) p = false ->
        procedure_step rt h l v = None)) /\
    forall act t, procedure_step rt h l v = Some (act,t) ->
      instruction_effect v t op /\ intact a w t /\
      forall p, act = Stop (Returned p) ->
        p = read_at S64 (bytes (initial w)) (sp w).

Definition procedure_safe a code entry :=
  forall w rt hs, well_placed a w -> poll_contract a w rt ->
  forall n pc v, arrives rt hs entry code (initial w) n pc v ->
    intact a w v /\
    forall name suffix args, nth_error code pc = Some (Ins name suffix args) ->
      safe_attempt rt (hs n pc) a w (Ins name suffix args) v.

Lemma checked_attempt rt h a w l v k op stack :
  well_placed a w -> poll_contract a w rt ->
  holds_all a w k v -> audit_decode l = Some op -> permitted a w v op stack ->
  safe_attempt rt h a w l v.
Proof.
  intros Layout Contract Known Decode Approved.
  exists op,stack. split; [exact Decode|]. split; [exact Approved|].
  rewrite (audit_decode_sound rt h _ _ v Decode).
  split.
  - intros addr n need Foot p. destruct Approved as [_ Permit].
    rewrite Foot in Permit. destruct Permit as (Ok & PayloadOk & _).
    pose proof (operand_positive _ _ _ _ Foot) as Width.
    destruct (in_address_space _ _ _ _ _ Layout Width Ok) as [Lo Hi].
    split; [exact Ok|]. split; [exact Width|]. split; [exact Lo|]. split; [exact Hi|].
    split; [exact PayloadOk|]. exact (audit_unmapped _ _ _ _ _ _ _ Foot).
  - intros act t Step. split; [exact (audit_effect _ _ _ _ _ _ Step)|].
    split.
    + exact (proj1 (propagate_sound _ _ _ _ _ _ _ _ _ _ Layout Contract Known Approved Step)).
    + intros p ->. exact (return_matches _ _ _ _ _ _ _ _ _ (proj1 Known) Approved Step).
Qed.

Theorem table_safe a code entry cx table :
  check_table a code entry cx table = true -> procedure_safe a code entry.
Proof.
  intros Checked w rt hs Layout Contract n pc v Seen.
  destruct (control_sound rt hs entry code (initial w) starts weaker
    (audit_transfer a code cx) table (holds_all a w) Checked
    (starts_sound a w) (weaker_sound a w)
    (edge_safe a w rt hs entry code cx Layout Contract) n pc v Seen)
    as (pre & Slot & Known & Line).
  split; [exact (proj1 Known)|].
  intros name suffix args At.
  destruct (certified_instruction _ _ _ _ _ _ _ _ _ Line At)
    as (op & post & Decode & Accepted & _).
  destruct (approved_step _ _ _ _ _ _ _ _ _ _ _ _ _ Layout Seen Known Accepted)
    as (stack & k & All & Permit & _).
  exact (checked_attempt _ _ _ _ _ _ _ _ _ Layout Contract All Decode Permit).
Qed.

Theorem audit_safe rounds a code entry cx :
  audit rounds a code entry cx = true -> procedure_safe a code entry.
Proof. exact (table_safe _ _ _ _ _). Qed.
