(** A read through a pointer loaded from memory needs
    a proof about that pointer. We record the positions
    of such reads as explicit proof obligations. The
    table checks the rest of the procedure and continues
    to track register origins past each load.

    A successful table check alone gives no permission
    for a listed read. A separate proof must justify
    every visit to each listed position, including a
    visit on which the machine faults. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Amd64Word Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64LoopAttempt Amd64AuditWorld Amd64AuditDecode
  Amd64AuditDecodeProof Amd64AuditClaims Amd64AuditCheck Amd64AuditControl
  Amd64AuditABI Amd64AuditIncoming Amd64AuditShadowLayout Amd64AuditShadowSelect
  Amd64AuditShadowRun Amd64AuditShadowABI.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Tracking a read without assuming its permission

    At a listed position we require a plain load.
    If the load succeeds, we forget the old contents
    of its destination. The read changes no memory
    and cannot create an origin for the loaded word. *)

Definition listed reads pc := existsb (Nat.eqb pc) reads.

Lemma listed_spec reads pc : listed reads pc = true <-> In pc reads.
Proof.
  unfold listed. rewrite existsb_exists. split.
  - intros (q & Here & Eq). now apply Nat.eqb_eq in Eq as ->.
  - intro Here. exists pc. split; [exact Here|apply Nat.eqb_refl].
Qed.

Definition defer_read pre op :=
  match op with
  | Ordinary (ILoad _ _ dst) => Some (incoming_post pre dst)
  | _ => None
  end.

Lemma deferred_load pre op post :
  defer_read pre op = Some post ->
  exists z addr dst, op = Ordinary (ILoad z addr dst) /\ post = incoming_post pre dst.
Proof.
  destruct op; try discriminate. destruct i; try discriminate.
  intro Step. injection Step as <-. do 3 eexists. now split.
Qed.

Definition obligation_transfer reads a code cx pc pre op :=
  if listed reads pc then defer_read pre op else shadow_transfer a code cx pc pre op.

Theorem obligation_edge reads a w storage rt hs entry code cx :
  well_placed a w -> shadow_layout a w storage ->
  poll_contract a w rt -> shadow_poll w storage rt ->
  transfer_preserves rt hs entry code (initial w) (obligation_transfer reads a code cx)
    (shadow_holds a w storage).
Proof.
  intros Layout Metadata Contract Poll n pc v pre l op post dst t Seen At Decode Known Ack Step.
  unfold obligation_transfer in Ack. destruct (listed reads pc).
  - destruct (deferred_load _ _ _ Ack) as (z & addr & r & -> & ->).
    rewrite audit_incoming in Step. split.
    + exact (incoming_post_sound _ _ _ _ _ _ _ _ _ (proj1 Known) Step).
    + unfold read_argument in Step. destruct (accessible _ _ _); [|discriminate].
      injection Step as _ <-. exact (proj2 Known).
  - exact (shadow_edge a w storage rt hs entry code cx Layout Metadata Contract Poll
             _ _ _ _ _ _ _ _ _ Seen At Decode Known Ack Step).
Qed.

(** ## The invariant at a visit

    All successful transfers preserve the register
    and stack facts. In particular we can consult
    a checked row before a pointer lookup to identify
    the object that granted access. *)

Definition obligation_table rounds reads a code entry cx :=
  infer_table rounds code entry starts weaker
    (with_saves (obligation_transfer reads a code cx)) common.

Definition check_read_edges reads a code entry cx table :=
  check_control code entry starts weaker
    (with_saves (obligation_transfer reads a code cx)) table.

Theorem obligation_row reads a w storage rt hs entry code cx table n pc v :
  well_placed a w -> shadow_layout a w storage ->
  poll_contract a w rt -> shadow_poll w storage rt ->
  check_read_edges reads a code entry cx table = true ->
  arrives rt hs entry code (initial w) n pc v ->
  exists pre, nth_error table pc = Some (Some pre) /\
    shadow_holds a w storage pre v /\
    certified_line code weaker (with_saves (obligation_transfer reads a code cx)) table pc pre =
      true.
Proof.
  intros Layout Metadata Contract Poll Checked.
  pose proof (with_saves_invariant _ _ _ _ _ _ _ (shadow_intact w storage) Layout
    (obligation_edge reads a w storage rt hs entry code cx Layout Metadata Contract Poll)) as Edges.
  exact (control_sound rt hs entry code (initial w) starts weaker
    (with_saves (obligation_transfer reads a code cx)) table (shadow_holds a w storage) Checked
    (shadow_starts _ _ _) (shadow_weaker _ _ _) Edges n pc v).
Qed.

Definition required_row table pc (test : knowledge -> bool) :=
  match nth_error table pc with
  | Some (Some pre) => test pre
  | _ => false
  end.

Corollary obligation_row_test reads a w storage rt hs entry code cx table n pc v test :
  well_placed a w -> shadow_layout a w storage ->
  poll_contract a w rt -> shadow_poll w storage rt ->
  check_read_edges reads a code entry cx table = true ->
  required_row table pc test = true ->
  arrives rt hs entry code (initial w) n pc v ->
  exists k, shadow_holds a w storage k v /\ test k = true.
Proof.
  intros Layout Metadata Contract Poll Checked Test Seen.
  destruct (obligation_row _ _ _ _ _ _ _ _ _ _ _ _ _ Layout Metadata Contract Poll Checked Seen)
    as (k & Slot & Known & Line).
  unfold required_row in Test. rewrite Slot in Test. now exists k.
Qed.

(** ## Discharging the list

    A proof for each listed line can use the actual
    execution prefix and the exact operand. The
    resulting theorem accounts for every attempted
    instruction and every completed return. *)

Definition read_obligations reads w rt hs entry code
    (reason : nat -> nat -> line -> machine -> Prop) :=
  forall n pc v l, In pc reads ->
    arrives rt hs entry code (initial w) n pc v ->
    nth_error code pc = Some l -> reason n pc l v.

Definition justified_visits a w storage rt hs entry code
    (reason : nat -> nat -> line -> machine -> Prop) :=
  forall n pc v, arrives rt hs entry code (initial w) n pc v ->
    intact a w v /\ shadow_intact w storage v /\
    forall name suffix args, nth_error code pc = Some (Ins name suffix args) ->
      let l := Ins name suffix args in
      (shadow_attempt rt (hs n pc) a w storage l v \/ reason n pc l v) /\
      forall target t, procedure_step rt (hs n pc) l v = Some (Stop (Returned target),t) ->
        restored a w target t.

Theorem discharged_visits reads a w storage rt hs entry code cx table reason :
  well_placed a w -> shadow_layout a w storage ->
  poll_contract a w rt -> shadow_poll w storage rt ->
  check_read_edges reads a code entry cx table = true ->
  read_obligations reads w rt hs entry code reason ->
  justified_visits a w storage rt hs entry code reason.
Proof.
  intros Layout Metadata Contract Poll Checked Extra n pc v Seen.
  destruct (obligation_row _ _ _ _ _ _ _ _ _ _ _ _ _ Layout Metadata Contract Poll Checked Seen)
    as (pre & Slot & Known & Line).
  split; [exact (proj1 (proj1 Known))|]. split; [exact (proj2 Known)|].
  intros name suffix args At l.
  destruct (certified_instruction _ _ _ _ _ _ _ _ _ Line At)
    as (op & post & Decode & Accepted & _).
  destruct (with_saves_inv _ _ _ _ _ Accepted) as (Saved & next & Step & _).
  split.
  - unfold obligation_transfer in Step. destruct (listed reads pc) eqn:Test.
    + right. exact (Extra n pc v l (proj1 (listed_spec _ _) Test) Seen At).
    + left. exact (shadow_accepted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                    Layout Metadata Contract Seen At Decode Known Step).
  - intros target t. unfold l. rewrite (audit_decode_sound rt (hs n pc) _ _ _ Decode).
    exact (checked_return _ _ _ _ _ _ _ _ _ (proj1 Known) Saved).
Qed.
