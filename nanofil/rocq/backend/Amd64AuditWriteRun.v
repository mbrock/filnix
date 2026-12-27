(** We run a procedure audit that also remembers which
    array a pointer store is about to update. At a join
    we keep an array fact only when every possible incoming
    edge proves it. The machine proof covers every visit
    to a line, including an attempt that faults. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64LoopAttempt Amd64AuditWorld Amd64AuditState
  Amd64AuditFacts Amd64AuditClaims Amd64AuditSpans Amd64AuditShadowLayout
  Amd64AuditDecode Amd64AuditEffect Amd64AuditCheck Amd64AuditControl Amd64AuditABI
  Amd64AuditWriteLayout Amd64AuditWriteTracker Amd64AuditWriteTrackStep
  Amd64AuditWritePermission Amd64AuditWriteEffects.
Import ListNotations.
Local Open Scope list_scope.

(** ## Facts at a join

    A dead edge carries a proof of impossibility.
    A live edge carries both the ordinary register
    facts and the current array fact. *)

Inductive write_facts :=
| DeadEdge
| LiveEdge (known : knowledge) (state : array_track).

Local Definition track_dec (x y : array_track) : {x = y} + {x <> y}.
Proof. decide equality; first [apply Z.eq_dec|decide equality]. Defined.

Definition track_weaker x y :=
  match y with
  | Untracked => true
  | _ => if track_dec x y then true else false
  end.

Definition write_weaker x y :=
  match x,y with
  | DeadEdge,_ => true
  | LiveEdge k state,LiveEdge k' state' => weaker k k' && track_weaker state state'
  | _,_ => false
  end.

Definition write_common x y :=
  match x,y with
  | DeadEdge,_ => y
  | _,DeadEdge => x
  | LiveEdge k state,LiveEdge k' state' =>
      LiveEdge (common k k') (if track_dec state state' then state else Untracked)
  end.

Definition write_holds a w storage pre v :=
  match pre with
  | DeadEdge => False
  | LiveEdge k state => holds_all a w k v /\ tracks a w storage state v
  end.

Lemma write_weaker_sound a w storage x y v :
  write_holds a w storage x v -> write_weaker x y = true ->
  write_holds a w storage y v.
Proof.
  destruct x as [|k state], y as [|k' state']; try contradiction; try discriminate.
  intros [Known Track]. cbn [write_weaker]. rewrite andb_true_iff. intros [Basic Keep].
  split; [exact (weaker_sound _ _ _ _ _ Known Basic)|].
  destruct state'; try exact I.
  all: cbn [track_weaker] in Keep; destruct (track_dec _ _) as [->|]; [exact Track|discriminate].
Qed.

(** ## The transfer and the certificate

    We learn facts from any preceding guard and then
    check the current operation. A separate pass checks
    the proposed table against the entry point and every
    possible control flow edge. *)

Definition write_start := LiveEdge starts Untracked.

Definition write_transfer a code cx pc pre op :=
  match pre with
  | DeadEdge => Some DeadEdge
  | LiveEdge k state =>
      if impossible_store code pc state then Some DeadEdge
      else
        let now := learn a code pc cx k in
        if check_saves now op then
          option_map (fun stack =>
            LiveEdge (recover_frame op now (propagate op stack now))
              (track_array code pc now op stack state))
            (write_permission a code pc cx now state op)
        else None
  end.

Definition write_table rounds a code entry cx :=
  infer_table rounds code entry write_start write_weaker
    (write_transfer a code cx) write_common.

Definition write_checked a code entry cx :=
  check_control code entry write_start write_weaker (write_transfer a code cx).

Definition write_audit rounds a code entry cx :=
  write_checked a code entry cx (write_table rounds a code entry cx).

Lemma approved_write rt hs entry code s pc n v a w storage cx pre op post :
  well_placed a w -> store_layout a w storage -> store_runtime a w storage rt ->
  arrives rt hs entry code s n pc v -> write_holds a w storage pre v ->
  write_transfer a code cx pc pre op = Some post ->
  exists k state stack,
    holds_all a w k v /\ tracks a w storage state v /\
    write_allowed a w storage rt code pc v op stack /\ check_saves k op = true /\
    post = LiveEdge (recover_frame op k (propagate op stack k)) (track_array code pc k op stack state).
Proof.
  intros Layout Metadata Runtime Seen Before Transfer.
  destruct pre as [|k state]; [contradiction|]. destruct Before as [Known Track].
  cbn [write_transfer] in Transfer.
  destruct (impossible_store _ _ _) eqn:Dead.
  { exact (False_rect _ (impossible_store_sound _ _ _ _ _ _ _ _ _ _ _ _ Track Dead Seen)). }
  pose proof (learn_sound_from _ _ _ _ _ _ _ _ _ cx _ _ Layout Seen Known) as Current.
  destruct (check_saves _ _) eqn:Saved; [|discriminate].
  destruct (write_permission _ _ _ _ _ _ _) as [stack|] eqn:Permit; [|discriminate].
  injection Transfer as <-.
  exists (learn a code pc cx k),state,stack.
  split; [exact Current|]. split; [exact Track|]. split; [|now split].
  exact (write_permission_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
           Layout Metadata Runtime Current Track Seen Permit).
Qed.

Lemma write_edge rt hs entry code s a w storage cx :
  well_placed a w -> store_layout a w storage -> store_runtime a w storage rt ->
  transfer_preserves rt hs entry code s (write_transfer a code cx) (write_holds a w storage).
Proof.
  intros Layout Metadata Runtime n pc v pre l op post dst t Seen At Decode Known Ack Step.
  destruct (approved_write _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Layout Metadata Runtime Seen Known Ack) as (k & state & stack & Current & Track & Permit & Saved & ->).
  destruct (write_effect _ _ _ _ _ _ _ _ _ _ _ _ _ Layout Metadata Runtime Current Permit Step)
    as [After Frame].
  split; [exact (recover_frame_sound _ _ _ _ _ _ _ _ _ _ Layout Current After Step)|].
  exact (track_array_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
           Layout Metadata Current Track Seen Step Frame).
Qed.

(** ## Every attempted instruction

    The conclusion about each shadow write includes the
    slot address and the source lower word before the
    memory operation. The proof of a successful transition
    also establishes the facts for the next arrival.
    Any return must restore the saved registers and use
    the original return word. *)

Definition write_attempt a w storage rt code pc h l v :=
  exists op stack,
    audit_decode l = Some op /\ write_allowed a w storage rt code pc v op stack /\
    (forall addr index, touches op = IndexedWrite addr index ->
       op = shadow_store /\ addr = mkAddress RDX 0 /\ index = R8 /\
       paired_store code pc /\ shadow_write_attempt a w storage v) /\
    forall act t, procedure_step rt h l v = Some (act,t) ->
      instruction_effect v t op /\ intact a w t /\
      forall target, act = Stop (Returned target) -> restored a w target t.

Definition write_safe a code entry :=
  forall w storage rt hs,
    well_placed a w -> store_layout a w storage -> store_runtime a w storage rt ->
    forall n pc v, arrives rt hs entry code (initial w) n pc v ->
      intact a w v /\
      forall name suffix args, nth_error code pc = Some (Ins name suffix args) ->
        write_attempt a w storage rt code pc (hs n pc) (Ins name suffix args) v.

Theorem write_table_safe a code entry cx table :
  write_checked a code entry cx table = true -> write_safe a code entry.
Proof.
  intros Checked w storage rt hs Layout Metadata Runtime n pc v Seen.
  assert (Initial : write_holds a w storage write_start (initial w))
    by exact (conj (starts_sound a w) I).
  destruct (control_sound rt hs entry code (initial w) write_start write_weaker
    (write_transfer a code cx) table (write_holds a w storage)
    Checked Initial (write_weaker_sound a w storage)
    (write_edge _ _ _ _ _ _ _ _ _ Layout Metadata Runtime) _ _ _ Seen)
    as (pre & Slot & Known & Certified).
  split.
  - destruct pre; [contradiction|exact (proj1 (proj1 Known))].
  - intros name suffix args Line.
    destruct (certified_instruction _ _ _ _ _ _ _ _ _ Certified Line)
      as (op & post & Decode & Ack & Edges).
    destruct (approved_write _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Layout Metadata Runtime Seen Known Ack) as (k & state & stack & Current & Track & Permit & Saved & ->).
    exists op,stack. split; [exact Decode|]. split; [exact Permit|].
    split.
    + intros addr index Mode.
      exact (shadow_write_ready _ _ _ _ _ _ _ _ _ _ _ Layout Metadata Permit Mode).
    + intros act t Step.
      rewrite (Amd64AuditDecodeProof.audit_decode_sound _ _ _ _ _ Decode) in Step.
      split; [exact (Amd64AuditEffectProof.audit_effect _ _ _ _ _ _ Step)|].
      split; [exact (proj1 (proj1 (write_effect _ _ _ _ _ _ _ _ _ _ _ _ _
                        Layout Metadata Runtime Current Permit Step)))|].
      intros target ->. exact (checked_return _ _ _ _ _ _ _ _ _ Current Saved Step).
Qed.

Corollary write_audit_safe rounds a code entry cx :
  write_audit rounds a code entry cx = true -> write_safe a code entry.
Proof. exact (write_table_safe _ _ _ _ _). Qed.
