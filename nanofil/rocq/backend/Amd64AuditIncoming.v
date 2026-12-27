(** An integer parameter on the caller's stack is an
    extra source for a load. We check the address against
    the declared argument words and prove the access stays
    within the machine address space.

    The caller keeps ownership of those words. The frame,
    thread and writable heap objects must exclude them,
    and a poll helper must leave them unchanged. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64AuditWorld Amd64AuditState Amd64AuditFacts
  Amd64AuditTransfer Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditEffect
  Amd64AuditClaims Amd64AuditRegisters Amd64AuditPermit Amd64AuditCheck
  Amd64AuditBytes Amd64AuditArguments.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The caller's side of the contract

    We place each argument above the return address. We
    do not need to assume that the bytes are mapped, since
    a missing mapping stops a load before it can return. *)

Definition argument_bytes (args : list Z) w (P : Z -> Prop) :=
  forall base, In base args -> forall i, 0 <= i < 8 -> P (sp w + base + i).

Record arguments_placed args a w : Prop := {
  placed_call : well_placed a w;
  placed_words : forall base, In base args -> 8 <= base /\ sp w + base + 8 <= size_modulus S64;
  placed_read_only : argument_bytes args w (outside_writes a w)
}.

Record argument_contract args a w rt : Prop := {
  argument_poll : poll_contract a w rt;
  argument_poll_bytes : argument_bytes args w (outside_poll w rt)
}.

Definition arguments_preserved args w v :=
  argument_bytes args w (fun x => bytes v x = bytes (initial w) x).

(** ## A scalar load

    We allow only frame and stack addressing. The audit
    must also establish how the base register relates to
    the stack pointer on entry. *)

Definition incoming_check args pre z addr :=
  match area_of addr, address_origin (words pre) addr with
  | Frame, Some (Origin RSP d) => inside_argument args d (operand_size z)
  | _, _ => false
  end.

Definition incoming_address args w v z addr :=
  area_of addr = Frame /\
  exists base d, In base args /\
    base <= d /\ d + operand_size z <= base + 8 /\
    effective_address addr v = sp w + d /\
    0 <= sp w + d /\ sp w + d + operand_size z <= size_modulus S64.

Theorem incoming_check_sound args a w pre v z addr :
  arguments_placed args a w -> holds_all a w pre v ->
  incoming_check args pre z addr = true -> incoming_address args w v z addr.
Proof.
  intros Layout (_ & Known & _) Test.
  unfold incoming_check in Test. destruct (area_of addr) eqn:Area; try discriminate.
  destruct (address_origin (words pre) addr) as [[r d]|] eqn:At; [|discriminate].
  destruct r; try discriminate.
  apply inside_argument_spec in Test as [Width (base & Member & Lo & Hi)].
  destruct (placed_words _ _ _ Layout _ Member) as [Low High].
  assert (SP : 0 <= sp w) by apply get_reg_range.
  split; [exact Area|]. exists base,d. split; [exact Member|].
  split; [exact Lo|]. split; [exact Hi|].
  rewrite (address_origin_sound _ _ _ _ _ Known At).
  change (word_of _ _) with (wrap S64 (sp w + d)).
  rewrite wrap_small by lia. lia.
Qed.

Lemma incoming_original args w v z addr :
  arguments_preserved args w v -> incoming_address args w v z addr ->
  read_at z (bytes v) (effective_address addr v) =
    read_at z (bytes (initial w)) (effective_address addr v).
Proof.
  intros Preserved (_ & base & d & Member & Begin & End & At & _).
  rewrite At. apply read_at_agree. intros i Range.
  unfold operand_size in End. replace (sp w + d + i) with (sp w + base + (d + i - base)) by lia.
  exact (Preserved _ Member (d + i - base) ltac:(lia)).
Qed.

(** ## The value read

    A missing byte stops the instruction. A successful
    load returns the corresponding bytes of the caller's
    argument and leaves all memory unchanged. *)

Definition read_argument z addr dst v : option (procedure_action * machine) :=
  let p := effective_address addr v in
  if accessible z p v
  then Some (Continue None,set_reg z dst (read_at z (bytes v) p) v)
  else None.

Definition incoming_attempt args rt h w l v :=
  exists z addr dst,
    audit_decode l = Some (Ordinary (ILoad z addr dst)) /\
    incoming_address args w v z addr /\
    procedure_step rt h l v = read_argument z addr dst v.

Lemma audit_incoming rt h z addr dst v :
  audit_step rt h (Ordinary (ILoad z addr dst)) v = read_argument z addr dst v.
Proof.
  cbn [audit_step step]. unfold read_argument.
  destruct (accessible _ _ _); reflexivity.
Qed.

Lemma incoming_unmapped rt h l v z addr dst :
  audit_decode l = Some (Ordinary (ILoad z addr dst)) ->
  accessible z (effective_address addr v) v = false ->
  procedure_step rt h l v = None.
Proof.
  intros Decode Miss. rewrite (audit_decode_sound rt h _ _ v Decode), audit_incoming.
  unfold read_argument. now rewrite Miss.
Qed.

Lemma incoming_load_result args w v z addr dst act t :
  arguments_preserved args w v -> incoming_address args w v z addr ->
  read_argument z addr dst v = Some (act,t) ->
  act = Continue None /\ accessible z (effective_address addr v) v = true /\
  mapped t = mapped v /\ bytes t = bytes v /\
  get_reg z dst t = read_at z (bytes (initial w)) (effective_address addr v).
Proof.
  intros Saved Address. unfold read_argument.
  destruct (accessible _ _ _) eqn:Mapped; [|discriminate].
  intro Step. injection Step as <- <-.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|]. rewrite get_set_reg_same by reflexivity.
  rewrite wrap_small by apply read_at_range. exact (incoming_original _ _ _ _ _ Saved Address).
Qed.

(** ## The facts after a load

    A caller can supply any integer. We drop the old
    destination fact and grant no authority to the value
    we just read. *)

Definition incoming_post pre dst :=
  Knowledge (forget (words pre) [dst]) (claims pre).

Lemma incoming_post_sound a w pre v z addr dst act t :
  holds_all a w pre v -> read_argument z addr dst v = Some (act,t) ->
  holds_all a w (incoming_post pre dst) t.
Proof.
  intros (Safe & Known & Inside & Claims). unfold read_argument.
  destruct (accessible _ _ _); [|discriminate]. intro Step. injection Step as <- <-.
  split.
  - eapply preserves_trans; [exact Safe|]. apply preserves_same; reflexivity.
  - split; [|exact (conj Inside Claims)].
    eapply forget_sound; [exact Known| |apply kept_slots_same; reflexivity].
    intros r Other. apply get_set_reg_other. intros ->. apply Other. now left.
Qed.

Definition incoming_only args pre op :=
  match op with
  | Ordinary (ILoad z addr dst) =>
      if incoming_check args pre z addr then Some (incoming_post pre dst) else None
  | _ => None
  end.

Lemma incoming_only_inv args pre op post :
  incoming_only args pre op = Some post ->
  exists z addr dst, op = Ordinary (ILoad z addr dst) /\
    incoming_check args pre z addr = true /\ post = incoming_post pre dst.
Proof.
  destruct op as [i| | | | | | | | | | | | | | | | | | |]; try discriminate.
  destruct i as [|z addr dst| | | | | | | | | | | | | | | | |]; try discriminate.
  cbn [incoming_only]. destruct (incoming_check _ _ _ _) eqn:Checked; [|discriminate].
  intro Step. injection Step as <-. exists z,addr,dst. now repeat split.
Qed.
