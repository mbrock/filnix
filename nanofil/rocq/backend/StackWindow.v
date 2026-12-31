(** A caller needs its incoming stack arguments again when a callee
    returns. The root starts with a mapped stack, and each nested call
    puts its arguments inside that same interval. We follow the mapping
    through the machine steps that actually run. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Amd64Machine Amd64Word Amd64Memory Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Amd64AuditDecode Amd64AuditDecodeProof Gimso SelectRep
  SelectTerms SelectRuntime SelectContext SelectCrossEdge FunctionImage ImageViews.
From Backend Require PacketRoot DirectEntry SelectCrossStack SelectCrossProtect ImagePoint.
From Backend Require FixedActivation BufferedOrigin BufferedEvent PacketTransfer BufferEntry.
Import ListNotations.
Local Open Scope Z_scope.
Definition area c x := limit (call_machine c) - stack_slack <= x < SelectCrossProtect.stack_end c.
Definition full c v := forall x, area c x -> mapped v x = true.
Definition within first c := forall v, full first v -> SelectCrossProtect.slots_at c v.

(** The entry check covers the stack through the return address. Above
    it, the argument layout accounts for every byte up to the last slot. *)
Lemma initial w md c : ready w md c -> full c (call_machine c).
Proof.
  intro R. destruct (proj2 (proj1 (initial_call _ _ _ R))) as
    (spec & env & _ & _ & _ & Init & (_ & (K & _ & _ & Args & _) & _ & _ & _ & Map) & _).
  intros x X. unfold area,SelectCrossProtect.stack_end in X. rewrite Init in X |- *.
  destruct (Z_lt_ge_dec x (stack (Amd64AuditWorld.initial env)+8)); [apply Map; now left|].
  unfold FileCall.stack_inputs_for,inputs,typed_locations in Args. unfold typed_locations in X.
  match type of X with context [bank_locations ?ks ?rs 0 0] =>
    pose proof (SelectCrossStack.bank_span ks rs 0 0) as Span; destruct (bank_locations ks rs 0 0) as [[ls hi] last] end.
  cbn [fst snd] in Args,X. destruct Span as [Size Words]. rewrite Z.max_r in X by lia.
  set (i := (x-stack (Amd64AuditWorld.initial env)-8)/8).
  pose proof (Z.div_mod (x-stack (Amd64AuditWorld.initial env)-8) 8 ltac:(lia)) as Eq.
  pose proof (Z.mod_pos_bound (x-stack (Amd64AuditWorld.initial env)-8) 8 ltac:(lia)) as Mod. fold i in Eq.
  apply (proj1 (proj2 (proj2 (Args i (proj2 (Words i) ltac:(lia)))) x ltac:(unfold Amd64AuditWorld.sp; unfold stack in *; lia))).
Qed.
(** The public adapter borrows through the return address. Its packet
    takes the place of the incoming stack slots of a fast call. *)
Lemma physical_initial w A c : FixedActivation.admission w A c ->
  full (BufferedOrigin.lender c) (call_machine c).
Proof.
  unfold FixedActivation.admission. destruct (BufferedOrigin.fixed_buffer c) eqn:B.
  - intros (_ & _ & _ & site & xs & (_ & _ & _ & _ & _ & _ & _ & _ & _ &
      words & K & ro & fr & _ & _ & (_ & _ & Map) & _) & _).
    unfold BufferedOrigin.fixed_buffer in B. apply andb_true_iff in B as [B _].
    unfold BufferedOrigin.lender,BufferedOrigin.buffered. rewrite B,orb_true_r.
    intros x X. apply Map. left.
    change (limit (call_machine c) - stack_slack <= x < stack (call_machine c) + 8 + 8*0) in X. rewrite Z.mul_0_r,Z.add_0_r in X. exact X.
  - intro Ready. unfold BufferedOrigin.lender. rewrite (BufferedEvent.fixed _ _ _ Ready). exact (initial _ _ _ Ready).
Qed.
Lemma physical_space w c : BufferedOrigin.fixed_buffer c = false ->
  PacketRoot.stack_space w (BufferedOrigin.lender c) <-> PacketRoot.stack_space w c.
Proof.
  unfold BufferedOrigin.lender,BufferedOrigin.buffered,BufferedOrigin.fixed_buffer.
  destruct (PacketRoot.adapter c) eqn:A; [|destruct (BufferEntry.buffer c); [discriminate|easy]].
  unfold PacketRoot.stack_space,PacketRoot.stack_end. rewrite A. cbn [orb]. destruct (PacketRoot.adapter (PacketTransfer.physical c)); reflexivity.
Qed.
Lemma machine_of_lender c : call_machine (BufferedOrigin.lender c) = call_machine c.
Proof. unfold BufferedOrigin.lender. destruct (BufferedOrigin.buffered c); reflexivity. Qed.
Lemma inside first c w md : ready w md c -> limit (call_machine c) = limit (call_machine first) ->
  SelectCrossProtect.stack_end c <= SelectCrossProtect.stack_end first -> within first c.
Proof.
  intros R Lim High v M x X. destruct (proj2 (proj1 (initial_call _ _ _ R))) as (spec & env & _ & _ & _ & Init & (_ & _ & Low & _) & _).
  change (limit (Amd64AuditWorld.initial env) - stack_slack + 8 <= stack (Amd64AuditWorld.initial env)) in Low.
  rewrite <- Init in Low. rewrite M, (initial _ _ _ R); unfold area; lia.
Qed.
Lemma child first parent c w md F t : ready w md c -> limit (call_machine c) = limit (call_machine first) ->
  entered F t c -> outer F = call_machine parent -> stack (call_machine c) < stack (call_machine parent) ->
  stack (call_machine parent) <= stack (call_machine first) -> within first c.
Proof.
  intros R Lim Enter Base Less Bound. apply (inside _ _ _ _ R Lim).
  pose proof (DirectEntry.nested _ _ _ _ Enter Base Less) as High.
  unfold PacketRoot.stack_end in High. rewrite (ImagePoint.fixed_not_adapter _ _ _ R) in High.
  unfold SelectCrossProtect.stack_end. lia.
Qed.

(** Ordinary instructions can write bytes without changing the mapping.
    Both direct and indirect helper calls need the runtime's guarantee,
    whether the helper returns or resumes somewhere else. *)
Definition keeps first rt := forall n u v, helper_reply rt n u v -> full first u -> full first v.
Lemma preserve first rt code (a : addresses rt code) h pc l op u act v : keeps first rt ->
  file_decode code l = Some op -> file_step a h pc l u = Some (act,v) -> full first u -> full first v.
Proof.
  intros Law Decode Step M.
  assert (Internal : internal_step a op u -> full first v).
  { intro I. intros x X. rewrite (proj1 (file_step_writes a h pc l op u act v Decode Step I)). now apply M. }
  destruct op as [op|dst|extra]; try solve [apply Internal; exact I].
  - destruct op; try solve [apply Internal; exact I].
    unfold file_decode in Decode. unfold file_step in Step. destruct (local_call code l); [discriminate|].
    destruct (extra_decode l); [discriminate|]. destruct (audit_decode (helper_form l)) as [insn|] eqn:E; [|discriminate].
    injection Decode as Eq. subst insn. rewrite (audit_decode_sound rt h _ _ u E) in Step.
    cbn [audit_step] in Step. unfold procedure_failure in Step. rewrite E in Step.
    destruct (call_helper rt _ u) eqn:H; destruct (is_ret l); try discriminate.
    + cbn [option_map advance_file] in Step. destruct (next_pc _ _ _); [|discriminate]. injection Step as _ <-. eapply Law; [left; exact H|exact M].
    + destruct (without_return_reply _ _ _ _ _ Step) as [->|Reply]; [exact M|]. eapply Law; eassumption.
  - destruct extra; try solve [apply Internal; exact I].
    + rewrite (extra_decoded a h pc l _ u Decode) in Step. cbn [extra_step] in Step.
      destruct (accessible _ _ _); [|discriminate]. cbn [internal_step] in Internal.
      destruct (line_at _ _); [apply Internal; discriminate|]. destruct (external_at _ _); [|discriminate].
      destruct (reporter_reason _); [injection Step as _ <-; exact M|].
      destruct (String.eqb _ _); [injection Step as _ <-; exact M|].
      destruct (helper_result_reply _ _ _ _ _ _ Step) as [->|Reply]; [exact M|]. eapply Law; eassumption.
    + rewrite (extra_decoded a h pc l _ u Decode) in Step. cbn [extra_step] in Step.
      destruct (capture_input a pc u) as [t|] eqn:Input; [|discriminate].
      assert (T : full first t).
      { unfold capture_input in Input. destruct (_ && _); [|discriminate]. injection Input as <-. exact M. }
      destruct (helper_result_reply _ _ _ _ _ _ Step) as [->|Reply]; [exact T|]. eapply Law; eassumption.
Qed.
Lemma next_full {count} (files : Fin.t count -> file) locate relocate first i p h l u j q evt v :
  keeps first (rt (files i)) -> (exists op, file_decode (code (files i)) l = Some op) ->
  FunctionImage.step files locate relocate i p h l u = Some (next j q evt,v) -> full first u -> full first v.
Proof.
  intros Law Dec Step M. unfold FunctionImage.step in Step. destruct (foreign _ _ _ _ _ _) as [[k r]|].
  - unfold enter_local in Step. destruct (_ && _); [inversion Step; subst; exact M|discriminate].
  - assert (D : exists op, file_decode (code (files i)) (routed_line files locate relocate i l) = Some op).
    { unfold routed_line. destruct (outside_call _ _ _ _ _) as [key|]; [|exact Dec].
      unfold file_decode. destruct (local_call _ _); [eexists; reflexivity|]. cbn [extra_decode ins0 plt helper_form].
      destruct (reporter_reason key); [eexists; reflexivity|].
      destruct (String.eqb key "_setjmp"%string); eexists; reflexivity. }
    destruct D as [op D]. destruct (file_step _ _ _ _ _) as [[act t]|] eqn:E; [|discriminate].
    pose proof (preserve _ _ _ _ _ _ _ _ _ _ _ Law D E M) as T.
    destruct act as [r|[[x| |]| | | | |x]]; try discriminate; try destruct (locate x) as [[k r]|]; inversion Step; subst; exact T.
Qed.
