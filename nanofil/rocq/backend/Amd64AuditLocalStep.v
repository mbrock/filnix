(** We extend the procedure checker with two kinds of
    instruction. A scratch register can address an initialized
    local object. A local failure handler can return only
    to the trap that follows its call.

    Every other instruction uses the ordinary check. The
    proof records which rule supplies permission, before
    assuming that the machine can complete the step. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64LoopAttempt Amd64AuditLines
  Amd64AuditWorld Amd64AuditState Amd64AuditClaims Amd64AuditDecode
  Amd64AuditEffect Amd64AuditEffectProof Amd64AuditWords Amd64AuditPermit
  Amd64AuditTransfer Amd64AuditCheck Amd64AuditRun Amd64AuditLocal
  Amd64AuditLocalCall Amd64AuditLocalInit.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The transfer

    We forget every register and slot after the reporter.
    We keep the history of earlier stores. For a local
    write, the ordinary update invalidates every overlapping
    slot before recording the new word if one is known. *)

Definition forgotten := Knowledge (Facts (fun _ => None) []) [].
Definition is_reporter op :=
  match op with Invoke name => String.eqb name local_reporter | _ => false end.
Definition is_error op :=
  match op with Invoke name => String.eqb name error_reporter | _ => false end.
Definition trap_after_call code pc :=
  instructions_before code pc [report_call] || instructions_before code pc [error_call].
Definition is_trap op := match op with Trap => true | _ => false end.

Definition local_destination need (d : Z) :=
  match need with Read => None | Write => Some d end.

Definition local_operand a cx k op :=
  match touches op with
  | Operand addr n need =>
      option_map (fun d => (d,n,need)) (local_origin a cx k addr n (alignment_of op))
  | _ => None
  end.

Definition local_next a code cx pc row op :=
  let pre := local_facts row in
  if is_reporter op then if reporter_at cx code pc then Some forgotten else None
  else if is_error op then if error_at cx code pc then Some forgotten else None
  else if is_trap op then if trap_after_call code pc then Some pre else None
  else match local_operand a cx pre op with
       | Some (d,n,need) =>
           if bytes_ready (local_zeros row) d n
           then Some (propagate op (local_destination need d) pre)
           else None
       | None => audit_transfer a code cx pc pre op
       end.

(** ## A justification for every case

    A local operand starts at the address traced back
    to the entry stack. The object layout and the earlier
    initialization both cover the full width of this visit. *)

Inductive local_reason rt hs entry code a w cx tick pc v pre op post : Prop :=
| RegularStep k stack :
    holds_all a w k v -> permitted a w v op stack ->
    post = propagate op stack k ->
    local_reason rt hs entry code a w cx tick pc v pre op post
| ReportStep :
    op = Invoke local_reporter -> reporter_at cx code pc = true -> post = forgotten ->
    local_reason rt hs entry code a w cx tick pc v pre op post
| ErrorStep :
    op = Invoke error_reporter -> error_at cx code pc = true -> post = forgotten ->
    local_reason rt hs entry code a w cx tick pc v pre op post
| TrapStep :
    op = Trap -> trap_after_call code pc = true ->
    local_reason rt hs entry code a w cx tick pc v pre op post
| ArrayStep addr n need d :
    touches op = Operand addr n need -> effective_address addr v = sp w + d ->
    -stack_depth a <= d -> d + n <= -8 ->
    granted_local cx w (sp w + d) n (alignment_of op) ->
    initialized_range rt hs entry code w tick (sp w + d) n ->
    post = propagate op (local_destination need d) pre ->
    local_reason rt hs entry code a w cx tick pc v pre op post.

Lemma reporter_test op : is_reporter op = true -> op = Invoke local_reporter.
Proof. destruct op; try discriminate. intro E. now apply String.eqb_eq in E as ->. Qed.

Lemma error_test op : is_error op = true -> op = Invoke error_reporter.
Proof. destruct op; try discriminate. intro E. now apply String.eqb_eq in E as ->. Qed.

Lemma trap_test op : is_trap op = true -> op = Trap.
Proof. destruct op; try discriminate. reflexivity. Qed.

Theorem local_accepted rt hs entry code a w cx tick pc v row op post :
  well_placed a w -> reporters_for code a w rt ->
  arrives rt hs entry code (initial w) tick pc v ->
  local_holds rt hs entry code a w tick row v ->
  local_next a code cx pc row op = Some post ->
  local_reason rt hs entry code a w cx tick pc v (local_facts row) op post.
Proof.
  intros Layout [Stack _] Seen (Known & History) Step.
  unfold local_next in Step. cbv zeta in Step.
  destruct (is_reporter op) eqn:Call.
  { destruct (reporter_at _ _ _) eqn:Exit; [|discriminate].
    injection Step as <-. apply ReportStep; [now apply reporter_test|exact Exit|reflexivity]. }
  destruct (is_error op) eqn:Error.
  { destruct (error_at _ _ _) eqn:Exit; [|discriminate].
    injection Step as <-. apply ErrorStep; [now apply error_test|exact Exit|reflexivity]. }
  destruct (is_trap op) eqn:Halt.
  { destruct (trap_after_call _ _) eqn:Before; [|discriminate].
    apply TrapStep; [now apply trap_test|exact Before]. }
  destruct (local_operand _ _ _ _) as [[[d n] need]|] eqn:Local.
  2: { destruct (approved_step _ _ _ _ _ _ _ _ _ _ _ _ _ Layout Seen Known Step)
         as (stack & k & All & Allowed & After).
       eapply RegularStep; eassumption. }
  destruct (bytes_ready _ _ _) eqn:Ready; [|discriminate].
  injection Step as <-.
  unfold local_operand in Local.
  destruct (touches op) eqn:Touch; try discriminate.
  destruct (local_origin _ _ _ _ _ _) as [off|] eqn:Origin; [|discriminate].
  injection Local as -> -> ->.
  destruct (local_origin_sound _ _ _ _ _ _ _ _ _ Layout Stack Known Origin)
    as (Address & Begin & End & area & _ & id & obj & delta & Location).
  eapply ArrayStep; [exact Touch|exact Address|exact Begin|exact End| | |reflexivity].
  - exists id,obj,area,delta. exact Location.
  - exact (bytes_ready_sound _ _ _ _ _ _ _ _ _ History Ready).
Qed.

(** ## Register facts after the step

    A local write changes bytes only inside its operand.
    The frame has enough room below the return address
    and the saved frame pointer. A returning reporter can
    invalidate every tracked register and slot. *)

Lemma holds_forgotten a w t : intact a w t -> holds_all a w forgotten t.
Proof.
  intro Safe. split; [exact Safe|]. split.
  - constructor; [intros r o; discriminate|intros d o []].
  - split; [intros d o []|constructor].
Qed.

Lemma local_permitted a w d n need :
  -stack_depth a <= d -> d + n <= -8 -> allowed a w (sp w + d) n need.
Proof. intros Lo Hi. apply InStack; intros; lia. Qed.

Lemma array_effect rt h a w pre v op t act addr n need d :
  well_placed a w -> holds_all a w pre v ->
  touches op = Operand addr n need -> effective_address addr v = sp w + d ->
  -stack_depth a <= d -> d + n <= -8 ->
  audit_step rt h op v = Some (act,t) ->
  holds_all a w (propagate op (local_destination need d) pre) t.
Proof.
  intros Layout (Before & Values & Slots & Claims) Touch At Lo Hi Step.
  pose proof (audit_effect _ _ _ _ _ _ Step) as Effect.
  pose proof Effect as Memory. unfold instruction_effect in Memory. rewrite Touch in Memory.
  destruct Memory as (_ & Map & Bytes).
  assert (Kept : forall name, op = Invoke name -> kept_regs v t Amd64AuditRegisters.caller_saved).
  { intros name ->. discriminate. }
  assert (Frame : frame_change a w pre v t op (local_destination need d)).
  { destruct need.
    - exact (kept_slots_same _ _ _ _ Bytes).
    - exists addr,n. split; [exact Touch|]. split; [exact Lo|]. split; [lia|exact At]. }
  destruct (update_words_sound _ _ _ _ _ _ _ _ _ (local_destination need d) Values Slots
    (proj2 (stack_extent _ _ Layout)) Step Effect
    (audit_stored_word _ _ _ _ _ _ Step) Kept Frame) as (After & Inside).
  split; [|exact (conj After (conj Inside Claims))].
  eapply preserves_trans; [exact Before|]. destruct need.
  - now apply preserves_same.
  - rewrite At in Bytes. exact (preserves_write _ _ _ _ _ _ Layout
      (local_permitted _ _ _ _ _ Lo Hi) Map Bytes).
Qed.

Theorem local_after rt hs entry code a w cx tick pc v pre op post act t :
  well_placed a w -> poll_contract a w rt -> reporters_for code a w rt ->
  holds_all a w pre v ->
  local_reason rt hs entry code a w cx tick pc v pre op post ->
  audit_step rt (hs tick pc) op v = Some (act,t) -> holds_all a w post t.
Proof.
  intros Layout Poll (_ & Handler & Error) Known Reason Step.
  destruct Reason as [k stack All Allowed -> | -> _ -> | -> AtError -> | -> _ |
    addr n need d Touch At Lo Hi Grant Init ->].
  - exact (propagate_sound _ _ _ _ _ _ _ _ _ _ Layout Poll All Allowed Step).
  - cbn [audit_step] in Step.
    destruct (call_helper rt local_reporter v) as [u|] eqn:Call; [|discriminate].
    injection Step as <- <-. apply holds_forgotten.
    exact (preserves_trans _ _ _ _ _ (proj1 Known) (Handler _ _ Call)).
  - cbn [audit_step] in Step.
    destruct (call_helper rt error_reporter v) as [u|] eqn:Call; [|discriminate].
    injection Step as <- <-. apply holds_forgotten.
    pose proof (proj1 (error_shape _ _ _ AtError)) as Here.
    exact (preserves_trans _ _ _ _ _ (proj1 Known) (Error (nth_error_In _ _ Here) _ _ Call)).
  - discriminate.
  - exact (array_effect _ _ _ _ _ _ _ _ _ _ _ _ _ Layout Known Touch At Lo Hi Step).
Qed.
