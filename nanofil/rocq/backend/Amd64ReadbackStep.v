(** We prove that a machine instruction respects the
    store and load recorded in the IR. The proof uses
    the existing safety table to justify the write.
    It then follows the written bytes to the return
    registers, including the zero status for a normal
    return. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Memory.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Procedure Amd64LoopAttempt Amd64AuditWorld Amd64AuditState Amd64AuditFacts
  Amd64AuditClaims Amd64AuditDecode Amd64AuditRegisters Amd64AuditEffect Amd64AuditEffectProof
  Amd64AuditPermit Amd64AuditAccess Amd64AuditCheck Amd64Location Amd64Readback Amd64ReadbackCheck
  Amd64AuditRun Amd64AuditArea.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Writing the word

    A successful store must write the low eight bytes
    of the constant. An immediate store on AMD64 first
    sign-extends a 32-bit value. A register store takes
    its bits from the preceding full-width move. *)

Lemma word_permission a q w v op stack addr :
  well_placed a w -> permitted a w v op stack ->
  touches op = Operand addr 8 Write -> alignment_of op = 1 ->
  area_of addr = Payload -> effective_address addr v = rb_base q w ->
  rb_base q w + 8 <= size_modulus S64 /\
  admitted_payload a w (rb_base q w) 8 Write 1.
Proof.
  intros Layout [_ Granted] Touch Align Area At.
  rewrite Touch, Align, Area, At in Granted.
  destruct Granted as [Allowed [Grant _]]. split; [|exact (Grant eq_refl)].
  exact (proj2 (in_address_space _ _ _ 8 _ Layout ltac:(lia) Allowed)).
Qed.

Lemma rb_immediate a q w rt h i addr v act t stack :
  well_placed a w -> permitted a w v (Immediate S64 i addr) stack ->
  area_of addr = Payload -> effective_address addr v = rb_base q w ->
  audit_step rt h (Immediate S64 i addr) v = Some (act,t) ->
  word_written a q w (wrap S64 (signed_at S32 i)) t.
Proof.
  intros Layout Permit Area At Step.
  destruct (word_permission _ _ _ _ _ _ _ Layout Permit eq_refl eq_refl Area At)
    as [Fits Grant].
  cbn [audit_step] in Step. rewrite At in Step.
  destruct (_ && _) eqn:OK; [|discriminate]. injection Step as _ <-.
  exact (rb_store_bytes _ _ _ _ _ Fits Grant).
Qed.

Lemma rb_register_store a q w rt h r addr v act t stack :
  well_placed a w -> permitted a w v (Ordinary (IStore S64 r addr)) stack ->
  area_of addr = Payload -> effective_address addr v = rb_base q w ->
  audit_step rt h (Ordinary (IStore S64 r addr)) v = Some (act,t) ->
  word_written a q w (get_reg S64 r v) t.
Proof.
  intros Layout Permit Area At Step.
  destruct (word_permission _ _ _ _ _ _ _ Layout Permit eq_refl eq_refl Area At)
    as [Fits Grant].
  cbn [audit_step step] in Step. rewrite At in Step.
  destruct (accessible _ _ _) eqn:OK; [|discriminate]. injection Step as _ <-.
  pose proof (rb_store_bytes _ _ _ v (get_reg S64 r v) Fits Grant) as Stored.
  now rewrite (wrap_small _ _ (get_reg_range S64 r v)) in Stored.
Qed.

Lemma kept_word_bytes rt h op v act t :
  keeps_memory op = true ->
  audit_step rt h op v = Some (act,t) -> bytes t = bytes v.
Proof.
  intros Keep Step. pose proof (audit_effect _ _ _ _ _ _ Step) as Effect.
  unfold keeps_memory in Keep. unfold instruction_effect in Effect.
  destruct (touches op) as [|addr n need| | |]; try discriminate.
  - exact (proj2 Effect).
  - destruct need; [exact (proj2 (proj2 Effect))|discriminate].
Qed.

(** ## From the byte to the return

    We prove the effect of each permitted move on the
    selected byte. Neither the status calculation nor the
    epilogue may change the result or the stored bytes. *)

Lemma rb_select a q w value rt h addr r v act t :
  0 <= rb_offset q < 8 -> word_written a q w value v ->
  effective_address addr v = rb_base q w + rb_offset q ->
  audit_step rt h (Ordinary (ILoadExt false S8 S32 addr r)) v = Some (act,t) ->
  phase_holds a q w value (Selected r) t.
Proof.
  intros Range Stored At Step.
  cbn [audit_step step] in Step. change (size_ltb S8 S32) with true in Step.
  rewrite At in Step. destruct (accessible _ _ _) eqn:OK; [|discriminate].
  injection Step as _ <-. split; [eapply word_unchanged; [exact Stored|reflexivity]|].
  rewrite get_set_reg_same by reflexivity. rewrite (rb_read_written _ _ _ _ _ Range Stored).
  apply wrap_small. pose proof (rb_byte_range q value).
  pose proof (size_modulus_ge S32). lia.
Qed.

Lemma rb_clear a q w value rt h v act t :
  phase_holds a q w value (Selected RDX) v ->
  audit_step rt h (Ordinary (IBinary BXor S32 (SReg RAX) RAX)) v = Some (act,t) ->
  readback_result a q w value t.
Proof.
  intros [WrittenBytes Result] Step.
  cbn [audit_step step source_value binary_value binary_writes] in Step.
  rewrite Z.lxor_nilpotent in Step. injection Step as _ <-.
  split; [eapply word_unchanged; [exact WrittenBytes|reflexivity]|].
  split.
  - rewrite get_reg_set_flags, get_set_reg_other by discriminate. exact Result.
  - rewrite get_reg_set_flags, get_set_reg_same by (cbn; lia). reflexivity.
Qed.

(** ## Spilling the result

    The ABI proof gives a physical range for each frame
    access. The written object lies outside that range.
    We also track the low four bytes of the frame word
    that carries the result. *)

Definition rb_areas a w v op :=
  forall addr n need, touches op = Operand addr n need ->
    in_area a w (area_of addr) (effective_address addr v) n need (alignment_of op).

Lemma rb_frame_write a q w value rt h src d v act t :
  well_placed a w -> word_written a q w value v ->
  rb_areas a w v (Ordinary (IStore S64 src (mkAddress RBP d))) ->
  audit_step rt h (Ordinary (IStore S64 src (mkAddress RBP d))) v = Some (act,t) ->
  word_written a q w value t /\
  read_at S32 (bytes t) (effective_address (mkAddress RBP d) t) = get_reg S32 src v.
Proof.
  intros Layout [Fits Grant WrittenBytes] Areas Step.
  pose proof (payload_apart _ _ _ _ _ _ Layout Grant) as Apart.
  destruct (Areas (mkAddress RBP d) 8 Write eq_refl) as (Lo & _ & Hi).
  specialize (Hi eq_refl).
  cbn [audit_step step] in Step.
  destruct (accessible _ _ _) eqn:OK; [|discriminate]. injection Step as _ <-.
  split.
  - constructor; [exact Fits|exact Grant|].
    intros i Range. cbn [bytes set_bytes]. unfold write_at.
    rewrite (write_bytes_outside 8) by lia. exact (WrittenBytes i Range).
  - cbn [bytes set_bytes effective_address address_base address_displacement].
    rewrite (read_at_narrower S32 S64) by (cbn; lia).
    rewrite read_write_at_same. unfold get_reg. rewrite wrap_wrap.
    apply wrap_narrower. cbn. lia.
Qed.

Lemma rb_away_effect r op rt h v act t :
  rb_away r op = true ->
  audit_step rt h op v = Some (act,t) ->
  keeps_memory op = true /\ forall z, get_reg z r t = get_reg z r v.
Proof.
  unfold rb_away. rewrite !andb_true_iff. intros [[_ Keep] Away] Step.
  split; [exact Keep|]. intros z.
  destruct op; try discriminate Away; cbn [audit_step] in Step.
  - destruct (step h i v) as [u|fault] eqn:Run; [|discriminate].
    injection Step as _ <-. unfold get_reg. rewrite (step_frame _ _ _ _ _ Run); [reflexivity|].
    apply negb_true_iff in Away. intro Member.
    assert (Found : existsb (gpr_eqb r) (writes i) = true).
    { apply existsb_exists. exists r. split; [exact Member|apply gpr_eqb_refl]. }
    congruence.
  - injection Step as _ <-. rewrite get_set_reg_other; [reflexivity|].
    intro Eq. apply negb_true_iff in Away. apply gpr_eqb_eq in Eq. congruence.
Qed.

Lemma rb_reload_value a q w value rt h d dst v act t :
  phase_holds a q w value (Spilled d) v ->
  audit_step rt h (Ordinary (ILoad S32 (mkAddress RBP d) dst)) v = Some (act,t) ->
  phase_holds a q w value (Selected dst) t.
Proof.
  intros [Stored Saved] Step.
  cbn [audit_step step] in Step. destruct (accessible _ _ _); [|discriminate].
  injection Step as _ <-. split; [eapply word_unchanged; [exact Stored|reflexivity]|].
  rewrite get_set_reg_same by reflexivity. rewrite (wrap_small _ _ (read_at_range _ _ _)).
  exact Saved.
Qed.

(** ## One successful step

    We combine the cases in a single rule. The
    initial phase and the operation determine which
    values the successor must retain. *)

Theorem readback_row_step a q w value rt h v op act t pre post stack :
  0 <= rb_offset q < 8 -> well_placed a w ->
  readback_row q w value v pre op post ->
  phase_holds a q w value pre v -> permitted a w v op stack -> rb_areas a w v op ->
  audit_step rt h op v = Some (act,t) ->
  phase_holds a q w value post t.
Proof.
  intros Range Layout Row Known Permit Areas Step.
  destruct Row as [op OK |i r Word|i addr Word Area At|r addr Area At|
    op OK Keep|addr r Area At|src dst| | | |src d|src d|d dst|d op Away|op A D].
  - exact I.
  - cbn [audit_step step source_value] in Step. injection Step as _ <-.
    cbn [phase_holds]. rewrite get_set_reg_same by reflexivity. now rewrite wrap_wrap.
  - subst value. exact (rb_immediate _ _ _ _ _ _ _ _ _ _ _ Layout Permit Area At Step).
  - cbn [phase_holds] in Known. subst value.
    exact (rb_register_store _ _ _ _ _ _ _ _ _ _ _ Layout Permit Area At Step).
  - exact (word_unchanged _ _ _ _ _ _ Known (kept_word_bytes _ _ _ _ _ _ Keep Step)).
  - exact (rb_select _ _ _ _ _ _ _ _ _ _ _ Range Known At Step).
  - destruct Known as [Stored Result]. cbn [audit_step step source_value] in Step.
    injection Step as _ <-. split; [eapply word_unchanged; [exact Stored|reflexivity]|].
    rewrite get_set_reg_same by reflexivity. now rewrite (wrap_small _ _ (get_reg_range S32 src v)).
  - exact (rb_clear _ _ _ _ _ _ _ _ _ Known Step).
  - cbn [audit_step] in Step. destruct (accessible _ _ _); [|discriminate].
    injection Step as _ <-. destruct Known as [Stored Result].
    split; [eapply word_unchanged; [exact Stored|reflexivity]|exact Result].
  - cbn [audit_step] in Step. destruct (accessible _ _ _); [|discriminate].
    injection Step as _ <-. destruct Known as [Stored Result].
    split; [eapply word_unchanged; [exact Stored|reflexivity]|exact Result].
  - exact (proj1 (rb_frame_write _ _ _ _ _ _ _ _ _ _ _ Layout Known Areas Step)).
  - destruct Known as [Stored Result].
    destruct (rb_frame_write _ _ _ _ _ _ _ _ _ _ _ Layout Stored Areas Step)
      as [Still Saved]. exact (conj Still (eq_trans Saved Result)).
  - exact (rb_reload_value _ _ _ _ _ _ _ _ _ _ _ Known Step).
  - destruct Known as [Stored Saved].
    destruct (rb_away_effect _ _ _ _ _ _ _ Away Step) as [Keep Base].
    pose proof (kept_word_bytes _ _ _ _ _ _ Keep Step) as Same.
    split; [exact (word_unchanged _ _ _ _ _ _ Stored Same)|].
    unfold effective_address. cbn [address_base]. now rewrite Same, Base.
  - destruct Known as (Stored & Result & Status).
    destruct (rb_away_effect _ _ _ _ _ _ _ A Step) as [Keep Left].
    destruct (rb_away_effect _ _ _ _ _ _ _ D Step) as [_ Right].
    split; [exact (word_unchanged _ _ _ _ _ _ Stored (kept_word_bytes _ _ _ _ _ _ Keep Step))|].
    rewrite Left, Right. now split.
Qed.

(** ## Attempts and returns

    We state the address and width before the machine
    touches memory. When the machine attempts the load,
    the selected byte is already present in memory. The
    proof of this fact requires no mapping assumption. *)

Definition readback_attempt a q w value v pre op :=
  match touches op with
  | Registers => True
  | Operand addr width need =>
      area_of addr = Payload ->
      match need with
      | Write =>
          (pre = Waiting \/ exists r, pre = Prepared r) /\
          width = 8 /\ effective_address addr v = rb_base q w
      | Read =>
          pre = Written /\ width = 1 /\
          effective_address addr v = rb_base q w + rb_offset q /\
          word_written a q w value v /\
          read_at S8 (bytes v) (effective_address addr v) = rb_byte q value
      end
  | _ => False
  end.

Lemma auxiliary_attempt a q w value v pre op :
  auxiliary op = true -> readback_attempt a q w value v pre op.
Proof.
  intro OK. unfold readback_attempt.
  destruct (touches op) as [|addr n need| | |] eqn:Touch;
    try exact I; try solve [intro Area; exact (False_rect _ (auxiliary_apart _ _ _ _ OK Touch Area))].
  all: destruct op; unfold auxiliary in OK; try discriminate; rewrite Touch in OK; discriminate.
Qed.

Lemma readback_before a q w value v pre op post :
  0 <= rb_offset q < 8 -> readback_row q w value v pre op post ->
  phase_holds a q w value pre v -> readback_attempt a q w value v pre op.
Proof.
  intros Range Row Known.
  destruct Row as [op OK |i r Word|i addr Word Area At|r addr Area At|
    op OK Keep|addr r Area At|src dst| | | |src d|src d|d dst|d op Away|op A D].
  - now apply auxiliary_attempt.
  - exact I.
  - intro. exact (conj (or_introl eq_refl) (conj eq_refl At)).
  - intro. split; [right; now exists r|exact (conj eq_refl At)].
  - now apply auxiliary_attempt.
  - intro. split; [reflexivity|]. split; [reflexivity|]. split; [exact At|].
    split; [exact Known|]. rewrite At. exact (rb_read_written _ _ _ _ _ Range Known).
  - exact I.
  - exact I.
  - intro Impossible. discriminate.
  - intro Impossible. discriminate.
  - intro Impossible. discriminate.
  - intro Impossible. discriminate.
  - intro Impossible. discriminate.
  - apply auxiliary_attempt. exact (rb_away_auxiliary _ _ Away).
  - apply auxiliary_attempt. exact (rb_away_auxiliary _ _ A).
Qed.

Lemma readback_return q w value v pre post :
  readback_row q w value v pre Return post -> post = Returning.
Proof.
  intro Row. inversion Row; subst; try discriminate. reflexivity.
Qed.
