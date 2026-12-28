(** The allocated emitter moves an integer argument into
    a scratch register before some branches, returns and
    arithmetic instructions. We certify this move for an
    arbitrary allocation. When it reads the stack, the
    active [[frame]] supplies permission for the read. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Layout EmitOps EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64AuditWorld Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditDecode
  Amd64AuditAccess Amd64AuditPermit Amd64Poll Amd64AuditEffect Amd64AuditCheck Amd64AuditDirect
  Amd64AuditRegisters Amd64AuditSpans Amd64AuditTable Amd64AuditRun Amd64AuditABI
  Amd64AuditABIRun Amd64AuditWords Amd64EmitStable Amd64EmitReuse Amd64EmitLinear
  Amd64EmitTable Amd64EmitPath Amd64EmitLocal Amd64EmitChain Amd64EmitLiteral
  Amd64EmitBounds Amd64AllocatedHome Amd64EmitStack Amd64EmitIntegerLoad Amd64LoopGuard Amd64EmitArrival
  Amd64EmitSequence Amd64EmitFrame Amd64EmitHomes Amd64EmitHeader Amd64EmitFailure Amd64EmitInitialize Amd64ByteFamily Emit.
From Backend Require Amd64RawLoad Amd64RawStore.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition has_operand rc v :=
  match v with
  | Tmp x => usable_home rc x
  | Const _ => True
  | Global _ => False
  end.

Definition spells_pair tag r :=
  spells (reg64 tag) r /\ register (reg32 tag) = Some (S32,r).

Lemma scratch_move32 a code cx table pc k s d src dst :
  register s = Some (S32,src) -> register d = Some (S32,dst) ->
  known_reg (words k) dst = None ->
  segment a code cx table pc k [ins "mov" "l" [reg s;reg d]] [Some k] (Some k).
Proof.
  intros From To Empty. set (op := Ordinary (IMov S32 (SReg src) dst)).
  assert (Decode : audit_decode (ins "mov" "l" [reg s;reg d]) = Some op).
  { lazy -[register]. now rewrite From, To. }
  apply segment_next. eapply explain_less with (full := propagate op None k).
  - exact (explain_instruction _ _ _ _ _ _ _ _ _ Decode (learned_extends _ _ _ _ _) eq_refl).
  - exact (forget_scratch _ _ Empty).
Qed.

Lemma scratch_immediate a code cx table pc k l z value dst :
  audit_decode l = Some (Ordinary (IMov z (SImm value) dst)) ->
  known_reg (words k) dst = None ->
  segment a code cx table pc k [l] [Some k] (Some k).
Proof.
  intros Decode Empty.
  set (op := Ordinary (IMov z (SImm value) dst)).
  apply segment_next. eapply explain_less with (full := propagate op None k).
  - eapply (explain_instruction a code cx pc k k _ op); [exact Decode|apply learned_extends|reflexivity].
  - destruct z; exact (forget_scratch _ _ Empty).
Qed.


(** ## Immediate operands

    A 32-bit move also fills a 64-bit register when
    the upper bits are zero. For other constants the
    emitter chooses between a sign-extended immediate
    and a full 64-bit move. *)

Lemma constant32 a code cx table pc k value name dst :
  0 <= value < two32 -> register name = Some (S32,dst) ->
  known_reg (words k) dst = None ->
  segment a code cx table pc k [ins "mov" "l" [imm value;reg name]] [Some k] (Some k).
Proof.
  intros Bound Name Empty. apply (scratch_immediate _ _ _ _ _ _ _ S32 value dst); [|exact Empty].
  assert (Fits : immediate_fits S32 value = true).
  { change ((-2147483648 <=? value) && (value <? two32) = true).
    rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. lia. }
  lazy -[register immediate_fits]. now rewrite Name, Fits.
Qed.

Lemma constant_move a code cx table pc k n half full low dst :
  spells full dst -> register low = Some (S32,dst) -> known_reg (words k) dst = None ->
  segment a code cx table pc k (load_const_reg n half full low) [Some k] (Some k).
Proof.
  intros Full Low Empty. unfold spells in Full. unfold load_const_reg.
  destruct half.
  - eapply constant32; [apply Z.mod_pos_bound; reflexivity|exact Low|exact Empty].
  - fold (signed_literal n). pose proof (signed_literal_range n) as Range.
    set (v := signed_literal n) in *. clearbody v.
    destruct ((0 <=? v) && (v <? two31)) eqn:Small.
    + rewrite andb_true_iff, Z.leb_le, Z.ltb_lt in Small.
      eapply constant32; [unfold two31, two32 in *; lia|exact Low|exact Empty].
    + destruct ((-two31 <=? v) && (v <? 0)) eqn:Signed.
      * apply (scratch_immediate _ _ _ _ _ _ _ S64 v dst); [|exact Empty].
        assert (Fits : immediate_fits S64 v = true).
        { change ((-two31 <=? v) && (v <? two31) = true).
          rewrite andb_true_iff, Z.leb_le, Z.ltb_lt in Signed |- *.
          unfold two31 in *. lia. }
        lazy -[register immediate_fits reg64]. now rewrite Full, Fits.
      * apply (scratch_immediate _ _ _ _ _ _ _ S64 v dst); [|exact Empty].
        assert (Fits : wide_immediate_fits v = true).
        { change ((-two63 <=? v) && (v <? two64) = true).
          rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. unfold two63, two64 in *. lia. }
        lazy -[register wide_immediate_fits reg64]. now rewrite Full, Fits.
Qed.


Lemma load_constant a code cx table k n half full low dst :
  spells full dst -> register low = Some (S32,dst) -> known_reg (words k) dst = None ->
  sequence_ok a code cx table k (load_const_reg n half full low) [Some k] (Some k).
Proof.
  intros Full Low Empty. apply sequence_plain.
  - unfold load_const_reg. destruct half; [repeat constructor|].
    fold (signed_literal n). destruct (_ && _); [|destruct (_ && _)]; repeat constructor.
  - apply self_edge.
  - intro pc. exact (constant_move _ _ _ _ _ _ _ _ _ _ _ Full Low Empty).
Qed.

(** ## Moving from a home

    The same two register spellings serve a direct
    move and a reload. The allocator can put the
    source in any usable home. We forget the result
    after the move, so the destination must be free. *)

Lemma low_spelling h : register (hreg32 h) = Some (S32,home_register h).
Proof. now destruct h. Qed.

Definition read_home rc x (half : bool) full low :=
  let dst := if half then low else full in
  match nm_find x (rc_reg rc) with
  | Some h => [ins "mov" (class_suffix half) [reg (hreg_at h half);reg dst]]
  | None => with_slot (rc_cx rc) (KTmp x)
              (fun off => [ins "mov" (class_suffix half) [mem (-off) "rbp";reg dst]])
  end.

Lemma home_move a code table rc n k x half full low dst :
  active_frame a rc n -> usable_home rc x ->
  base_known k -> known_reg (words k) dst = None ->
  spells full dst -> register low = Some (S32,dst) ->
  sequence_ok a code (rc_cx rc) table k (read_home rc x half full low) [Some k] (Some k).
Proof.
  intros Active Home Base Scratch Full Low.
  unfold read_home, usable_home in *. destruct (nm_find x (rc_reg rc)) as [h|].
  - apply sequence_one; [exact I|]. intro pc. destruct half.
    + exact (scratch_move32 _ _ _ _ _ _ _ _ _ _ (low_spelling h) Low Scratch).
    + exact (scratch_move _ _ _ _ _ _ _ _ _ _ (home_spelling h) Full Scratch).
  - destruct Home as (d & At & Valid). unfold with_slot. rewrite At.
    apply sequence_one; [exact I|]. intro pc. destruct half.
    + exact (scratch_read32 _ _ _ _ _ _ _ _ _ Base Scratch
        (active_range _ _ _ _ Active (proj1 Valid)) Low).
    + exact (scratch_read _ _ _ _ _ _ _ _ _ Base
        (active_range _ _ _ _ Active (proj1 Valid)) Full Scratch).
Qed.

Theorem scalar_source a code table rc n k v kind tag dst :
  active_frame a rc n -> has_operand rc v -> kind = W \/ kind = L ->
  base_known k -> known_reg (words k) dst = None -> spells_pair tag dst ->
  sequence_ok a code (rc_cx rc) table k (rload rc v kind tag) [Some k] (Some k).
Proof.
  intros Active Home Kind Base Scratch Pair. destruct v as [x|z|]; [| |contradiction].
  - destruct Pair as [Full Low]. destruct Kind as [->| ->].
    + exact (home_move _ _ _ _ _ _ x true _ _ _ Active Home Base Scratch Full Low).
    + exact (home_move _ _ _ _ _ _ x false _ _ _ Active Home Base Scratch Full Low).
  - destruct Pair as [Full Low]. destruct Kind as [->| ->].
    + exact (load_constant _ _ _ _ _ z true _ _ _ Full Low Scratch).
    + exact (load_constant _ _ _ _ _ z false _ _ _ Full Low Scratch).
Qed.

Lemma single_stable a code cx table k ls :
  sequence_ok a code cx table k ls [Some k] (Some k) ->
  sequence_ok a code cx table k ls (stable_rows k ls) (Some k).
Proof.
  intro Move. destruct (sequence_rows _ _ _ _ _ _ _ _ Move O) as [Size _].
  unfold stable_rows. now rewrite <- Size.
Qed.

(** The emitter omits a copy when the allocated source
    already has the desired register and width. We
    use the length of the emitted code to account
    for the missing row. *)
Theorem scalar_move a code table rc n k v half full low dst :
  active_frame a rc n -> has_operand rc v -> base_known k ->
  known_reg (words k) dst = None -> spells full dst -> register low = Some (S32,dst) ->
  let ls := rload_into rc v half full low in
  sequence_ok a code (rc_cx rc) table k ls (stable_rows k ls) (Some k).
Proof.
  intros Active Home Base Scratch Full Low ls.
  destruct v as [x|z|]; [| |contradiction].
  - pose proof (home_move a code table rc n k x half _ _ _ Active Home Base Scratch Full Low) as Move.
    unfold ls, rload_into. unfold read_home in Move. destruct (nm_find x (rc_reg rc)).
    + destruct (_ && _); [apply sequence_nil|now apply single_stable].
    + now apply single_stable.
  - apply single_stable. exact (load_constant _ _ _ _ _ z half _ _ _ Full Low Scratch).
Qed.


(** ## Writing an allocated result

    A result may replace a register or a spill slot.
    In both cases the destination must be absent
    from the facts needed after this instruction.
    The frame supplies room for a spilled word. *)

Definition free_target rc x k :=
  match nm_find x (rc_reg rc) with
  | Some h => known_reg (words k) (home_register h) = None
  | None => exists d, slot (rc_cx rc) (KTmp x) = Some d /\
              frame_word (rc_cx rc) d /\ clear_word k d
  end.

Theorem save_integer a code table rc n k x src r :
  active_frame a rc n -> base_known k -> free_target rc x k ->
  spells src r -> register (reg32_of_full src) = Some (S32,r) ->
  sequence_ok a code (rc_cx rc) table k (rstore_key rc src (KTmp x)) [Some k] (Some k).
Proof.
  intros Active Base Free Full Low.
  unfold free_target in Free. cbn [rstore_key].
  destruct (nm_find x (rc_reg rc)) as [h|].
  - apply sequence_one; [exact I|]. intro pc. destruct (temp_is_w rc x).
    + exact (scratch_move32 _ _ _ _ _ _ _ _ _ _ Low (low_spelling h) Free).
    + exact (scratch_move _ _ _ _ _ _ _ _ _ _ Full (home_spelling h) Free).
  - destruct Free as (d & At & Valid & Clear).
    unfold slot_store, with_slot. rewrite At.
    apply sequence_one; [exact I|]. intro pc.
    exact (scratch_write _ _ _ _ _ _ _ _ _ Base (active_range _ _ _ _ Active Valid) Full Clear).
Qed.
