(** A store writes the same number of bytes whether
    its source is a constant, an allocated register or
    a spill. We prove that the emitted instructions
    use the checked address in RAX, including when
    they first reload a temporary into EDX or RDX. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Layout EmitOps EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64AuditWorld Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditDecode
  Amd64AuditAccess Amd64AuditPermit Amd64Poll Amd64AuditEffect Amd64AuditCheck Amd64AuditDirect
  Amd64AuditRegisters Amd64AuditSpans Amd64AuditTable Amd64AuditRun Amd64AuditABI
  Amd64AuditABIRun Amd64AuditWords Amd64EmitStable Amd64EmitReuse Amd64EmitLinear
  Amd64EmitTable Amd64EmitPath Amd64EmitLocal Amd64EmitChain Amd64EmitLiteral
  Amd64EmitBounds Amd64AllocatedHome Amd64EmitStack Amd64EmitIntegerLoad Amd64LoopGuard.
From Backend Require Amd64RawLoad Amd64RawStore Amd64Patch Amd64PatchBody Amd64PatchStore Amd64ByteFamily.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Literal operands

    A literal up to four bytes always fits in the
    instruction. For a larger literal we reuse the
    proof that accounts for a separate move through
    the scratch register when necessary. *)

Definition as_field w :=
  match w with
  | Wb => Amd64Patch.ByteField | Wh => Amd64Patch.HalfField
  | Ww => Amd64Patch.IntField | _ => Amd64Patch.LongField
  end.

Lemma store_width w :
  writes_integer w = true -> Amd64Patch.field_width (as_field w) = w.
Proof. destruct w; intro Int; try discriminate; reflexivity. Qed.

Definition store_rows rc (k : knowledge) w v :=
  match v with
  | Tmp d =>
      match nm_find d (rc_reg rc) with
      | Some _ => [Some k]
      | None => [Some k;Some k]
      end
  | Const x => Amd64PatchStore.store_rows k (as_field w) x
  | Global _ => []
  end.

Lemma store_constant a code cx table pc k rc w x :
  writes_integer w = true -> known_reg (words k) RDX = None ->
  authorized_rax k (width_bytes w) Write ->
  segment a code cx table pc k (rraw_store rc w (Const x))
    (store_rows rc k w (Const x)) (Some k).
Proof.
  intros Int Scratch Permit. cbn [store_rows].
  rewrite <- (store_width w Int) in Permit |- *.
  rewrite Amd64PatchBody.literal_store, (store_width w Int).
  exact (Amd64PatchStore.write_segment _ _ _ _ _ _ _ _ Scratch Permit).
Qed.

(** ## Register operands

    One move suffices when the value has a register.
    A spill first loads an entire 32-bit or 64-bit
    operand. The final store can still be as narrow
    as a single byte. *)

Definition from_register w h :=
  match width_suffix w, hreg_width h w with
  | Some suf, Some rn => [ins "mov" suf [reg rn;mem 0 "rax"]]
  | _, _ => todo "store width"
  end.

Definition spill_class w := match w with Wl => L | _ => W end.

Lemma store_source rc w x :
  writes_integer w = true ->
  rraw_store rc w (Tmp x) =
    match nm_find x (rc_reg rc) with
    | Some h => from_register w h
    | None => rload rc (Tmp x) (spill_class w) "d" ++ store_insn w "d"
    end.
Proof.
  intro Int. unfold rraw_store. destruct w; try discriminate;
    destruct (nm_find x (rc_reg rc)); reflexivity.
Qed.

Definition store_move w home :=
  match home with Some h => from_register w h | None => store_insn w "d" end.

Definition store_gpr home :=
  match home with Some h => home_register h | None => RDX end.

Lemma decode_store_move w home :
  writes_integer w = true ->
  exists z l, operand_size z = width_bytes w /\ store_move w home = [l] /\
    audit_decode l = Some (Ordinary (IStore z (store_gpr home) (mkAddress RAX 0))).
Proof.
  unfold writes_integer. destruct (Amd64RawStore.integer_store_size w) as [z|] eqn:Size;
    [|discriminate].
  intro Int. exists z. destruct w; try discriminate Size; injection Size as <-;
    destruct home as [[]|]; eexists; repeat split.
Qed.

Lemma store_register a code cx table pc k w home :
  writes_integer w = true -> authorized_rax k (width_bytes w) Write ->
  segment a code cx table pc k (store_move w home) [Some k] (Some k).
Proof.
  intros Int Access. destruct (decode_store_move w home Int) as (z & l & Width & -> & Decode).
  rewrite <- Width in Access.
  exact (register_store_segment _ _ _ _ _ _ _ _ _ _ Decode (learned_extends _ _ _ _ _) Access).
Qed.

Lemma store_reload a code cx table pc k rc w x d :
  writes_integer w = true -> nm_find x (rc_reg rc) = None ->
  slot (rc_cx rc) (KTmp x) = Some d -> fits_stack a d ->
  base_known k -> known_reg (words k) RDX = None ->
  segment a code cx table pc k (rload rc (Tmp x) (spill_class w) "d") [Some k] (Some k).
Proof.
  intros Int Place Slot Fits Base Scratch.
  destruct w; try discriminate Int; cbn [spill_class rload class_half];
    rewrite Place; unfold with_slot; rewrite Slot.
  all: try solve [exact (scratch_read32 _ _ _ _ _ _ _ "edx" _ Base Scratch Fits eq_refl)].
  exact (scratch_read _ _ _ _ _ _ _ "rdx" _ Base Fits eq_refl Scratch).
Qed.

Definition store_ready a rc v :=
  match v with
  | Tmp x =>
      match nm_find x (rc_reg rc) with
      | Some _ => True
      | None => exists d, slot (rc_cx rc) (KTmp x) = Some d /\ fits_stack a d
      end
  | Const _ => True
  | Global _ => False
  end.

Theorem store_segment a code cx table pc k rc w v :
  writes_integer w = true -> store_ready a rc v ->
  base_known k -> known_reg (words k) RDX = None ->
  authorized_rax k (width_bytes w) Write ->
  segment a code cx table pc k (rraw_store rc w v) (store_rows rc k w v) (Some k).
Proof.
  intros Int Ready Base Scratch Access. destruct v as [x|x|g]; try contradiction.
  - rewrite (store_source _ _ _ Int). cbn [store_rows store_ready] in *.
    destruct (nm_find x (rc_reg rc)) as [h|] eqn:Place.
    + exact (store_register _ _ _ _ _ _ _ (Some h) Int Access).
    + destruct Ready as (d & Slot & Fits).
      eapply (segment_join _ _ _ _ _ _ _ [Some k] k _ [Some k]).
      * exact (store_reload _ _ _ _ _ _ _ _ _ _ Int Place Slot Fits Base Scratch).
      * exact (store_register _ _ _ _ _ _ _ None Int Access).
  - exact (store_constant _ _ _ _ _ _ _ _ _ Int Scratch Access).
Qed.


(** A store introduces no labels, even if it needs
    a second instruction. This lets a caller append
    its rows at the current position in the file. *)
Lemma store_instructions rc w v :
  writes_integer w = true -> Forall instruction_only (rraw_store rc w v).
Proof.
  intro Int. destruct v as [x|x|g].
  - rewrite (store_source _ _ _ Int).
    destruct (nm_find x (rc_reg rc)) as [h|] eqn:Place.
    + destruct w; repeat constructor.
    + apply Forall_app. split; [|destruct w; repeat constructor].
      destruct w; cbn [spill_class rload class_half]; rewrite Place; unfold with_slot;
        destruct (slot (rc_cx rc) (KTmp x)); repeat constructor.
  - rewrite <- (store_width w Int), Amd64PatchBody.literal_store.
    destruct (as_field w); try solve [repeat constructor].
    cbn [Amd64PatchBody.field_store]. destruct (Amd64ByteFamily.choose_store x); repeat constructor.
  - destruct w; try discriminate Int; repeat constructor.
Qed.
