(** The comparison reads both inputs before it writes the result.
    Even if the result reuses an input register, the caller still has
    the same stack and every [[lower]] still occupies its original slot. *)

From Stdlib Require Import String List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Emit EmitOps EmitInst Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AuditDecodeProof
  Amd64AuditEffect Amd64AllocatedHome Amd64File Amd64LoopGuard Amd64CmpXchg Amd64RawLoad Located LocatedAllocation
  SelectTerms SelectRep SelectFile SelectLet SelectFootprint SelectScalar SelectFragment Gimso SelectReturn
  Fuse SelectCompare SelectWindows LocatedTyped SelectSpill SelectScratch SelectALU SelectMoves SelectStoreFrame.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma cas_frame md outer cs s u links pm rc st t z x hit nv :
  chain md outer cs s u links -> body pm rc s st u -> SelectPanic.link_ok rc = true -> exit_area rc s u ->
  (forall y, reserved outer y -> y < x \/ x + operand_size z <= y) ->
  mapped t = mapped u -> bytes t = cas_bytes_after z (bytes u) x hit nv ->
  (forall g, observed g -> get_reg S64 g t = get_reg S64 g u) ->
  chain md outer cs s t links /\ body pm rc s st t.
Proof.
  intros Chain Body Link Area Apart Map Data Same.
  destruct hit.
  - set (r := set_bytes (bytes u) t).
    assert (Keep : unchanged u r RAX) by (split; [reflexivity|split; [exact Map|intros; now apply Same]]).
    replace t with (set_bytes (write_at z (bytes r) x (wrap z nv)) r).
    + exact (store_frame md outer cs s r links pm rc st u z x (wrap z nv)
        (chain_bytes _ _ _ _ _ _ r Chain eq_refl) (preserve_body _ _ _ _ _ _ Keep Body) Link Area Apart).
    + change (set_bytes (cas_bytes_after z (bytes u) x true nv) t = t). rewrite <- Data. now destruct t.
  - split; [exact (chain_bytes _ _ _ _ _ _ _ Chain Data)|].
    apply (preserve_body _ _ _ _ u t); [split; [exact Data|split; [exact Map|intros; now apply Same]]|exact Body].
Qed.

Lemma cas_save {rt code} (a : addresses rt code) c lo l rc d r half u val :
  nm_find d (rc_reg rc) = Some r -> temp_is_w rc d = half ->
  get_reg S64 RAX u = val -> wrap (width half) val = val ->
  moves a c lo l u (rstore_key rc "rax" (KTmp d)) (set_reg S64 (home_register r) val u).
Proof.
  intros Reg Half Value Small. unfold rstore_key. rewrite Reg,Half,<- Small,<- zero_upper.
  eapply decoded_move with (i:=IMov (width half) (SReg RAX) (home_register r));
    [auto|destruct half,r; reflexivity|intros; discriminate|].
  intro h. cbn [Amd64Step.step source_value]. rewrite <- Value. unfold get_reg. now rewrite wrap_narrower by (destruct half; cbn; lia).
Qed.
