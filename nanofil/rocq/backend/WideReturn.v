(** This control shows that a compiled variadic function can reach the
    wide return case of [RootCut.phase_at]. It checks the pending moves
    at the return address, before the caller saves the result. *)
From Stdlib Require Import List String ZArith Bool Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics Maps Identity.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRep SelectRuntime Amd64Compiled Amd64AuditCompiler
  Located LocatedAllocation SelectDriver SelectStack SelectReturn SelectInv SelectLiveness PacketBodyCut
  SelectFootprint SelectRouting Amd64Published Amd64Step SelectFragment OpenLocated Amd64NativeHeap SelectRetained SelectHeap.
Import ListNotations.
Local Open Scope Z_scope.
From Backend Require Import WideFixture WideHeap SelectMoves SelectImportLane Amd64Xmm.
From Backend Require Import WidePost WideFrame SelectLayout.
From Backend Require RootCut SelectDriverExample.
Definition nextitem := Eval vm_compute in nth 3 (items md) first.
Definition eb : eblock.
Proof. let z := eval vm_compute in (SelectDriver.action nextitem) in lazymatch z with Instruction _ ?y _ _ => exact y end. Defined.
Definition grp (i:nat) := Group (firstn 1 (skipn i (b_insts blk))) (firstn 1 (skipn i (eb_insts eb))).
Lemma successor st mem fuel : site parts md nextitem (mkLConfig (with_store (lc_frame l) st) [] mem fuel) 35.
Proof.
  split; [vm_compute;right;right;right;now left|]. split; [reflexivity|].
  split; [exists (skipn 44 ls); vm_compute;reflexivity|]. left. split; [vm_compute;reflexivity|].
  exists blk,[grp 0;grp 1],(grp 2),[]. repeat split.
  do 3 (constructor;[apply (SelectDriverExample.single_interval (Abi.module_symbols md));reflexivity|]). constructor.
Qed.
Lemma window : channel_window md parts (lc_frame l) [] rc (channels_of result) 0 31.
Proof.
  split.
  - intros [|[|[|[|[|k]]]]] line H; vm_compute in H |- *; try discriminate; exact H.
  - split.
    + intros j J. change (31 < j < 35)%nat in J. assert (j=32%nat \/ j=33%nat \/ j=34%nat) by lia.
      destruct H as [->|[->| ->]];vm_compute;reflexivity.
    + left. split; [split;[vm_compute;reflexivity|exists nextitem;split;[vm_compute;right;right;right;now left|vm_compute;reflexivity]]|].
      intros st mem fuel. exists nextitem. exact (successor st mem fuel).
Qed.
(** The machine returns the bits in XMM0. Extracting them into RAX
    leaves the stack slot writable for every choice of flags. *)
Lemma pending : RootCut.pending_moves Wd md parts place c inner l u rc 0 result.
Proof.
  intro h. split; [vm_compute;reflexivity|]. intro g. exists (after g). split; [|exact (post g)].
  pose proof (actual_slot g 8 (or_introl eq_refl)) as Good.
  assert (Slot : slot_ok rc b (extracted DoubleLane g u) 8).
  { destruct Good as [A B C D E F G H]. constructor; [exact A|exact B|exact C|exact D|exact E|vm_compute;reflexivity|exact G|exact H]. }
  pose proof (save_slot place inner (layout_of md) l b (conj (Z.le_refl _) eq_refl) rc _ 8 "rax" RAX eq_refl Slot ltac:(vm_compute;reflexivity)) as Move.
  assert (Bits : get_reg S64 RAX (extracted DoubleLane g u) = 4294967313) by (vm_compute;reflexivity).
  rewrite Bits in Move.
  assert (Store : rstore_key rc "rax" (KTmp (TAtom "answer")) = [ins "mov" "q" [reg "rax";Layout.mem (-8) "rbp"]]) by (vm_compute;reflexivity).
  assert (Bytes : forall t, bytes (extracted DoubleLane g t) = bytes t) by reflexivity.
  rewrite Bytes in Move.
  assert (Release : forall t, SelectRelease.released 0 h t = t) by reflexivity.
  rewrite Store,Release.
  unfold after. exact Move.
Qed.
Theorem resumed : RootCut.phase_at Wd md parts place [] c inner l 31 u.
Proof.
  right. split.
  - exists callitem. split; [apply nth_In;vm_compute;lia|]. split;[vm_compute;now left|vm_compute;lia].
  - split; [split;[reflexivity|split;[intros;reflexivity|split;[vm_compute;easy|intros;discriminate]]]|].
    exists rc,result,0. split; [vm_compute;easy|]. exact (conj window pending).
Qed.
