(** The wide-return control replaces a scalar without moving the two
    roots of the [[snapshot]]. We check both the located temporaries and
    the words that the collector can scan in the caller's [[frame]]. *)
From Stdlib Require Import List String ZArith Bool Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics Maps Identity.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRep SelectRuntime Amd64Compiled Amd64AuditCompiler
  Located LocatedAllocation SelectDriver SelectStack SelectReturn SelectInv SelectLiveness PacketBodyCut
  SelectFootprint SelectRouting Amd64Published Amd64Step SelectFragment OpenLocated Amd64NativeHeap SelectRetained SelectHeap.
Import ListNotations.
Local Open Scope Z_scope.
From Backend Require Import WideFixture WideHeap.
From Backend Require PlainHandles.
Definition temps h := match h with
  | HSlot 8 => CWord (WInt 4294967313)
  | HSlot 16 => CWord (WInt 4096)
  | HSlot 40 | HSlot 48 => CCap (Ro idx)
  | HReg HR10 => CWord (WInt 4104)
  | _ => CWord (WInt 0) end.
Definition blk := hd (mkBlock (TAtom ""%string) [] [] (JRet (Const 0))) (fn_blocks take).
Definition pt := Exec (b_label blk) (skipn 2 (b_insts blk)) (b_jump blk).
Definition l := mkLConfig (mkLFrame take temps [] None pt) [] t (-4).
Section Post.
Variable flags0 : flag -> bool.
Let v := after flags0.
Lemma keep : retained_on Wd md c l v K ro zero.
Proof.
  constructor.
  - intros; exact I.
  - repeat split;try constructor;intros x Bad;contradiction.
  - intros x Bad;contradiction.
  - exact (live_heap flags0).
  - intros n g flag Bad. discriminate.
  - exact (protected flags0).
  - apply PlainHandles.plain_shadow. split; [intros lw i flag|split; intros lw n];
      intros (d & r & a & _ & _ & _ & Bad & _);contradiction.
  - assert (C : forallb (fun x => bytes v x =? bytes s x) meta = true) by (vm_compute; reflexivity).
    rewrite forallb_forall in C. intros x X. split; [apply Z.eqb_eq,C,metadata_in,X|reflexivity].
  - constructor; [intros x Bad|intros p cap Bad|intros x Bad| |intros i Bad|intros i Bad|intros k i Bad];try contradiction.
    intros p o H. exfalso. change (frame_chain s 0 0 p o) in H. induction H; [contradiction|assumption].
  - intros i Bad; contradiction.
Qed.
Lemma only p o : frame_chain v 132320 16704 p o -> p=132320 /\ o=16704.
Proof. intros H. induction H; [now split|]. destruct IHframe_chain as [-> _]. contradiction H0. vm_compute;reflexivity. Qed.
(** The frame chain ends after one link. Its two entries both identify
    the same live heap object, regardless of the result test's flags. *)
Lemma roots : resident Wd md c l v.
Proof.
  exists K,ro,zero. split; [exact keep|]. split; [apply empty_locals;reflexivity|]. split.
  - split.
    + intros n p [Bad|[Eq|[Eq|[Bad|[Bad|[]]]]]] _ _ Ptr d D; try discriminate Bad;
        injection Eq as <-; vm_compute in Ptr,D; injection Ptr as <-; injection D as <-;
        left;left;split; [exact (RegionRoot t ro idx (mkRegion idx 4112 Heap Live) eq_refl)|right;exists idx;now split |exact (RegionRoot t ro idx (mkRegion idx 4112 Heap Live) eq_refl)|right;exists idx;now split].
    + split;intros p q ptr (_ & _ & Bad & _);exfalso;vm_compute in Bad;destruct Bad as [Bad|[Bad|[Bad|[Bad|[Bad|[]]]]]];discriminate.
  - split; [exists [];split;[exact I|intro Bad;contradiction Bad;reflexivity]|]. split; [|reflexivity].
    split; [intros x _;reflexivity|]. split; [|split]; intros p o H; destruct (only p o H) as [-> ->].
    + intros i I. change (0 <= i < 2) in I. right. left. exists idx,(mkRegion idx 4112 Heap Live).
      assert (i=0 \/ i=1) by lia. destruct H0 as [-> | ->]; repeat split;vm_compute;reflexivity.
    + split; [vm_compute;easy|]. intros i (_ & _ & I). change (2 <= i < 2) in I. lia.
    + intros i (_ & _ & I). change (2 <= i < 2) in I. lia.
Qed.
End Post.
