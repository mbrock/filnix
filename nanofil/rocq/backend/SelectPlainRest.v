(** Which instructions other than a [Let] can reach selection on
    their own? Fusion and ABI lowering leave only pointer [[flight]]s,
    fences and fixed-register operations. The last group includes four
    instructions that the object encoder accepts but the machine model
    cannot execute. *)
From Stdlib Require Import List Bool.
From Nanofil Require Import Term Maps Syntax Semantics Validate Dominance.
From Backend Require Import Asm Plan Fuse Abi Layout Emit EmitInst Regs Amd64Survives
  Amd64StaticUsesLines Amd64Lowering Amd64Compiled Amd64File SelectDriver SelectLayout
  SelectWindows SelectFamilies.
From Backend Require Amd64Frame SelectOrigin SelectObligations SelectPlainItems SelectFence SelectAdjustItems SelectPointerCopyItems.
Import ListNotations.

Definition surviving i := match i with
  | Let _ _ _ _ | Fence | AsmFixed _ _ _ => True
  | Flight _ o args _ => match o,args with Copy,[_] | (Add|Sub),[_;_] => True | _,_ => False end
  | _ => False end.

(** Source locations disappear before fusion. For the remaining
    instructions we recover the validator's checks on the original
    operands and the two decisions that left the instruction alone. *)
Lemma shape md sy f pl eb idx i : valid md = Some true -> In (IFunc f) md ->
  lower_function sy f = Some pl -> In eb (allocated_blocks pl) ->
  In (EPlain idx (PInst (FPlain i))) (eb_insts eb) ->
  surviving i /\ match i with AsmFixed m ins outs => valid_fixed (temp_defs f) m ins outs = true | _ => True end.
Proof.
  intros V M Low B Op.
  destruct (SelectPlainItems.survived _ _ _ _ _ _ Low B Op) as (rest & symbols & payload & reads & take & Fused & Lower).
  destruct (SelectOrigin.block_source _ _ _ _ Low B) as (b & gs & Member & _ & _ & Src & Code & _ & _ & Groups).
  rewrite Code in Op. pose proof (intervals_cover gs Groups) as Cover.
  assert (Here : In i (prepared_insts (flat_map source gs))).
  { clear -Cover Op. induction Cover as [|xs y rest ys Pick More IH]; [contradiction|].
    apply in_app_iff. destruct Op as [->|Tail]; [left; rewrite (plain_chunk _ _ _ Pick); now left|right; now apply IH]. }
  apply in_flat_map in Here as (raw & InRaw & Prepared).
  assert (U : valid_inst md (temp_defs f) raw = true).
  { apply (validated_inst _ _ _ _ V M Member). rewrite Src. apply in_or_app. now left. }
  destruct raw; try contradiction; destruct Prepared as [<-|[]]; try discriminate; try solve [now split].
  - unfold prepared_check. repeat match goal with |- context [match ?v with _ => _ end] => destruct v end; now split.
  - cbn [valid_inst] in U. rewrite !andb_true_iff in U. destruct U as [[Form _] _].
    destruct o; try discriminate; destruct args as [|a [|b' [|]]]; discriminate || now split.
  - destruct callee; try discriminate. cbn [prepared_check lower_inst] in Lower.
    destruct (call_symbol_signature _ _); try discriminate. destruct (direct_target _ _ _); try discriminate.
    destruct (Abi.fast_result r); discriminate.
Qed.

(** The validator requires empty register lists for both fences and
    pause. The other instructions remain unsupported even if the caller
    discards every output register. *)
Lemma fixed borrowed enabled md i f pl rc n eb pos idx m ins outs :
  valid_fixed (temp_defs f) m ins outs = true ->
  let x := Item i f pl rc (Instruction n eb pos (EPlain idx (PInst (FPlain (AsmFixed m ins outs))))) in
  family_with borrowed enabled md x = match m with FxLfence | FxSfence | FxPause => true | _ => false end.
Proof.
  destruct m; try solve [intros _ x; destruct n; reflexivity].
  all: destruct ins,outs; try discriminate; intros _ x; unfold family_with;
    assert (H : SelectFence.fam_fence x = true) by reflexivity; rewrite H; repeat rewrite orb_true_r; reflexivity.
Qed.

Lemma emitted_fixed i f pl rc n eb pos idx m ins outs :
  In (fixed_line m) (emitted (Item i f pl rc (Instruction n eb pos
    (EPlain idx (PInst (FPlain (AsmFixed m ins outs))))))).
Proof. apply in_or_app. right. now left. Qed.

Lemma unsupported {rt code} (a : addresses rt code) h pc u m :
  In m [FxCpuid;FxXgetbv;FxRdtsc;FxRdtscp] ->
  file_decode code (fixed_line m) = None /\ file_step a h pc (fixed_line m) u = None.
Proof. intros [<-|[<-|[<-|[<-|[]]]]]; split; reflexivity. Qed.

Definition other i := match i with
  | Flight _ _ _ _ | Fence | AsmFixed (FxLfence|FxSfence|FxPause) _ _ => true
  | _ => false end.

(** The entry check supplies the frame bound for pointer arithmetic.
    Once the module compiles, only four fixed instructions can fail
    selection here. SelectPlainItems handles the separate Let case. *)
Theorem reduction borrowed enabled md os x n eb pos idx inst :
  valid md = Some true -> force_pieces (module_code_allocated md) = Some os ->
  In x (items md) -> action x = Instruction n eb pos (EPlain idx (PInst (FPlain inst))) ->
  Amd64Frame.frame_encodable (rc_cx (context x)) ->
  match inst with Let _ _ _ _ => True | _ => family_with borrowed enabled md x = other inst end.
Proof.
  intros V Built Member Act Frame.
  pose proof Member as Origin.
  apply (SelectObligations.enumerated Built) in Origin as
    (i & f & pl & rc & code & u & At & _ & Low & _ & _ & _ & -> & Need).
  cbn [action] in Act. subst u.
  destruct Need as [Eq|[[_ Eq]|(j & block & Block & [[_ Eq]|[(off & op & Op & Eq)|Eq]])]]; try discriminate.
  injection Eq as <- <- <- <-.
  destruct (shape _ _ _ _ _ _ _ V (nth_error_In _ _ At) Low (nth_error_In _ _ Block)
    (nth_error_In _ _ Op)) as [Kind Fixed].
  set (x := Item i f pl rc (Instruction n eb pos (EPlain idx (PInst (FPlain inst))))) in *.
  destruct inst; try contradiction; [exact I| | |].
  - change (family_with borrowed enabled md x = true).
    destruct o; try contradiction;
      solve [eapply SelectPointerCopyItems.enumerated; [exact V|exact Built|exact Member|reflexivity]
            |eapply SelectAdjustItems.enumerated; [exact V|exact Built|exact Member|reflexivity|exact Frame|auto]].
  - unfold family_with. assert (H : SelectFence.fam_fence x = true) by reflexivity.
    rewrite H. repeat rewrite orb_true_r. reflexivity.
  - now apply fixed.
Qed.
