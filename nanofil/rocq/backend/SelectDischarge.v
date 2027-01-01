(** A caller proving selection for a whole file can skip the actions
    that the emitter already settles. The other checks refer to the
    actual allocated blocks, including instructions that emit no lines. *)
From Stdlib Require Import List String Bool.
From Nanofil Require Import Syntax.
From Backend Require Import Asm Plan Layout Emit Regs Amd64StaticUsesLines
  Amd64Survives Amd64Compiled SelectDriver SelectObligations SelectResidual SelectFamilies.
Import ListNotations.

(** The declaration matters for a void return. Lowering alone does
    not rule out a void exit in a function declared to return a word. *)
Inductive automatic (f : func) : ejump -> Prop :=
| go l : empty_target f l -> automatic f (EJumpPlain (PJump (JGoto (To l))))
| test z t u : empty_target f t -> empty_target f u ->
    automatic f (EJumpPlain (PJump (JBranch (Const z) (To t) (To u))))
| void p : fn_ret f = RVoid -> automatic f (EJumpPlain (PReturnVoid p))
| scalar k z p : automatic f (EJumpPlain (PReturnValue (RClass k) (Const z) p))
| pair z w : fn_ret f = RTuple [L;L] -> automatic f (EJumpPlain (PReturnRegisters [Const z;Const w]))
| typed k h z w : (k = L \/ k = P \/ k = Single \/ k = Double) ->
    (h = L \/ h = P \/ h = Single \/ h = Double) ->
    automatic f (EJumpPlain (PReturnTyped [k;h] [Const z;Const w])).

Lemma exit sy i f pl rc n eb :
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  In eb (allocated_blocks pl) -> automatic f (eb_jump eb) ->
  let x := Item i f pl rc (Terminator n eb) in
  fam_jump x = true \/ fam_branch x = true \/ fam_return x = true.
Proof.
  intros Lower Context Block Auto x. remember (eb_jump eb) as j eqn:J. symmetry in J.
  destruct Auto as [l Target|z t u T U|p V|k z p|z w Pair|k h z w K H].
  { left. unfold fam_jump. change (action x) with (Terminator n eb). cbn iota. rewrite J.
    exact (simple sy x eb l "j" Lower Context Target). }
  { right. left. exact (branch sy i f pl rc n eb _ _ _ Lower Context J T U eq_refl). }
  all: right; right; unfold fam_return; change (action x) with (Terminator n eb); cbn iota; rewrite J;
    destruct (returned _ _ _ _ _ Lower Block J) as (src & E & Ptl);
    unfold exit_ok,wide_exit; change (fn x) with f.
  - rewrite V in Ptl |- *. injection Ptl as Ret. rewrite V, <- Ret in E.
    destruct src; try discriminate. injection E as ->. reflexivity.
  - destruct src; try discriminate; destruct (fn_ret f) as [r| |ks|]; destruct (pl_return pl);
      cbn [Abi.lower_jump] in E; try discriminate;
      repeat match type of E with _ = (if ?c then _ else _) => destruct c in E end;
      try discriminate; injection E as -> _ ->; destruct r; try discriminate; reflexivity.
  - now rewrite Pair.
  - destruct src; try discriminate; destruct (fn_ret f) as [r| |ks|]; destruct (pl_return pl); cbn [Abi.lower_jump] in E; try discriminate.
    + destruct (existsb _ _) eqn:Float in E; [|discriminate]. injection E as <- _.
      destruct K as [->|[->|[->| ->]]], H as [->|[->|[->| ->]]]; try discriminate; reflexivity.
    + destruct (_ && _) in E; discriminate.
Qed.

(** The same rules serve ordinary files and files that enable the
    extra call cases. Only the remaining instructions need to know
    which call policy the checker uses. *)
Section File.
Context (borrowed enabled : bool) (md : Syntax.module).
Let check := family_with borrowed enabled md.

Lemma accepted x : fam_entry x = true \/ fam_body x = true \/ fam_return x = true \/
  fam_jump x = true \/ fam_branch x = true \/ SelectFence.fam_fence x = true -> check x = true.
Proof.
  unfold check,family_with. intros [H|[H|[H|[H|[H|H]]]]]; rewrite H; repeat rewrite orb_true_r; reflexivity.
Qed.

Definition remaining i f pl rc :=
  setjmp_func f = false /\ check (Item i f pl rc Entry) = true /\
  forall n eb, nth_error (allocated_blocks pl) n = Some eb ->
    (forall k op, nth_error (eb_insts eb) k = Some op ->
      let x := Item i f pl rc (Instruction n eb k op) in
      SelectFence.fam_fence x = false -> check x = true) /\
    (~ automatic f (eb_jump eb) -> check (Item i f pl rc (Terminator n eb)) = true).

Theorem complete os : force_pieces (module_code_allocated md) = Some os ->
  (forall i f pl rc, nth_error md i = Some (IFunc f) ->
    Abi.lower_function (Abi.module_symbols md) f = Some pl ->
    allocated_context (Abi.module_symbols md) f pl = Some rc -> remaining i f pl rc) ->
  all_in_family (family_with borrowed enabled) md = true.
Proof.
  intros Built Rest. apply not_false_is_true. intro Bad.
  apply (refusal Built) in Bad as (i & f & pl & rc & code & At & L & C & _ & _ & Fail).
  destruct (Rest i f pl rc At L C) as (Plain & EntryOK & Blocks).
  destruct Fail as [Jump|[_ (a & Need & Reject)]]; [congruence|].
  apply diff_false_true. rewrite <- Reject. fold check.
  destruct Need as [->|[[_ ->]|(n & eb & Block & Case)]]; [exact EntryOK| |].
  - apply accepted. destruct (entry_forms md borrowed enabled i f pl rc Entry EntryOK (or_introl eq_refl)) as [H|H].
    + left. exact H.
    + right. left. exact H.
  - destruct (Blocks n eb Block) as [Ops End].
    destruct Case as [[_ ->]|[(k & op & Op & ->)| ->]].
    + apply accepted. right. right. right. left. reflexivity.
    + destruct (SelectFence.fam_fence (Item i f pl rc (Instruction n eb k op))) eqn:Fence.
      * apply accepted. right. right. right. right. right. exact Fence.
      * exact (Ops k op Op Fence).
    + apply End. intro Auto. apply diff_false_true. rewrite <- Reject. apply accepted.
      destruct (exit _ i _ _ _ n _ L C (nth_error_In _ _ Block) Auto) as [H|[H|H]];
        right; right; [right; left|right; right; left|left]; exact H.
Qed.
End File.
