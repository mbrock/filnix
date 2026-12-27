(** Which input registers are allowed to carry [[capability]]
    lower bounds? We ask the compiler for the layout of the
    incoming arguments. Only the second word of a pointer in
    an integer register contributes permission.

    We start at the typed entry to the function. We use its
    emitted stack size, including room for the saved frame
    pointer and scratch space below the stack pointer. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Text Asm Plan Abi Layout EmitInst Emit Regs Checks Compile
  Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Asm Amd64Flow Amd64Procedure
  Amd64NativeReuseSetup Amd64AuditWorld Amd64AuditOperand Amd64Compiled.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The input words

    The ABI assigns integer and floating point arguments to
    separate banks. We use the same assignment as the emitter
    and pair each word with its physical location. *)

Definition lower_input (input : Plan.word * location) :=
  match input with
  | (Wf L (SrcSlot (KLower (KTmp _))), LocReg short) =>
      match sized_register S64 (reg (reg64 short)) with
      | Some r => [r]
      | None => []
      end
  | _ => []
  end.

Definition incoming_registers pl :=
  let ws := pl_incoming pl in
  let '(ls,_,_) := typed_locations ws (pl_return pl) in
  flat_map lower_input (combine ws ls).

Lemma incoming_register_spec pl r :
  In r (incoming_registers pl) <->
  exists d short,
    In (Wf L (SrcSlot (KLower (KTmp d))), LocReg short)
       (combine (pl_incoming pl)
         (fst (fst (typed_locations (pl_incoming pl) (pl_return pl))))) /\
    sized_register S64 (reg (reg64 short)) = Some r.
Proof.
  unfold incoming_registers. destruct (typed_locations _ _) as [[ls n] x].
  cbn [fst]. rewrite in_flat_map. split.
  - intros ([w loc] & Pair & Member).
    destruct w as [k src].
    destruct k,src; try contradiction.
    destruct k; try contradiction. destruct k; try contradiction.
    destruct loc as [short| |]; try contradiction.
    cbn [lower_input] in Member.
    destruct (sized_register _ _) as [g|] eqn:Reg; [|contradiction].
    destruct Member as [<-|[]]. do 2 eexists. exact (conj Pair Reg).
  - intros (d & short & Pair & Reg).
    eexists. split; [exact Pair|]. cbn [lower_input]. rewrite Reg. now left.
Qed.

Lemma lowered_words sy f pl :
  lower_function sy f = Some pl -> pl_incoming pl = fast_params (body_params f).
Proof.
  unfold lower_function.
  destruct (Fuse.fused_blocks _ _) as [bs|]; [|discriminate].
  destruct (signature _ _) as [sig|]; [|discriminate].
  destruct (return_protocol _) as [ret|]; [|discriminate].
  destruct (frame_of _ _ _ _) as [fr|]; [|discriminate].
  destruct (Plan.all_some _ _) as [blocks|]; [|discriminate].
  destruct (public_object _) as [obj|]; [|discriminate].
  intro Eq. injection Eq as <-. reflexivity.
Qed.

Lemma lower_parameter sy f pl r :
  lower_function sy f = Some pl -> In r (incoming_registers pl) ->
  exists d short,
    In (P,d) (body_params f) /\
    In (Wf L (SrcSlot (KLower (KTmp d))), LocReg short)
       (combine (pl_incoming pl)
         (fst (fst (typed_locations (pl_incoming pl) (pl_return pl))))) /\
    sized_register S64 (reg (reg64 short)) = Some r.
Proof.
  intros Lowered Root. apply incoming_register_spec in Root as (d & short & Word & Reg).
  exists d,short. split; [|exact (conj Word Reg)].
  apply in_combine_l in Word. rewrite (lowered_words _ _ _ Lowered) in Word.
  unfold fast_params in Word. apply in_flat_map in Word as ([k t] & Param & Part).
  destruct k; cbn in Part; intuition congruence.
Qed.

(** ## The procedure contract

    We allow eight bytes for the saved frame pointer and
    sixteen more for an extended constant below the frame.
    A buffered result uses a different thread register. The
    current checker declines that calling convention. *)

Record interface := Interface {
  bounds : call_bounds;
  symbol : string;
  context : ctx
}.

Definition from_plan pl cx :=
  Interface (CallBounds (cx_size cx + 8 + 16) (incoming_registers pl))
    (impl_symbol (pl_sig pl) (cx_name cx)) cx.

Definition function_interface sy f : option interface :=
  match lower_function sy f with
  | Some pl =>
      match pl_return pl, selected_emitter sy f pl with
      | Plan.Registers, Some em => Some (from_plan pl (reuse_context em))
      | _,_ => None
      end
  | None => None
  end.

Theorem argument_authority sy f spec r :
  function_interface sy f = Some spec ->
  In r (root_registers (bounds spec)) ->
  exists pl em d short, lower_function sy f = Some pl /\
    selected_emitter sy f pl = Some em /\
    spec = from_plan pl (reuse_context em) /\
    In (P,d) (body_params f) /\
    In (Wf L (SrcSlot (KLower (KTmp d))), LocReg short)
       (combine (pl_incoming pl)
         (fst (fst (typed_locations (pl_incoming pl) (pl_return pl))))) /\
    sized_register S64 (reg (reg64 short)) = Some r.
Proof.
  unfold function_interface. destruct (lower_function _ _) as [pl|] eqn:Lower;
    [|discriminate].
  destruct (pl_return pl); [|discriminate].
  destruct (selected_emitter _ _ _) as [em|] eqn:Selected; [|discriminate].
  intro Eq. injection Eq as <-. intro Root.
  destruct (lower_parameter _ _ _ _ Lower Root) as (d & short & Facts).
  exists pl,em,d,short. exact (conj eq_refl (conj Selected (conj eq_refl Facts))).
Qed.
