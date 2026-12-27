(** After a [[check]] succeeds, the emitted store still has to read
    its source without losing the checked address. The code puts the
    source in `%rdx` and writes the low bytes through `%rax`. The proof
    accounts for both moves, including a read from a temporary's slot,
    and shows how a store outside the frame preserves live integers. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Nanofil Require Import Term Syntax.
From Nanofil Require Values Memory Ops Semantics.
From Backend Require Import Asm Plan Layout EmitOps EmitInst Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Total Amd64Frame Amd64Checks.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** The store width selects the part of `%rdx` that reaches memory.
    Even a byte store reads its source at the 32-bit [[class]]. *)
Definition integer_store_size (w : width) : option size :=
  match w with
  | Wb => Some S8 | Wh => Some S16 | Ww => Some S32 | Wl => Some S64
  | _ => None
  end.

(** The emitted move writes the byte count that the IR checks. *)
Lemma integer_store_bytes w z :
  integer_store_size w = Some z -> Z.of_nat (size_bytes z) = width_bytes w.
Proof. destruct w; intros H; inversion H; reflexivity. Qed.

(** The source of an integer store takes a single move. A temporary
    needs a slot and a constant needs an immediate operand. *)
Local Lemma store_source_move cx ge e v k u val :
  class_size k = Some u -> operand_placed cx v ->
  Semantics.value_x ge e k v = Some (Values.WInt val) ->
  exists op suffix args,
    (op = "mov" \/ op = "movabs") /\ load cx v k "d" = [ins op suffix args].
Proof.
  intros K P X. destruct v as [n|n|n].
  - destruct P as [off H]. unfold load, with_slot.
    destruct k; try discriminate K; rewrite H; exists "mov"; eexists _, _;
      split; try left; reflexivity.
  - destruct k; try discriminate K.
    + exists "mov". eexists _, _. split; [left|]; reflexivity.
    + exists "movabs". eexists _, _. split; [right|]; reflexivity.
  - unfold Semantics.value_x in X.
    destruct (lookup n (Semantics.ge_globals ge)); discriminate.
Qed.

(** A move in a checked sequence has the same effect as in the
    straight-line model. This lets us reuse the frame proof for
    reads from a slot and for immediate operands. *)
Lemma store_source_correct cx ge live e k u v val s hs :
  class_size k = Some u ->
  slots_laid_out cx -> frame_encodable cx ->
  operand_placed cx v -> operand_live live v ->
  Semantics.value_x ge e k v = Some (Values.WInt val) ->
  frame_placed cx s -> represents cx live e s ->
  exists t, run_check hs (load cx v k "d") s = Some (None, t) /\
    regs t RDX = val /\ only_register RDX s t.
Proof.
  intros K L E P V X F R.
  destruct (load_operand_spec cx ge live e k u v val "d" RDX K L E
              ltac:(split; reflexivity) P V X) as [code [D H]].
  destruct (H s _ (conj F R) (run_runs (hs O) code s)) as [t [T Q]].
  exists t. split; [|exact Q].
  destruct (store_source_move cx ge e v k u val K P X) as [op [suffix [args [M A]]]].
  rewrite A in D |- *. cbn [decode_lines] in D.
  destruct (decode_line (ins op suffix args)) as [i|] eqn:I; [|discriminate D].
  injection D as <-. cbn [run] in T.
  destruct (step (hs O) i s) as [t'|] eqn:S; [|discriminate T].
  injection T as ->.
  assert (C : check_step (hs O) (ins op suffix args) s =
    match decode_line (ins op suffix args) with
    | Some j => match step (hs O) j s with
                | Next s' => Some (None, s') | Fault _ => None end
    | None => None end).
  { destruct M as [->| ->]; reflexivity. }
  cbn [run_check]. rewrite C, I, S. reflexivity.
Qed.

(** A store through `%rax` uses no displacement. The source register
    may contain more bits than the store writes. *)
Lemma store_insn_correct w z s hs :
  integer_store_size w = Some z ->
  accessible z (get_reg S64 RAX s) s = true ->
  run_check hs (store_insn w "d") s = Some (None,
    set_bytes (write_at z (bytes s) (get_reg S64 RAX s) (get_reg z RDX s)) s).
Proof.
  intros Zs H.
  assert (A : effective_address (mkAddress RAX 0) s = get_reg S64 RAX s).
  { unfold effective_address. rewrite Z.add_0_r. apply wrap_wrap. }
  assert (S : step (hs O) (IStore z RDX (mkAddress RAX 0)) s =
    Next (set_bytes (write_at z (bytes s) (get_reg S64 RAX s) (get_reg z RDX s)) s)).
  { cbn [step]. rewrite A, H. reflexivity. }
  assert (M : exists l, store_insn w "d" = [l] /\
    check_step (hs O) l s =
    match step (hs O) (IStore z RDX (mkAddress RAX 0)) s with
    | Next t => Some (None, t) | Fault _ => None end).
  { destruct w; inversion Zs; eexists; split; reflexivity. }
  destruct M as [l [-> D]]. cbn [run_check]. rewrite D, S. reflexivity.
Qed.

(** Once the [[capability]] check reaches the store, a mapped target
    outside the frame suffices. The two moves write exactly the low
    bytes of the IR operand, leaving all live slots intact. *)
Theorem raw_store_correct cx ge live e w z k v val s hs :
  integer_store_size w = Some z ->
  Semantics.width_value_class w = Some k ->
  slots_laid_out cx -> frame_encodable cx ->
  operand_placed cx v -> operand_live live v ->
  Semantics.value_x ge e k v = Some (Values.WInt val) ->
  frame_placed cx s -> represents cx live e s ->
  accessible z (get_reg S64 RAX s) s = true ->
  (get_reg S64 RAX s + width_bytes w <= regs s RBP - cx_size cx \/
   regs s RBP <= get_reg S64 RAX s) ->
  exists t, run_check hs (raw_store cx w v) s = Some (None, t) /\
    (forall a, bytes t a = write_at z (bytes s) (get_reg S64 RAX s) val a) /\
    mapped t = mapped s /\
    (forall r, r <> RDX -> regs t r = regs s r) /\ represents cx live e t.
Proof.
  intros Zs K L E P V X F R H Apart.
  assert (Op : raw_store cx w v = load cx v k "d" ++ store_insn w "d" /\
               exists u, class_size k = Some u).
  { destruct w; try discriminate Zs; inversion K;
      split; try reflexivity; eexists; reflexivity. }
  destruct Op as [-> [u U]].
  destruct (store_source_correct cx ge live e k u v val s hs U L E P V X F R)
    as [mid [Run [Val [Regs [Bytes Map]]]]].
  assert (A : get_reg S64 RAX mid = get_reg S64 RAX s).
  { unfold get_reg. now rewrite Regs by discriminate. }
  assert (Acc : accessible z (get_reg S64 RAX mid) mid = true).
  { unfold accessible. now rewrite A, Map. }
  rewrite run_check_app, Run, (store_insn_correct _ _ _ _ Zs Acc).
  rewrite Bytes, A.
  eexists. split; [reflexivity|]. cbn [set_bytes bytes mapped regs].
  split.
  - intro a. unfold get_reg. rewrite Val. apply write_at_wrap.
  - split; [exact Map|]. split; [exact Regs|].
    eapply represents_same_frame; [exact L| | |exact R].
    + apply Regs. discriminate.
    + intros a Ha. apply write_bytes_outside.
      rewrite (integer_store_bytes _ _ Zs). lia.
Qed.

(** The IR checks integer stores at byte alignment. It writes the low
    bytes on success and returns the original memory on failure. *)
Lemma integer_store_result w z m a c val result :
  integer_store_size w = Some z ->
  Memory.access_res m a c (Z.of_nat (size_bytes z)) Write 1 = Some result ->
  Ops.store_res w m a c (Values.WInt val) =
    Some (result, match result with
                  | Memory.RVal _ => Memory.store_bytes m a (Z.of_nat (size_bytes z)) val
                  | _ => m end).
Proof.
  intros Width Check. rewrite (integer_store_bytes _ _ Width) in Check |- *.
  destruct w; try discriminate Width; unfold Ops.store_res; now rewrite Check.
Qed.
