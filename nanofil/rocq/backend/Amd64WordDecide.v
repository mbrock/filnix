(** We can decide from the source whether the lowering
    theorem covers a function. We count definitions
    once for the whole function and record each check
    as we scan a block. This avoids searching backward
    from every raw memory instruction. *)

From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Nanofil Require Dominance.
From Backend Require Import Fuse Abi Regs RegsLiveTotal Amd64WordSubset Amd64WordCompiler
  Amd64WordRecognize Amd64WordNames Amd64WordLocal Amd64WordEncoding Amd64WordTotal.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Checking one instruction

    The first consumer of a check must use a zero
    displacement or simply test the pointer. A later
    use may have a displacement and can obtain its
    proof from another block. *)

Definition first_fits rest :=
  match rest with
  | [] => false
  | i :: _ =>
      match Validate.raw_access i with
      | Some (_,_,off,_) => off =? 0
      | None => true
      end
  end.

Lemma first_fits_spec rest : first_fits rest = true <-> zero_consumer rest.
Proof.
  destruct rest as [|i rest]; [split; [discriminate|contradiction]|].
  cbn [first_fits zero_consumer].
  destruct (Validate.raw_access i) as [[[[q x] off] need]|]; [apply Z.eqb_eq|easy].
Qed.

Definition counts f := counted (defined_names (fn_params f) (fn_blocks f)).

Definition can_reuse many (seen : nmap unit) q off :=
  (-2147483648 <=? off) && (off <=? 2147483647) &&
  (nm_mem q seen || negb (multiple many q)).

Definition records (seen : nmap unit) pre :=
  forall q, nm_mem q seen = true <-> tested q pre.

Lemma reuse_spec f pre seen q off :
  records seen pre ->
  (can_reuse (counts f) seen q off = true <->
    -2147483648 <= off <= 2147483647 /\ (tested q pre \/ defined_once f q)).
Proof.
  intro Seen. unfold can_reuse, counts.
  now rewrite !andb_true_iff, !Z.leb_le, orb_true_iff, negb_true_iff, (Seen q), source_counts.
Qed.

Definition fits_here many seen i rest :=
  match Fuse.prepared_check i with
  | Let _ A (Check 0 n r al | HalfCheck _ 0 n r al) _ => emitted_check (Check 0 n r al) && first_fits rest
  | _ =>
      match Validate.raw_access i with
      | Some (q,_,off,_) => can_reuse many seen q off
      | None => true
      end
  end.

Definition record_test (seen : nmap unit) i :=
  match i with
  | Let q A _ _ => nm_add q tt seen
  | _ => seen
  end.

Lemma fits_here_spec p f pre seen i rest :
  records seen pre -> supported_inst p i ->
  (fits_here (counts f) seen i rest = true <-> fits_instruction f pre i rest).
Proof.
  intros Seen Sub. destruct Sub as [q n r al o args origin Test|q|d k t off q Int|w off v q Int|d k o vs Op].
  - rewrite (fits_test _ _ _ _ _ _ _ _ _ _ Test).
    unfold fits_here. rewrite (prepared_test _ _ _ _ _ _ _ Test).
    destruct origin as [[bd earlier]|]; cbn [test_opcode test_args test_bound option_map fst];
      now rewrite andb_true_iff, fitting_check, first_fits_spec.
  - easy.
  - destruct (integer_class _ _ Int) as [->| ->]; apply reuse_spec; exact Seen.
  - apply reuse_spec. exact Seen.
  - destruct Op; easy.
Qed.

Lemma record_spec p pre seen i :
  records seen pre -> supported_inst p i -> records (record_test seen i) (pre ++ [i]).
Proof.
  intros Seen Sub a. rewrite tested_step.
  destruct Sub as [q n r al o args origin Test|q|d k t off q Int|w off v q Int|d k o vs Op]; cbn [record_test].
  { rewrite Dominance.nm_mem_add_iff, (Seen a). split.
    + intros [->|Old]; [right; now exists o,args|now left].
    + intros [Old|(o' & args' & Eq)]; [now right|left; now injection Eq]. }
  4: destruct Op.
  2: destruct (integer_class _ _ Int) as [->| ->].
  all: rewrite (Seen a); split; [now left|].
  all: intros [Known|(op & vs & Eq)]; [exact Known|discriminate].
Qed.


(** ## Scanning the graph

    Each block starts with an empty set of local
    checks. Every block can consult the same table
    of definition counts, whatever the traversal
    order of the graph. *)

Fixpoint fits_all many seen ins :=
  match ins with
  | [] => true
  | i :: rest => fits_here many seen i rest && fits_all many (record_test seen i) rest
  end.

Lemma fits_all_spec p f pre seen ins :
  Forall (supported_inst p) ins -> records seen pre ->
  (fits_all (counts f) seen ins = true <-> fits_from f pre ins).
Proof.
  intro Body. revert pre seen. induction Body as [|i rest Sub More IH]; intros pre seen Seen.
  - easy.
  - cbn [fits_all fits_from]. rewrite andb_true_iff, (fits_here_spec _ _ _ _ _ _ Seen Sub).
    now rewrite (IH _ _ (record_spec _ _ _ _ Seen Sub)).
Qed.

Definition fits_blocks f :=
  let many := counts f in
  forallb (fun b => fits_all many nm_empty (b_insts b)) (fn_blocks f).

Lemma fits_blocks_spec f :
  supported_native f -> (fits_blocks f = true <-> fits_instructions f).
Proof.
  intros [_ [p [_ [_ Blocks]]]].
  assert (Empty : records nm_empty []).
  { intro q. rewrite Dominance.nm_mem_empty. split; [discriminate|intros (i & [] & _)]. }
  unfold fits_blocks, fits_instructions. cbn zeta.
  induction Blocks as [|b bs [_ [Body _]] More IH].
  - split; [intros; constructor|intros; reflexivity].
  - cbn [forallb]. rewrite andb_true_iff, Forall_cons_iff, IH.
    now rewrite (fits_all_spec p _ [] _ _ Body Empty).
Qed.

Definition encodable_word f :=
  native_word f && ((Zlength (fn_blocks f) <? 2 ^ 40) && fits_blocks f).

Theorem encodable_word_spec f : encodable_word f = true <-> encodable_function f.
Proof.
  unfold encodable_word, encodable_function, within_rounds.
  rewrite !andb_true_iff, native_word_spec, Z.ltb_lt.
  split; intros [Shape [Small Fits]]; split; try exact Shape.
  all: split; [exact Small|apply (fits_blocks_spec _ Shape); exact Fits].
Qed.

Theorem can_compile md f sy :
  valid md = Some true -> In (IFunc f) md -> native_word f = true ->
  within_rounds (fn_blocks f) ->
  (encodable_word f = true <-> exists code, item_code_allocated sy (IFunc f) = Some code).
Proof.
  intros Valid Fn Shape Small. apply native_word_spec in Shape.
  rewrite (word_compilation_iff _ _ _ Valid Fn Shape Small), encodable_word_spec.
  unfold encodable_function. tauto.
Qed.
