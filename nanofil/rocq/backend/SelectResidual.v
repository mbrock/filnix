(** Which selection checks does a successful emission leave to the
    caller? We remove block labels and duplicate entry checks, then use
    the compiler's block table and return protocol to settle common
    terminators without inspecting their assembly. *)
From Stdlib Require Import List String Bool.
From Nanofil Require Import Term Maps Syntax Semantics Walk.
From Backend Require Import Asm Plan Layout Emit Regs Amd64StaticUsesLines
  Amd64Survives Amd64EmitAllocation Amd64WordContract SelectDriver
  SelectLayout SelectOrigin SelectObligations SelectFamilies.
Import ListNotations.
Local Open Scope string_scope.

(** Source lookup takes the first matching label. The block table
    keeps the last one. Without validation we require every match to
    have an empty phi list. *)
Definition empty_target f l := (exists b, find_block l (fn_blocks f) = Some b) /\
  forall b, In b (fn_blocks f) -> b_label b = l -> b_phis b = [].

Lemma no_moves sy f pl rc l from tag : Abi.lower_function sy f = Some pl ->
  allocated_context sy f pl = Some rc -> empty_target f l ->
  redge_moves rc from (To l) tag = [].
Proof.
  intros L C [_ Empty].
  assert (Table : cx_blocks (rc_cx rc) = block_table (pl_blocks pl) BinNums.Z0 nm_empty).
  { unfold allocated_context in C. destruct (number_func_blocks _ _) as [[[tm cm] ns] count].
    destruct (function_registers _ _ _ _ _) as [rm|]; [|discriminate].
    injection C as <-. exact (proj1 (assigned_labels sy f pl (rev' ns) cm rm true)). }
  destruct (lowered_blocks _ _ _ L) as (payload & reads & _ & Blocks).
  assert (Safe : forall n ps, nm_find l (block_table (pl_blocks pl) BinNums.Z0 nm_empty) = Some (n,ps) -> ps = []).
  { clear -Blocks Empty.
    enough (Step : forall m start, (forall n ps, nm_find l m = Some (n,ps) -> ps = []) ->
      forall n ps, nm_find l (block_table (pl_blocks pl) start m) = Some (n,ps) -> ps = []).
    2: { induction Blocks as [|b pb bs pbs [Label [Phis _]] More IH]; intros m start Old; [exact Old|].
         cbn [block_table]. apply IH.
         - intros c InC. apply Empty. now right.
         - intros n ps. rewrite nm_find_add,Label,Phis. destruct (name_eqb l (b_label b)) eqn:Eq.
           + intros [= _ <-]. apply Empty; [now left|symmetry; now apply term_eqb_eq].
           + apply Old. }
    apply Step. intros n ps. rewrite nm_find_empty. discriminate. }
  unfold redge_moves,block_phis. cbn [edge_label]. rewrite Table.
  destruct (nm_find _ _) as [[n ps]|] eqn:At; [rewrite (Safe n ps eq_refl)|]; reflexivity.
Qed.

Lemma simple sy x eb l tag : Abi.lower_function sy (fn x) = Some (lowered x) ->
  allocated_context sy (fn x) (lowered x) = Some (context x) -> empty_target (fn x) l ->
  simple_edge x eb (To l) tag = true.
Proof.
  intros L C H. unfold simple_edge. rewrite (no_moves _ _ _ _ _ _ _ L C H).
  destruct H as [[b Found] Empty]. cbn [edge_label]. rewrite Found.
  apply find_block_in in Found as [Member Name]. now rewrite (Empty b Member Name).
Qed.

(** Neither arm can call a helper. Even when the emitter inverts
    the test to fall through to the true arm, it emits only jumps. *)
Lemma branch sy i f pl rc n eb v t u :
  let x := Item i f pl rc (Terminator n eb) in
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  eb_jump eb = EJumpPlain (PJump (JBranch v (To t) (To u))) ->
  empty_target f t -> empty_target f u -> integer_source x W v = true -> fam_branch x = true.
Proof.
  intros x L C J T U Input. unfold fam_branch. change (action x) with (Terminator n eb). cbn iota.
  rewrite J,Input. unfold checked_edge. rewrite (simple sy x eb t "t" L C T),(simple sy x eb u "f" L C U).
  change (SelectFused.runtime_only x = true). unfold SelectFused.runtime_only,SelectFused.allowed_calls,emitted.
  cbn [x action context lowered]. rewrite J. cbn [rejump_lines rpjump_lines]. unfold rselected_branch.
  rewrite (no_moves _ _ _ _ _ (eb_label eb) "t" L C T),(no_moves _ _ _ _ _ (eb_label eb) "f" L C U).
  destruct (to_next (To t) _), (to_next (To u) _); destruct v as [a|a|a]; try reflexivity;
    destruct (nm_find a (rc_reg rc)) eqn:R; try reflexivity;
    unfold rload; rewrite R; unfold with_slot; destruct (Layout.slot _ _); reflexivity.
Qed.

(** A plain return still carries the function's declared type after
    lowering. The protocol excludes classes with no register return. *)
Lemma returned sy f pl eb p : Abi.lower_function sy f = Some pl ->
  In eb (allocated_blocks pl) -> eb_jump eb = EJumpPlain p ->
  exists j, p = Abi.lower_jump (fn_ret f) (pl_return pl) j /\
    Abi.return_protocol (fn_ret f) = Some (pl_return pl).
Proof.
  intros L B J. destruct (block_source _ _ _ _ L B) as (b & gs & _ & _ & _ & _ & _ & _ & End & _).
  destruct (lowered_blocks _ _ _ L) as (payload & reads & Protocol & _).
  rewrite J in End. exists (b_jump b). split; [|exact Protocol].
  unfold Abi.lower_function in L.
  repeat match type of L with
    | (match ?v with _ => _ end) = _ => destruct v
    end; try discriminate; injection L as <-; exact (proj1 End).
Qed.
