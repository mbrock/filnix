(** Rechecking a store can introduce another proof
    temporary. The allocator numbers it even though
    the store has no result. We track the added entries
    without fixing the length of the list or assuming
    that the numbering algorithm will skip any of them. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Fuse FrameSlots Abi Layout Regs Amd64Survives
  Amd64Patch Amd64PatchFuse Amd64PatchBlocks Amd64Overlay Amd64OverlayFuse Amd64OverlayFrame
  Amd64OverlayBlocks Amd64TwinWords Amd64TwinFuse Amd64TwinPlan Amd64TwinBlocks
  Amd64WriteChecks Amd64WriteFuse Amd64WritePlan.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Lemma write_params x d y n m a b steps :
  body_params (write_function x d y n m a b steps) = patch_params.
Proof. unfold body_params. rewrite write_fixed. reflexivity. Qed.

Inductive proof_extension :
  nmap nat * ZMap.t class * list name * nat -> Prop :=
| NamesStart : proof_extension (twin_tm,twin_cm,twin_rev,4%nat)
| NamesStep tm cm names next i :
    proof_extension (tm,cm,names,next) ->
    proof_extension (nm_add (numbered i) next tm, zmap_add_nat next A cm,
                     numbered i :: names,S next).

Lemma proof_extensions steps i st :
  proof_extension st -> proof_extension (number_block_insts (later_writes i steps) st).
Proof.
  revert i st.
  induction steps as [|[[] w] steps IH]; intros i [[[tm cm] names] next] Prev; [exact Prev| |].
  - cbn [later_writes store_check store_use number_block_insts number_inst_defs inst_temp_defs].
    apply IH. unfold record_temp_def. destruct (nm_mem _ _); [exact Prev|now constructor].
  - apply IH. exact Prev.
Qed.

Lemma write_numbers x d y n m a b steps :
  let f := write_function x d y n m a b steps in
  proof_extension (number_func_blocks (fn_blocks f)
    (number_params (body_params f) (nm_empty, ZMap.empty class, [], O))).
Proof.
  cbn zeta. rewrite write_params.
  destruct a,b; exact (proof_extensions steps 2 _ NamesStart).
Qed.

Lemma extension_facts st :
  proof_extension st ->
  let '(tm,cm,names,next) := st in
  (4 <= next)%nat /\
  nm_find (TAtom "p") tm = Some O /\
  nm_find (TAtom "a") tm = Some 2%nat /\
  nm_find va_snapshot tm = None /\
  (forall k, Z.of_nat next <= k -> ZMap.find k cm = None) /\
  ZMap.find 0 cm = Some P /\ ZMap.find 2 cm = Some P /\
  exists suffix, names = suffix ++ twin_rev.
Proof.
  intro More. induction More as [|tm cm ns next i Prev IH].
  - repeat split; try reflexivity.
    + intros k Large. unfold twin_cm, over_cm, patch_cm, zmap_add_nat.
      rewrite !ZF.add_neq_o, ZF.empty_o by lia. reflexivity.
    + exists []. reflexivity.
  - destruct IH as (Count & P0 & A2 & NoVar & Above & First & Third & tail & End).
    rewrite !nm_find_add. unfold zmap_add_nat.
    rewrite !ZF.add_neq_o by lia.
    split; [lia|]. split; [exact P0|]. split; [exact A2|]. split; [exact NoVar|].
    split.
    + intros k Large. rewrite ZF.add_neq_o by lia. apply Above. lia.
    + split; [exact First|]. split; [exact Third|]. exists (numbered i :: tail). now rewrite End.
Qed.

(** ## The lower word remains shared

    The sharing pass counts definitions of the argument
    and the derived pointer. Every new name starts with
    a different prefix. Both counts stay at one. *)

Definition later_names i steps :=
  flat_map (fun ins => map fst (inst_temp_defs ins)) (later_writes i steps).

Lemma counts_unchanged i steps acc key :
  key = TAtom "p" \/ key = TAtom "a" ->
  nm_find key
    (fold_left (fun m n => nm_add n (nm_mem n m) m) (later_names i steps) acc) =
    nm_find key acc.
Proof.
  intro Pointer. revert i acc. unfold later_names.
  induction steps as [|[[] w] steps IH]; intros i acc; [reflexivity| |].
  - cbn [later_writes store_check store_use flat_map inst_temp_defs map app fold_left].
    rewrite IH, nm_find_add. now destruct Pointer as [-> | ->].
  - apply IH.
Qed.

Lemma writes_no_flight params steps i acc :
  flight_param_lowers_acc params (later_writes i steps) acc = acc.
Proof.
  revert i. induction steps as [|[[] w] steps IH]; intro i; [reflexivity|apply IH|apply IH].
Qed.

Theorem write_shared x d y n m a b steps :
  shared_flights (write_function x d y n m a b steps) = [(TAtom "a",TAtom "p")].
Proof.
  unfold shared_flights. rewrite writes_no_jump.
  assert (Names : defined_names (fn_params (write_function x d y n m a b steps))
      (fn_blocks (write_function x d y n m a b steps)) =
    [TAtom "p"; TAtom "chk0"; TAtom "a"; TAtom "chk1"] ++ later_names 2 steps).
  { unfold defined_names, later_names. destruct a,b.
    all: cbn [write_function write_insts write_test twin_store fn_params fn_blocks map flat_map
              b_phis b_insts inst_temp_defs app]; now rewrite app_nil_r. }
  assert (Flights : flight_param_lowers_acc ([TAtom "p"] : list name) (write_insts x d y n m a b steps) [] =
                    [(TAtom "a",TAtom "p")]).
  { destruct a,b; apply writes_no_flight. }
  rewrite Names. cbn [write_function fn_params fn_blocks b_insts map snd fold_left].
  match goal with
  | |- context[flight_param_lowers_acc ?ps _ _] => change ps with [TAtom "p"]
  end.
  rewrite Flights.
  unfold counted, multiple. cbn [app fold_left filter fst snd].
  rewrite !counts_unchanged by auto. reflexivity.
Qed.
