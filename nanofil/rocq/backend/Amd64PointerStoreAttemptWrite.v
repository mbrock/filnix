(** A pointer store writes a [[lower]] word to a shadow slot
    and then writes the address to the object. The first
    instruction can fail before the second runs. If the second
    faults, the first write has already taken effect.

    We start at either attempted write. We find the state
    where this visit reloaded the destination, its root and
    the saved address of the [[aux|shadow array]]. *)

From Stdlib Require Import String List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory.
From Nanofil Require Validate.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Checks Amd64Flow Amd64Procedure
  Amd64LoopGuard Amd64LoopOperand Amd64LoopAttempt Amd64AtomicAttempt Amd64StackAtomic
  Amd64LoopPointerPath Amd64LoopPointerTransfer Amd64LoopPointerReload Amd64NativeReuseSetup
  Amd64NativeReuseFlight Amd64PointerStoreAttemptReload.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The two words

    Both emitters preserve the destination registers while
    loading the source pointer. They can choose different
    instructions to load a constant. *)

Definition prepare_store em b index p v :=
  let cx := reuse_context em in
  pointer_store_effect cx b index v p AuxEnsure ++
  pointer_store_effect cx b index v p LowerBarrier.

Definition store_source_moves em v :=
  lower_load (reuse_context em) v "rsi" ++
  match em with
  | ReuseAllocated rc => rload rc v L "r9"
  | ReuseStack cx => load cx v L "r9"
  end.

Definition before_store em v (primary : bool) :=
  store_source_moves em v ++ if primary then [transfer_line WriteShadow] else [].

Definition store_position em b index p v primary :=
  List.length (prepare_store em b index p v) +
  List.length (write_reload em p) + List.length (before_store em v primary).

Definition store_lines em b index p v :=
  prepare_store em b index p v ++ write_reload em p ++ store_source_moves em v ++ writes.

Lemma store_emission em b index p v off :
  let ac := AStorePointer off v (AtValue p) Validate.store_effects in
  match em with
  | ReuseAllocated rc => rraw_access rc b index ac
  | ReuseStack cx => EmitInst.raw_access cx b index ac
  end = store_lines em b index p v.
Proof.
  intro ac. unfold ac, store_lines, prepare_store, write_reload, pointer_reuse_setup, store_source_moves.
  destruct em; cbn [reuse_context reuse_load rraw_access EmitInst.raw_access
    Validate.store_effects flat_map].
  all: unfold rpointer_store_effect, pointer_store_effect, rflight_load, flight_load;
    now rewrite <- !app_assoc, !app_nil_r.
Qed.

Definition store_operand (primary : bool) t :=
  if primary then get_reg S64 RAX t else shadow_word t R8.

Definition store_data (primary : bool) t :=
  get_reg S64 (if primary then R9 else RSI) t.

Definition pointer_store_step primary t :=
  let a := store_operand primary t in
  if accessible S64 a t then
    Some (Continue None, set_bytes (write_at S64 (bytes t) a (store_data primary t)) t)
  else None.

Lemma write_step rt h primary t :
  procedure_step rt h (transfer_line (write_kind primary)) t = pointer_store_step primary t.
Proof.
  unfold pointer_store_step, store_operand, store_data. destruct primary.
  - cbn [write_kind transfer_line procedure_step ins]. unfold flow_step.
    cbn [check_step extra_step ins mem reg].
    change (decode_line _) with (Some (IStore S64 R9 (mkAddress RAX 0))).
    cbn [step]. unfold effective_address. cbn [address_base address_displacement].
    rewrite Z.add_0_r, wrap_small by apply get_reg_range.
    destruct (accessible _ _ _); reflexivity.
  - change (procedure_step rt _ _ _) with
      (match indexed_move true (LInt 0) "rdx" "r8" "rsi" t with
       | Some (dst,v,[]) => Some (Continue dst,v) | _ => None end).
    unfold indexed_move. change (indexed_address _ _ _ _) with
      (Some (wrap S64 (wrap S64 (get_reg S64 RDX t + 0) + get_reg S64 R8 t))).
    change (sized_register _ _) with (Some RSI). rewrite Z.add_0_r, wrap_add_l.
    unfold shadow_word. destruct (accessible _ _ _); reflexivity.
Qed.

Lemma store_path em v primary r :
  carried r -> address_path r (before_store em v primary) r.
Proof.
  intro R. destruct em as [rc|cx].
  - exact (setup_path rc v primary r R).
  - unfold before_store, store_source_moves. rewrite <- app_assoc.
    assert (Other : r <> RSI /\ r <> R9)
      by (destruct R as [-> | [-> | [-> | ->]]]; split; discriminate).
    apply (Amd64StackAtomic.stack_lower_path _ _ _ RSI);
      [reflexivity|exact (proj1 Other)|].
    apply (Amd64StackAtomic.stack_load_path _ _ _ "r9" R9);
      [auto|reflexivity|reflexivity|exact (proj2 Other)|].
    destruct primary; [|constructor]. eapply path_move; [|constructor].
    intros rt h s u Step.
    change (procedure_step rt h (transfer_line (write_kind false)) s =
      Some (Continue None,u)) in Step.
    rewrite write_step in Step.
    unfold pointer_store_step in Step. destruct (accessible _ _ _) in Step;
      [now injection Step as <- |discriminate].
Qed.

(** ## The state at the earlier reload

    Each move consumes one tick. We can therefore locate a
    common starting state for all four registers by subtracting
    the length of the path from the attempted write. *)

Lemma after_sources rt hs entry code s pc em p v primary n t :
  let body := write_reload em p in
  let setup := before_store em v primary in
  placed_at code pc body ->
  placed_at code (pc + List.length body) setup ->
  arrives rt hs entry code s n (pc + List.length body + List.length setup) t ->
  exists j u,
    n = j + List.length body + List.length setup /\
    arrives rt hs entry code s j pc u /\ reloaded_words rt em p u t.
Proof.
  intros body setup Reload Moves Seen.
  destruct (arrival_pair _ _ _ _ _ _ _ _ _ _ _ (store_path em v primary RAX (or_introl eq_refl))
    Moves Seen RCX RCX (store_path em v primary RCX ltac:(unfold carried; auto)))
    as (k & w & Count & At & A & B).
  pose proof (Amd64NativeReuseFlight.move_register _ _ _ _ _ _ _ _ _ _ _ _
    (store_path em v primary RDX ltac:(unfold carried; auto)) Moves Seen Count At) as D.
  pose proof (Amd64NativeReuseFlight.move_register _ _ _ _ _ _ _ _ _ _ _ _
    (store_path em v primary R8 ltac:(unfold carried; auto)) Moves Seen Count At) as I.
  destruct (arrived_reload _ _ _ _ _ _ _ _ _ _ Reload At)
    as (j & u & Earlier & Start & Loaded).
  exists j,u. split; [now rewrite Count, Earlier|]. split; [exact Start|].
  unfold reloaded_words. now rewrite A, B, D, I.
Qed.

Definition reload_position first em b index p v :=
  first + List.length (prepare_store em b index p v).

Theorem store_arrival rt hs entry code s first em b index p v primary n t :
  let start := reload_position first em b index p v in
  let pos := first + store_position em b index p v primary in
  let l := transfer_line (write_kind primary) in
  placed_at code first (store_lines em b index p v) ->
  arrives rt hs entry code s n pos t ->
  nth_error code pos = Some l /\
  procedure_step rt (hs n pos) l t = pointer_store_step primary t /\
  exists j u,
    n = j + List.length (write_reload em p) + List.length (before_store em v primary) /\
    arrives rt hs entry code s j start u /\ reloaded_words rt em p u t.
Proof.
  intros start pos l Here Seen.
  unfold store_lines in Here.
  destruct (placed_split _ _ _ _ Here) as [_ Tail].
  destruct (placed_split _ _ _ _ Tail) as [Reload Source].
  set (rest := if primary then [] else [transfer_line WriteAddress]).
  assert (Split : store_source_moves em v ++ writes = before_store em v primary ++ l :: rest)
    by (unfold before_store, l, rest, writes; destruct primary; now rewrite <- ?app_assoc).
  rewrite Split in Source.
  destruct (placed_setup _ _ _ _ _ Source) as [Before Line].
  assert (Pos : pos = start + List.length (write_reload em p) +
    List.length (before_store em v primary))
    by (unfold pos, start, store_position, reload_position; now rewrite !Nat.add_assoc).
  split; [now rewrite Pos|]. split; [apply write_step|].
  rewrite Pos in Seen. exact (after_sources _ _ _ _ _ _ _ _ _ _ _ _ Reload Before Seen).
Qed.
