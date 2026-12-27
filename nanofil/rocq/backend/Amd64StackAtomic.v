(** A function that calls [setjmp] keeps its temporaries on the
    stack. For each atomic pointer access we follow the checked
    address and [[lower]] word through this emitter's argument
    setup. Both words reach the call even when the helper fails
    to return a result. *)

From Stdlib Require Import String List ZArith Lia.
From Nanofil Require Import Term Syntax Maps.
From Backend Require Import Asm Plan Abi Layout EmitInst Regs Amd64Word Amd64Machine
  Amd64Step Amd64Asm Amd64Checks Amd64Flow Amd64Procedure Amd64LoopGuard
  Amd64LoopOperand Amd64LoopAttempt Amd64AtomicAttempt Amd64NativeCompilation
  Amd64NativeOperand Amd64LoopPointerAtomic Amd64Atomic Amd64PointerCas.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Arguments from the stack

    Most stack loads use the same code as a load after a spill.
    The two emitters can choose different instructions for wide
    constants, so we handle those loads separately. *)

Definition stack_context cx := mkRCtx cx nm_empty nm_empty [] false (module_symbols []).

Lemma stack_load_path_memory cx v k dst g r rest last :
  (k = W \/ k = L) ->
  sized_register S32 (reg (reg32 dst)) = Some g ->
  sized_register S64 (reg (reg64 dst)) = Some g -> r <> g ->
  address_path r rest last -> address_path r (load cx v k dst ++ rest) last /\
  memory_path (load cx v k dst).
Proof.
  intros K R32 R64 Other Path.
  pose proof (path_load_memory (stack_context cx) v k dst g r rest last K R32 R64 Other Path) as Home.
  destruct v as [x|n|g'].
  - destruct K as [-> | ->]; cbn [rload class_half stack_context rc_reg] in Home;
      rewrite nm_find_empty in Home; exact Home.
  - destruct K as [-> | ->]; [exact Home|].
    cbn [load class_half app]. eapply Amd64LoopOperand.memory_move_path; [|exact Path].
    eapply Amd64LoopOperand.wide_keeps; [exact R64|exact Other].
  - exact Home.
Qed.

Definition stack_exchange_moves cx e v :=
  [ins "mov" "q" [reg "rax"; reg "rsi"]; ins "mov" "q" [reg "rcx"; reg "rdx"]]
  ++ origin_store cx "c" ++ slot_load cx KThread "rdi" ++
  load cx e L "r8" ++ lower_load cx e "r9" ++
  load cx v L "a" ++ lower_load cx v "rcx" ++ cas_stack_lines.

Local Lemma stack_load_path cx v k dst g r rest last :
  (k = W \/ k = L) ->
  sized_register S32 (reg (reg32 dst)) = Some g ->
  sized_register S64 (reg (reg64 dst)) = Some g -> r <> g ->
  address_path r rest last -> address_path r (load cx v k dst ++ rest) last.
Proof.
  intros K R32 R64 Other Path.
  exact (proj1 (stack_load_path_memory _ _ _ _ _ _ _ _ K R32 R64 Other Path)).
Qed.

Local Lemma stack_lower_path cx v dst g r rest :
  sized_register S64 (reg dst) = Some g -> r <> g ->
  address_path r rest r -> address_path r (lower_load cx v dst ++ rest) r.
Proof.
  exact (Amd64LoopPointerAtomic.path_lower (stack_context cx) v dst g r rest).
Qed.

(** The stack emitter records the origin at the call site for
    both kinds of writes. This store uses the accumulator after
    the address has already moved into the argument register. *)
Lemma stack_store_paths cx v :
  address_path RAX (atomic_store_setup_lines cx v) RSI /\
  address_path RCX (atomic_store_setup_lines cx v) RDX.
Proof.
  unfold atomic_store_setup_lines.
  apply Amd64LoopPointerAtomic.write_paths. intros r [-> | ->].
  all: apply Amd64LoopPointerAtomic.path_origin; [discriminate|].
  all: apply (Amd64LoopPointerAtomic.path_slot _ _ _ RDI); [reflexivity|discriminate|].
  all: apply (stack_load_path _ _ _ "c" RCX); [auto|reflexivity|reflexivity|discriminate|].
  all: rewrite <- (app_nil_r (lower_load _ _ _)).
  all: apply (stack_lower_path _ _ _ R8); [reflexivity|discriminate|constructor].
Qed.

Lemma stack_exchange_paths cx e v :
  address_path RAX (stack_exchange_moves cx e v) RSI /\
  address_path RCX (stack_exchange_moves cx e v) RDX.
Proof.
  unfold stack_exchange_moves.
  apply Amd64LoopPointerAtomic.write_paths. intros r [-> | ->].
  all: apply Amd64LoopPointerAtomic.path_origin; [discriminate|].
  all: apply (Amd64LoopPointerAtomic.path_slot _ _ _ RDI); [reflexivity|discriminate|].
  all: apply (stack_load_path _ _ _ "r8" R8); [auto|reflexivity|reflexivity|discriminate|].
  all: apply (stack_lower_path _ _ _ R9); [reflexivity|discriminate|].
  all: apply (stack_load_path _ _ _ "a" RAX); [auto|reflexivity|reflexivity|discriminate|].
  all: apply (stack_lower_path _ _ _ RCX); [reflexivity|discriminate|].
  all: apply Amd64LoopPointerAtomic.stack_arguments; discriminate.
Qed.

(** ## The helper instruction

    An atomic access performs its transfer in a runtime helper.
    We locate the call and identify the argument registers from
    the operation that the emitter selected. *)

Definition stack_setup cx :=
  mkAtomicSetup (atomic_load_setup_lines cx) (atomic_store_setup_lines cx)
    (stack_exchange_moves cx).

Lemma stack_call_layout cx b index ac :
  call_layout (stack_setup cx) ac (EmitInst.raw_access cx b index ac).
Proof.
  intros setup name addr lower Site. destruct Site; cbn [stack_setup load_moves store_moves exchange_moves].
  - eexists. split; [reflexivity|apply Amd64LoopPointerAtomic.load_paths].
  - exists []. split; [|apply stack_store_paths].
    cbn [EmitInst.raw_access flat_map]. rewrite app_nil_r.
    unfold pointer_store_effect, atomic_store_setup_lines. now rewrite <- !app_assoc.
  - eexists. split; [|apply stack_exchange_paths].
    unfold EmitInst.raw_access, raw_cas, stack_exchange_moves.
    rewrite <- !app_assoc. reflexivity.
Qed.

Definition stack_tested_atomic rt hs entry code s first side x need cx ac :=
  tested_calls rt hs entry code s first side x need (stack_setup cx) ac.

Theorem stack_atomic_calls rt hs entry code s first side x need cx b index ac :
  placed_at code first (EmitInst.raw_access cx b index ac) ->
  tested_entry rt hs entry code s first side x need ->
  stack_tested_atomic rt hs entry code s first side x need cx ac.
Proof.
  exact (checked_calls _ _ _ _ _ _ _ _ _ _ _ _ (stack_call_layout cx b index ac)).
Qed.
