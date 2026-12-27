(** The last two parameters of this function arrive on
    the stack. The function subtracts the second stack
    word from the first. We check the ordinary entry and
    the entry that the compiler emits for local linkage.

    The caller can supply either 32-bit or 64-bit integers.
    Each parameter occupies its own eight-byte stack word. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax IRNotation.
From Backend Require Import Asm Plan Abi Layout Emit Regs Nfb Checks Compile Amd64Compiled
  Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow Amd64Procedure
  Amd64AuditWorld Amd64AuditState Amd64AuditClaims Amd64AuditDecode
  Amd64AuditABI Amd64AuditABIRun Amd64AuditInterface Amd64AuditArguments
  Amd64AuditIncoming Amd64AuditIncomingRun Amd64AuditIncomingCompiler.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Two integer arguments on the stack

    The pointer takes two integer registers. The next two
    arguments take the remaining registers, leaving the
    final two words on the caller's stack. *)

Definition difference_function lk k :=
  ir_fn{ lk "stack_difference"(P %"p", k %"a", k %"b", k %"x", k %"y") -> (RClass k)
    { @"entry": %"result" : k = Sub %"x", %"y" => ret %"result" } }.

Definition difference_source lk k := Nfb.enc_module [IFunc (difference_function lk k)].

Definition difference_entry lk k :=
  compile_arguments 2 CMCombined (difference_source lk k) 0.

Example two_stack_slots :
  argument_offsets (difference_function "export" L) = [8;16] /\
  argument_offsets (difference_function "export" W) = [8;16].
Proof. vm_compute. now split. Qed.

Example checked_export :
  option_map input_offsets (difference_entry "export" L) = Some [8;16] /\
  option_map input_offsets (difference_entry "export" W) = Some [8;16].
Proof. vm_compute. now split. Qed.

Example checked_local :
  option_map input_offsets (difference_entry "local" L) = Some [8;16] /\
  option_map input_offsets (difference_entry "local" W) = Some [8;16].
Proof. vm_compute. now split. Qed.

Definition emitted_difference lk :=
  match compile_allocated_checks CMCombined (difference_source lk L) with
  | Pieces ps =>
      match force_pieces ps with Some ([code] :: _) => code | _ => [] end
  | _ => []
  end.

Definition difference_symbol := "pizlonatedFIP2142898_stack_difference".
Definition difference_bounds := CallBounds 88 [RCX].

Lemma difference_compiled lk :
  lk = "export" \/ lk = "local" ->
  match difference_entry lk L with
  | Some p =>
      input_code p = emitted_difference lk /\
      input_offsets p = [8;16] /\
      symbol (input_spec p) = difference_symbol /\
      bounds (input_spec p) = difference_bounds
  | None => False
  end.
Proof. intros [->| ->]; vm_compute; repeat split. Qed.

Theorem difference_checked lk :
  lk = "export" \/ lk = "local" ->
  procedure_arguments [8;16] difference_bounds (emitted_difference lk) difference_symbol.
Proof.
  intro Linkage. pose proof (difference_compiled lk Linkage) as Result.
  destruct (difference_entry lk L) as [p|] eqn:Build; [|contradiction].
  destruct Result as (Code & Offsets & Symbol & Bounds).
  unfold difference_entry in Build.
  destruct (compile_arguments_sound _ _ _ _ _ Build) as [(_ & _ & ABI & _) _].
  now rewrite Offsets, Bounds, Code, Symbol in ABI.
Qed.

(** The public entry for local linkage loads the arguments
    before pushing RBP. The exported entry loads them
    after the push. They address the same two words. *)

Example two_addressing_modes :
  nth_error (emitted_difference "local") 4 = Some (ins "mov" "q" [mem 8 "rsp";reg "rsi"]) /\
  nth_error (emitted_difference "local") 5 = Some (ins "mov" "q" [mem 16 "rsp";reg "rax"]) /\
  nth_error (emitted_difference "export") 15 = Some (ins "mov" "q" [mem 16 "rbp";reg "r10"]) /\
  nth_error (emitted_difference "export") 16 = Some (ins "mov" "q" [mem 24 "rbp";reg "r11"]).
Proof. vm_compute. repeat split. Qed.

(** ## Rejected instructions

    Every replacement decodes. We make sure the checker
    rejects a write into an argument, a read across either
    boundary of a word and a load through an integer that
    was just read from the stack. *)

Local Definition modified_entry pc l :=
  match difference_entry "export" L with
  | None => None
  | Some p =>
      let code := firstn pc (input_code p) ++ l :: skipn (S pc) (input_code p) in
      Some (check_argument_entry 2 (ArgumentEntry (input_spec p) (input_offsets p) code))
  end.

Local Definition rejected_word pc l :=
  audit_decode l <> None /\ modified_entry pc l = Some false.

Example no_argument_write :
  rejected_word 15 (ins "mov" "q" [reg "r10";mem 16 "rbp"]).
Proof. vm_compute. split; [discriminate|reflexivity]. Qed.

Example no_straddling_load :
  rejected_word 15 (ins "mov" "q" [mem 15 "rbp";reg "r10"]) /\
  rejected_word 15 (ins "mov" "q" [mem 17 "rbp";reg "r10"]) /\
  rejected_word 16 (ins "mov" "q" [mem 32 "rbp";reg "r11"]).
Proof. vm_compute. repeat split; discriminate. Qed.

Example no_new_authority :
  rejected_word 16 (ins "mov" "q" [mem 0 "r10";reg "r11"]).
Proof. vm_compute. split; [discriminate|reflexivity]. Qed.

Example exact_slot_end :
  modified_entry 15 (ins "mov" "l" [mem 20 "rbp";reg "r10d"]) = Some true /\
  rejected_word 15 (ins "mov" "l" [mem 21 "rbp";reg "r10d"]).
Proof. vm_compute. repeat split; discriminate. Qed.

(** A third pointer would occupy the same two argument
    slots. Neither its address nor its lower bound counts
    as a scalar parameter. *)

Example pointer_words_excluded :
  let f := ir_fn{ "export" "third_pointer"(P %"a", P %"b", P %"c") -> (RClass P)
              { @"entry": => ret %"c" } } in
  fst (fst (typed_locations (fast_params (body_params f)) Plan.Registers)) =
    [LocReg "d";LocReg "c";LocReg "r8";LocReg "r9";LocStack 0;LocStack 1] /\
  argument_offsets f = [].
Proof. vm_compute. now split. Qed.
