(** A [[getter]] returns an address and its lower bound. The caller
    uses the same result moves whether it called a local definition,
    a runtime helper or another compiled file. *)
From Backend Require BufferedBase SelectContext PacketTransfer PacketRoot BufferEntry FunctionImage
  SelectWeak.
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64ProcedureLoop
  Amd64File Amd64Labels Amd64AuditCompiler Amd64Compiled Amd64AuditRegisters Amd64AuditTransfer Located Gimso SelectTerms SelectRep
  SelectRuntime SelectRetained SelectDriver SelectGetterForm SelectGetterRoots SelectRouting SelectCold.
Import ListNotations.
Local Open Scope Z_scope.

Lemma local_lower w md c n : BufferedBase.ready w md c -> local_value md n -> exists v, function_lower w n = Some v.
Proof.
  intros Ready Local. destruct (BufferedBase.cases _ _ _ Ready) as [G|(h & _ & site & xs & (_ & _ & _ & _ & _ & Static & _) & _)].
  - exact (PacketRoot.Generic.initial_functions _ _ _ G n Local).
  - exact (SelectContext.functions _ _ _ _ Static n Local).
Qed.

Definition at_state (E : OpenIR.effect) (result : FileCall.exit_contract) w md os {rt}
    (a : addresses rt (output_lines os)) ge (mode : routing a) c n (remote : bool) rep l :=
  forall pc u K ro arrays,
  let s := call_machine c in let line := ins0 "call" [get_operand remote n] in
  let run := run_by mode (OutsideStep:=E) BufferEntry.owned result ge (layout_of md) (cuts os md) rep c in
  validated md -> force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  environment_of md rt ge -> honest w rt -> BufferedBase.ready w md c ->
  returns_outside a c /\ BufferedBase.support w md os a mode c ->
  reaches mode c pc u -> nth_error (output_lines os) pc = Some line -> (S pc < List.length (output_lines os))%nat ->
  FunctionImage.room c u -> retained_on w md c l u K ro arrays -> entry_roots w c l K u ->
  (forall t, kept_regs u t caller_saved -> mapped t = mapped u ->
    (forall x, ~ (limit s - stack_slack <= x < stack u) -> bytes t x = bytes u x) -> intact w (PacketTransfer.physical c) u t) ->
  (forall t, getter_return w md ge (PacketTransfer.physical c) n u l K ro t -> run (cuts os md (S pc)) l (S pc) t) ->
  run false l pc u.

Definition core E result w md os {rt} (a : addresses rt (output_lines os)) ge mode c n remote :=
  forall rep l, at_state E result w md os a ge mode c n remote rep l.

Definition local := forall E result w md os rt (a : addresses rt (output_lines os)) ge mode c n,
  SelectWeak.object_value w md ge n ->
  (forall dst u, label_pc (output_lines os) (getter_symbol (name_text n)) = Some dst ->
    (dst < List.length (output_lines os))%nat -> stays mode (ins0 "call" [get_operand false n]) u) ->
  core E result w md os a ge mode c n false.
