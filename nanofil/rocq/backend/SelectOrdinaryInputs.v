(** An ordinary function never allocates a setjmp snapshot. Its symbolic
    prologue therefore produces an image, but the checker still has to
    compare each incoming word with the value in its home. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Syntax Semantics Validate.
From Nanofil Require IRNotation.
From Backend Require Import Plan Abi Layout Regs Amd64Survives Amd64StaticUsesLines
  Amd64AuditInterface Amd64Compiled Amd64AuditCompiler Amd64Labels Located LocatedAllocation
  SelectRep SelectInstall SelectHomes SelectDriver.
From Backend Require Amd64Setjmp Amd64Machine SelectImageOrdinary SelectParameterCount SelectImageExecution SelectMapEntry SelectWire Gimso Encode.
Import ListNotations.
Local Open Scope Z_scope.

Theorem ordinary md code rest obj f pl rc : valid md = Some true -> Gimso.compiles_to_amd64 md code ->
  Encode.encode_lines rest code = inl obj -> In (IFunc f) md ->
  lower_function (module_symbols md) f = Some pl -> allocated_context (module_symbols md) f pl = Some rc ->
  variadic_func f = false -> pl_return pl = Registers -> setjmp_func f = false ->
  exists im, final_image f pl rc = Some im /\ (checked_image f pl rc = true <->
    SelectMapEntry.check_entry_slots rc pl im (args_of f) = true /\
    parameters im (allocated_placement f pl rc) (args_of f) (incoming_registers pl) = true).
Proof.
  intros V Built Enc M L C Fixed Ret Plain.
  pose proof (Amd64Setjmp.no_setjmp_sites _ _ _ L Plain) as Sites.
  destruct (proj2 (SelectParameterCount.image _ _ _ _ _ _ _ V Built Enc M L C Fixed Ret) Sites) as [im Run].
  exists im. split; [exact Run|].
  rewrite (proj2 (SelectImageExecution.checked _ _ _ _ _ _ _ V Built Enc M L C Fixed Ret)).
  split; [intros [_ [_ H]]; exact (H _ Run)|]. intro Tests. split; [exact Sites|].
  pose proof (SelectParameterCount.compiled _ _ _ _ _ V Built Enc M) as Fit. rewrite (SelectImageOrdinary.fixed_body _ Fixed) in Fit. split; [exact Fit|].
  intros other Eq. rewrite Run in Eq. injection Eq as <-. exact Tests.
Qed.

(** Eight floating-point arguments fill the XMM bank. The local entry
    clears the upper half of the ninth argument in ESI. The exported
    entry clears it when it reads the stack slot into EAX. *)
Section Ninth.
Import IRNotation.
Local Open Scope string_scope.
Let ninth := ir_fn{ "local" "ninth"(Single %"a", Single %"b", Single %"c", Single %"d",
  Single %"e", Single %"f", Single %"g", Single %"h", Single %"i") -> (RClass Single) {
  @"start": => ret %"i"
} }.

Local Definition inspect (f : func) :=
  let md := [IFunc f] in let sy := module_symbols md in
  match force_pieces (module_code_allocated md), lower_function sy f with
  | Some os, Some pl => match allocated_context sy f pl, Encode.encode_lines false (output_lines os) with
    | Some rc, inl _ => match final_image f pl rc with
      | Some im => let pm := allocated_placement f pl rc in
        Some (valid md, unique_labels (output_lines os), variadic_func f, setjmp_func f,
          pl_return pl, pl_sites pl, SelectMapEntry.check_entry_slots rc pl im (args_of f),
          parameters im pm (args_of f) (incoming_registers pl), checked_image f pl rc,
          check_parameter im pm (args_of f) (incoming_registers pl) (TAtom "i") Single,
          physical im (pm_home pm (TAtom "i")))
      | None => None end
    | _,_ => None end
  | _,_ => None end.

Example private_single : inspect ninth =
  Some (Some true,true,false,false,Registers,[],true,true,true,true,Low (OldSlot (-16))).
Proof. vm_compute. reflexivity. Qed.

Example exported_single :
  inspect (mkFunc (fn_name ninth) (TAtom "export") (fn_ret ninth) (fn_params ninth) (fn_blocks ninth)) =
  Some (Some true,true,false,false,Registers,[],true,true,true,true,Low (OldSlot (-16))).
Proof. vm_compute. reflexivity. Qed.

(** The shim reads two whole stack words. A direct call skips the shim
    and supplies both registers itself. The first spill must leave the
    second register intact, and only the [Single] loses its high bits. *)
Local Definition pair_image (f : func) :=
  let md := [IFunc f] in let sy := module_symbols md in
  match lower_function sy f with
  | Some pl => match allocated_context sy f pl with
    | Some rc => let pm := allocated_placement f pl rc in
      let homes im := (physical im (pm_home pm (TAtom "i")), physical im (pm_home pm (TAtom "j"))) in
      Some (valid md, checked_image f pl rc, option_map homes (final_image f pl rc),
            option_map homes (SelectWire.direct_image f pl rc))
    | None => None end
  | None => None end.

Example single_double : pair_image ir_fn{ "local" "sd"(Single %"a", Single %"b", Single %"c", Single %"d",
  Single %"e", Single %"f", Single %"g", Single %"h", Single %"i", Double %"j") -> (RClass Double) {
  @"start": => ret %"j"
} } = Some (Some true, true, Some (Low (OldSlot (-16)), OldSlot (-24)),
            Some (Low (Original Amd64Machine.RSI), Original Amd64Machine.RAX)).
Proof. vm_compute. reflexivity. Qed.

Example double_single : pair_image ir_fn{ "local" "ds"(Single %"a", Single %"b", Single %"c", Single %"d",
  Single %"e", Single %"f", Single %"g", Single %"h", Double %"i", Single %"j") -> (RClass Single) {
  @"start": => ret %"j"
} } = Some (Some true, true, Some (OldSlot (-16), Low (OldSlot (-24))),
            Some (Original Amd64Machine.RSI, Low (Original Amd64Machine.RAX))).
Proof. vm_compute. reflexivity. Qed.
End Ninth.
