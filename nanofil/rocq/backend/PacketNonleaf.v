(** A variadic function can pass the entry check even if it calls a
    library function. The entry check alone cannot justify the call
    to write_pair in this example. *)
From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Semantics ExternalMachine IRNotation.
From Backend Require Import Abi Layout Gimso SelectCrossEdge SelectCrossLinks SelectImport FunctionImage PacketFixture.
From Backend Require SelectLibrary SelectGetterForm SelectDriver PacketRoot Amd64Compiled.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Definition report := ir_fn{ "export" "leaf"(P %"a", P %"b", P %"c", P %"d") -> RVoid {
  @"entry": %"cursor" : P = VaArgs #32;
    %"label" : P = Copy $"text";
    %"stream" : P = Copy $"output";
    call void $"write_pair"(P %"stream", P %"label") => ret void
} }.
Definition callee_module := [IData (TAtom "text") LLocal 8 [Str [111;107;0]]; IFunc report].
Definition site := mkCallSite (TAtom "entry") CVoid (TAtom "leaf")
  (repeat (Arg P (Tmp (TAtom "p"))) 9) [] JRetVoid.
Example admitted B : program B = callee_module -> defines_packet B site.
Proof.
  intro Eq. unfold defines_packet. rewrite Eq. exists report. split; [right; now left|].
  do 5 (split; [vm_compute; reflexivity|]). split.
  2: { eexists. eexists. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|vm_compute; easy]. }
  split; [vm_compute; lia|]. split; [reflexivity|].
  do 9 (constructor; [right; right; now left|]). constructor.
Qed.
Example nonleaf : validated [IFunc sender] /\ validated callee_module /\
  value_only_import callee_module (TAtom "output") /\
  existsb (SelectGetterForm.fam_get callee_module) (SelectDriver.items callee_module) = true /\
  (exists sig, call_signature CVoid [Arg P (Tmp (TAtom "stream")); Arg P (Tmp (TAtom "label"))] = Some sig /\ sig <> 0) /\
  exists output, Amd64Compiled.force_pieces (Regs.module_code_allocated callee_module) = Some output.
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split.
  - split; [|repeat split]. exists report,(hd (mkBlock (TAtom "entry") [] [] JRetVoid) (fn_blocks report)),(TAtom "stream").
    repeat split; cbn; tauto.
  - split; [vm_compute; reflexivity|]. split; [eexists; split; [reflexivity|discriminate]|].
    vm_compute. eexists. reflexivity.
Qed.
