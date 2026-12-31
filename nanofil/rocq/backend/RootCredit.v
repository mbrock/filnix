(** A variadic caller can enter a function that allocates a local object.
    We use the saved [[frame]] from the four-pointer packet example to
    check how much credit remains for that allocation. The new caller
    has the same argument layout but a different body. *)
From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Semantics IRNotation.
From Backend Require Import Layout Gimso SelectTerms SelectRuntime SelectLocalSpace.
From Backend Require PacketRoot PacketFrame PacketStates PacketTrace PacketImage PacketSeed
  SelectHomes MachineReplay RootCut.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition caller := ir_fn{ "export" "outer"(P %"a", P %"b", P %"c", P %"d") -> RVoid {
  @"entry": %"cursor" : P = VaArgs #32; call void $"allocate"() => ret void
} }.
Definition callee := ir_fn{ "export" "allocate"() -> RVoid {
  @"entry": alloca "cell" 8 => ret void
} }.
Definition program := [IFunc caller; IFunc callee].
Definition public := mkFunctionCall (impl_symbol 0 "outer") caller PacketImage.xs PacketImage.m PacketStates.start.
Definition private_call := mkFunctionCall (impl_symbol (Plan.pl_sig (SelectDriver.lowered PacketSeed.item0)) "outer") (SelectHomes.private_body caller)
  PacketSeed.ys PacketStates.t PacketTrace.body_state.

(** The callee needs space even though the public function has no local
    objects. The adapter itself consumes six stack words and four saves. *)
Example nested_credit : validated program /\ compiles_to_amd64 program (MachineReplay.listing program) /\
  PacketRoot.adapter public = true /\ nested program /\
  local_credit public = local_credit private_call + 80 /\
  0 < budget (local_objects callee) <= local_credit private_call.
Proof.
  split; [vm_compute;reflexivity|]. split; [apply MachineReplay.compiled; vm_compute; discriminate || reflexivity|].
  split; [reflexivity|]. split.
  - let bs := eval hnf in (fn_blocks caller) in match bs with ?b :: _ => exists caller,b,callee,CVoid,(@nil arg) end.
    split; [now left|]. split; [now left|]. split; [right; left; reflexivity|]. split; [discriminate|].
    left. exists (fn_name callee). split; [right; left; reflexivity|reflexivity].
  - split.
    + rewrite (RootCut.credit public private_call eq_refl PacketFrame.saved).
      change (PacketRoot.drop (call_function public)) with 48. lia.
    + vm_compute; easy.
Qed.
Print Assumptions nested_credit.
