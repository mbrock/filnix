(** The caller supplies a pointer into an object. The function checks
    that pointer before the runtime copies the remaining whole words
    and their [[capability|capabilities]] into the return buffer. *)
From Stdlib Require Import List String.
From Nanofil Require Import Term Syntax IRNotation.
From Backend Require Import Regs Amd64Compiled Amd64AuditCompiler Gimso SelectRep SelectDriver SelectFamilies.
From Backend Require SelectLibrary SelectRuntime.
Import ListNotations.
Local Open Scope string_scope.

Definition packet := [IFunc ir_fn{ "export" "packet"(P %"p") -> RData {
  @"entry": => ret %"p"
} }].

Example packet_safe : validated packet /\ exists lines, compiles_to_amd64 packet lines /\
  forall w imports, memory_safe OpenIR.E_safe (SelectRuntime.honest w) (SelectRuntime.ready w) FileCall.owned
    (SelectLibrary.links OpenIR.E_safe w imports) (SelectFamilies.sites w) packet lines /\
  preserves_outcomes OpenIR.E_safe (SelectRuntime.honest w) (SelectRuntime.ready w)
    (FileCall.result (SelectRuntime.function_lower w)) (SelectLibrary.links OpenIR.E_safe w imports)
    (SelectFamilies.sites w) packet lines.
Proof.
  assert (V : validated packet) by (vm_compute; reflexivity).
  assert (Covered : covered family packet).
  { split; [intros g [E|[]]; injection E as <-; reflexivity|].
    split; [|vm_compute; reflexivity]. intros g p r bs b i [E|[]]. injection E as <-.
    intros _ _ _ [<-|[]] []. }
  split; [exact V|].
  set (lines := match force_pieces (module_code_allocated packet) with Some os => output_lines os | None => [] end).
  assert (Built : compiles_to_amd64 packet lines) by (eexists; vm_compute; easy).
  exists lines. split; [exact Built|]. intros w imports. split.
  - exact (SelectFamilies.safe OpenIR.E_safe w imports packet lines ltac:(intro Needed; discriminate) V Covered Built).
  - exact (SelectFamilies.outcomes OpenIR.E_safe w imports packet lines ltac:(intro Needed; discriminate) V Covered Built).
Qed.
