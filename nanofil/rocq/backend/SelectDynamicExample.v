(** This caller receives a pointer from outside the module. The compiler
    cannot recover the function name from a copy instruction. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Syntax IRNotation.
From Backend Require Import Regs Amd64Compiled Amd64AuditCompiler Gimso SelectRep SelectDriver SelectFamilies.
From Backend Require SelectLibrary SelectRuntime.
Import ListNotations.
Local Open Scope string_scope.
Module Source.
Definition caller := ir_fn{ "export" "caller"(P %"p") -> RVoid {
  @"entry": %"q" : F = CheckFunction %"p"; rawcall void %"q"() => ret void
} }.
Definition md := [IFunc caller].
End Source.

Example guard : SelectImport.needs_dynamic Source.md = true /\
  existsb (fam_dynamic Source.md) (items Source.md) = true /\ existsb (fam_fast Source.md) (items Source.md) = false.
Proof. vm_compute. now repeat split. Qed.

(** The safety theorem covers this caller without knowing which
    function the pointer names or whether the check will succeed. *)
Example parameter_safe : validated Source.md /\ exists lines, compiles_to_amd64 Source.md lines /\
  forall w imports, memory_safe OpenIR.E_safe (SelectRuntime.honest w) (SelectRuntime.ready w) FileCall.owned
    (SelectLibrary.links OpenIR.E_safe w imports) (SelectFamilies.sites w) Source.md lines.
Proof.
  assert (V : validated Source.md) by (vm_compute; reflexivity).
  assert (Covered : covered family Source.md).
  { split.
    - intros g [E|[]]. injection E as <-. reflexivity.
    - split; [|vm_compute; reflexivity]. intros g p r bs b i [E|[]]. injection E as <-.
      intros _ _ _ [<-|[]] [<-|[<-|[]]]; exact I. }
  split; [exact V|].
  set (lines := match force_pieces (module_code_allocated Source.md) with Some os => output_lines os | None => [] end).
  assert (Built : compiles_to_amd64 Source.md lines) by (eexists; vm_compute; easy).
  exists lines. split; [exact Built|]. intros w imports. exact (SelectFamilies.safe OpenIR.E_safe w imports Source.md lines V Covered Built).
Qed.

Local Open Scope Z_scope.
(** The caller keeps six integers live across the indirect call.
    It saves the answer on the stack while it calls count. *)
Definition pressure := [IFunc ir_fn{ "export" "pressure"(P %"p", L %"a", L %"b", L %"c", L %"d", L %"e", L %"f") -> (RClass L) {
  @"entry": %"q" : F = CheckFunction %"p";
    rawcall %"x" : L = %"q"(L #7, L #3);
    call %"i" : W = $"count"();
    call %"j" : W = $"measure"(L %"a", L %"b", L %"c", L %"d", L %"e", L %"f");
    call %"z" : L = $"send"(L %"a", L %"b", L %"c", L %"d", L %"e", L %"f", L %"x", W %"i") => ret %"z"
} }].

Example spilled_answer : validated pressure /\
  existsb (fun x => fam_dynamic pressure x && spilled x (TAtom "x")) (items pressure) = true.
Proof. vm_compute. now split. Qed.
