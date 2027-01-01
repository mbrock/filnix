(** The caller puts a heap pointer in a local cell, calls the library
    and loads the pointer from the cell again. The ordinary checker
    rejects the call. The opt-in checker accepts the whole function. *)
From Stdlib Require Import List String ZArith Bool.
From Nanofil Require Import Term Syntax Values Memory Semantics Validate.
From Nanofil Require IRNotation.
From Backend Require Import Regs Amd64Compiled Amd64AuditCompiler Gimso SelectRep SelectDriver SelectFamilies.
From Backend Require SelectRuntime SelectScope SelectLibrarySite Flavours.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Module Body.
Import IRNotation.
Definition guest := ir_fn{ "export" "guest"() -> (RClass P) {
  @"start": alloca "cell" 8; %"p" : P = (Alloc 8) #16;
    %"write" : A = (CheckLocal (TAtom "cell") 0 8 Write 8);
    (RawStorePointer 0 (Tmp (TAtom "p")) (Tmp (TAtom "write")) local_store_effects);
    call void $"visit"();
    %"read" : A = (CheckLocal (TAtom "cell") 0 8 Read 8);
    %"out" : P = (RawLoadPointer 0 local_load_effects) %"read" => ret %"out"
} }.
End Body.
Import Body.
Definition md := [IFunc guest].
Definition code := Eval vm_compute in match force_pieces (module_code_allocated md) with
  | Some out => output_lines out | None => [] end.

Example visit_checked : validated md /\ compiles_to_amd64 md code /\
  all_in_family family md = false /\ SelectScope.covered_on (family_with true false) md (fun _ => true).
Proof.
  split; [vm_compute; reflexivity|]. split; [eexists; vm_compute; easy|].
  split; [vm_compute; reflexivity|]. apply SelectScope.whole. split.
  - intros f [E|[]]. injection E as <-. reflexivity.
  - split; [|vm_compute; reflexivity]. intros g p r bs b i [E|[]]. injection E as <-.
    intros _ _ _ [<-|[]] [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]; exact I.
Qed.

Example visit_safe ge w table : memory_safe Flavours.flagged (SelectRuntime.honest w)
  (from_entry (SelectLibrarySite.caller_ready ge w) guest) FileCall.owned
  (SelectLibrarySite.links ge (fun _ => true) w table) (sites w) md code.
Proof.
  destruct visit_checked as (V & Built & _ & Covered).
  exact (safe_library_entry ge w table md code guest (fun _ => true) ltac:(intro Needed; discriminate) V (or_introl eq_refl) eq_refl Covered Built).
Qed.

Example visit_outcomes ge w table : preserves_outcomes Flavours.flagged (SelectRuntime.honest w)
  (from_entry (SelectLibrarySite.caller_ready ge w) guest) (FileCall.result (SelectRuntime.function_lower w))
  (SelectLibrarySite.links ge (fun _ => true) w table) (sites w) md code.
Proof.
  destruct visit_checked as (V & Built & _ & Covered).
  exact (outcomes_library_entry ge w table md code guest (fun _ => true) ltac:(intro Needed; discriminate) V (or_introl eq_refl) eq_refl Covered Built).
Qed.
