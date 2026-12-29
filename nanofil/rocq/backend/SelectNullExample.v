(** A pointer can carry a nonzero address without a [[capability]].
    Its [[check]] must stop before the load. The same address with
    a lower bound from a parameter need not stop. *)
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax IRNotation Validate.
From Backend Require Import Regs SelectDriver SelectNullLoad SelectFamilies Gimso Amd64Compiled Amd64AuditCompiler.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope string_scope.

Definition copied lw := [IFunc ir_fn{ "export" "copied"(L %"bits", P %"donor") -> (RClass L) {
  @"entry": (Flight (TAtom "p") Copy [FValue (Tmp (TAtom "bits"))] lw);
    %"q" : A = (Check 0 8 Read 1) %"p";
    %"v" : L = (RawLoad LdL 0) %"q" => ret %"v"
} }].

Definition literal := [IFunc ir_fn{ "export" "literal"() -> (RClass W) {
  @"entry": %"q" : A = (Check 0 4 Read 1) #0;
    %"v" : W = (RawLoad (LdNarrow Sw) 0) %"q" => ret %"v"
} }].

Definition output md := match force_pieces (module_code_allocated md) with Some os => os | None => [] end.

Example donor : let md := copied (LowerOf (Tmp (TAtom "donor"))) in
  valid md = Some true /\ compiles_to_amd64 md (output_lines (output md)) /\
  existsb fam_null_load (items md) = false.
Proof. intro md. split; [vm_compute; reflexivity|]. split; [exists (output md); vm_compute; easy|reflexivity]. Qed.

Example no_lower w : closed_safe w (copied LowerNone) (output_lines (output (copied LowerNone))).
Proof.
  apply safe_all; [closed_calls|vm_compute; reflexivity| |exists (output (copied LowerNone)); vm_compute; easy].
  split; [intros g [E|[]]; injection E as <-; reflexivity|]. split; [|vm_compute; reflexivity].
  intros g p r bs b i [E|[]]. injection E as <-. intros _ _ _ [<-|[]] [<-|[<-|[<-|[]]]]; exact I.
Qed.

Example constants md : In md [literal; copied (LowerOf (Const 0))] ->
  valid md = Some true /\ compiles_to_amd64 md (output_lines (output md)) /\
  forallb (family md) (items md) = true.
Proof.
  intro Member. split; [destruct Member as [<-|[<-|[]]]; reflexivity|].
  split; [exists (output md)|]; destruct Member as [<-|[<-|[]]]; vm_compute; easy.
Qed.
