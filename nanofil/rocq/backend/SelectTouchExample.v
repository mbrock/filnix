(** Can a program check a pointer now and read the value later?
    The first test checks both bounds. The second uses a [[half_check]]
    and saves its proof for the load that follows the touch. *)
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax IRNotation Validate.
From Backend Require Import Regs SelectDriver SelectTouch SelectFamilies Gimso Amd64Compiled Amd64AuditCompiler.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope string_scope.

Definition probe side := [IFunc ir_fn{ "export" "probe"(P %"p") -> (RClass L) {
  @"entry": %"first" : A = (Check 0 8 Read 1) %"p";
    (Touch (TAtom "first"));
    %"second" : A = (HalfCheck side 0 8 Read 1) %"first", %"p";
    (Touch (TAtom "second"));
    %"v" : L = (RawLoad LdL 0) %"second" => goto poll "exit";
  @"exit": => ret %"v"
} }].

Definition plain := [IFunc ir_fn{ "export" "plain"(P %"p") -> (RClass L) {
  @"entry": %"q" : A = (Check 0 16 Write 8) %"p";
    (Touch (TAtom "q")) => ret #7
} }].

Definition output md := match force_pieces (module_code_allocated md) with Some os => os | None => [] end.

Example full w : closed_safe w plain (output_lines (output plain)).
Proof.
  apply safe_all; [closed_calls|vm_compute; reflexivity| |exists (output plain); vm_compute; easy].
  split; [intros g [E|[]]; injection E as <-; reflexivity|]. split; [|vm_compute; reflexivity].
  intros g p r bs b i [E|[]]. injection E as <-. intros _ _ _ [<-|[]] [<-|[<-|[]]]; exact I.
Qed.

Example both_bounds w side : closed_safe w (probe side) (output_lines (output (probe side))).
Proof.
  apply safe_all; [destruct side; closed_calls|destruct side; vm_compute; reflexivity| |exists (output (probe side)); destruct side; vm_compute; easy].
  split; [intros g [E|[]]; injection E as <-; reflexivity|]. split; [|destruct side; vm_compute; reflexivity].
  intros g p r bs b i [E|[]]. injection E as <-. intros _ _ _ [<-|[<-|[]]]; [intros [<-|[<-|[<-|[<-|[<-|[]]]]]]; exact I|intros []].
Qed.

(** A folded [[flight]] adds an offset before the check. The rule
    for an unmodified pointer must not accept that instruction. *)
Example folded : let md := [IFunc ir_fn{ "export" "field"(P %"p") -> (RClass L) {
  @"entry": (Flight (TAtom "field") Add [FAddress (Tmp (TAtom "p")); FValue (Const 8)] (LowerOf (Tmp (TAtom "p"))));
    %"q" : A = (Check 0 8 Read 1) %"field";
    (Touch (TAtom "q")) => ret #7
} }] in valid md = Some true /\ compiles_to_amd64 md (output_lines (output md)) /\
  existsb fam_touch (items md) = false /\ all_in_family family md = false.
Proof. intro md. split; [vm_compute; reflexivity|]. split; [exists (output md); vm_compute; easy|vm_compute; easy]. Qed.
