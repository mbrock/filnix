(** A byte comparison can return a negative number in a long register.
    We check the compiled [[cas]] in a complete function and repeat the
    check for a word whose address the caller has already tested. *)
From Stdlib Require Import List String ZArith Bool.
From Nanofil Require Import Term Syntax IRNotation.
From Backend Require Import Regs Gimso Amd64Compiled Amd64AuditCompiler SelectDriver SelectFamilies SelectCasForm.
From Backend Require Amd64CmpXchgExamples.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition narrow := [IFunc Amd64CmpXchgExamples.ExchangeIR.exchange_byte].

Definition checked := [IFunc ir_fn{ "export" "update"(P %"p", W %"x") -> (RClass W) {
  @"entry": %"first" : A = (Check 0 4 Write 4) %"p";
    (Touch (TAtom "first"));
    %"q" : A = (HalfCheck Lower 0 4 Write 4) %"first", %"p";
    %"v" : W = (RawCas (CasNarrow Uw) 0) %"q", #17, %"x" => ret %"v"
} }].

Definition output md := match force_pieces (module_code_allocated md) with Some os => os | None => [] end.

Example selected : existsb fam_cas (items narrow) = true /\ existsb fam_cas (items checked) = true.
Proof. vm_compute. easy. Qed.

Example signed_byte w : closed_safe w narrow (output_lines (output narrow)).
Proof.
  apply safe_all; [closed_calls|vm_compute; reflexivity| |exists (output narrow); vm_compute; easy].
  split; [intros g [E|[]]; injection E as <-; reflexivity|]. split; [|vm_compute; reflexivity].
  intros g p r bs b i [E|[]]. injection E as <-. intros _ _ _ [<-|[]] [<-|[<-|[]]]; exact I.
Qed.

Example word w : closed_safe w checked (output_lines (output checked)).
Proof.
  apply safe_all; [closed_calls|vm_compute; reflexivity| |exists (output checked); vm_compute; easy].
  split; [intros g [E|[]]; injection E as <-; reflexivity|]. split; [|vm_compute; reflexivity].
  intros g p r bs b i [E|[]]. injection E as <-. intros _ _ _ [<-|[]] [<-|[<-|[<-|[<-|[]]]]]; exact I.
Qed.

(** The function still needs five arguments after the [[poll]]. They
    occupy all five registers that the helper preserves, so the compiler
    saves the old integer on the stack. *)
Definition pressure := [IFunc ir_fn{ "export" "main"(P %"p", W %"a", W %"b", W %"c", W %"d", W %"e") -> (RClass W) {
  @"entry": %"q" : A = (Check 0 4 Write 4) %"p";
    %"v" : W = (RawCas (CasNarrow Sw) 0) %"q", #40, #41 => goto poll "use";
  @"use": %"aa" : W = Mul %"a", %"a"; %"bb" : W = Mul %"b", %"b";
    %"cc" : W = Mul %"c", %"c"; %"dd" : W = Mul %"d", %"d"; %"ee" : W = Mul %"e", %"e";
    %"ab" : W = Add %"aa", %"bb"; %"cd" : W = Add %"cc", %"dd";
    %"sum" : W = Add %"ab", %"cd"; %"all" : W = Add %"sum", %"ee";
    %"result" : W = Add %"all", %"v" => ret %"result"
} }].

Example spilled_word w :
  existsb (fun x => fam_cas x && writes_reg x (TAtom "p") && spilled x (TAtom "v")) (items pressure) = true /\
  closed_safe w pressure (output_lines (output pressure)).
Proof.
  split; [vm_compute; reflexivity|].
  apply safe_all; [closed_calls|vm_compute; reflexivity| |exists (output pressure); vm_compute; easy].
  split; [intros g [E|[]]; injection E as <-; reflexivity|]. split; [|vm_compute; reflexivity].
  intros g p r bs b i [E|[]]. injection E as <-. intros _ _ _ [<-|[<-|[]]] H;
    repeat (destruct H as [<-|H]; [exact I|]); contradiction.
Qed.

(** A pointer exchange must also update the [[shadow]]. The integer
    rule cannot justify that extra write. *)
Definition pointer := [IFunc ir_fn{ "export" "replace"(P %"p", P %"x", P %"y") -> (RClass P) {
  @"entry": %"q" : A = (Check 0 8 Write 8) %"p";
    %"v" : P = (RawCas CasP 0) %"q", %"x", %"y" => ret %"v"
} }].

Example separate : validated pointer /\ compiles_to_amd64 pointer (output_lines (output pointer)) /\
  existsb fam_cas (items pointer) = false.
Proof. split; [vm_compute; reflexivity|]. split; [exists (output pointer); vm_compute; easy|vm_compute; reflexivity]. Qed.
