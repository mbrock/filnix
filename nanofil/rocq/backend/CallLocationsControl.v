(** A poll edge anywhere in the module tells the compiler that the
    input already contains checks. The caller keeps both source marks
    after its call even though the poll belongs to another function. *)
From Stdlib Require Import List String ZArith Bool.
From Nanofil Require Import Term Syntax Transport IRNotation.
From Backend Require Import Compile Regs Amd64Compiled Amd64AuditCompiler Amd64Labels
  SelectDriver SelectFamilies SelectInvoke.
From Backend Require Nfb Promote Copy Pizlonate Checks CertifiedShared.
Import ListNotations.
Local Open Scope string_scope.

Definition marks := [Loc (TAtom "a.c") 4; Loc (TAtom "a.c") 5].
Definition caller tail := IFunc ir_fn{ "export" "caller"(P %"p") -> (RClass W) {
  @"start": code(Call (CResult (TAtom "r") W) (Global (TAtom "f")) [] :: tail)
    => ret %"r" } }.
Definition callee := IFunc ir_fn{ "local" "f"() -> (RClass W) { @"start": => ret #17 } }.
Definition loop := IFunc ir_fn{ "local" "spin"() -> RVoid {
  @"entry": => goto "loop"; @"loop": => goto poll "loop" } }.
Definition input extra := Nfb.enc_module (caller marks :: callee :: extra).
Definition checked t := match Promote.promote_module t with
  | Some p => match Copy.copy_module p with
    | Some c => match Pizlonate.pizlonate_module c with Some m => decode_module m | _ => None end
    | _ => None end
  | _ => None end.
Definition builds t := match compile_allocated t with
  | Pieces ps => match force_pieces ps with Some os => unique_labels (output_lines os) | _ => false end
  | _ => false end.
Example kept : checked (input [loop]) = Some [caller marks;callee;loop] /\
  builds (input [loop]) = true /\ existsb (fam_call_for true [caller marks;callee;loop])
    (items [caller marks;callee;loop]) = true.
Proof. vm_compute. repeat split. Qed.

Example dropped : checked (input []) = Some [caller [];callee] /\ builds (input []) = true /\
  existsb (fam_call_for true [caller [];callee]) (items [caller [];callee]) = true.
Proof. vm_compute. repeat split. Qed.

(** Keeping the poll in both inputs isolates the effect of the marks.
    The public checker must accept both and return the same code. *)
Example public : exists code,
  CertifiedShared.full Checks.CMReference (input [loop]) = Some code /\
  CertifiedShared.full Checks.CMReference (Nfb.enc_module [caller [];callee;loop]) = Some code.
Proof. vm_compute. eexists. split; reflexivity. Qed.
