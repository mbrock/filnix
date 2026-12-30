(** The compiler emits no instruction between two branch targets in
    the optimized program from single-exec/00041.c. A jump to either
    label must reach the same instruction. We check that the file has
    a layout in which the two symbols have the same address. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Syntax IRNotation.
From Backend Require Import Asm Amd64File Amd64Flow Amd64ProcedureLoop Amd64Compiled
  Amd64AuditCompiler SelectDriver SelectFamilies Gimso SelectRuntime.
From Backend Require SharedLayout.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition source := [IFunc ir_fn{ "export" "main"() -> (RClass W) {
  @"start": => goto "L4";
  @"L4" [%"pr.4" : W = phi ("start" => #0, "L28" => %"v33", "L11" => %"pr.4");
          %"pr.1" : W = phi ("start" => #2, "L28" => %"v27", "L11" => %"v27")]:
    %"v8" : W = (Cmp Slt W) %"pr.1", #5000 => br %"v8" ? "L9" : "L6";
  @"L9" [%"pr.6" : W = phi ("L19" => %"pr.5", "L4" => #1);
          %"pr.2" : W = phi ("L19" => %"v25", "L4" => #2)]:
    %"v14" : W = Mul %"pr.2", %"pr.2";
    %"v16" : W = (Cmp Sle W) %"v14", %"pr.1" => br %"v16" ? "L10" : "L11";
  @"L10": %"v22" : W = Rem %"pr.1", %"pr.2";
    %"v23" : W = (Cmp Eq W) %"v22", #0 => br %"v23" ? "L19" : "L18";
  @"L18": => goto "L19";
  @"L19" [%"pr.5" : W = phi ("L18" => %"pr.6", "L10" => #0)]:
    %"v25" : W = Add %"pr.2", #1 => goto poll "L9";
  @"L11": %"v27" : W = Add %"pr.1", #1 => br %"pr.6" ? "L28" : poll "L4";
  @"L28": %"v33" : W = Add %"pr.4", #1 => goto poll "L4";
  @"L6": %"v38" : W = (Cmp Ne W) %"pr.4", #669 => br %"v38" ? "L34" : "L36";
  @"L34": => ret #1;
  @"L36": => ret #0
} }].

Definition listing := Eval vm_compute in match force_pieces (Regs.module_code_allocated source) with
  | Some os => output_lines os | None => [] end.

Example accepted : validated source /\ covered family source /\ compiles_to_amd64 source listing.
Proof.
  split; [vm_compute; reflexivity|]. split.
  - split; [intros f [E|[]]; injection E as <-; reflexivity|]. split; [|vm_compute; reflexivity].
    intros f p r bs b i [E|[]] _ _ _ Block Inst. injection E as <-.
    repeat destruct Block as [<-|Block]; try contradiction;
      repeat destruct Inst as [<-|Inst]; try contradiction; exact I.
  - eexists. split; [vm_compute; reflexivity|]. split; vm_compute; reflexivity.
Qed.

Example targets : label_pc listing ".Lmain.L18" = Some 60%nat /\ label_pc listing ".Lmain.L19" = Some 61%nat /\
  nth_error listing 59 = Some (Label (LSym ".Lmain.L18")) /\ nth_error listing 60 = Some (Label (LSym ".Lmain.L19")).
Proof. vm_compute. repeat split. Qed.

Definition rows := Eval vm_compute in SharedLayout.sample_rows sample_address listing O None.
Definition runtime := SharedLayout.runtime listing rows.
Definition layout := SharedLayout.layout listing rows ltac:(vm_compute; reflexivity).

Example shared : assembled layout /\ symbol_address runtime ".Lmain.L18" = Some (sample_address 60) /\
  symbol_address runtime ".Lmain.L19" = Some (sample_address 60).
Proof. split; [apply SharedLayout.zero_width|vm_compute; split; reflexivity]. Qed.
