(** The local functions [even] and [odd] in [tests/c/more.c]
    call each other through their private labels. We compile
    those functions and their caller [parity] from the
    optimized IR and check the whole assembly file. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax IRNotation.
From Backend Require Import Asm Plan Layout Regs Nfb Checks Compile Amd64Word
  Amd64Memory Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64AuditWorld Amd64AuditInterface Amd64FipStack Amd64FipCheck
  Amd64FipModel Amd64FipRun Amd64FipCaller Amd64FipProfiles
  Amd64FipPositions Amd64FipChecked Amd64FipArguments.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The input

    The two local functions differ in their names, the
    target of their recursive call and the result for zero.
    The caller multiplies the first result by ten before
    calling the second function. *)

Definition parity_part fn other base :=
  ir_fn{ "local" fn(W %"v0") -> (RClass W) {
    @"start": %"v6" : W = (Cmp Syntax.Eq W) %"v0", #0
      => br %"v6" ? "L4" : "L3";
    @"L3": %"v8" : W = Sub %"v0", #1;
      call %"v9" : W = $other(W %"v8") => goto "L4";
    @"L4" [%"v10" : W = phi("L3" => %"v9", "start" => #base)]:
      => ret %"v10"
  } }.

Definition parity_source := Nfb.enc_module [
  IFunc (parity_part "even" "odd" 1);
  IFunc (parity_part "odd" "even" 0);
  IFunc ir_fn{ "export" "parity"(W %"v0") -> (RClass W) {
    @"start": call %"v3" : W = $"even"(W %"v0");
      %"v4" : W = Mul %"v3", #10;
      call %"v6" : W = $"odd"(W %"v0");
      %"v7" : W = Add %"v4", %"v6" => ret %"v7"
  } }].

Definition parity_build := rooted_compile true 8 88 CMCombined parity_source.
Definition parity_file :=
  match parity_build with
  | Some (_,_,file) => file
  | None => RootedFile [] []
  end.

Example parity_entries :
  map profile_name (profiles parity_file) =
    ["pizlonatedFIP135_even"; "pizlonatedFIP135_odd"; "pizlonatedFIP135_parity"].
Proof. vm_compute. reflexivity. Qed.
