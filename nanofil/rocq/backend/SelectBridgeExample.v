(** A caller passes five words to one local function and six to
    another. Both calls use the fast address in a function object.
    The first shim must leave RAX alone. The second must overwrite it. *)
From Stdlib Require Import List String ZArith Lia Bool.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Nanofil Require IRNotation.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Amd64Compiled Amd64AuditCompiler
  Amd64Survives Amd64LoopGuard Located Gimso SelectRep SelectRuntime SelectDriver SelectHomes
  SelectBridge SelectRouting.
From Backend Require SelectFloatLink SelectFastCall.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Module Body.
Import IRNotation.
Definition first := ir_fn{ "export" "outer"(P %"p") -> (RClass L) {
  @"start": %"one" : F = CheckFunction %"p";
    rawcall %"x" : L = %"one"(L #1, W #2, L #3, W #4, L #55) => ret %"x"
} }.
Definition second := ir_fn{ "export" "outer"(P %"q") -> (RClass L) {
  @"start": %"two" : F = CheckFunction %"q";
    rawcall %"y" : L = %"two"(L #1, W #2, L #3, W #4, L #55, L #66) => ret %"y"
} }.
Definition five := ir_fn{ "local" "five"(L %"a", W %"b", L %"c", W %"d", L %"e") -> (RClass L) {
  @"start": => ret %"e"
} }.
Definition six := ir_fn{ "local" "six"(L %"a", W %"b", L %"c", W %"d", L %"e", L %"f") -> (RClass L) {
  @"start": => ret %"f"
} }.
End Body.
Import Body.
Definition caller (both : bool) := if both then second else first.
Definition target (both : bool) := if both then six else five.
Definition md both := [IFunc (caller both);IFunc (target both)].
Definition compile both := match force_pieces (module_code_allocated (md both)) with
  | Some os => os | None => [] end.
Definition short := Eval vm_compute in compile false.
Definition long := Eval vm_compute in compile true.
Definition assembly (both : bool) := if both then long else short.
Definition lines both := output_lines (assembly both).
Example compiled both : validated (md both) /\ compiles_to_amd64 (md both) (lines both).
Proof. destruct both; split; [vm_compute; reflexivity|exists long; vm_compute; easy|vm_compute; reflexivity|exists short; vm_compute; easy]. Qed.

Definition link b := mkLinkage (fun s => option_map sample_address (label_pc (lines b) s))
  (fun _ _ => None) no_stops.
Definition here b : addresses (link b) (lines b).
Proof.
  pose (index := SelectFloatLink.index_of).
  refine (Build_addresses (link b) (lines b) sample_address (fun x => if (Nat.ltb (index x) (List.length (lines b)) &&
    (sample_address (index x) =? x)) then Some (index x) else None) _ _ (fun _ => None) _ _).
  - intros pc Bound. change (0 <= sample_address pc < 18446744073709551616).
    unfold sample_address. destruct b; vm_compute in Bound; lia.
  - intros x pc. split.
    + destruct (_ && _) eqn:Test; [|discriminate]. rewrite andb_true_iff,Nat.ltb_lt,Z.eqb_eq in Test.
      intro Eq. injection Eq as E. now subst pc.
    + intros [Bound <-]. unfold index,SelectFloatLink.index_of. rewrite sample_inverse,Z.eqb_refl.
      apply Nat.ltb_lt in Bound. now rewrite Bound.
  - discriminate.
  - intros name pc At. cbn [link symbol_address]. now rewrite At.
Defined.

Definition call_pc (b : bool) := if b then 50%nat else 48%nat.
Definition public (b : bool) := if b then 210%nat else 203%nat.
Definition body (b : bool) := if b then 213%nat else 205%nat.
Definition symbol (b : bool) := if b then "six" else "five".
Definition before b := mkMachine (fun r => match r with RSP => 65536 | RDI => 1024 | RSI => 2048
  | RDX => 1 | RCX => 2 | R8 => 3 | R9 => 4 | RAX => 777 | _ => 0 end) (fun _ => false)
  (write_at S64 (fun x => match x with 65536 => 55 | 65544 => 66 | _ => 0 end) 2048 (sample_address (public b)))
  (fun _ => true).
Definition arrival b := push_address (before b) (sample_address (S (call_pc b))).
Definition empty := mkMem (fun _ => 0) [] (fun _ => CNone) (fun _ => None).
Definition outer b := mkFunctionCall "outer" (caller b) [] empty (set_reg S64 RSP 65672 (before b)).
Definition entry b := mkLConfig (mkLFrame (target b) (fun _ => CWord (WInt 0)) [] None
  (Enter (TAtom "start") None)) [] empty (-1).
Definition path b expected :=
  nth_error (lines b) (call_pc b) = Some SelectFastCall.indirect_line /\
  label_pc (lines b) (impl_symbol (if b then 23561750 else 2141967) (symbol b)) = Some (public b) /\
  label_pc (lines b) (private_label (symbol b)) = Some (body b) /\
  (forall h, file_step (here b) h (call_pc b) SelectFastCall.indirect_line (before b) = Some (Go (public b),arrival b)) /\
  run_by (FileRun (here b) (fun _ _ _ => false)) (OutsideStep:=OpenIR.E_safe) FileCall.owned
    (fun _ _ _ _ _ => False) (mkGenv (md b) [] (fun _ _ => None)) (layout_of (md b)) (cuts (assembly b) (md b))
    (fun _ _ j v => j = body b /\ get_reg S64 RSI v = 55 /\ get_reg S64 RAX v = expected)
    (outer b) false (entry b) (public b) (arrival b).

Lemma checked b : path b (if b then 66 else 777).
Proof.
  unfold path. do 3 (split; [destruct b; vm_compute; reflexivity|]).
  split.
  { intro h. assert (Decode : file_decode (lines b) SelectFastCall.indirect_line =
      Some (Extra (Indirect (mkAddress RSI 0)))) by reflexivity.
    rewrite (extra_decoded _ _ _ _ _ _ Decode). cbn [extra_step].
    assert (Resolve : line_at (here b) (read_at S64 (bytes (before b)) 2048) = Some (public b))
      by (destruct b; vm_compute; reflexivity).
    change (effective_address (mkAddress RSI 0) (before b)) with 2048. rewrite Resolve.
    unfold enter_local. assert (Bound : Nat.ltb (S (call_pc b)) (List.length (lines b)) = true)
      by (destruct b; vm_compute; reflexivity).
    now rewrite Bound. }
  eapply SelectBridge.execute with (last:=body b) (n:=stack_words (target b)) (name:=private_label (symbol b)).
  - intros d [->|[-> _]]; destruct b; vm_compute; repeat split; discriminate.
  - intros [|[|[|[|k]]]] x At; destruct b; vm_compute in At; try discriminate; injection At as <-; vm_compute; reflexivity.
  - destruct b; vm_compute; reflexivity.
  - intros j Range. destruct b; cbn [public body] in Range.
    + assert (j = 211%nat \/ j = 212%nat) by lia. destruct H as [->| ->]; vm_compute; reflexivity.
    + replace j with 204%nat by lia. vm_compute. reflexivity.
  - destruct b; vm_compute; reflexivity.
  - destruct b; vm_compute; repeat split.
Qed.

(** This checks the machine path only. The family does not yet accept
    the site. The shim reads the fifth word and preserves RAX. *)
Example one_word : stack_words five = 1 /\ path false 777.
Proof. split; [reflexivity|exact (checked false)]. Qed.

(** This checks the machine path only. The family does not yet accept
    the site. The shim replaces RAX with the sixth word. *)
Example two_words : stack_words six = 2 /\ path true 66.
Proof. split; [reflexivity|exact (checked true)]. Qed.
