(** The caller passes one argument more than any of its six targets
    expects. Each call must enter the generic adapter. The caller
    reads the result as a pointer, so it can see both the data word
    and the [[lower]] that the adapter wrote. *)

From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Nanofil Require IRNotation Validate.
From Backend Require SelectImport SelectFastExample.
From Backend Require Import Asm Plan Layout Regs Amd64Compiled Amd64Word Amd64Memory
  Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Amd64AuditCompiler SelectRep SelectRuntime.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Module Source.
Import IRNotation.
Definition caller := ir_fn{ "export" "caller"(P %"p") -> (RClass P) {
  @"entry": %"q" : F = CheckFunction %"p";
    rawcall %"r" : P = %"q"(P %"p", W #23) => ret %"r"
} }.
Definition program := [IFunc caller;
  IFunc ir_fn{ "local" "none"(P %"p") -> RVoid { @"entry": => ret void } };
  IFunc ir_fn{ "local" "small"(P %"p") -> (RClass W) { @"entry": => ret #37 } };
  IFunc ir_fn{ "local" "large"(P %"p") -> (RClass L) { @"entry": => ret #4294967315 } };
  IFunc ir_fn{ "local" "pointer"(P %"p") -> (RClass P) { @"entry": => ret %"p" } };
  IFunc ir_fn{ "local" "single"(P %"p") -> (RClass Single) { @"entry": => ret #2147483665 } };
  IFunc ir_fn{ "local" "double"(P %"p") -> (RClass Double) { @"entry": => ret #6442450961 } }].
End Source.
Import Source.

Example dynamic_parameter : SelectImport.needs_dynamic program = true /\
  SelectImport.needs_dynamic SelectFastExample.program = false.
Proof. vm_compute. now split. Qed.

Definition code := Eval vm_compute in match force_pieces (module_code_allocated program) with
  | Some os => output_lines os | None => [] end.
Example compiled : Validate.valid program = Some true /\
  exists os, force_pieces (module_code_allocated program) = Some os /\ code = output_lines os.
Proof. split; [vm_compute; reflexivity|eexists; vm_compute; now split]. Qed.

Definition index_of x := Z.to_nat ((x-4096)/256).
Definition rt := mkLinkage (fun name => option_map sample_address (label_pc code name)) (fun _ _ => None) no_stops.
Definition link : addresses rt code.
Proof.
  refine (Build_addresses rt code sample_address (fun x =>
    if Nat.ltb (index_of x) (List.length code) && (sample_address (index_of x) =? x) then Some (index_of x) else None)
    _ _ (fun _ => None) _ _).
  - intros pc Bound. vm_compute in Bound. change (0 <= 4096 + 256 * Z.of_nat pc < 18446744073709551616). lia.
  - intros x pc. split.
    + destruct (_ && _) eqn:Test; [|discriminate]. rewrite andb_true_iff,Nat.ltb_lt,Z.eqb_eq in Test.
      intro Eq. injection Eq as E. now subst pc.
    + intros [Bound <-]. unfold index_of. rewrite sample_inverse,Z.eqb_refl. apply Nat.ltb_lt in Bound. now rewrite Bound.
  - discriminate.
  - intros name pc At. cbn [rt symbol_address]. now rewrite At.
Defined.

Fixpoint run fuel pc u target seen := match fuel with
  | O => None
  | S n => let hit := seen || Nat.eqb pc target in match nth_error code pc with
    | Some (Label (LSym _)) => run n (S pc) u target hit
    | Some line => match file_step link (fun _ => false) pc line u with
      | Some (Go j,v) => run n j v target hit
      | Some (Halt (Procedure (Returned x)),v) =>
          Some (hit,x,stack v,get_reg S64 RBX v,get_reg S64 RDX v,get_reg S64 RCX v)
      | _ => None end
    | None => None end end.

Definition invoke name result :=
  match Abi.signature result [P], Abi.signature (RClass P) [P], label_pc code (".L" ++ name ++ "..generic") with
  | Some tag, Some outer, Some adapter =>
    match label_pc code (impl_symbol tag name),label_pc code (impl_symbol outer "caller"),
          symbol_address rt (function_object_symbol name) with
    | Some fast, Some start, Some header =>
      let b := header + 16 in
      let image := write_at S64 (write_at S64 (write_at S64 (write_at S64 (write_at S64
        (write_at S64 (write_at S64 (fun _ => 0) 128 262144) 262472 10000) header b) (b-8) (b+131*2^48))
        b (sample_address fast)) (b+8) (sample_address adapter)) (b+16) tag in
      let input := mkMachine (fun r => match r with RSP => 262472 | RDI => 128 | RBX => 77
        | RDX | RCX => b | _ => 0 end) (fun _ => false) image (fun _ => true) in
      run 200 start input adapter false
    | _,_,_ => None end
  | _,_,_ => None end.

Example returns :
  invoke "none" RVoid = Some (true,10000,262480,77,0,0) /\
  invoke "small" (RClass W) = Some (true,10000,262480,77,37,0) /\
  invoke "large" (RClass L) = Some (true,10000,262480,77,4294967315,0) /\
  invoke "pointer" (RClass P) = Some (true,10000,262480,77,139280,139280).
Proof. vm_compute. now repeat split. Qed.

(** Both results set bit 31. The single reaches the caller without sign
    extension, while the double retains bit 32 as well. *)
Example floating_returns :
  invoke "single" (RClass Single) = Some (true,10000,262480,77,2147483665,0) /\
  invoke "double" (RClass Double) = Some (true,10000,262480,77,6442450961,0).
Proof. vm_compute. now split. Qed.

(** Both integer classes select the same fast entry. We set the high
    half of RDX before entry to check that the 32-bit return clears it.
    The 64-bit body sets bit 32, which the 32-bit caller discards. *)
Definition fast_result name caller_class :=
  match Abi.signature (RClass caller_class) [P] with
  | Some tag => match label_pc code (impl_symbol tag name) with
    | Some pc =>
      let image := write_at S64 (write_at S64 (fun _ => 0) 128 262144) 262472 10000 in
      let input := mkMachine (fun r => match r with RSP => 262472 | RDI => 128 | RDX => 2^48 | _ => 0 end)
        (fun _ => false) image (fun _ => true) in
      match run 100 pc input pc false with
      | Some (true,10000,262480,_,x,_) => Some (x,SelectImport.observed (CResult (TAtom "r") caller_class) (Ret (WInt x)))
      | _ => None end
    | None => None end
  | None => None end.

Example integer_returns :
  SelectImport.compatible_result (RClass W) (RClass L) /\
  SelectImport.compatible_result (RClass L) (RClass W) /\
  fast_result "small" L = Some (37, Ret (WInt 37)) /\
  fast_result "large" W = Some (4294967315, Ret (WInt 19)).
Proof. vm_compute. intuition. Qed.
