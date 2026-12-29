(** A checked byte store followed by a signed load can run out
    of registers. We keep several arguments live across both
    accesses and follow the spills in the emitted instructions. *)

From Stdlib Require Import String ZArith List Bool.
From Nanofil Require Import Term Syntax Maps Values Memory.
From Nanofil Require Semantics Validate IRNotation.
From Backend Require Import Asm Plan PlanTerm Layout Abi EmitInst Emit Regs
  Amd64Word Amd64Memory Amd64Machine Amd64Access Amd64AccessExamples Amd64Flow
  Amd64IR Amd64AllocatedExamples Amd64Survives.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** The additions keep seven arguments live for the allocator.
    Their results are deliberately unused, so the function can
    return the loaded byte on its own. *)
Module SpillIR.
Import IRNotation.

Definition spill_test :=
  ir_fn{ "export" "spill_test"(L %"a", L %"b", L %"c", L %"d", L %"e", L %"f", L %"g",
                              P %"p", W %"x") -> (RClass L) {
    @"entry":
      %"q" : A = (Check 0 8 Write 8) %"p";
      store Wb [%"q" + 0] <- %"x";
      %"r" : A = (Check 0 1 Read 1) %"p";
      %"y" : L = (RawLoad (LdNarrow Sb) 0) %"r";
      %"ab" : L = Add %"a", %"b";
      %"bc" : L = Add %"b", %"c";
      %"cd" : L = Add %"c", %"d";
      %"de" : L = Add %"d", %"e";
      %"ef" : L = Add %"e", %"f";
      %"fg" : L = Add %"f", %"g";
      %"ga" : L = Add %"g", %"a"
      => ret %"y"
  } }.

End SpillIR.
Import SpillIR.

Definition spill_context f :=
  let sy := module_symbols [IFunc f] in
  match lower_function sy f with
  | None => None
  | Some plan =>
      let '(tm,cm,ns,_) := number_func_blocks (fn_blocks f)
        (number_params (body_params f) (nm_empty, ZMap.empty class, [], O)) in
      let ebs := allocated_blocks plan in
      let bm := number_eblocks_labels ebs O nm_empty in
      let params := names_to_tids tm (map snd (body_params f)) in
      let rbs := eblocks_to_r_acc tm bm O ebs [] in
      match allocate_regs cm (nm_find FrameSlots.va_snapshot tm) params rbs with
      | Some rm => Some (build_rctx (entry_plan f plan) (rev' ns) cm rm)
      | None => None
      end
  end.

(** The address and its lower occupy separate slots. The store
    consumes the last use of x, so the load can reuse its slot
    for y. We check that the lines with these homes occur just
    after the entry label in the compiled function. *)
Example spill_code :
  Validate.valid [IFunc spill_test] = Some true /\
  match spill_context spill_test, allocated_function spill_test with
  | Some rc, Some lines =>
      let entry := TAtom "entry" in
      map (fun n => key_pm_loc rc (KTmp (TAtom n))) ["p";"x";"y"] =
        [Some (PmSlot 24); Some (PmSlot 8); Some (PmSlot 8)] /\
      slot (rc_cx rc) (KLower (KTmp (TAtom "p"))) = Some 88 /\
      firstn 31 (skipn 29 lines) =
        [label (block_label (rc_cx rc) entry)] ++
        reinst_lines rc entry store_choice ++ reinst_lines rc entry load_choice
  | _, _ => False
  end.
Proof. vm_compute. repeat split. Qed.

(** ## Executing the argument moves and the two accesses

    Execution starts after the prologue saves the thread pointer.
    The first four integers arrive in registers. The remaining
    arguments arrive on the stack above the frame pointer. *)

Definition spill_arguments :=
  let b := bytes (access_state 0 0) in
  let b := write_at S64 b (4096 + 16) 5 in
  let b := write_at S64 b (4096 + 24) 6 in
  let b := write_at S64 b (4096 + 32) 7 in
  let b := write_at S64 b (4096 + 40) 8200 in
  let b := write_at S64 b (4096 + 48) 8192 in
  let b := write_at S64 b (4096 + 56) byte_argument in
  mkMachine (fun r => match r with
                     | RBP => 4096 | RDX => 1 | RCX => 2 | R8 => 3 | R9 => 4 | _ => 0
                     end)
    (fun _ => true) b
    (fun x => ((3984 <=? x) && (x <? 4160)) || ((8176 <=? x) && (x <? 8208))).

Definition observe_spill hs count :=
  match allocated_function spill_test with
  | Some ls =>
      match run_flow no_helpers hs (firstn count (skipn 16 ls)) spill_arguments with
      | Some (None,t,[]) =>
          Some (map (fun r => get_reg S64 r t) [R10;R11;RBX;R12;R13;R14;R15],
                read_at S64 (bytes t) 4088, read_at S64 (bytes t) 8200)
      | _ => None
      end
  | _ => None
  end.

Definition spill_ir ge cfg :=
  observe_ir ge cfg spill_test
    [(TAtom "a",WInt 1); (TAtom "b",WInt 2); (TAtom "c",WInt 3); (TAtom "d",WInt 4);
     (TAtom "e",WInt 5); (TAtom "f",WInt 6); (TAtom "g",WInt 7);
     (TAtom "p",WPtr (mkPtr 8200 (Obj (global_id 8192)))); (TAtom "x",WInt byte_argument)].

(** We inspect the stack slot and the object after the argument
    moves, after the store and after the load. The seven live
    registers retain their original contents throughout. *)
Example spill_result ge cfg hs :
  let held := [1;2;3;4;5;6;7] in
  let word := 34 * 256 + 128 in
  let signed := 2 ^ 64 - 128 in
  observe_spill hs 14 = Some (held, byte_argument, 34 * 256 + 17) /\
  observe_spill hs 31 = Some (held, byte_argument, word) /\
  observe_spill hs 44 = Some (held, signed, word) /\
  spill_ir ge cfg = Some (Some (WInt signed), word).
Proof. vm_compute. repeat split. Qed.
