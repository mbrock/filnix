(** These examples compare a signed byte in an object with the low
    byte of an integer argument. We locate the [[cas|compare-and-exchange]]
    in an allocated function, run the emitted lines and compare the
    old value and the surrounding bytes with the IR execution. *)

From Stdlib Require Import String ZArith List Bool.
From Nanofil Require Import Term Syntax Maps Values Memory.
From Nanofil Require Semantics Validate IRNotation.
From Backend Require Import Asm Plan PlanTerm Layout Abi EmitInst Emit Regs
  Amd64Word Amd64Memory Amd64Machine Amd64Checks Amd64Access Amd64AccessExamples Amd64Flow
  Amd64IR Amd64AllocatedExamples.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Module ExchangeIR.
Import IRNotation.

Definition exchange_byte :=
  ir_fn{ "export" "exchange_byte"(P %"p", L %"x") -> (RClass L) {
    @"entry":
      %"q" : A = (Check 0 1 Write 1) %"p";
      %"y" : L = (RawCas (CasNarrow Sb) 0) %"q", %"x", #273
      => ret %"y"
  } }.

End ExchangeIR.
Import ExchangeIR.

Definition byte_exchange :=
  EPlain 0 (PInst (FFused (Check 0 1 Write 1)
    (ACas (TAtom "y") L (CasNarrow Sb) 0 (AtValue (Tmp (TAtom "p")))
      (Tmp (TAtom "x")) (Const 273)))).

Definition exchange_context :=
  let slots := nm_of_list [(key_term (KLower (KTmp (TAtom "p"))),24)] in
  let cx := mkCtx "exchange_byte" slots nm_empty 48 40 nm_empty in
  let homes := nm_of_list [(TAtom "p",HR10); (TAtom "x",HR11); (TAtom "y",HR10)] in
  mkRCtx cx homes nm_empty [] false (module_symbols [IFunc exchange_byte]).

Definition exchange_lines := reinst_lines exchange_context (TAtom "entry") byte_exchange.

(** The allocator reuses the register of the incoming address
    for the result once the exchange has consumed the pointer. *)
Example exchange_code :
  Validate.valid [IFunc exchange_byte] = Some true /\
  block_choices exchange_byte = [[byte_exchange]] /\
  exists pre post,
    allocated_function exchange_byte =
      Some (pre ++ [label (block_label (rc_cx exchange_context) (TAtom "entry"))] ++
            exchange_lines ++ post).
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  set (code := match allocated_function exchange_byte with Some ls => ls | _ => [] end).
  exists (firstn 14 code), (skipn (15 + List.length exchange_lines) code).
  vm_compute. reflexivity.
Qed.

Definition exchange_input x bits :=
  let s := set_reg S64 R10 8200 (set_reg S64 R11 x (access_state 8200 bits)) in
  set_bytes (write_at S8 (bytes s) 8200 128) s.

Definition exchange_ir ge cfg x :=
  let m := store_bytes input_memory 8200 1 128 in
  let e := [(TAtom "p",WPtr (mkPtr 8200 (Obj (global_id 8192)))); (TAtom "x",WInt x)] in
  match fn_blocks exchange_byte with
  | [b] => observe_steps ge (at_code cfg (b_label b) (b_insts b) (b_jump b) e m) 2
  | _ => None
  end.

(** The low byte of 384 matches 128. The exchange stores the low
    byte of 273 and returns minus 128 at the 64-bit class. The
    adjacent byte retains its value of 34. *)
Example exchange_hit ge cfg hs :
  let native := observe_native hs exchange_lines (exchange_input 384 0) in
  exchange_ir ge cfg 384 = native /\
  native = Some (Some (WInt (2 ^ 64 - 128)),34 * 256 + 17).
Proof. vm_compute. split; reflexivity. Qed.

(** The expected byte now differs by one. The result is the same
    signed integer, and the original byte stays in the object. *)
Example exchange_miss ge cfg hs :
  let native := observe_native hs exchange_lines (exchange_input 127 0) in
  exchange_ir ge cfg 127 = native /\
  native = Some (Some (WInt (2 ^ 64 - 128)),34 * 256 + 128).
Proof. vm_compute. split; reflexivity. Qed.

(** Even a comparison that would miss needs write permission.
    A read-only object takes the failure branch before the
    register holding the pointer can be reused. *)
Example exchange_denied hs :
  match run_flow no_helpers hs exchange_lines (exchange_input 127 2) with
  | Some (Some dst,t,[]) =>
      dst = failure_label_aligned (rc_cx exchange_context) 1 Write 1 /\
      read_at S64 (bytes t) 8200 = 34 * 256 + 128 /\ get_reg S64 R10 t = 8200
  | _ => False
  end.
Proof. vm_compute. repeat split. Qed.

(** A different allocation puts both the expected value and the
    result in frame slots. A successful 32-bit comparison can leave
    the high half of the accumulator alone. The following move
    clears that half before the spill. *)
Example exchange_spilled_word hs :
  let rc := mkRCtx access_frame nm_empty nm_empty [] false (module_symbols []) in
  let code := rraw_cas rc (CasNarrow Uw) L (TAtom "d") (Tmp (TAtom "p")) (Const 42) in
  let old := 34 * 256 + 17 in
  let s := set_reg S64 RAX 8200 (access_state (2 ^ 32 + old) 0) in
  match run_flow no_helpers hs code s with
  | Some (None,t,[]) =>
      flags t ZF = true /\ read_at S64 (bytes t) 4080 = old /\ read_at S64 (bytes t) 8200 = 42
  | _ => False
  end.
Proof. vm_compute. repeat split. Qed.

(** The machine rejects an unmapped target, a source of the wrong
    width and a register destination with a lock prefix. *)
Example exchange_bad_operands h :
  let s := access_state 8200 0 in
  flow_step no_helpers h (ins "lock cmpxchg" "b" [reg "cl"; mem 0 "rdx"]) s = None /\
  flow_step no_helpers h (ins "lock cmpxchg" "b" [reg "cx"; mem (-8) "rbp"]) s = None /\
  flow_step no_helpers h (ins "lock cmpxchg" "l" [reg "ecx"; reg "edx"]) s = None.
Proof. vm_compute. repeat split. Qed.

(** ## A fused address calculation

    Adding eight to the incoming pointer reaches the last word
    of the object. The selector combines that addition with the
    check and the exchange. The replacement needs an immediate
    wider than 32 bits. *)

Module IndexedExchange.
Import IRNotation.

Definition exchange_last :=
  ir_fn{ "export" "exchange_last"(P %"p") -> (RClass L) {
    @"entry":
      %"v" = %"p" +p #8;
      %"r" : A = (Check 0 8 Write 8) %"v";
      %"y" : L = (RawCas CasL 0) %"r", #8721, #4294967297
      => ret %"y"
  } }.

End IndexedExchange.
Import IndexedExchange.

Local Definition last_choice :=
  EFlightFused 0 1 (TAtom "v") Add [FAddress (Tmp (TAtom "p")); FValue (Const 8)]
    (LowerOf (Tmp (TAtom "p"))) (mkKind 8 true 8)
    (ACas (TAtom "y") L CasL 0 (AtValue (Tmp (TAtom "v"))) (Const 8721) (Const 4294967297)).

Local Definition last_context :=
  let slots := nm_of_list [(key_term (KLower (KTmp (TAtom "p"))),40)] in
  let cx := mkCtx "exchange_last" slots nm_empty 64 56 nm_empty in
  let homes := nm_of_list [(TAtom "p",HR10); (TAtom "y",HR10)] in
  mkRCtx cx homes nm_empty [] false (module_symbols [IFunc exchange_last]).

Local Definition last_lines := reinst_lines last_context (TAtom "entry") last_choice.

Example exchange_last_code :
  Validate.valid [IFunc exchange_last] = Some true /\
  block_choices exchange_last = [[last_choice]] /\
  exists pre post,
    allocated_function exchange_last =
      Some (pre ++ [label (block_label (rc_cx last_context) (TAtom "entry"))] ++
            last_lines ++ post).
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  set (code := match allocated_function exchange_last with Some ls => ls | _ => [] end).
  exists (firstn 13 code), (skipn (14 + List.length last_lines) code).
  vm_compute. reflexivity.
Qed.

Example exchange_last_result ge cfg hs :
  let native := observe_native hs last_lines indexed_input in
  observe_ir ge cfg exchange_last [(TAtom "p",WPtr (mkPtr 8192 (Obj (global_id 8192))))] = native /\
  native = Some (Some (WInt (34 * 256 + 17)),2 ^ 32 + 1).
Proof. vm_compute. split; reflexivity. Qed.
