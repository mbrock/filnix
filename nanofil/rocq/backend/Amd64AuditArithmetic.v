(** A register allocator can spill a word and later add
    it directly from the frame. The arithmetic instruction
    now needs the same permission to read eight bytes as
    an explicit load. A missing byte stops execution.

    We also check the integer instructions used to select
    branches and switch cases. Their results can affect
    a subsequent address or whether control reaches it. *)

From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Maps Syntax.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64AuditWorld Amd64AuditDecode
  Amd64AuditDecodeProof Amd64AuditEffect Amd64AuditABIRun.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Arithmetic with a spilled word

    The procedure runner reads the old destination and
    the word at the effective address. The result replaces
    the destination and all of memory stays unchanged. *)

(** A spilled operand contributes the same read as a
    separate load at its width. This is true on a fault,
    before there is a result to inspect. *)
Theorem read_operation_step rt h l s z op addr dst :
  audit_decode l = Some (Ordinary (IReadOp z op addr dst)) ->
  touches (Ordinary (IReadOp z op addr dst)) = Operand addr (operand_size z) Read /\
  procedure_step rt h l s =
    let p := effective_address addr s in
    if accessible z p s then
      let result := read_result op z (get_reg z dst s) (read_at z (bytes s) p) in
      Some (Continue None, set_flags h (snd result) (set_reg z dst (fst result) s))
    else None.
Proof.
  intro Decode. split; [reflexivity|]. rewrite (audit_decode_sound rt h _ _ s Decode).
  cbn [audit_step step]. destruct (accessible _ _ _); reflexivity.
Qed.

Theorem spilled_arithmetic rt h l s subtract addr dst :
  audit_decode l = Some (Ordinary (IReadArithmetic subtract addr dst)) ->
  procedure_step rt h l s =
    let p := effective_address addr s in
    if accessible S64 p s then
      let x := get_reg S64 dst s in
      let y := read_at S64 (bytes s) p in
      let op := if subtract then BSub else BAdd in
      Some (Continue None, set_flags h (binary_flags op S64 x y)
        (set_reg S64 dst (binary_value op S64 x y) s))
    else None.
Proof.
  intro Decode. rewrite (audit_decode_sound rt h _ _ s Decode).
  cbn [audit_step step IReadArithmetic]. destruct (accessible _ _ _); destruct subtract; reflexivity.
Qed.

Theorem spilled_frame rt h l s t act subtract addr dst :
  audit_decode l = Some (Ordinary (IReadArithmetic subtract addr dst)) ->
  procedure_step rt h l s = Some (act,t) ->
  accessible S64 (effective_address addr s) s = true /\
  act = Continue None /\ bytes t = bytes s /\ mapped t = mapped s /\ x87 t = x87 s /\
  forall r, r <> dst -> regs t r = regs s r.
Proof.
  intro Decode. rewrite (spilled_arithmetic rt h _ _ _ _ _ Decode).
  cbv zeta. destruct (accessible _ _ _) eqn:Ok; [|discriminate].
  intro Step. injection Step as <- <-. repeat split.
  intros r Different. rewrite regs_set_flags, regs_set_reg_other by assumption. reflexivity.
Qed.

Example spilled_lines :
  audit_decode (ins "add" "q" [mem (-8) "rbp";reg "rbx"]) =
    Some (Ordinary (IReadArithmetic false (mkAddress RBP (-8)) RBX)) /\
  audit_decode (ins "sub" "q" [mem (-8) "rbp";reg "rbx"]) =
    Some (Ordinary (IReadArithmetic true (mkAddress RBP (-8)) RBX)) /\
  (forall subtract a d,
    touches (Ordinary (IReadArithmetic subtract a d)) = Operand a 8 Read).
Proof. vm_compute. repeat split. Qed.

(** ## Comparisons that read memory

    The condition codes record the difference in operand
    order. The register keeps every bit, even when the
    comparison only looks at its low half. *)

Theorem comparison_step rt h l s z a r :
  audit_decode l = Some (CompareMemory (RegisterLeft z r) a) ->
  procedure_step rt h l s =
    let p := effective_address a s in
    if accessible z p s then
      Some (Continue None, set_flags h
        (binary_flags BCmp z (get_reg z r s) (read_at z (bytes s) p)) s)
    else None.
Proof.
  intro Decode. now rewrite (audit_decode_sound rt h _ _ s Decode).
Qed.

Theorem comparison_frame rt h l s a side act t :
  audit_decode l = Some (CompareMemory side a) ->
  procedure_step rt h l s = Some (act,t) ->
  accessible (compare_size side) (effective_address a s) s = true /\
  act = Continue None /\ regs t = regs s /\ bytes t = bytes s /\
  mapped t = mapped s /\ x87 t = x87 s.
Proof.
  intro Decode. rewrite (audit_decode_sound rt h _ _ s Decode).
  cbn [audit_step]. destruct (accessible _ _ _); [|discriminate].
  intro Step. injection Step as <- <-. repeat split.
Qed.

Example comparison_lines :
  audit_decode (ins "cmp" "l" [mem (-8) "rbp";reg "ebx"]) =
    Some (CompareMemory (RegisterLeft S32 RBX) (mkAddress RBP (-8))) /\
  audit_decode (ins "cmp" "q" [mem (-16) "rcx";reg "rax"]) =
    Some (CompareMemory (RegisterLeft S64 RAX) (mkAddress RCX (-16))) /\
  audit_decode (ins "cmp" "q" [mem (-8) "rbp";reg "ebx"]) = None /\
  audit_decode (ins "cmp" "l" [mem (-8) "rbp";reg "rbx"]) = None /\
  (forall z a r, touches (CompareMemory (RegisterLeft z r) a) =
    Operand a (operand_size z) Read).
Proof. vm_compute. repeat split. Qed.

(** The register contains seven in its low half, and
    memory contains eight. Only four bytes are mapped.
    The narrow comparison takes the unsigned below branch.
    A wide comparison at the same address faults. *)
Local Definition four_bytes :=
  mkMachine (fun r => match r with RBP => 256 | _ => 4294967303 end)
    (fun _ => false) (fun p => if p =? 248 then 8 else 0)
    (fun p => (248 <=? p) && (p <? 252)).

Example comparison_direction rt h :
  match procedure_step rt h (ins "cmp" "l" [mem (-8) "rbp";reg "ebx"]) four_bytes with
  | Some (Continue None,t) =>
      condition_holds CondB (flags t) = true /\ get_reg S64 RBX t = 4294967303
  | _ => False
  end /\
  procedure_step rt h (ins "cmp" "q" [mem (-8) "rbp";reg "rbx"]) four_bytes = None.
Proof. repeat split. Qed.

(** A buffered caller tests the status byte before reading the result.
    The next byte may be nonzero or unmapped. Neither case changes
    the comparison, but the status byte itself must be mapped. *)
Theorem byte_zero_step rt h l s a :
  audit_decode l = Some (CompareMemory ByteZero a) ->
  touches (CompareMemory ByteZero a) = Operand a 1 Read /\
  procedure_step rt h l s =
    let p := effective_address a s in
    if accessible S8 p s then
      Some (Continue None, set_flags h (binary_flags BCmp S8 (read_at S8 (bytes s) p) 0) s)
    else None.
Proof. intro Decode. split; [reflexivity|now rewrite (audit_decode_sound rt h _ _ s Decode)]. Qed.

Local Definition status_bytes mapped := mkMachine (fun _ => 256) (fun _ => false)
  (fun p => if p =? 249 then 1 else 0) mapped.

Example status_test rt h :
  let line := ins "cmp" "b" [imm 0;mem (-8) "rbp"] in
  audit_decode line = Some (CompareMemory ByteZero (mkAddress RBP (-8))) /\
  audit_decode (ins "cmp" "b" [imm 1;mem (-8) "rbp"]) = None /\
  match procedure_step rt h line (status_bytes (fun p => p =? 248)),
        procedure_step rt h line (status_bytes (fun _ => true)),
        procedure_step rt h (ins "cmp" "l" [imm 0;mem (-8) "rbp"]) (status_bytes (fun _ => true)) with
  | Some (Continue None,t), Some (Continue None,u), Some (Continue None,v) =>
      condition_holds CondNE (flags t) = false /\ condition_holds CondNE (flags u) = false /\
      condition_holds CondNE (flags v) = true
  | _,_,_ => False
  end /\ procedure_step rt h line (status_bytes (fun p => negb (p =? 248))) = None.
Proof. repeat split. Qed.

(** The narrow product uses the four mapped bytes.
    A full word at the same address would cross the end
    of the mapping. The old destination is the factor
    only in the two-operand form. *)
Example product_direction rt h :
  match procedure_step rt h (ins "imul" "l" [mem (-8) "rbp";reg "ebx"]) four_bytes,
        procedure_step rt h (ins "imul" "l" [imm (-1);mem (-8) "rbp";reg "ebx"]) four_bytes with
  | Some (Continue None,t), Some (Continue None,u) =>
      get_reg S64 RBX t = 56 /\ get_reg S64 RBX u = 4294967288
  | _, _ => False
  end /\
  procedure_step rt h (ins "imul" "q" [mem (-8) "rbp";reg "rbx"]) four_bytes = None /\
  procedure_step rt h (ins "imul" "q" [imm 0;mem (-8) "rbp";reg "rbx"]) four_bytes = None.
Proof. repeat split. Qed.

Example read_lines :
  map audit_decode
    [ins "sub" "l" [mem 0 "rbp";reg "ebx"];ins "add" "l" [mem 0 "rbp";reg "ebx"];
     ins "and" "l" [mem 0 "rbp";reg "ebx"];ins "or" "l" [mem 0 "rbp";reg "ebx"];
     ins "xor" "l" [mem 0 "rbp";reg "ebx"]] =
    map (fun o => Some (Ordinary (IReadOp S32 o (mkAddress RBP 0) RBX)))
        [MSub;MAdd;MAnd;MOr;MXor].
Proof. reflexivity. Qed.

(** ## Frame boundaries

    The prologue reserves two words below the saved frame
    pointer. The caller also grants read access to the
    return word. A read one byte beyond either boundary
    must fail. *)

Local Definition read_spill name offset :=
  audit_abi 2 (CallBounds 24 [])
    [Label (LSym "start");ins "push" "q" [reg "rbp"];
     ins "mov" "q" [reg "rsp";reg "rbp"];
     ins "sub" "q" [imm 16;reg "rsp"];
     ins "mov" "q" [reg "rdx";mem (-8) "rbp"];
     ins name "q" [mem offset "rbp";reg "rax"];
     ins0 "leave" [];ins0 "ret" []] "start"
    (mkCtx "frame" nm_empty nm_empty 0 0 nm_empty).

Example spill_limits :
  map (read_spill "add") [-17;-16;-8;8;9] = [false;true;true;true;false] /\
  map (read_spill "sub") [-17;-16;-8;8;9] = [false;true;true;true;false] /\
  map (read_spill "cmp") [-17;-16;-8;8;9] = [false;true;true;true;false].
Proof. vm_compute. repeat split. Qed.

(** ## Integer operand sizes

    A register product and a signed shift use the width
    of the destination. An indexed address uses two full
    registers before truncating to the low 32 bits. *)

Example arithmetic_lines :
  map audit_decode
    [ins "sar" "l" [imm 1;reg "r10d"];ins "imul" "q" [reg "rcx";reg "r10"];
     ins "lea" "l" [OMemIndex (LInt 0) "r13" "rbx";reg "r10d"];
     ins "neg" "l" [reg "edx"];ins0 "cltd" [];ins "idiv" "l" [reg "ecx"]] =
  map (fun i => Some (Ordinary i))
    [ISar S32 1 R10; IMulReg S64 RCX R10; ILeaIndex32 (mkAddress R13 0) RBX R10;
     IUnary UNeg S32 RDX; IExtend S32; IDivide true S32 RCX].
Proof. vm_compute. reflexivity. Qed.

Example refused_arithmetic :
  map audit_decode
    [ins "sar" "q" [imm 256;reg "rax"];ins "sar" "l" [imm 1;reg "rax"];
     ins "imul" "l" [reg "rax";reg "eax"];ins "imul" "q" [mem 0 "ecx";reg "rax"];
     ins "lea" "l" [OMemIndex (LInt 0) "rax" "rsp";reg "eax"];
     ins "lea" "l" [OMemIndex (LInt 0) "eax" "rcx";reg "eax"];
     ins "add" "l" [mem 0 "rax";reg "rbx"];ins "sub" "q" [reg "rax";mem 0 "rbx"];
     ins "neg" "q" [mem 0 "rax"];ins "idiv" "l" [mem 0 "rax"]] = repeat None 10.
Proof. vm_compute. reflexivity. Qed.

Example division_by_zero rt h :
  procedure_step rt h (ins "idiv" "l" [reg "ecx"])
    (mkMachine (fun _ => 0) (fun _ => false) (fun _ => 0) (fun _ => false)) = None.
Proof. reflexivity. Qed.
