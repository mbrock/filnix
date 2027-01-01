(** A native procedure mixes integer instructions, stack
    operations, runtime calls and transfers through the x87
    stack. We decode each supported line to typed operands.
    The audit can then follow registers and memory without
    interpreting mnemonic strings again. *)

From Stdlib Require Import String ZArith List Bool.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Checks Amd64Flow Amd64Procedure.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Typed instructions

    The ordinary instruction set already records widths,
    registers and addresses. We add the control transfers
    and memory operations that the procedure runner handles
    around those instructions. *)

(** The stack limit test compares a register against
    a word in memory. An instruction that compares
    against a spilled value uses the operands in the
    other order. A buffered caller compares just the status
    byte against zero. All three forms leave registers alone. *)
Inductive comparison :=
| MemoryLeft (r : gpr)
| RegisterLeft (z : size) (r : gpr)
| ByteZero.

Definition compare_size side :=
  match side with MemoryLeft _ => S64 | RegisterLeft z _ => z | ByteZero => S8 end.

Definition compare_flags side x s :=
  match side with
  | MemoryLeft r => binary_flags BCmp S64 x (get_reg S64 r s)
  | RegisterLeft z r => binary_flags BCmp z (get_reg z r s) x
  | ByteZero => binary_flags BCmp S8 x 0
  end.

Inductive opcode : Type :=
| Ordinary (i : instr)
| Push | Leave | Return
| Overflow | Fail | Invoke (name : string)
| Jump (cc : option condition) (target : string)
| CompareMemory (side : comparison) (a : address)
| TestByte (n : Z) (a : address)
| Lea (a : address) (r : gpr)
| Rip (name : string) (r : gpr)
| Immediate (z : size) (n : Z) (a : address)
| Exchange (z : size) (r : gpr) (a : address)
| Extended (write : bool) (a : address)
| IndexedLoad (a : address) (index dst : gpr)
| IndexedLea (a : address) (index dst : gpr)
| Trap
| IndexedStore (a : address) (index src : gpr)
| CompareZero (a : address).

Definition CompareStack r := CompareMemory (MemoryLeft r).

Definition compare_operand z d b dst :=
  match memory_operand (OMem d b), sized_register z (OReg dst) with
  | Some a, Some r => Some (CompareMemory (RegisterLeft z r) a)
  | _, _ => None
  end.

(** A shadow load often overwrites its own index register.
    We compute the sum before updating the destination.
    The indexed store uses the same address calculation. *)
Definition indexed_target a index s :=
  wrap S64 (effective_address a s + get_reg S64 index s).

(** A fault has no successor. A return, an overflow alarm
    and a call to the access reporter each have a final state.
    A helper has a successor only if the runtime supplies one. *)
Definition audit_step (rt : linkage) (h : havoc) (op : opcode) (s : machine)
    : option (procedure_action * machine) :=
  match op with
  | Ordinary i =>
      match step h i s with
      | Next t => Some (Continue None,t)
      | Fault _ => None
      end
  | Push =>
      let sp := wrap S64 (get_reg S64 RSP s - 8) in
      if accessible S64 sp s then
        let saved := write_at S64 (bytes s) sp (get_reg S64 RBP s) in
        Some (Continue None,set_reg S64 RSP sp (set_bytes saved s))
      else None
  | Leave =>
      let bp := get_reg S64 RBP s in
      if accessible S64 bp s then
        let saved := read_at S64 (bytes s) bp in
        Some (Continue None,set_reg S64 RSP (bp + 8) (set_reg S64 RBP saved s))
      else None
  | Return =>
      let sp := get_reg S64 RSP s in
      if accessible S64 sp s then
        Some (Stop (Returned (read_at S64 (bytes s) sp)),set_reg S64 RSP (sp + 8) s)
      else None
  | Overflow =>
      Some ((if condition_holds CondAE (flags s) then Stop StackOverflow else Continue None),s)
  | Fail => Some (Stop AccessFailure,s)
  | Trap => None
  | Invoke name => option_map (fun t => (Continue None,t)) (call_helper rt name s)
  | Jump cc target =>
      let taken := match cc with Some c => condition_holds c (flags s) | None => true end in
      Some (Continue (if taken then Some target else None),s)
  | CompareMemory side a =>
      let p := effective_address a s in
      let z := compare_size side in
      if accessible z p s then
        Some (Continue None,set_flags h (compare_flags side (read_at z (bytes s) p) s) s)
      else None
  | TestByte n a =>
      let p := effective_address a s in
      if immediate_fits S8 n && accessible S8 p s then
        Some (Continue None,set_flags h
          (binary_flags BTest S8 (read_at S8 (bytes s) p) (wrap S8 n)) s)
      else None
  | Lea a r => Some (Continue None,set_reg S64 r (effective_address a s) s)
  | Rip name r => option_map (fun p => (Continue None,set_reg S64 r p s)) (symbol_address rt name)
  | Immediate z n a =>
      let p := effective_address a s in
      if immediate_fits z n && accessible z p s then
        let v := match z with S64 => signed_at S32 n | _ => n end in
        Some (Continue None,set_bytes (write_at z (bytes s) p v) s)
      else None
  | Exchange z r a =>
      let p := effective_address a s in
      if accessible z p s then Some (Continue None,cmpxchg_state h z p r s) else None
  | Extended write a =>
      option_map (fun t => (Continue None,t)) (x87_transfer write (effective_address a s) s)
  | IndexedLoad a index dst =>
      let p := indexed_target a index s in
      if accessible S64 p s then
        Some (Continue None,set_reg S64 dst (read_at S64 (bytes s) p) s)
      else None
  | IndexedLea a index dst =>
      Some (Continue None,set_reg S64 dst (indexed_target a index s) s)
  | IndexedStore a index src =>
      let p := indexed_target a index s in
      if accessible S64 p s then
        Some (Continue None,set_bytes (write_at S64 (bytes s) p (get_reg S64 src s)) s)
      else None
  | CompareZero a =>
      let p := effective_address a s in
      if accessible S32 p s then
        Some (Continue None,set_flags h
          (binary_flags BCmp S32 (read_at S32 (bytes s) p) 0) s)
      else None
  end.

(** ## Decoding a procedure

    The decoder accepts ordinary two-operand instructions only
    for operand shapes that cannot select an alternative operation
    after a fault. A failed load, for example, must remain a
    failed load in the procedure runner. *)

Definition audit_plain name suffix src dst :=
  option_map Ordinary (decode_line (Ins name (Some suffix) [src;dst])).

Definition register_moves := ["mov";"movzb";"movsb";"movzw";"movsw";"movsl"].

Definition audit_arithmetic name :=
  existsb (String.eqb name)
    (register_moves ++ ["movabs";"add";"sub";"and";"or";"xor";"cmp";"test";"shl";"shr";"sar";"imul";"cmovne"]).

(** A register can receive a value, a computed address or a
    linked symbol. Extending moves read the width of the source.
    The allocator can compute directly with a spilled
    word. Such a line must account for the read of
    the entire operand. *)
Definition audit_to_register name suffix src dst :=
  match src with
  | OReg _ | OImm _ =>
      if audit_arithmetic name then audit_plain name suffix src (OReg dst) else None
  | OMem d b =>
      if existsb (String.eqb name) register_moves then audit_plain name suffix src (OReg dst)
      else if String.eqb name "lea" && String.eqb suffix "q" then
        match memory_operand (OMem d b), sized_register S64 (OReg dst) with
        | Some a, Some r => Some (Lea a r)
        | _, _ => None
        end
      else if String.eqb name "lea" && String.eqb suffix "l" then
        audit_plain name suffix src (OReg dst)
      else if (String.eqb name "add" || String.eqb name "sub") && String.eqb suffix "q" then
        match memory_operand (OMem d b), sized_register S64 (OReg dst) with
        | Some a, Some r => Some (Ordinary (IReadArithmetic (String.eqb name "sub") a r))
        | _,_ => None
        end
      else if (String.eqb name "add" || String.eqb name "sub") && String.eqb suffix "l"
              || existsb (String.eqb name) ["and";"or";"xor";"imul"]
           then audit_plain name suffix src (OReg dst)
      else if String.eqb name "cmp" && String.eqb suffix "l" then compare_operand S32 d b dst
      else if String.eqb name "cmp" && String.eqb suffix "q" then compare_operand S64 d b dst
      else None
  | OMemIndex d b i =>
      if String.eqb name "lea" && String.eqb suffix "l" then
        audit_plain name suffix src (OReg dst)
      else match memory_operand (OMem d b), sized_register S64 (OReg i),
            sized_register S64 (OReg dst) with
      | Some a, Some x, Some r =>
          if gpr_eqb x RSP then None
          else if String.eqb suffix "q" then
            if String.eqb name "mov" then Some (IndexedLoad a x r)
            else if String.eqb name "lea" then Some (IndexedLea a x r)
            else None
          else None
      | _,_,_ => None
      end
  | ORip (ELit (LSym sym)) =>
      if String.eqb name "lea" && String.eqb suffix "q"
      then option_map (Rip sym) (sized_register S64 (OReg dst)) else None
  | OGotpcrel (LSym sym) =>
      if String.eqb name "mov" && String.eqb suffix "q"
      then option_map (Rip sym) (sized_register S64 (OReg dst)) else None
  | _ => None
  end.

(** The instruction width constrains both the immediate and
    the register name. The memory operand independently needs
    a 64-bit base and a signed 32-bit displacement. *)
Definition audit_to_memory name suffix src d b :=
  match suffix_size suffix, memory_operand (OMem d b) with
  | Some z, Some a =>
      match src with
      | OReg source =>
          if String.eqb name "mov" then audit_plain name suffix src (OMem d b)
          else if String.eqb name "cmp" && String.eqb suffix "q" then
            option_map (fun r => CompareStack r a) (sized_register S64 (OReg source))
          else if String.eqb name "lock cmpxchg" then
            option_map (fun r => Exchange z r a) (sized_register z (OReg source))
          else None
      | OImm (ELit (LInt n)) =>
          if immediate_fits z n then
            if String.eqb name "mov" then Some (Immediate z n a)
            else if String.eqb name "test" && String.eqb suffix "b" then Some (TestByte n a)
            else if String.eqb name "cmp" && String.eqb suffix "l" && Z.eqb n 0
                 then Some (CompareZero a)
            else if String.eqb name "cmp" && String.eqb suffix "b" && Z.eqb n 0
                 then Some (CompareMemory ByteZero a)
            else None
          else None
      | _ => None
      end
  | _, _ => None
  end.

(** The shadow slot selected by a store depends on
    both an array register and an offset register.
    The index cannot be the stack pointer. *)
Definition audit_indexed_store name suffix src d b i :=
  match src with
  | OReg r =>
      match memory_operand (OMem d b), sized_register S64 (OReg i),
            sized_register S64 (OReg r) with
      | Some a, Some x, Some source =>
          if String.eqb name "mov" && String.eqb suffix "q" && negb (gpr_eqb x RSP)
          then Some (IndexedStore a x source) else None
      | _,_,_ => None
      end
  | _ => None
  end.

Definition audit_one name suffix arg :=
  match arg with
  | OReg r =>
      if String.eqb name "push" && String.eqb suffix "q" && String.eqb r "rbp"
      then Some Push
      else if existsb (String.eqb name) ["neg";"not";"idiv";"div"]
      then option_map Ordinary (decode_line (Ins name (Some suffix) [OReg r]))
      else None
  | OMem d b =>
      if String.eqb suffix "t" then
        if String.eqb name "fld" then option_map (Extended false) (memory_operand (OMem d b))
        else if String.eqb name "fstp" then option_map (Extended true) (memory_operand (OMem d b))
        else None
      else None
  | _ => None
  end.

(** A jump to a local label stays in the function. At an
    external call we distinguish the access reporter from
    helpers that can return. *)
Definition audit_target name arg :=
  match arg with
  | OReg r => option_map Ordinary (decode_bare name [OReg r])
  | OPlt (LSym sym) =>
      if String.eqb name "call" then
        Some (if String.eqb sym "filc_optimized_access_check_fail" then Fail else Invoke sym)
      else if String.eqb name "jae" && String.eqb sym "filc_stack_overflow_failure"
           then Some Overflow else None
  | OSym (ELit (LSym target)) =>
      if String.eqb name "jmp" then Some (Jump None target)
      else option_map (fun cc => Jump (Some cc) target) (jump_condition name)
  | _ => None
  end.

Definition audit_decode (l : line) : option opcode :=
  match l with
  | Ins name None [] =>
      if String.eqb name "leave" then Some Leave
      else if String.eqb name "ret" then Some Return
      else if String.eqb name "ud2" then Some Trap
      else option_map Ordinary (decode_bare name [])
  | Ins name None [arg] => audit_target name arg
  | Ins name (Some suffix) [arg] => audit_one name suffix arg
  | Ins name (Some suffix) [_;_;_] =>
      if String.eqb name "imul" then option_map Ordinary (decode_line l) else None
  | Ins name (Some suffix) [src;dst] =>
      match dst with
      | OReg r => audit_to_register name suffix src r
      | OMem d b => audit_to_memory name suffix src d b
      | OMemIndex d b i => audit_indexed_store name suffix src d b i
      | _ => None
      end
  | _ => None
  end.

(** Only an instruction can supply an operation to the
    analysis. Labels have a separate control flow rule. *)
Lemma decoded_instruction l op :
  audit_decode l = Some op -> exists name suffix args, l = Ins name suffix args.
Proof.
  destruct l as [| |name suffix args|]; try discriminate.
  intros _. now exists name,suffix,args.
Qed.
