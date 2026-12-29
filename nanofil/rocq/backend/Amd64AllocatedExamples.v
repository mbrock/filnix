(** These examples start with checked IR and ask the register
    allocator to emit a whole function. We identify the instructions
    between the entry label and the return sequence and execute
    those lines with the incoming arguments in their homes. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Nanofil Require Import Term Syntax Maps Values Memory.
From Nanofil Require Semantics Validate IRNotation.
From Backend Require Import Asm Plan PlanTerm Layout Abi EmitInst Emit Regs
  Amd64Word Amd64Memory Amd64Machine Amd64Access Amd64AccessExamples Amd64Flow Amd64IR.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition allocated_function f :=
  let sy := module_symbols [IFunc f] in
  match lower_function sy f with
  | Some p => function_code_allocated sy f p
  | None => None
  end.

(** An allocated block keeps its checks separate from preceding
    instructions unless the allocator can fuse them. *)
Definition block_choices f :=
  match lower_function (module_symbols [IFunc f]) f with
  | Some p =>
      let bs := pl_blocks p in
      map eb_insts (build_eblocks_acc (plan_read_counts_acc bs nm_empty) bs [])
  | None => []
  end.

Module ByteIR.
Import IRNotation.

Definition byte_round_trip :=
  ir_fn{ "export" "byte_round_trip"(P %"p", W %"x") -> (RClass L) {
    @"entry":
      %"q" : A = (Check 0 8 Write 8) %"p";
      store Wb [%"q" + 0] <- %"x";
      %"r" : A = (Check 0 1 Read 1) %"p";
      %"y" : L = (RawLoad (LdNarrow Sb) 0) %"r"
      => ret %"y"
  } }.

Definition indexed_load :=
  ir_fn{ "export" "indexed_load"(P %"p") -> (RClass L) {
    @"entry":
      %"v" = %"p" +p #8;
      %"r" : A = (Check 0 8 Read 8) %"v";
      %"y" : L = (RawLoad LdL 0) %"r"
      => ret %"y"
  } }.

End ByteIR.
Import ByteIR.

(** ## A store followed by a signed load

    The allocator puts the incoming address in `%r10` and the
    integer source in `%r11`. Once the address dies, the signed
    load can place its result back in `%r10`. *)

Definition byte_context :=
  let slots := nm_of_list [(key_term (KLower (KTmp (TAtom "p"))),24)] in
  let cx := mkCtx "byte_round_trip" slots nm_empty 48 40 nm_empty in
  let homes := nm_of_list [(TAtom "p",HR10); (TAtom "x",HR11); (TAtom "y",HR10)] in
  mkRCtx cx homes nm_empty [] false (module_symbols [IFunc byte_round_trip]).

Definition store_choice :=
  EPlain 0 (PInst (FFused (Check 0 8 Write 8)
    (AStore Wb 0 (Tmp (TAtom "x")) (AtValue (Tmp (TAtom "p")))))).

Definition load_choice :=
  EPlain 1 (PInst (FFused (Check 0 1 Read 1)
    (ALoad (TAtom "y") L (LdNarrow Sb) 0 (AtValue (Tmp (TAtom "p")))))).

Definition byte_store := reinst_lines byte_context (TAtom "entry") store_choice.
Definition signed_load := reinst_lines byte_context (TAtom "entry") load_choice.

(** The context above records only the homes needed by this pair.
    We check the resulting lines against the actual function,
    starting just after its entry label. *)
Example byte_code :
  Validate.valid [IFunc byte_round_trip] = Some true /\
  block_choices byte_round_trip = [[store_choice; load_choice]] /\
  exists pre post,
    allocated_function byte_round_trip =
      Some (pre ++ [label (block_label (rc_cx byte_context) (TAtom "entry"))] ++
            byte_store ++ signed_load ++ post).
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  set (code := match allocated_function byte_round_trip with Some ls => ls | _ => [] end).
  exists (firstn 14 code), (skipn (15 + List.length byte_store + List.length signed_load) code).
  vm_compute. reflexivity.
Qed.

Definition byte_argument := 384.
Definition byte_input :=
  set_reg S64 R10 8200 (set_reg S32 R11 byte_argument (access_state 8200 0)).

Definition input_memory := mkMem (write_at S64 zero_bytes 8200 (34 * 256 + 17))
  [mkRegion (Oid 8192 O) 8208 Heap Live] (fun _ => CNone) (fun _ => None).

(** We start the evaluator at the entry block of the same function.
    The observation records the result temporary and the word
    that contains the byte under test. *)
Fixpoint observe_steps ge cfg count :=
  match count with
  | O => Some (lookup (TAtom "y") (Semantics.fr_env (Semantics.c_frame cfg)),
               load_bytes (Semantics.c_mem cfg) 8200 8)
  | S n =>
      match Semantics.step ge cfg with
      | Semantics.Next next => observe_steps ge next n
      | _ => None
      end
  end.

Definition observe_ir ge cfg f e :=
  match fn_blocks f with
  | [b] => observe_steps ge (at_code cfg (b_label b) (b_insts b) (b_jump b) e input_memory)
                         (List.length (b_insts b))
  | _ => None
  end.

Definition byte_ir ge cfg :=
  observe_ir ge cfg byte_round_trip
    [(TAtom "p",WPtr (mkPtr 8200 (Obj (Oid 8192 O)))); (TAtom "x",WInt byte_argument)].

Definition observe_native hs code s :=
  match run_flow no_helpers hs code s with
  | Some (None,t,[]) => Some (Some (WInt (get_reg S64 R10 t)), read_at S64 (bytes t) 8200)
  | _ => None
  end.

(** Only the low byte of 384 reaches memory. The load treats that
    byte as minus 128 and leaves the next byte of the object alone. *)
Example byte_result ge cfg hs :
  byte_ir ge cfg = observe_native hs (byte_store ++ signed_load) byte_input /\
  observe_native hs (byte_store ++ signed_load) byte_input =
    Some (Some (WInt (2 ^ 64 - 128)),34 * 256 + 128).
Proof. vm_compute. split; reflexivity. Qed.

(** If the address advances by one byte, the first check runs
    past the end of the object. Neither the store nor the following
    load executes. *)
Example byte_rejected hs :
  let s := set_reg S64 R10 8201 byte_input in
  match run_flow no_helpers hs (byte_store ++ signed_load) s with
  | Some (Some dst,t,[]) =>
      dst = failure_label_aligned (rc_cx byte_context) 8 Write 8 /\
      read_at S64 (bytes t) 8200 = 34 * 256 + 17 /\ get_reg S64 R10 t = 8201
  | _ => False
  end.
Proof. vm_compute. repeat split. Qed.

(** ## A pointer addition fused with its check

    The second function computes the address of the next word. The
    address has one use, so the allocator combines the addition with
    the check and load. The lower bound still comes from the original
    pointer's root in the frame. *)

Definition indexed_instruction :=
  EFlightFused 0 1 (TAtom "v") Add [FAddress (Tmp (TAtom "p")); FValue (Const 8)]
    (LowerOf (Tmp (TAtom "p"))) (mkKind 8 false 8)
    (ALoad (TAtom "y") L LdL 0 (AtValue (Tmp (TAtom "v")))).

Definition indexed_context :=
  let slots := nm_of_list [(key_term (KLower (KTmp (TAtom "p"))),40)] in
  let cx := mkCtx "indexed_load" slots nm_empty 64 56 nm_empty in
  let homes := nm_of_list [(TAtom "p",HR10); (TAtom "y",HR10)] in
  mkRCtx cx homes nm_empty [] false (module_symbols [IFunc indexed_load]).

Definition indexed_lines :=
  reinst_lines indexed_context (TAtom "entry") indexed_instruction.

Example indexed_code :
  Validate.valid [IFunc indexed_load] = Some true /\
  block_choices indexed_load = [[indexed_instruction]] /\
  exists pre post,
    allocated_function indexed_load =
      Some (pre ++ [label (block_label (rc_cx indexed_context) (TAtom "entry"))] ++
            indexed_lines ++ post).
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  set (code := match allocated_function indexed_load with Some ls => ls | _ => [] end).
  exists (firstn 13 code), (skipn (14 + List.length indexed_lines) code).
  vm_compute. reflexivity.
Qed.

Definition indexed_input :=
  let s := set_reg S64 R10 8192 (access_state 8192 0) in
  mkMachine (regs s) (flags s) (write_at S64 (bytes s) 4056 8192)
    (fun x => ((4032 <=? x) && (x <? 4096)) || mapped s x).

(** The addition lands exactly eight bytes before the end of the
    object. The loaded word overwrites the original address. *)
Example indexed_result ge cfg hs :
  observe_ir ge cfg indexed_load [(TAtom "p",WPtr (mkPtr 8192 (Obj (Oid 8192 O))))] =
    observe_native hs indexed_lines indexed_input /\
  observe_native hs indexed_lines indexed_input =
    Some (Some (WInt (34 * 256 + 17)),34 * 256 + 17).
Proof. vm_compute. split; reflexivity. Qed.
