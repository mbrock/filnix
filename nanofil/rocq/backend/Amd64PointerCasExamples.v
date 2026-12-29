(** We compile a function that exchanges a pointer and returns the
    old value. The location holds a boxed pointer. A model helper
    reads both words of the box and gets the replacement from the
    stack. It clobbers the scratch registers on both outcomes.

    We start at the exported label, so this test also exercises the
    incoming arguments, the caller's [[frame]] and the return sequence.
    We compare the result and the contents of the slot with the IR
    that the compiler selected. *)

From Stdlib Require Import String ZArith List Bool.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics Run Runtime.
From Nanofil Require Transport.
From Backend Require Import Asm Plan PlanTerm Layout Abi Regs Checks Compile
  PizlonateEvidenceProof Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64Aux Amd64Shadow Amd64AtomicSlot Amd64PointerExamples Amd64Compiled
  Amd64Procedure Amd64ProcedureRoundTrip Amd64ProcedureTripIR Amd64PointerCas.
From Backend Require PizlonateProof.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Compiling the exchange

    The destination and the expected value arrive in registers.
    The replacement arrives on the caller's stack. The function
    must pass it on to the helper in a new pair of stack words. *)

Definition unchecked_exchange :=
  PizlonateProof.enc_umodule [UIFunc
    (mkUFunc (TAtom "exchange") (TAtom "export") (RClass P)
      [(P,TAtom "dst"); (P,TAtom "expected"); (P,TAtom "replacement")]
      [mkUBlock (TAtom "entry") []
        [UCas (TAtom "old") P CasP (Tmp (TAtom "expected"))
          (Tmp (TAtom "replacement")) (Tmp (TAtom "dst"))]
        (JRet (Tmp (TAtom "old")))])].

Definition exchange_code :=
  match compile_allocated_checks CMCombined unchecked_exchange with
  | Pieces ps =>
      match force_pieces ps with Some ([code] :: _) => code | _ => [] end
  | _ => []
  end.

Definition exchange_context :=
  let slots := nm_of_list [(key_term KThread,8);
      (key_term (KLower (KTmp (TAtom "dst"))),72);
      (key_term (KLower (KTmp (TAtom "expected"))),64);
      (key_term (KLower (KTmp (TAtom "replacement"))),56);
      (key_term (KLower (KTmp (TAtom "old"))),48)] in
  let cx := mkCtx "exchange" slots nm_empty 96 88 nm_empty in
  let homes := nm_of_list [(TAtom "dst",HRbx); (TAtom "expected",HR12);
                           (TAtom "replacement",HR13); (TAtom "old",HR10)] in
  mkRCtx cx homes nm_empty [] false (module_symbols []).

(** The emitted exchange uses the same homes as the fragment proof.
    The allocator gives the result a scratch register because the
    call has already returned when the result becomes live. *)
Definition exchange_lines :=
  reinst_lines exchange_context (TAtom "entry")
    (EPlain 0 (PInst (FFused (Check 0 8 Write 8)
      (ACas (TAtom "old") P CasP 0 (AtValue (Tmp (TAtom "dst")))
        (Tmp (TAtom "expected")) (Tmp (TAtom "replacement")))))).

Example exchange_fragment :
  exists before after,
    exchange_code = before ++ [label ".Lexchange.entry"] ++ exchange_lines ++ after.
Proof.
  exists (firstn 29 exchange_code), (skipn (30 + List.length exchange_lines) exchange_code).
  vm_compute. reflexivity.
Qed.

(** ## A stable box

    The shadow entry at 12296 points one byte past the start of
    the box. Its two words at 36864 and 36872 hold the address and
    [[lower]] bound. The helper also updates the primary address
    so an ordinary load could observe the same pointer. *)

Definition exchange_machine dst expected :=
  let b := write_at S64 (trip_bytes 24584 12288 0) 4120 24576 in
  let b := write_at S64 b 12296 36865 in
  let b := write_at S64 b 36864 28680 in
  let b := write_at S64 b 36872 28672 in
  mkMachine (fun r =>
    match r with
    | RSP => 4104 | RBP => 4608 | RDI => 32768
    | RDX => dst | RCX => 8192 | R8 => expected | R9 => 0
    | RBX => 17 | R12 => 18 | R13 => 19 | R14 => 20 | R15 => 21
    | _ => 0
    end) (fun _ => false) b
    (fun a => ((3984 <=? a) && (a <? 4128)) || ((8176 <=? a) && (a <? 8208)) ||
              ((12288 <=? a) && (a <? 12304)) || ((24560 <=? a) && (a <? 24592)) ||
              ((32768 <=? a) && (a <? 32792)) || ((36864 <=? a) && (a <? 36880))).

Definition boxed_exchange call :=
  let b := bytes call in
  let a := get_reg S64 RSI call in
  let base := get_reg S64 RDX call in
  let box := read_at S64 b (aux_address b base + (a - base)) - 1 in
  let old := read_at S64 b box in
  let lower := read_at S64 b (box + 8) in
  let sp := get_reg S64 RSP call in
  let addr := read_at S64 b sp in
  let cap := read_at S64 b (sp + 8) in
  let b' := if old =? get_reg S64 R8 call
            then write_at S64 (write_at S64 (write_at S64 b (box + 8) cap) box addr) a addr
            else b in
  set_reg S64 RDX lower (set_reg S64 RAX old (set_bytes b' (clobber_scratch call))).

Definition exchange_runtime :=
  mkLinkage (fun name =>
    match name with
    | ".Lexchange..origin_c" => Some 49152
    | ".Lexchange..chk.8.1.8" => Some 49216
    | _ => None
    end)
    (fun name s => if String.eqb name cas_symbol then Some (boxed_exchange s) else None) no_stops.

Definition run_exchange hs :=
  run_procedure exchange_runtime hs "pizlonatedFIP141521_exchange" exchange_code.

(** The trace records each instruction's output. We also retain
    its input at each call to inspect the argument registers. *)
Fixpoint exchange_calls (s : machine) (trace : procedure_trace) :=
  match trace with
  | [] => []
  | (i,t) :: rest =>
      let more := exchange_calls t rest in
      match nth_error exchange_code (Z.to_nat i) with
      | Some (Ins "call" None [OPlt (LSym name)]) => (name,s,t) :: more
      | _ => more
      end
  end.

(** ## Comparing the native execution with the IR

    The evaluator enters the block, checks the location and performs
    the exchange. We inspect memory just before the return and check
    the final result with one more step. A failed check ends the
    computation before either pointer can change. *)

Definition exchange_args dst expected :=
  [WPtr (mkPtr dst (Obj (global_id 8192))); WPtr (mkPtr expected CNone); WPtr (mkPtr 24584 (Obj (global_id 24576)))].

Definition exchange_ir dst expected prefix result t :=
  match final_module CMCombined unchecked_exchange with
  | Some md =>
      let ge := mkGenv md [] InterpRuntime.free in
      match find_fn ge (TAtom "exchange") with
      | Some (Semantics.Defined f) =>
          match call_frame f (exchange_args dst expected) with
          | Some fr =>
              let start := (mkConfig fr [] (trip_memory 12288) 1,32768) in
              match Transport.Model.run_steps ge prefix start with
              | inl (last,_) =>
                  final ge last result /\
                  Transport.Model.run_steps ge 4%positive start = inr (Finished result) /\
                  trip_heap_agrees t (c_mem last) /\
                  atomic_slot (rc_cx exchange_context) t (c_mem last) 8192 8200 (fun _ => 0)
              | _ => False
              end
          | _ => False
          end
      | _ => False
      end
  | _ => False
  end.

Definition exchange_contents t :=
  map (read_at S64 (bytes t)) [8200;12296;36864;36872].

Definition exchange_returns hs expected addr lower :=
  let s := exchange_machine 8200 expected in
  match run_exchange hs s with
  | Some (Returned address,t,trace) =>
      match exchange_calls s trace with
      | [(name,call,ret)] =>
          name = cas_symbol /\
          cas_entry (rc_cx exchange_context) 8200 8192 49152 32768 expected 0 24584 24576 call /\
          get_reg S64 RSP call = 3984 /\
          trip_frame call = (4008,4624,49152,[8192;0;24576]) /\
          exchange_contents call = [28680;36865;28680;28672] /\
          map (fun g => get_reg S64 g ret) [RAX;RDX;RCX;R8;R9;R10] = [28680;28672;3;3;3;3] /\
          exchange_contents t = [addr;36865;addr;lower] /\
          address = 16384 /\ get_reg S64 RSP t = 4112 /\ get_reg S64 RBP t = 4608 /\
          map (fun g => get_reg S64 g t) [RAX;RDX;RCX] = [0;28680;28672] /\
          map (fun g => get_reg S64 g t) [RBX;R12;R13;R14;R15] = [17;18;19;20;21] /\
          read_at S64 (bytes t) 32784 = 4624 /\
          exchange_ir 8200 expected 3%positive (Ret (WPtr (mkPtr 28680 (Obj (global_id 28672))))) t
      | _ => False
      end
  | _ => False
  end.

(** The expected address matches even though the expected lower
    bound is zero. The result retains the original lower bound. *)
Example exchange_equal_addresses hs : exchange_returns hs 28680 24584 24576.
Proof. vm_compute. repeat split; try discriminate; right; discriminate. Qed.

(** Changing only the expected address leaves both the primary
    word and the box unchanged. The caller still gets the old pair. *)
Example exchange_unequal_addresses hs : exchange_returns hs 28672 28680 28672.
Proof. vm_compute. repeat split; try discriminate; right; discriminate. Qed.

(** The first byte lies inside the object. The alignment check
    rejects the access and the only call reports the failure. *)
Example exchange_unaligned hs :
  let s := exchange_machine 8193 28680 in
  match run_exchange hs s with
  | Some (AccessFailure,t,trace) =>
      map (fun '(name,_,_) => name) (exchange_calls s trace) =
        ["filc_optimized_access_check_fail"] /\
      map (fun g => get_reg S64 g t) [RDI;RSI;RDX;RSP] = [8193;8192;49216;4000] /\
      exchange_contents t = [28680;36865;28680;28672] /\
      exchange_ir 8193 28680 1%positive (Trap Misaligned) t
  | _ => False
  end.
Proof. vm_compute. repeat split; try discriminate; right; discriminate. Qed.
