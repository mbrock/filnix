(** The source counts down in a loop and stores each count
    through its argument. We compile the function and follow
    its emitted back edge until the counter reaches zero. *)

From Stdlib Require Import String ZArith List Bool.
From Nanofil Require Import Term Syntax Values Memory Semantics Runtime Run.
From Nanofil Require Transport.
From Backend Require Import Asm Plan Layout Abi Emit Regs Checks Compile PizlonateEvidenceProof
  Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64Labels Amd64Compiled
  Amd64CompiledExamples Amd64HalfReachExamples Amd64Procedure Amd64ProcedureExamples
  Amd64ProcedureAgreement Amd64ProcedureLoop.
From Backend Require PizlonateProof.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition unchecked_count :=
  PizlonateProof.enc_umodule [UIFunc
    (mkUFunc (TAtom "count_down") (TAtom "export") (RClass L) [(P,TAtom "p")]
      [mkUBlock (TAtom "entry") [] [] (JGoto (To (TAtom "body")));
       mkUBlock (TAtom "body")
        [Phi (TAtom "i") L [(TAtom "entry",Const 3);(TAtom "body",Tmp (TAtom "next"))]]
        [UStore Wl (Tmp (TAtom "i")) (Tmp (TAtom "p"));
         UCore (Let (TAtom "next") L Sub [Tmp (TAtom "i");Const 1]);
         UCore (Let (TAtom "more") W (Cmp Ne L) [Tmp (TAtom "next");Const 0])]
        (JBranch (Tmp (TAtom "more")) (To (TAtom "body")) (To (TAtom "exit")));
       mkUBlock (TAtom "exit") [] [] (JRet (Tmp (TAtom "i")))])].

Definition count_code :=
  match compile_allocated_checks CMCombined unchecked_count with
  | Pieces ps =>
      match force_pieces ps with Some ([code] :: _) => code | _ => [] end
  | _ => []
  end.

Definition count_entry := "pizlonatedFIP1066_count_down".
Definition count_linkage :=
  mkLinkage (fun name =>
    if String.eqb name ".Lcount_down..origin_c" then Some 12288
    else if String.eqb name ".Lcount_down..origin_n" then Some 12320
    else if String.eqb name ".Lcount_down..chk.8.1.1" then Some 12352
    else None) (fun _ _ => None) no_stops.
Definition count_run fuel hs p :=
  run_loop fuel count_linkage hs count_entry count_code (read_back_machine p 2048).

Definition count_ir p :=
  match final_module CMCombined unchecked_count with
  | Some md =>
      let ge := mkGenv md [] InterpRuntime.free in
      match find_fn ge (TAtom "count_down") with
      | Some (Semantics.Defined f) =>
          match call_frame f [half_pointer p] with
          | Some fr =>
              match Transport.Model.run_steps ge 32%positive (mkConfig fr [] half_memory 5,16384) with
              | inr (Finished result) => Some result
              | _ => None
              end
          | None => None
          end
      | _ => None
      end
  | None => None
  end.

(** ## The emitted back edge

    The incoming thread has no poll request, so the two
    polls bypass the slow helper. Each taken jump on line
    50 returns to line 24, just after the loop label.
    The capability check and the store run on each visit. *)

Definition count_store := ins "mov" "q" [reg "rbx";mem 0 "rax"].

Example count_selection :
  unique_labels count_code = true /\
  nth_error count_code 50 = Some (ins0 "jmp" [sym ".Lcount_down.body"]) /\
  label_pc count_code ".Lcount_down.body" = Some 24%nat /\
  nth_error count_code 37 = Some count_store /\
  filter through_rax count_code = [count_store].
Proof. vm_compute. repeat split. Qed.

Definition at_line (i : Z) (trace : procedure_trace) :=
  filter (fun e => fst e =? i) trace.

Definition stores_seen trace :=
  map (fun e => let s := snd e in (get_reg S64 RAX s, read_at S64 (bytes s) 8192))
    (at_line 37 trace).

(** The test on line 26 leaves AF undefined. Its three
    values come from separate dynamic instructions. The
    store sequence and final result hold for every choice. *)
Definition count_returns (hs : nat -> nat -> havoc) :=
  match count_run 89 hs 8192 with
  | Some (Returned address,t,trace) =>
      stores_seen trace = [(8192,3);(8192,2);(8192,1)] /\
      List.length (at_line 50 trace) = 2%nat /\ at_line 46 trace = [] /\
      map (fun event => flags (snd event) AF) (at_line 26 trace) =
        [hs 19%nat 26%nat AF;hs 41%nat 26%nat AF;hs 63%nat 26%nat AF] /\
      get_reg S64 RDX t = 1 /\ get_reg S64 RAX t = 0 /\ address = 16384 /\
      get_reg S64 RBX t = 17 /\ get_reg S64 R12 t = 18 /\
      get_reg S64 RBP t = 4608 /\ get_reg S64 RSP t = 4112 /\
      read_at S64 (bytes t) 6160 = 4624 /\ read_at S64 (bytes t) 8192 = 1
  | _ => False
  end.

Example count_down_returns hs :
  count_ir 8192 = Some (Ret (WInt 1)) /\ count_returns hs.
Proof. vm_compute. repeat split. Qed.

(** The last eight-byte start address is 8200. Moving it
    forward by one byte must leave both the store and the
    back edge out of the trace. *)
Example count_down_denied hs :
  count_ir 8201 = Some (Trap OutOfBounds) /\
  match count_run 89 hs 8201 with
  | Some (AccessFailure,t,trace) =>
      stores_seen trace = [] /\ at_line 50 trace = [] /\
      get_reg S64 RDI t = 8201 /\ get_reg S64 RSI t = 8192 /\
      get_reg S64 RDX t = 12352 /\ read_at S64 (bytes t) 8200 = 95
  | _ => False
  end.
Proof. vm_compute. repeat split. Qed.

(** ## The compiler result

    The compile call validates its final IR and builds all
    output pieces. The trace above comes from the first of
    these pieces, starting at its exported label. *)

Local Opaque compile_allocated_checks.

Theorem compiled_count_down :
  exists ps outputs md,
    compile_allocated_checks CMCombined unchecked_count = Pieces ps /\
    force_pieces ps = Some outputs /\ nth_error outputs O = Some [count_code] /\
    final_module CMCombined unchecked_count = Some md /\ safe_runs md outputs /\
    count_ir 8192 = Some (Ret (WInt 1)) /\ forall hs, count_returns hs.
Proof.
  assert (Build : Amd64CompiledExamples.complete
    (compile_allocated_checks CMCombined unchecked_count)) by (vm_compute; exact I).
  destruct (Amd64CompiledExamples.complete_pieces _ Build) as (ps & outputs & Entry & All).
  destruct (compiled_guards _ _ _ _ (or_introl Entry) All) as (md & Final & _ & _ & Safe).
  exists ps,outputs,md. split; [exact Entry|]. split; [exact All|]. split.
  - assert (Used : count_code <> []).
    { intro H. pose proof (proj1 (proj2 count_selection)) as Line.
      rewrite H in Line. discriminate Line. }
    unfold count_code in Used |- *.
    exact (Amd64ProcedureAgreement.first_piece _ _ _ Entry All Used).
  - split; [exact Final|]. split; [exact Safe|]. split; [vm_compute; reflexivity|].
    intro hs. exact (proj2 (count_down_returns hs)).
Qed.

(** ## Boundaries of the runner

    The forward scanner cannot follow a back edge. The new
    runner must also stop without a result if it runs out of
    fuel before the return, or if it encounters an invalid
    instruction or an ambiguous label. *)

Example count_short hs :
  count_run 88 hs 8192 = None /\
  run_procedure count_linkage (hs O) count_entry count_code (read_back_machine 8192 2048) = None.
Proof. vm_compute. now split. Qed.

Example invalid_loop hs :
  let run := fun code => run_loop 8 count_linkage hs "f" code (read_back_machine 8192 2048) in
  run [label "f"; ins0 "jmp" [sym "missing"]] = None /\
  run [label "f"; label "f"; ins0 "ret" []] = None /\
  run [label "f"; ins0 "invalid" []; ins0 "ret" []] = None.
Proof. vm_compute. repeat split. Qed.

(** When a forward run does reach its exit, both runners
    must report the same trace including the same states. *)
Local Opaque count_code.

Example count_failure_forward hs :
  exists t trace,
    run_procedure count_linkage hs count_entry count_code (read_back_machine 8201 2048) =
      Some (AccessFailure,t,trace) /\
    count_run (List.length count_code) (fun _ => hs) 8201 = Some (AccessFailure,t,trace).
Proof.
  assert (Exit : match run_procedure count_linkage hs count_entry count_code
    (read_back_machine 8201 2048) with Some (AccessFailure,_,_) => True | _ => False end)
    by (vm_compute; exact I).
  destruct (run_procedure _ _ _ _ _) as [[[why t] trace]|] eqn:Run; [|contradiction].
  destruct why; try contradiction. exists t, trace. split; [reflexivity|].
  exact (forward_loop _ _ _ _ _ _ _ _ _ (proj1 count_selection) (Nat.le_refl _) Run).
Qed.
