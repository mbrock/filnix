(** A compiler can make a perfectly safe mistake.
    Suppose a function must store 37 and read it back.
    A store of 38 to the same writable word makes the
    wrong computation. A store to the return address
    violates memory safety.

    We start with the actual output of the C compiler,
    change one instruction at a time and ask the same
    assembly checker about each result. We also run the
    final IR and the three assembly listings to see what
    each program does. *)

From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Runtime Run.
From Nanofil Require Transport.
From Backend Require Import Asm Plan Abi Layout Emit Regs Checks Compile Amd64Word
  Amd64Memory Amd64Machine Amd64Flow Amd64Procedure Amd64Compiled
  Amd64CompiledExamples Amd64HalfReachExamples Amd64ProcedureExamples Amd64AuditCompiler
  Amd64AuditExamples Amd64AuditWorld Amd64AuditContracts Amd64AuditContractReport
  Amd64AuditContractSafety Amd64AuditCompilerExplain Amd64AuditModule
  Amd64AuditSafety Amd64AuditInterface Amd64AuditABIRun Amd64AuditCount
  Amd64AuditCheck Amd64AuditPermit Amd64AuditEffect Amd64AuditDecode
  Amd64AuditDiagnostic Amd64AuditProcedureExplain Amd64AuditExplain
  Amd64AuditRefusal Amd64AuditState Amd64StaticUsesReport.
From Frontend Require Import CAudit CAuditExamples.
Import CompiledIR ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## One C function

    The optimizer keeps a single check for the store
    and the load. The instruction at line 27 stores
    the immediate value in the checked word. *)

Definition save_text :=
  "long save(long *p) { *p = 37; return *p; }".

Definition save_result := audit_text false save_text.

Definition save_module :=
  match save_result with
  | Audited md _ _ => md
  | _ => []
  end.

Definition save_code :=
  match save_result with
  | Audited _ ([code] :: _) _ => code
  | _ => []
  end.

Definition save_entry := "pizlonatedFIP1066_save".

Definition store_at value target :=
  ins "mov" "q" [imm value;target].

Definition wrong_value :=
  at_line save_code 27 (store_at 38 (mem 0 "rax")).

Definition wrong_address :=
  at_line save_code 27 (store_at 37 (mem 8 "rbp")).

Example original_store :
  nth_error save_code 27 = Some (store_at 37 (mem 0 "rax")).
Proof. vm_compute. reflexivity. Qed.

Definition with_body (code : list line) :=
  match save_result with
  | Audited _ (_ :: tail) _ => [code] :: tail
  | _ => []
  end.

Definition check_save code :=
  audit_output 8 save_module (with_body code).

Example audit_decisions :
  map check_save [save_code;wrong_value;wrong_address] = [true;true;false].
Proof. vm_compute. reflexivity. Qed.

(** ## What the programs compute

    We pass the address of the second word of a live
    object. It contains 95 at entry. The caller has put
    16384 in the return slot. *)

Definition save_ir : option outcome :=
  let ge := mkGenv save_module [] InterpRuntime.free in
  match find_fn ge (TAtom "save") with
  | Some (Semantics.Defined f) =>
      match call_frame f [half_pointer 8200] with
      | Some fr =>
          match Transport.Model.run_steps ge 8%positive
            (mkConfig fr [] half_memory 1,16384) with
          | inr (Finished result) => Some result
          | _ => None
          end
      | None => None
      end
  | _ => None
  end.

Example ir_saves_37 : save_ir = Some (Ret (WInt 37)).
Proof. vm_compute. reflexivity. Qed.

Definition save_machine hs code :=
  match run_procedure read_back_linkage hs save_entry
      (output_lines (with_body code)) (read_back_machine 8200 2048) with
  | Some (Returned target,t,_) =>
      Some (read_at S64 (bytes t) 8200,get_reg S64 RDX t,target)
  | _ => None
  end.

Example save_runs hs :
  save_machine hs save_code = Some (37,37,16384) /\
  save_machine hs wrong_value = Some (38,38,16384) /\
  save_machine hs wrong_address = Some (95,95,37).
Proof. vm_compute. repeat split. Qed.

(** ## What the extra check promises

    We can use the safety theorem even for the listing
    with the wrong value. We show that the machine state
    above satisfies its entry conditions. The edited
    listings are experiments on the checker's input.
    The compiler itself emits the first listing. *)

Definition save_choice code :=
  match audit_contracts 8 save_module (with_body code) with
  | inl cs => Some cs
  | inr _ => None
  end.

Example contract_decisions :
  map save_choice [save_code;wrong_value;wrong_address] =
    [Some [Some RegisterInputs];Some [Some RegisterInputs];None].
Proof. vm_compute. reflexivity. Qed.

Example refused_destination :
  let actual := rendered_line (store_at 37 (mem 8 "rbp")) in
  let original := rendered_line (store_at 37 (mem 0 "rax")) in
  explain_output 8 save_module (with_body wrong_address) =
    Some (RejectedProcedure 0 save_entry
      (AbiFailure (RejectedLine 27 RejectedTransfer)
        (Some (NoPermission (OutsideFrame (Origin RSP 0) 8 Write 72))))
      (Some (DiagnosticContext (Some actual) (Some (0%nat,1%nat,"check",14%nat,13%nat,original))))).
Proof. vm_compute. reflexivity. Qed.

Definition save_world := count_world (read_back_machine 8200 2048).

Lemma save_layout :
  well_placed one_root save_world /\ poll_contract one_root save_world read_back_linkage.
Proof.
  assert (Large : well_placed count_bounds save_world).
  { apply count_layout; reflexivity. }
  split; [|apply identity_contract; intros v t; discriminate].
  destruct Large as [Stack Top High Areas Frames Threads Objects Small Headers Roots].
  constructor; try assumption.
  intros b obj Found. specialize (Frames _ _ Found).
  change (stack_depth count_bounds) with 88 in Frames.
  change (stack_depth one_root) with 72.
  destruct Frames as [Before|After]; [left|now right].
  eapply Z.le_trans; [exact Before|]. apply Z.sub_le_mono_l. vm_compute. discriminate.
Qed.

Example unedited_output :
  save_result = Audited save_module (with_body save_code) [Some RegisterInputs].
Proof. vm_compute. reflexivity. Qed.

Lemma save_spec :
  exists f spec, nth_error save_module 0 = Some (IFunc f) /\
    function_interface (module_symbols save_module) f = Some spec /\
    symbol spec = save_entry /\ bounds spec = one_root.
Proof.
  assert (View :
    match nth_error save_module 0 with
    | Some (IFunc f) =>
        match function_interface (module_symbols save_module) f with
        | Some spec => symbol spec = save_entry /\ bounds spec = one_root
        | None => False
        end
    | _ => False
    end) by (vm_compute; now split).
  destruct (nth_error save_module 0) as [it|] eqn:First; [|contradiction].
  destruct it; try contradiction.
  destruct (function_interface _ _) as [spec|] eqn:Interface; [|contradiction].
  do 2 eexists. split; [reflexivity|]. exact (conj Interface View).
Qed.

(** This implication needs a calling convention for the
    function and an accepted assembly file. It does not
    ask which transformation produced the instructions. *)
Lemma accepted_entry_safe rounds md outputs index f spec :
  audit_output rounds md outputs = true ->
  nth_error md index = Some (IFunc f) ->
  function_interface (module_symbols md) f = Some spec ->
  safe_entry (module_symbols md) f spec (output_lines outputs).
Proof.
  intros Accepted First Spec.
  destruct (checked_module_entries _ _ _ Accepted _ _ First)
    as (actual & code & Interface & _ & _ & _ & ABI & _).
  rewrite Spec in Interface. injection Interface as <-.
  exact (entry_permissions _ _ _ _ Spec ABI).
Qed.

Lemma changed_value_accepted :
  audit_output 8 save_module (with_body wrong_value) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem safe_wrong_value hs :
  (exists f spec, nth_error save_module 0 = Some (IFunc f) /\
    function_interface (module_symbols save_module) f = Some spec /\
    symbol spec = save_entry /\ bounds spec = one_root /\
    safe_entry (module_symbols save_module) f spec (output_lines (with_body wrong_value))) /\
  save_ir = Some (Ret (WInt 37)) /\
  save_machine hs wrong_value = Some (38,38,16384).
Proof.
  split; [|exact (conj ir_saves_37 (proj1 (proj2 (save_runs hs))))].
  destruct save_spec as (f & spec & First & Spec & Symbol & Bounds).
  exists f,spec. split; [exact First|]. split; [exact Spec|].
  split; [exact Symbol|]. split; [exact Bounds|].
  exact (accepted_entry_safe _ _ _ _ _ _ changed_value_accepted First Spec).
Qed.
