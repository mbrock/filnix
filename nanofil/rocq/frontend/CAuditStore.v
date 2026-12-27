(** We start with the source of two pointer assignments.
    The compiler returns a contract and an assembly file.
    We exhibit a caller that meets the contract and run
    the emitted file with that caller. *)

From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Plan Abi Layout Emit Regs Checks Amd64Compiled
  Amd64AuditCompiler Amd64AuditContracts Amd64AuditContractReport
  Amd64AuditContractSafety Amd64AuditInterface Amd64AuditWorld
  Amd64Word Amd64Machine Amd64Memory Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64LoopTrace Amd64LoopAttempt Amd64AuditDecode Amd64AuditEffect
  Amd64AuditWriteLayout Amd64AuditWritePair Amd64AuditWriteEffects
  Amd64AuditWritePermission Amd64AuditWriteContract
  Amd64AuditWriteExamples Amd64AuditWriteCaller.
From Frontend Require Import CLowerState CAudit CAuditExamples.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The compiler's result

    Each file contains one function. The body matches
    the backend example instruction for instruction. The
    file also contains the final GNU stack directive. *)

Definition store_file clear :=
  write_code clear ++ [Dir (DSection SNoteGnuStack)].

Definition store_result clear :=
  match audit_text true (store_text clear) with
  | Audited (IFunc f :: rest) outputs [Some StoreInputs] =>
      match function_interface (module_symbols (IFunc f :: rest)) f with
      | Some spec => Some (output_lines outputs,symbol spec,bounds spec)
      | None => None
      end
  | _ => None
  end.

Lemma store_compiled clear :
  store_result clear = Some (store_file clear,write_entry_name clear,write_bounds clear).
Proof. destruct clear; vm_compute; reflexivity. Qed.

Definition store_world := write_world 8200 12293 1 0.

Lemma store_licensed clear :
  exists md outputs f spec,
    audit_text true (store_text clear) = Audited md outputs [Some StoreInputs] /\
    nth_error md 0 = Some (IFunc f) /\
    function_interface (module_symbols md) f = Some spec /\
    output_lines outputs = store_file clear /\
    symbol spec = write_entry_name clear /\
    contract_caller StoreInputs f (bounds spec) store_world write_linkage /\
    indexed_write_contract StoreInputs (module_symbols md) f spec (output_lines outputs).
Proof.
  destruct (pointer_store_pairs clear) as (md & outputs & Compiled & Indexed).
  pose proof (store_compiled clear) as Matching.
  unfold store_result in Matching. rewrite Compiled in Matching.
  destruct md as [|[f| | |] rest]; try discriminate.
  destruct (Indexed 0%nat f eq_refl) as (spec & c & Choice & Spec & Sound).
  injection Choice as <-.
  rewrite Spec in Matching. injection Matching as Code Name Bounds.
  exists (IFunc f :: rest),outputs,f,spec. split; [exact Compiled|].
  split; [reflexivity|]. split; [exact Spec|]. split; [exact Code|]. split; [exact Name|].
  split; [|exact Sound]. rewrite Bounds. split; [apply write_placed|].
  exists write_storage. split; [apply write_layout|apply write_runtime].
Qed.

(** ## Two words at the second slot

    The destination object starts at 8192. We write
    eight bytes past its base. The new lower word goes
    eight bytes past the shadow array's base of 16384.
    We also look for the actual visit to that instruction. *)

Definition store_returns clear hs :=
  match run_loop 100 write_linkage hs (write_entry_name clear) (store_file clear)
    (initial store_world) with
  | Some (Returned target,t,tr) =>
      target = 24576 /\
      read_at S64 (bytes t) 8200 = (if clear then 0 else 12293) /\
      read_at S64 (bytes t) 16392 = (if clear then 0 else 12288) /\
      existsb (fun event => fst event =? Z.of_nat (write_pc clear)) tr = true
  | _ => False
  end.

Lemma store_finished clear hs : store_returns clear hs.
Proof. destruct clear; vm_compute; repeat split. Qed.

Lemma store_visited clear hs :
  exists n v, arrives write_linkage hs (write_entry_name clear) (store_file clear)
    (initial store_world) n (write_pc clear) v.
Proof.
  pose proof (store_finished clear hs) as Finished.
  unfold store_returns in Finished.
  destruct (run_loop _ _ _ _ _ _) as [[[why t] tr]|] eqn:Run; [|contradiction].
  destruct why; try contradiction.
  destruct Finished as (_ & _ & _ & Visit).
  apply existsb_exists in Visit. destruct Visit as ([pc u] & At & Here).
  apply Z.eqb_eq in Here. cbn in Here. subst pc.
  destruct (In_nth_error _ _ At) as [n Event].
  eexists n,_. exact (visit_arrives _ _ _ _ _ _ _ _ _
    (finished_trace _ _ _ _ _ _ _ _ _ Run) Event).
Qed.

Definition store_row := ins "mov" "q" [reg "rsi"; mem_index 0 "rdx" "r8"].

Lemma store_location clear :
  nth_error (store_file clear) (write_pc clear) = Some store_row.
Proof. destruct clear; vm_compute; reflexivity. Qed.

(** We apply the general indexed write theorem to
    this visit. The caller satisfies the contract.
    The two stores have the permissions it promised. *)
Theorem source_store_pair clear hs :
  exists md outputs f spec n v,
    audit_text true (store_text clear) = Audited md outputs [Some StoreInputs] /\
    nth_error md 0 = Some (IFunc f) /\
    function_interface (module_symbols md) f = Some spec /\
    contract_caller StoreInputs f (bounds spec) store_world write_linkage /\
    arrives write_linkage hs (symbol spec) (output_lines outputs) (initial store_world)
      n (write_pc clear) v /\
    (exists storage, store_layout (bounds spec) store_world storage /\
       store_runtime (bounds spec) store_world storage write_linkage /\
       shadow_write_attempt (bounds spec) store_world storage v /\
       write_arguments (module_symbols md) f (bounds spec) store_world storage v) /\
    write_pair write_linkage hs (output_lines outputs) (symbol spec) (initial store_world)
      n (write_pc clear) store_row v.
Proof.
  destruct (store_licensed clear) as
    (md & outputs & f & spec & Compiled & Item & Spec & Code & Name & Caller & Indexed).
  destruct (store_visited clear hs) as (n & v & Seen).
  pose proof (store_location clear) as At.
  rewrite <- Name, <- Code in Seen. rewrite <- Code in At.
  destruct (Indexed _ _ _ Caller _ _ _ Seen "mov" (Some "q") [reg "rsi";mem_index 0 "rdx" "r8"]
    shadow_store (mkAddress RDX 0) R8 At eq_refl eq_refl) as (_ & _ & _ & _ & Granted & Pair).
  exists md,outputs,f,spec,n,v. split; [exact Compiled|].
  split; [exact Item|]. split; [exact Spec|]. split; [exact Caller|].
  exact (conj Seen (conj Granted Pair)).
Qed.
