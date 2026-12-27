(** The C frontend hands the backend an IR module. If
    the optimizer already promoted local variables and
    propagated copies, the backend can start directly at
    [[pizlonate|pizlonation]]. Otherwise it runs these passes
    before checking the program.

    Both paths end at the same assembly audit. A successful
    result supplies the same instructions that ordinary
    compilation would have emitted. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Plan Abi Layout Emit Regs Checks Compile Amd64Compiled
  Amd64CompiledMemory Amd64AuditCompiler Amd64AuditContracts Amd64AuditContractReport
  Amd64AuditContractSafety.
Import ListNotations.
Local Open Scope list_scope.

Definition optimized_contracts rounds mode source :=
  report_contracts rounds (fun _ => checked_final mode source)
    (checked_lines_allocated_checks mode source).

Theorem optimized_contracts_sound rounds mode source md outputs cs :
  optimized_contracts rounds mode source = AcceptedContracts md outputs cs ->
  checked_final mode source = Some md /\
  checked_lines_allocated_checks mode source = Pieces (module_code_allocated md) /\
  force_pieces (module_code_allocated md) = Some outputs /\ contract_program md outputs cs.
Proof.
  unfold optimized_contracts, report_contracts.
  destruct (checked_lines_allocated_checks mode source) as [| |parts] eqn:Build; try discriminate.
  destruct (force_pieces parts) as [pieces|] eqn:Forced; [|discriminate].
  destruct (checked_allocated_valid _ _ _ Build) as (final & Final & Valid & Same).
  rewrite Final. destruct (audit_contracts _ _ _) as [found|] eqn:Checked; [|discriminate].
  intro Success. injection Success as <- <- <-. subst parts.
  split; [reflexivity|]. split; [reflexivity|]. split; [exact Forced|].
  exact (contract_program_sound _ _ _ _ (validated_memory _ _ Valid Forced) Checked).
Qed.

(** ## Emitting a translation unit

    The frontend has already chosen the optimization
    passes. We take its exact output as input. The guarantee
    applies even if some optimization changed the computation
    the program was supposed to perform. *)

Definition allocate_ir (optimized : bool) mode source :=
  if optimized then checked_lines_allocated_checks mode source
  else cc_allocated_checks mode source.

Definition audit_ir (optimized : bool) rounds mode source :=
  if optimized then optimized_contracts rounds mode source
  else cc_contracts rounds mode source.

Theorem audited_ir_safe optimized rounds mode source md outputs cs :
  audit_ir optimized rounds mode source = AcceptedContracts md outputs cs ->
  allocate_ir optimized mode source = Pieces (module_code_allocated md) /\
  force_pieces (module_code_allocated md) = Some outputs /\
  contract_program md outputs cs /\ contract_guarantee md outputs cs.
Proof.
  intro Accepted.
  assert (Safe : allocate_ir optimized mode source = Pieces (module_code_allocated md) /\
    force_pieces (module_code_allocated md) = Some outputs /\ contract_program md outputs cs).
  { destruct optimized.
    - exact (proj2 (optimized_contracts_sound _ _ _ _ _ _ Accepted)).
    - exact (proj2 (accepted_contracts rounds mode source _ _ _ _ (or_intror eq_refl) Accepted)). }
  destruct Safe as (Build & Forced & Program).
  exact (conj Build (conj Forced (conj Program (contract_program_safety _ _ _ Program)))).
Qed.
