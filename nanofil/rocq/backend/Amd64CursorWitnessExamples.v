(** We inspect the witnesses for both arms of a branch.
    Both use the incoming pointer in [%rdx] and [%rcx].
    The machine reads different words in the two cases.
    We also check the line numbers of accesses in a
    module containing a join and a loop. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Abi Layout Regs Checks Compile Amd64Word Amd64Machine
  Amd64AuditReport Amd64CursorReport Amd64CursorWitnesses Amd64CursorWitnessSafety
  Amd64CursorBranch Amd64CursorConvergence.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition branch_witnesses :=
  [SiteWitness 0 1 1 46 "pizlonatedFIP2529_bridge" RAX RDX 8 RCX 4 Read 1;
   SiteWitness 0 2 1 55 "pizlonatedFIP2529_bridge" RAX RDX 4 RCX 4 Read 1].

Example branch_report :
  report_witnesses 3 bridge_ir bridge_file [0%nat] = branch_witnesses.
Proof. vm_compute. reflexivity. Qed.

Theorem certified_branch :
  Forall (witness_certified bridge_ir bridge_file) branch_witnesses.
Proof.
  rewrite <- branch_report.
  exact (accepted_witnesses 3 CMCombined branch_source _ _ _ (or_introl (proj2 branch_lowering))).
Qed.

(** ## Positions in a larger file

    The second function follows the first procedure and
    its origin records. The back edge of its loop does
    not change the line number of the read. The claim
    holds on every trip through that line. *)

Definition report_rows result :=
  match result with
  | (AcceptedAssembly md outputs,sites) => report_witnesses 3 md outputs sites
  | _ => []
  end.

Example join_and_loop_rows :
  report_rows (joined_report joined_loop_source) =
    [SiteWitness 0 3 1 51 "pizlonatedFIP2529_at_join" RAX RDX 8 RCX 4 Read 1;
     SiteWitness 1 1 6 219 "pizlonatedFIP2529_per_trip" RAX RDX 8 RCX 4 Read 1].
Proof. vm_compute. reflexivity. Qed.

Example no_sites : report_witnesses 3 bridge_ir bridge_file [] = [].
Proof. reflexivity. Qed.
