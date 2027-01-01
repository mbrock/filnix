(** A return must account for the local objects in the memory that
    cleanup receives. A trap never resumes the caller, so it needs
    no such account. *)
From Nanofil Require Import Semantics.
From Backend Require Import Amd64Procedure Amd64File SelectTerms SelectFileExit.
From Backend Require SelectRuntime SelectCall LinkedIR Ledger.

Section Cut.
Variable run : genv -> config -> config -> Prop.
Variable w : SelectRuntime.world.
Variable ge : genv.

Definition result_by c why v o m := exists ls, cleanup_by run w ge ls c why v o m /\
  forall j, why = Returned j -> Ledger.account w (call_memory c) m.

Lemma local_by : SelectCall.local_exit result_by.
Proof.
  split.
  - intros c j v o m (ls & Done & _). exact (proj1 (local_cleanup_by run w ge ls) c j v o m Done).
  - intros c d v o m (ls & Done & _). exists ls. split; [exact (proj2 (local_cleanup_by run w ge ls) c d v o m Done)|discriminate].
Qed.
End Cut.

Definition result {extra} L := result_by (Gimso.ir_runs (LinkedIR.E_link_roots extra L)).
Definition local {extra} L := local_by (Gimso.ir_runs (LinkedIR.E_link_roots extra L)).
