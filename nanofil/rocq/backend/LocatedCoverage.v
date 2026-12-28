(** We connect the IR's live names to the sets that the register
    allocator checks. Each pass reconstructs a backwards scan of its
    input. The graph proof then follows demand across block edges,
    including loops and polls. One fact about writes to the frame
    supplies both slot separation and agreement on shared [[root|roots]]. *)

From Nanofil Require Import Syntax Validate.
From Backend Require Import Abi LocatedAllocation LocatedCuts LocatedGraph LocatedScan
  LocatedPrepare LocatedAbi LocatedTransfer LocatedSlots LocatedSharedCaps.

Section Coverage.
Context (md : module) (V : valid md = Some true) (Plain : plain_module md)
  (Reads : no_dropped_reads md).

Theorem definitions_materialized : fully_materialized md.
Proof.
  exact (materialized_from_stages md V Plain (prepare_stage md V Reads) (abi_stage md Plain Reads)).
Qed.

Theorem checked_blocks : blocks_statement md.
Proof.
  apply (blocks_from_transfer md V).
  exact (transfer_from_stages md V Plain (prepare_stage md V Reads) (abi_stage md Plain Reads)).
Qed.

Theorem calls_covered : covers_calls md.
Proof. exact (calls_from_blocks md V checked_blocks). Qed.

Theorem writes_covered : covers_writes md.
Proof. exact (writes_from_blocks md V Plain checked_blocks). Qed.
End Coverage.

(** Two pointers can share a [[capability]] slot on purpose. Overlap
    rules out accidental reuse, leaving just the copies whose values
    agree along the run. *)
Theorem allocation_from_frame_writes :
  (forall md, valid md = Some true -> plain_module md -> no_dropped_reads md ->
    covers_frame_writes md) -> allocation_statement.
Proof.
  intro Frame. apply allocation_from_cuts. intros md V Plain _ Reads.
  specialize (Frame md V Plain Reads).
  split; [exact (fun f => valid_function_temps md f V)|].
  split; [exact (calls_covered md V Plain Reads)|].
  split; [exact (writes_covered md V Plain Reads)|].
  split; [exact (slot_aliases_from_cuts md V Plain Frame)|].
  apply (shared_values_from_overlap md V Plain).
  exact (fun f pl rc dst n d => coexist_overlap md f pl rc dst n d V Frame).
Qed.

Theorem allocation : allocation_statement.
Proof. exact (allocation_from_frame_writes frame_writes). Qed.

(** Callers need only check the function shapes and the retained
    reads. The proof of result order supplies the storage guard. *)
Corollary allocated_sound md : valid md = Some true -> plain_module md -> no_dropped_reads md ->
  allocation_sound md (allocated_layout (module_symbols md)).
Proof.
  intros V Plain Reads. exact (allocation md V Plain (definitions_materialized md V Plain Reads) Reads).
Qed.
