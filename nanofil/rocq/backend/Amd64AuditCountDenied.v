(** We give the same compiled counting loop three callers.
    One supplies no [[capability]], one supplies a read-only
    object and one retains a pointer after freeing the object.

    Each caller can supply any address and any counter. The
    machine cannot reach the payload store in any of these
    executions, even when the address names a mapped word. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Checks Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopAttempt
  Amd64HalfReachExamples Amd64ProcedureLoopExamples Amd64ProcedureLoopCount
  Amd64NativeHeap Amd64NativeLoopHeapExamples Amd64Poll
  Amd64AuditWorld Amd64AuditDecode Amd64AuditEffect Amd64AuditPermit Amd64AuditCheck
  Amd64AuditRun Amd64AuditBytes Amd64AuditABIRun Amd64AuditCount Amd64AuditCountRuns
  Amd64AuditNoWrite.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The object and its header

    The data word at 8192 stays in memory in all three
    cases. For the freed object we collapse the bounds
    and set the free bit in its header. *)

Inductive restriction := MissingGrant | ReadGrant | FreedGrant.

Definition restricted_region kind :=
  match kind with
  | FreedGrant => mkRegion (global_id 8192) 8192 Heap Freed
  | _ => mkRegion (global_id 8192) 8208 Heap Live
  end.

Definition restricted_memory kind :=
  mkMem half_data [restricted_region kind] (fun _ => CNone).

Definition restricted_base kind :=
  match kind with MissingGrant => 0 | _ => 8192 end.

Definition restricted_flags kind :=
  match kind with MissingGrant => 0 | ReadGrant => 2 | FreedGrant => 4 end.

Definition restricted_cap kind :=
  match kind with MissingGrant => CNone | ReadGrant => Ro (global_id 8192) | FreedGrant => Obj (global_id 8192) end.

Definition restricted_machine kind n p :=
  let s := set_reg S64 RCX (restricted_base kind) (supply_address (repeat_machine n) p) in
  let b := write_at S64 (bytes s) 8176 (r_end (restricted_region kind)) in
  set_bytes (write_at S8 b 8190 (restricted_flags kind)) s.

Definition restricted_world kind n p :=
  World (restricted_machine kind n p) (restricted_memory kind)
    (fun _ => match kind with ReadGrant => true | _ => false end)
    (fun r => match r with RCX => restricted_cap kind | _ => CNone end).

Example actual_free :
  object_free_res (global_id 8192) 8192 half_memory = Some (ok,restricted_memory FreedGrant).
Proof. reflexivity. Qed.

Lemma restricted_lookup kind b reg :
  object_region b (m_regions (restricted_memory kind)) = Some reg ->
  b = global_id 8192 /\ reg = restricted_region kind.
Proof.
  cbn [m_regions restricted_memory object_region].
  replace (r_id (restricted_region kind)) with (global_id 8192) by (destruct kind; reflexivity).
  destruct (oid_eqb (global_id 8192) b) eqn:Here; [|discriminate].
  apply oid_eqb_eq in Here. intro Found. injection Found as <-. auto.
Qed.

Lemma restricted_layout kind n p :
  well_placed count_bounds (restricted_world kind n p).
Proof.
  assert (SP : sp (restricted_world kind n p) = 4104) by reflexivity.
  assert (TP : thread (restricted_world kind n p) = 6144) by reflexivity.
  constructor.
  - rewrite SP. change (8 <= 88 <= 4104). lia.
  - rewrite SP. vm_compute. discriminate.
  - rewrite TP. vm_compute. discriminate.
  - rewrite SP,TP. right. lia.
  - intros b reg Region. destruct (restricted_lookup kind _ _ Region) as [-> ->].
    rewrite SP. right. cbn [addr global_id]; lia.
  - intros b reg Region. destruct (restricted_lookup kind _ _ Region) as [-> ->].
    rewrite TP. right. cbn [addr global_id]; lia.
  - intros b reg d obj Region Other Apart.
    destruct (restricted_lookup kind _ _ Region) as [-> _].
    destruct (restricted_lookup kind _ _ Other) as [-> _]. contradiction.
  - intros b reg Region. destruct (restricted_lookup kind _ _ Region) as [-> ->].
    destruct kind; vm_compute; discriminate.
  - intros b reg Region. destruct (restricted_lookup kind _ _ Region) as [-> ->].
    destruct kind; constructor; try reflexivity; try discriminate; cbn [addr global_id]; lia.
  - intros r [<-|[]]. destruct kind.
    + apply EmptyRoot.
    + exact (RegionRoot (restricted_memory ReadGrant) (fun _ => true)
        (global_id 8192) (restricted_region ReadGrant) eq_refl).
    + exact (RegionRoot (restricted_memory FreedGrant) (fun _ => false)
        (global_id 8192) (restricted_region FreedGrant) eq_refl).
Qed.

(** ## Excluding every attempt

    The null and read-only grants cannot justify any
    payload write. The remaining grant names a region
    with no room for even one byte. *)

Lemma restricted_roots kind n p :
  no_writable_roots count_bounds (restricted_world kind n p).
Proof.
  intros root obj [<-|[]] Own Region. destruct kind; try discriminate Own.
  destruct (restricted_lookup FreedGrant _ _ Region) as [_ ->]. reflexivity.
Qed.

Theorem no_restricted_store kind n p rt hs tick v :
  poll_contract count_bounds (restricted_world kind n p) rt ->
  ~ arrives rt hs repeat_entry repeat_code (restricted_machine kind n p) tick 37 v.
Proof.
  intro Contract. destruct audited_count as (_ & ABI & _).
  assert (At : nth_error repeat_code 37 = Some count_store) by (vm_compute; reflexivity).
  unfold count_store in At.
  exact (no_payload_write _ _ _ _ _ hs tick 37 v _ _ _
    (Ordinary (IStore S64 RBX (mkAddress RAX 0))) (mkAddress RAX 0) 8
    (abi_safe _ _ _ ABI) (restricted_layout _ _ _) Contract
    (restricted_roots _ _ _) At eq_refl eq_refl eq_refl).
Qed.

Lemma restricted_data_outside kind n p x :
  8192 <= x < 8208 -> outside_writes count_bounds (restricted_world kind n p) x.
Proof.
  intro Span. apply (no_writable_outside _ _ _ (restricted_layout _ _ _) (restricted_roots _ _ _)).
  - right. change (4104 <= x). lia.
  - right. change (6144 + 24 <= x). lia.
Qed.

Theorem restricted_data_untouched kind n p rt hs tick pc v x :
  poll_identity rt -> 8192 <= x < 8208 ->
  arrives rt hs repeat_entry repeat_code (restricted_machine kind n p) tick pc v ->
  bytes v x = bytes (restricted_machine kind n p) x.
Proof.
  intros Identity Span Seen. destruct audited_count as (_ & ABI & _).
  exact (arrival_byte _ _ _ _ rt hs x (abi_safe _ _ _ ABI) (restricted_layout kind n p)
    (identity_contract _ _ _ Identity) (restricted_data_outside _ _ _ _ Span)
    (identity_outside _ _ _ Identity) _ _ _ Seen).
Qed.

(** ## The reported pair

    At address 8192 the IR distinguishes a missing
    capability, a read-only object and a store past an
    empty upper bound. The machine calls the same reporter
    in all three cases, with the original address and bound. *)

Definition restricted_fault kind :=
  match kind with
  | MissingGrant => NullCapability
  | ReadGrant => Readonly
  | FreedGrant => OutOfBounds
  end.

Local Definition denied_run kind :=
  run_loop 100 returning_poll clear_flags repeat_entry repeat_code (restricted_machine kind 1 8192).

Example reports_without_writing kind :
  match denied_run kind with
  | Some (why,t,tr) =>
      why = AccessFailure /\
      get_reg S64 RDI t = 8192 /\ get_reg S64 RSI t = restricted_base kind /\
      writes_from (restricted_machine kind 1 8192) tr = [] /\
      read_at S64 (bytes t) 8192 = 37
  | None => False
  end.
Proof. destruct kind; vm_compute; repeat split. Qed.

Local Opaque run_loop repeat_code.

Theorem audited_denial kind :
  let w := restricted_world kind 1 8192 in
  well_placed count_bounds w /\
  poll_contract count_bounds w returning_poll /\
  access_res (objects w) 8192 (authority w RCX) 8 Write 1 = Some (RTrap (restricted_fault kind)) /\
  exists t tr,
    run_loop 100 returning_poll clear_flags repeat_entry repeat_code (initial w) =
      Some (AccessFailure,t,tr) /\
    intact count_bounds w t /\
    get_reg S64 RDI t = 8192 /\ get_reg S64 RSI t = restricted_base kind /\
    writes_from (initial w) tr = [] /\ read_at S64 (bytes t) 8192 = 37.
Proof.
  intro w. pose proof (restricted_layout kind 1 8192) as Layout.
  pose proof (identity_contract count_bounds w _ returning_identity) as Contract.
  split; [exact Layout|]. split; [exact Contract|].
  split; [destruct kind; reflexivity|].
  pose proof (reports_without_writing kind) as Report.
  destruct (denied_run kind) as [[[why t] tr]|] eqn:Run; [|contradiction].
  destruct Report as [-> Values]. unfold denied_run in Run.
  exists t,tr. split; [exact Run|]. split; [|exact Values].
  destruct audited_count as (_ & ABI & _).
  exact (abi_run_loop _ _ _ w returning_poll clear_flags 100 AccessFailure t tr
    ABI Layout Contract Run).
Qed.
