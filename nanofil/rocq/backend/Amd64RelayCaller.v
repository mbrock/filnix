(** A relay takes the pointer in RDX and RCX
    and the counter in R8. Its checks have a
    definite outcome for every object table
    represented by the native caller. Even a
    null capability or a wrapped address picks
    one of the three interpreter paths. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Semantics Validate.
From Backend Require Import Amd64Word Amd64Machine Amd64Checks Amd64NativeHeap
  Amd64AuditWorld Amd64AuditArea Amd64AuditAccess Amd64PatchCode
  Amd64WordMoves Amd64MovesIR Amd64BufferCaller Amd64ByteAgreement
  Amd64CopyLoop Amd64CopyCode Amd64CursorLoopVisits Amd64CopyIRCount Amd64CopyIR Amd64CopyCaller
  Amd64Access Amd64Overlay Amd64Relay Amd64RelayFuse Amd64RelayLayout
  Amd64RelayPermission Amd64RelayIR.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma empty_after_free a w :
  well_placed a w -> freed_empty (m_regions (objects w)).
Proof.
  intros Layout base obj Here.
  exact (freed_end _ _ _ _ (entry_headers _ _ Layout base obj Here)).
Qed.

Lemma root_check_decision a w root addr n need alignment :
  well_placed a w -> In root (root_registers a) ->
  let check := access_res (objects w) addr (authority w root) n need alignment in
  check = Some ok \/ exists why, check = Some (RTrap why).
Proof.
  intros Layout Member.
  pose proof (entry_roots _ _ Layout root Member) as Root.
  destruct Root as [|base reg Region].
  - right. now exists NullCapability.
  - unfold object_cap. destruct (read_only w base);
      unfold access_res, cap_access_res; rewrite Region;
      destruct ((_ <=? _) && (_ <=? _)); try (right; now exists OutOfBounds).
    all: destruct need; cbn [readonly_access_res]; try (right; now exists Readonly).
    all: unfold aligned_res; destruct (addr mod alignment =? 0);
      [now left|right; now exists Misaligned].
Qed.

Definition relay_input_path d w := relay_path (objects w) (buffer_argument w) d.
Definition relay_inv w d := relay_grant (objects w) (buffer_argument w) d.
Definition relay_check_read w := relay_read_result (objects w) (buffer_argument w).
Definition relay_check_write w d := relay_write_result (objects w) (buffer_argument w) d.

Theorem relay_decision d w :
  well_placed relay_bounds w -> exists path, relay_input_path d w path.
Proof.
  intro Layout.
  destruct (root_check_decision _ _ RCX (buffer_base w) 8 Read 1 Layout (or_introl eq_refl))
    as [Load|[why Denied]].
  - destruct (root_check_decision _ _ RCX (raw_address (buffer_base w) d) 8 Write 1
      Layout (or_introl eq_refl)) as [Store|[why Denied]].
    + exists None. exact (RelayGranted (objects w) (buffer_argument w) d Load Store).
    + exists (Some (Write,why)). exact (RelayWriteTrap (objects w) (buffer_argument w) d _ Load Denied).
  - exists (Some (Read,why)). exact (RelayReadTrap (objects w) (buffer_argument w) d _ Denied).
Qed.

Lemma relay_granted w d :
  well_placed relay_bounds w ->
  relay_check_read w = Some ok -> relay_check_write w d = Some ok ->
  relay_inv w d.
Proof.
  intros Layout Load Store. constructor.
  - exact (addresses_fit _ _ Layout).
  - exact (empty_after_free _ _ Layout).
  - exact Load.
  - exact Store.
Qed.

Definition relay_run d ws w := run_relay d ws (objects w) (buffer_argument w) (copy_input w).
Definition relay_after d ws w :=
  relay_memory d ws (objects w) (buffer_argument w) (copy_input w).

Theorem relay_observed d ws w path :
  -2147483648 <= d <= 2147483647 -> valid (relay_module d ws) = Some true ->
  well_placed relay_bounds w -> relay_input_path d w path ->
  forall fuel, trips_left (copy_input w) + 2 <= fuel ->
  forall memory result, relay_run d ws w fuel memory result <->
     memory = relay_after d ws w path /\ result = relay_answer path.
Proof.
  intros Fits Valid Layout Path.
  exact (relay_interpreted d ws (objects w) (buffer_argument w) (copy_input w) path Fits Valid (copy_input_range w)
    (get_reg_range S64 RDX (initial w)) (addresses_fit _ _ Layout)
    (empty_after_free _ _ Layout) Path).
Qed.


(** ## The payload bytes

    A successful read puts all eight bytes
    inside one object. No native mapping
    assumption enters this argument. *)

Lemma relay_read_cells w :
  well_placed relay_bounds w -> relay_check_read w = Some ok ->
  forall i, 0 <= i < 8 -> payload_cell w (buffer_base w + i).
Proof.
  intros Layout Load i Range.
  destruct (root_payload _ _ RCX (buffer_base w) 8 Read 1 Layout (or_introl eq_refl) Load)
    as (root & reg & Member & Found & Bounds & Last & _).
  pose proof (root_address _ _ _ Layout Member). exists (root_id w root),reg. split; [exact Found|]. lia.
Qed.

Lemma relay_shift_ok w d :
  -2147483648 <= d <= 2147483647 -> relay_inv w d ->
  raw_address (buffer_base w) d = buffer_base w + d.
Proof.
  intros Fits [Small Empty Load Store].
  exact (relay_no_wrap _ (buffer_argument w) d Fits Small Load Store).
Qed.
