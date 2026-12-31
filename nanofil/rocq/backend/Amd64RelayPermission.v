(** A relay first reads a word, then writes it at
    a second address with the same [[capability]].
    The read supplies bounds at the first address.
    A successful write proves that the object is
    writable, so the loop can also write back at
    the first address without another check. *)

From Stdlib Require Import List String Bool ZArith Lia Relations.Relation_Operators.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Ops Semantics Coverage Validate.
From Backend Require Import Amd64Word Amd64Memory Amd64ByteIRSteps
  Amd64WordMoves Amd64MovesValid Amd64MovesIR Amd64MovesFuse Amd64CopyLoop Amd64CopyFuse
  Amd64CursorLoopVisits Amd64CopyIRStep Amd64CopyIRCount Amd64CopyEvidence Amd64Relay
  Amd64Access Amd64IR Amd64Overlay Amd64TwinWords Amd64TwinValid Amd64RelayFuse
  Amd64RelayEvidence Amd64CountedIR.
From Nanofil Require Identity Renew.
From Nanofil Require Import IRNotation.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition relay_move d to := Move Write (delta d to).

Definition relay_moves d ws := moves 0 d (map (relay_move d) ws).

Lemma same_relay_moves d ws :
  relay_moves d (map (relay_at d) ws) = relay_moves d ws.
Proof.
  unfold relay_moves. rewrite map_map. f_equal.
  apply map_ext. intro to. unfold relay_at. destruct (d =? 0) eqn:Zero; [|reflexivity].
  apply Z.eqb_eq in Zero. subst d. now destruct to.
Qed.

Definition relay_pointer p d := mkPtr (raw_address (ptr_addr p) d) (ptr_cap p).
Definition relay_read_result m p := access_res m (ptr_addr p) (ptr_cap p) 8 Read 1.
Definition relay_write_result m p d := access_res m (raw_address (ptr_addr p) d) (ptr_cap p) 8 Write 1.

Lemma relay_zero p :
  0 <= ptr_addr p < 2 ^ 64 -> raw_address (ptr_addr p) 0 = ptr_addr p.
Proof. unfold raw_address. rewrite Z.add_0_r. apply Z.mod_small. Qed.

Lemma relay_word p d : raw_address (raw_address (ptr_addr p) d) 0 = raw_address (ptr_addr p) d.
Proof. unfold raw_address. rewrite Z.add_0_r. apply Z.mod_mod. lia. Qed.

Lemma relay_writable m p d :
  relay_read_result m p = Some ok -> relay_write_result m p d = Some ok ->
  access_res m (ptr_addr p) (ptr_cap p) 8 Write 1 = Some ok.
Proof.
  unfold relay_read_result, relay_write_result, access_res, cap_access_res.
  destruct (ptr_cap p) as [|base|base| | | | ]; try discriminate.
  - auto.
  - destruct (object_region base (m_regions m)); [|discriminate].
    intros _ H. destruct ((_ <=? _) && (_ <=? _)) in H; discriminate.
Qed.

Lemma relay_no_wrap m p d :
  -2147483648 <= d <= 2147483647 ->
  objects_fit (m_regions m) ->
  relay_read_result m p = Some ok -> relay_write_result m p d = Some ok ->
  raw_address (ptr_addr p) d = ptr_addr p + d.
Proof.
  intros Fits Small ReadOk WriteOk.
  pose proof (allowed_bounds m p 8 (conj Small (relay_writable m p d ReadOk WriteOk))) as P.
  pose proof (allowed_bounds m (relay_pointer p d) 8 (conj Small WriteOk)) as Q.
  cbn [relay_pointer ptr_addr] in Q.
  unfold raw_address in *. pose proof (Z.div_mod (ptr_addr p + d) (2^64) ltac:(lia)).
  lia.
Qed.

Lemma renew_relay m p result :
  relay_read_result m p = Some ok ->
  access_res m (ptr_addr p) (ptr_cap p) 8 Write 1 = Some result ->
  renew_res result p m = Some (checked_res result (WPtr p)).
Proof.
  unfold relay_read_result, access_res, cap_access_res.
  destruct (ptr_cap p) as [|base|base| | | | ]; try discriminate;
    destruct (object_region base (m_regions m)) as [reg|]; try discriminate;
    destruct ((_ <=? _) && (_ <=? _)); try discriminate;
    cbn [readonly_access_res]; unfold aligned_res; rewrite Z.mod_1_r;
    intros _ H; injection H as <-; reflexivity.
Qed.

(** ## What the next comparison can assume

    We keep the original read permission when
    the pointer moves. The displacement and the
    selected bound come from the validator. They
    also justify the native guard on a failing store. *)

Lemma relay_prior_for m p d side :
  0 <= ptr_addr p < 2 ^ 64 -> objects_fit (m_regions m) -> freed_empty (m_regions m) ->
  relay_read_result m p = Some ok -> justified_second d side ->
  prior_access side m (raw_address (ptr_addr p) d) (ptr_cap p) 8.
Proof.
  intros Range Small Empty Grant Valid. destruct side as [b|]; [|exact I].
  exists m,(ptr_addr p),8,Read,1,d. rewrite relay_zero by exact Range.
  split; [exact Grant|]. split; [exact Small|]. split; [apply Identity.persists_refl|].
  split; [exact Empty|]. split; [apply Z.mod_mod; lia|]. split; [lia|exact Valid].
Qed.


Lemma relay_prior m p d :
  0 <= ptr_addr p < 2 ^ 64 -> objects_fit (m_regions m) -> freed_empty (m_regions m) ->
  relay_read_result m p = Some ok -> justified_second d (relay_side d) ->
  prior_access (relay_side d) m (raw_address (ptr_addr p) d) (ptr_cap p) 8.
Proof. exact (relay_prior_for m p d (relay_side d)). Qed.

(** ## The permissions that survive a trip

    A store can change a future load. It cannot
    change either permission because the object
    table lives outside the payload. *)

Record relay_grant m p d : Prop := {
  relay_small : objects_fit (m_regions m);
  relay_empty : freed_empty (m_regions m);
  relay_load_ok : relay_read_result m p = Some ok;
  relay_store_ok : relay_write_result m p d = Some ok
}.

Lemma same_relay_grant m m' p d :
  m_regions m' = m_regions m -> relay_grant m p d -> relay_grant m' p d.
Proof.
  intros Same [Small Empty Load Store].
  constructor; unfold relay_read_result, relay_write_result, access_res; now rewrite Same.
Qed.

Lemma relay_source_ok m p d :
  relay_grant m p d -> span_allowed m p 8.
Proof.
  intros [Small Empty Load Store]. exact (conj Small (relay_writable m p d Load Store)).
Qed.

Lemma relay_range m p d :
  relay_grant m p d -> 0 <= ptr_addr p < 2 ^ 64.
Proof.
  intro Grant. pose proof (allowed_bounds m p 8 (relay_source_ok m p d Grant)). lia.
Qed.

Definition relay_target p d to :=
  match to with Base => p | Derived => relay_pointer p d end.

Theorem relay_destination m p d to :
  -2147483648 <= d <= 2147483647 ->
  relay_grant m p d ->
  let q := relay_target p d to in
  ptr_addr q = ptr_addr p + delta d to /\
  raw_address (ptr_addr q) 0 = ptr_addr q /\
  access_res m (ptr_addr q) (ptr_cap q) 8 Write 1 = Some ok.
Proof.
  intros Fits Grant. destruct to; cbn [relay_target relay_pointer ptr_addr ptr_cap delta].
  - rewrite Z.add_0_r. split; [reflexivity|]. split.
    + exact (relay_zero p (relay_range m p d Grant)).
    + exact (proj2 (relay_source_ok m p d Grant)).
  - destruct Grant as [Small Empty Load Store].
    split; [exact (relay_no_wrap m p d Fits Small Load Store)|].
    split; [apply relay_word|exact Store].
Qed.
