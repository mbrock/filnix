(** We prove the two reads that use a pointer fetched
    from memory. The first loads an upper bound from
    the header of the object named by the [[lower]]
    word. The second reads the payload if the [[check]]
    succeeds.

    An object that has been freed still has a readable
    header. Its empty extent prevents the second read.
    An unmapped payload can fault even when the object
    grants access. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Checks Amd64Flow Amd64Procedure Amd64Access Amd64Guarded Amd64NativePolicy
  Amd64NativeHeap Amd64NativeObject Amd64AuditWorld Amd64AuditDecode
  Amd64AuditDecodeProof Amd64AuditEffect Amd64AuditIncoming Amd64AuditLoadedGuard.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The upper bound

    The null test before the header read rules out
    the empty root. The remaining case gives an
    object and its original header, including the
    permissions needed to load the upper bound. *)

Lemma nonzero_native_root m ro base c :
  native_root m ro base c -> base <> 0 ->
  exists i obj, addr i = base /\ object_region i (m_regions m) = Some obj /\ c = object_cap i (ro i).
Proof.
  intros Root Nonzero. destruct Root as [|base obj Region]; [contradiction|].
  exists base,obj. auto.
Qed.

Definition fetched_header rt h w l t :=
  let base := get_reg S64 RCX t in
  audit_decode l = Some (Ordinary (ILoad S64 (mkAddress RCX (-16)) RDX)) /\
  native_base t /\
  exists i obj, addr i = base /\ object_region i (m_regions (objects w)) = Some obj /\
    header_at t base obj (read_only w i) /\
    effective_address (mkAddress RCX (-16)) t = base - 16 /\
    procedure_step rt h l t = Some (Continue None,set_reg S64 RDX (r_end obj) t).

Theorem fetched_header_sound rt hs entry code a w storage source n t h l :
  well_placed a w -> intact a w t ->
  loaded_pair rt hs entry code a w storage source n t -> native_base t ->
  audit_decode l = Some (Ordinary (ILoad S64 (mkAddress RCX (-16)) RDX)) ->
  fetched_header rt h w l t.
Proof.
  intros Layout Stable Pair Tests Decode.
  destruct (loaded_root _ _ _ _ _ _ _ _ _ _ Pair) as (c & Root).
  destruct (nonzero_native_root _ _ _ _ Root (proj1 Tests)) as (i & obj & Eq & Found & _).
  pose proof (intact_headers _ _ _ Layout Stable _ _ Found) as H. rewrite Eq in H.
  pose proof (header_reloaded t t _ _ _ eq_refl eq_refl eq_refl
               H) as Header.
  assert (Address : effective_address (mkAddress RCX (-16)) t = get_reg S64 RCX t - 16).
  { unfold effective_address. cbn [address_base address_displacement].
    apply wrap_small. pose proof (lower_range _ _ _ _ Header).
    change (size_modulus S64) with (2^64). lia. }
  split; [exact Decode|]. split; [exact Tests|].
  exists i,obj. split; [exact Eq|]. split; [exact Found|]. split; [exact Header|]. split; [exact Address|].
  rewrite (audit_decode_sound rt h _ _ _ Decode),audit_incoming.
  unfold read_argument. now rewrite Address, (end_mapped _ _ _ _ Header), (end_word _ _ _ _ Header).
Qed.

(** ## The payload

    The second check applies to the address word that
    was actually loaded. We recover permission from
    the corresponding object and identify all the
    bytes of the read. The result includes exactly
    what the machine does when a byte is missing. *)

Definition fetched_payload rt h w l t z dst al :=
  let base := get_reg S64 RCX t in
  let p := get_reg S64 RAX t in
  let width := operand_size z in
  exists i, addr i = base /\ let c := object_cap i (read_only w i) in
  audit_decode l = Some (Ordinary (ILoad z (mkAddress RAX 0) dst)) /\
  native_policy t None width Read al /\
  native_root (objects w) (read_only w) base c /\
  access_res (objects w) p c width Read al = Some ok /\
  (exists obj, object_region i (m_regions (objects w)) = Some obj /\
    r_life obj = Live /\ base <= p /\ p+width <= r_end obj) /\
  0 <= p /\ p+width <= 2^48 /\
  procedure_step rt h l t =
    if accessible z p t then
      Some (Continue None,set_reg z dst (read_at z (bytes t) p) t)
    else None.

Theorem fetched_payload_sound rt hs entry code a w storage source n t h l z dst al :
  well_placed a w -> intact a w t ->
  loaded_pair rt hs entry code a w storage source n t ->
  native_policy t None (operand_size z) Read al ->
  audit_decode l = Some (Ordinary (ILoad z (mkAddress RAX 0) dst)) ->
  fetched_payload rt h w l t z dst al.
Proof.
  intros Layout Stable Pair Tests Decode.
  destruct (loaded_input _ _ _ _ _ _ _ _ _ _ Layout Stable Pair) as (c & Root & Input).
  destruct (nonzero_native_root _ _ _ _ Root (proj1 (proj1 (proj2 Tests)))) as (i & r & Eq & R & ->). exists i. split; [exact Eq|].
  assert (Positive : 0 < operand_size z) by (destruct z; reflexivity).
  destruct (native_live _ _ _ _ _ _ _ Positive eq_refl Input Tests)
    as (id & obj & ro & _ & E & Found & Live & _ & Begin & End).
  assert (id = i) by (unfold object_cap in E; destruct ro,(read_only w i); congruence). subst id.
  pose proof (proj1 (native_permission _ _ _ _ _ _ _ Positive eq_refl Input) Tests) as Permit.
  split; [exact Decode|]. split; [exact Tests|]. split; [exact Root|]. split; [exact Permit|].
  split; [exists obj; exact (conj Found (conj Live (conj Begin End)))|].
  split; [apply get_reg_range|]. split.
  - exact (Z.le_trans _ _ _ End (small_objects _ _ Layout _ _ Found)).
  - rewrite (audit_decode_sound rt h _ _ _ Decode),audit_incoming.
    unfold read_argument, effective_address. cbn [address_base address_displacement].
    rewrite Z.add_0_r, wrap_small by apply get_reg_range. reflexivity.
Qed.

Lemma fetched_header_continues rt h w l t act u :
  fetched_header rt h w l t -> procedure_step rt h l t = Some (act,u) ->
  act = Continue None /\ bytes u = bytes t /\ mapped u = mapped t.
Proof.
  intros (_ & _ & i & obj & Eq & _ & _ & _ & Step) Run.
  rewrite Step in Run. injection Run as <- <-. repeat split.
Qed.

Lemma fetched_payload_continues rt h w l t z dst al act u :
  fetched_payload rt h w l t z dst al -> procedure_step rt h l t = Some (act,u) ->
  act = Continue None /\ bytes u = bytes t /\ mapped u = mapped t.
Proof.
  intros (id & Eq & _ & _ & _ & _ & _ & _ & _ & Step) Run.
  rewrite Step in Run. destruct (accessible _ _ _); [|discriminate].
  injection Run as <- <-. repeat split.
Qed.
