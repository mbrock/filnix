(** We construct a caller for the two-step dereference.
    Its only input root names a read-only pointer slot
    at 8192. The address in the slot is arbitrary.
    The [[lower]] word, if present, names a different
    object at 12288.

    We allow the target to be live or freed. The caller
    may also withhold one byte of payload or metadata.
    This lets us test faults without weakening any
    assumption about the object headers. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Checks Amd64Flow Amd64Procedure Amd64LoopAttempt Amd64NativeHeap
  Amd64AuditWorld Amd64AuditCheck Amd64AuditShadowLayout Amd64AuditShadowRoots
  Amd64AuditDerefExamples.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The slot and its target

    An unboxed word and a tagged reference to a [[box]]
    can convey the same lower bound. If the array is
    absent or the entry has been cleared, the pointer
    carries a zero lower word. *)

Inductive lower_form := Unboxed | Boxed | NoArray | Cleared.

Definition source_array form := match form with NoArray => 0 | _ => 16384 end.

Definition slot_contents form :=
  match form with Unboxed => 12288 | Boxed => 20481 | _ => 0 end.

Definition target_lower form :=
  match form with Unboxed | Boxed => 12288 | _ => 0 end.

Definition target_end (dead : bool) := if dead then 12288 else 12296.

Definition follow_bytes form dead address :=
  let b := write_at S64 zero_bytes 4104 24576 in
  let b := write_at S64 b 6144 2048 in
  let b := write_at S64 b 6160 4624 in
  let b := write_at S64 b 8176 8200 in
  let b := write_at S64 b 8184 (source_array form + 2 * 2^48) in
  let b := write_at S64 b 8192 address in
  let b := write_at S64 b 12272 (target_end dead) in
  let b := write_at S64 b 12280 (if dead then 4 * 2^48 else 0) in
  let b := write_at S64 b 12288 91 in
  let b := write_at S64 b 16384 (slot_contents form) in
  let b := write_at S64 b 20480 777 in
  write_at S64 b 20488 12288.

Definition follow_map hole x :=
  ((4032 <=? x) && (x <? 4112)) || ((6144 <=? x) && (x <? 6168)) ||
  ((8176 <=? x) && (x <? 8192)) || ((12272 <=? x) && (x <? 12288)) ||
  ((((8192 <=? x) && (x <? 8200)) || ((12288 <=? x) && (x <? 12296)) ||
    ((16384 <=? x) && (x <? 16392)) || ((20480 <=? x) && (x <? 20496))) &&
    negb (x =? hole)).

Definition follow_machine form dead address hole :=
  mkMachine (fun r => match r with
    | RSP => 4104 | RBP => 4608 | RDI => 6144 | RCX | RDX => 8192
    | RBX => 17 | R12 => 18 | R13 => 19 | R14 => 20 | R15 => 21
    | _ => 0 end)
    (fun _ => false) (follow_bytes form dead address) (follow_map hole).

Definition source_object := mkRegion (global_id 8192) 8200 Heap Live.
Definition target_object dead :=
  mkRegion (global_id 12288) (target_end dead) Heap (if dead then Freed else Live).

Definition follow_objects dead :=
  mkMem zero_bytes [source_object;target_object dead] (fun _ => CNone).

Definition follow_world form dead address hole :=
  World (follow_machine form dead address hole) (follow_objects dead)
    (fun b => oid_eqb b (global_id 8192)) (fun r => match r with RCX => Ro (global_id 8192) | _ => CNone end).

Lemma follow_regions dead b obj :
  object_region b (m_regions (follow_objects dead)) = Some obj ->
  (b = global_id 8192 /\ obj = source_object) \/ (b = global_id 12288 /\ obj = target_object dead).
Proof.
  cbn [m_regions follow_objects object_region source_object target_object r_id].
  destruct (oid_eqb (global_id 8192) b) eqn:First.
  - apply oid_eqb_eq in First. intro Found. injection Found as <-. auto.
  - destruct (oid_eqb (global_id 12288) b) eqn:Second; [|discriminate].
    apply oid_eqb_eq in Second. intro Found. injection Found as <-. auto.
Qed.

(** ## Protecting the object headers

    Each object has a sixteen-byte header. Freeing
    the target moves its upper bound down to its base
    and sets the free bit without releasing the header. *)

Theorem follow_placed form dead address hole :
  well_placed follow_bounds (follow_world form dead address hole).
Proof.
  assert (SP : sp (follow_world form dead address hole) = 4104) by reflexivity.
  assert (TP : thread (follow_world form dead address hole) = 6144) by reflexivity.
  constructor.
  - rewrite SP. change (8 <= 72 <= 4104). lia.
  - rewrite SP. vm_compute. discriminate.
  - rewrite TP. vm_compute. discriminate.
  - rewrite SP,TP. right. lia.
  - intros b reg Region. destruct (follow_regions _ _ _ Region) as [[-> ->]|[-> ->]];
      rewrite SP; right; cbn [addr global_id]; try congruence; lia.
  - intros b reg Region. destruct (follow_regions _ _ _ Region) as [[-> ->]|[-> ->]];
      rewrite TP; right; cbn [addr global_id]; try congruence; lia.
  - intros b reg d obj Region Other Apart.
    destruct (follow_regions _ _ _ Region) as [[-> ->]|[-> ->]];
      destruct (follow_regions _ _ _ Other) as [[-> ->]|[-> ->]];
      cbn [source_object target_object target_end r_end]; destruct dead; cbn [addr global_id]; try congruence; lia.
  - intros b reg Region. destruct (follow_regions _ _ _ Region) as [[-> ->]|[-> ->]];
      destruct dead; vm_compute; discriminate.
  - intros b reg Region. destruct (follow_regions _ _ _ Region) as [[-> ->]|[-> ->]].
    + destruct form; constructor; try reflexivity; try discriminate; cbn [addr global_id]; try congruence; lia.
    + destruct dead; constructor; try reflexivity; try discriminate; cbn [addr global_id]; try congruence; lia.
  - intros r [<-|[]]. exact (RegionRoot (follow_objects dead) (fun b => oid_eqb b (global_id 8192))
                            (global_id 8192) source_object eq_refl).
Qed.
(** ## The initial shadow storage

    The sole shadow array occupies one word at
    16384. Its only possible tag selects the box
    at 20480. The second word of that box supplies
    the target's lower bound. *)

Definition follow_storage form :=
  ShadowStorage (fun b => if b =? 8192 then source_array form else 0)
    (fun box => box = 20480).

Lemma follow_zone form dead address hole p n :
  16384 <= p -> 0 <= n -> p+n <= 20496 ->
  metadata_zone follow_bounds (follow_world form dead address hole) p n.
Proof.
  intros Begin Size End.
  assert (SP : sp (follow_world form dead address hole) = 4104) by reflexivity.
  assert (TP : thread (follow_world form dead address hole) = 6144) by reflexivity.
  unfold metadata_zone. rewrite SP,TP. split; [lia|]. split; [lia|]. split; [lia|].
  split; [right; lia|]. split; [right; lia|].
  intros b obj Found. destruct (follow_regions _ _ _ Found) as [[-> ->]|[-> ->]];
    destruct dead; right; cbn [source_object target_object target_end r_end addr global_id]; lia.
Qed.

Lemma follow_shadow form dead address hole :
  shadow_layout follow_bounds (follow_world form dead address hole) (follow_storage form).
Proof.
  constructor.
  - intros b obj Found. destruct (follow_regions _ _ _ Found) as [[-> ->]|[-> ->]].
    + destruct form; reflexivity.
    + destruct dead; reflexivity.
  - intros b obj Found Array. destruct (follow_regions _ _ _ Found) as [[-> ->]|[-> ->]].
    + destruct form; try contradiction; apply follow_zone; vm_compute; discriminate.
    + contradiction.
  - intros b obj p Found Array Begin End Aligned.
    destruct (follow_regions _ _ _ Found) as [[-> ->]|[-> ->]]; [|contradiction].
    cbn [addr global_id] in Begin. change (p+8 <= 8200) in End. replace p with 8192 by lia.
    destruct form; vm_compute; congruence.
  - intros box Box. change (box = 20480) in Box. subst box. apply follow_zone; lia.
Qed.

Lemma follow_lower form dead address hole :
  initial_lower (follow_world form dead address hole) (follow_storage form) 8192 8192 =
    target_lower form.
Proof. destruct form; reflexivity. Qed.

Theorem follow_roots form dead address hole :
  shadow_roots (follow_world form dead address hole) (follow_storage form).
Proof.
  intros b obj p Found Begin End Aligned.
  destruct (follow_regions _ _ _ Found) as [[-> ->]|[-> ->]].
  - cbn [addr global_id] in Begin |- *. change (p+8 <= 8200) in End. replace p with 8192 by lia. rewrite follow_lower.
    destruct form.
    1,2: eexists; exact (RegionRoot (follow_objects dead) (fun b => oid_eqb b (global_id 8192))
                            (global_id 12288) (target_object dead) eq_refl).
    all: exists CNone; apply EmptyRoot.
  - exists CNone. apply EmptyRoot.
Qed.

(** ## Reporting a rejected access

    We assign distinct addresses to the descriptors
    of the two checks. A failure at the second check
    must use the descriptor for an ordinary integer
    read, even when the lower word is null. *)

Definition follow_runtime :=
  mkLinkage (fun label => match label with
    | ".Lfollow..origin_c" => Some 49152
    | ".Lfollow..chk.8.0.1" => Some 49216
    | ".Lfollow..chk.8.0.8" => Some 49248
    | _ => None
    end) (fun _ _ => None) no_stops.

Lemma follow_contract form dead address hole :
  poll_contract follow_bounds (follow_world form dead address hole) follow_runtime /\
  shadow_poll (follow_world form dead address hole) (follow_storage form) follow_runtime.
Proof.
  split.
  - intros v t Thread Call. discriminate Call.
  - intros x Byte v t Thread Call. discriminate Call.
Qed.
