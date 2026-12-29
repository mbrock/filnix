(** We construct a caller that can run both pointer stores.
    Each object has a shadow array, and the marking flag
    lies outside both objects and both arrays. We can
    remove one byte of payload or metadata while keeping
    the two object headers fully mapped. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Checks Amd64Flow Amd64Procedure Amd64Barrier Amd64NativeHeap
  Amd64AuditWorld Amd64AuditX87 Amd64AuditCheck Amd64AuditRegisters Amd64AuditShadowLayout
  Amd64AuditWriteLayout Amd64AuditWritePermission Amd64AuditWriteExamples.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The objects

    The destination contains two words and the source
    contains one. We give the caller arbitrary addresses
    for both pointers and fixed [[lower]] words. The
    initial value in the second destination slot points
    to the start of the destination itself. *)

Definition write_bytes mark :=
  let b := write_at S64 zero_bytes 4104 24576 in
  let b := write_at S64 b 6144 2048 in
  let b := write_at S64 b 6160 4624 in
  let b := write_at S64 b 8176 8208 in
  let b := write_at S64 b 8184 16384 in
  let b := write_at S64 b 8192 37 in
  let b := write_at S64 b 8200 8192 in
  let b := write_at S64 b 12272 12296 in
  let b := write_at S64 b 12280 20480 in
  let b := write_at S64 b 12288 91 in
  let b := write_at S64 b 16392 8192 in
  write_at S32 b 28672 mark.

Definition write_map hole x :=
  ((4016 <=? x) && (x <? 4112)) || ((6144 <=? x) && (x <? 6168)) ||
  ((8176 <=? x) && (x <? 8192)) || ((12272 <=? x) && (x <? 12288)) ||
  ((((8192 <=? x) && (x <? 8208)) || ((12288 <=? x) && (x <? 12296)) ||
    ((16384 <=? x) && (x <? 16400)) || ((20480 <=? x) && (x <? 20488)) ||
    ((28672 <=? x) && (x <? 28676))) && negb (x =? hole)).

Definition write_machine dst src mark hole :=
  mkMachine (fun r => match r with
    | RSP => 4104 | RBP => 4608 | RDI => 6144 | RCX => 8192 | RDX => dst
    | R8 => src | R9 => 12288 | RBX => 17 | R12 => 18 | R13 => 19 | R14 => 20 | R15 => 21
    | _ => 0 end)
    (fun _ => false) (write_bytes mark) (write_map hole).

Definition write_dest := mkRegion (global_id 8192) 8208 Heap Live.
Definition write_src := mkRegion (global_id 12288) 12296 Heap Live.
Definition write_objects := mkMem zero_bytes [write_dest;write_src] (fun _ => CNone).

Definition write_world dst src mark hole :=
  World (write_machine dst src mark hole) write_objects
    (fun _ => false) (fun r => match r with RCX => Obj (global_id 8192) | R9 => Obj (global_id 12288) | _ => CNone end).

Lemma write_regions b obj :
  object_region b (m_regions write_objects) = Some obj ->
  (b = global_id 8192 /\ obj = write_dest) \/ (b = global_id 12288 /\ obj = write_src).
Proof.
  cbn [m_regions write_objects object_region write_dest write_src r_id].
  destruct (oid_eqb (global_id 8192) b) eqn:First.
  - apply oid_eqb_eq in First. intro Found. injection Found as <-. auto.
  - destruct (oid_eqb (global_id 12288) b) eqn:Second; [|discriminate].
    apply oid_eqb_eq in Second. intro Found. injection Found as <-. auto.
Qed.

Lemma write_placed clear dst src mark hole :
  well_placed (write_bounds clear) (write_world dst src mark hole).
Proof.
  assert (SP : sp (write_world dst src mark hole) = 4104) by reflexivity.
  assert (TP : thread (write_world dst src mark hole) = 6144) by reflexivity.
  constructor.
  - rewrite SP. destruct clear; cbn [write_bounds stack_depth]; lia.
  - rewrite SP. vm_compute. discriminate.
  - rewrite TP. vm_compute. discriminate.
  - rewrite SP,TP. right. lia.
  - intros b reg Region. destruct (write_regions _ _ Region) as [[-> ->]|[-> ->]];
      rewrite SP; right; cbn [addr global_id]; try congruence; lia.
  - intros b reg Region. destruct (write_regions _ _ Region) as [[-> ->]|[-> ->]];
      rewrite TP; right; cbn [addr global_id]; try congruence; lia.
  - intros b reg d obj Region Other Apart.
    destruct (write_regions _ _ Region) as [[-> ->]|[-> ->]];
      destruct (write_regions _ _ Other) as [[-> ->]|[-> ->]];
      cbn [write_dest write_src r_end]; cbn [addr global_id]; try congruence; lia.
  - intros b reg Region. destruct (write_regions _ _ Region) as [[-> ->]|[-> ->]];
      vm_compute; discriminate.
  - intros b reg Region. destruct (write_regions _ _ Region) as [[-> ->]|[-> ->]];
      constructor; try reflexivity; try discriminate; cbn [addr global_id]; try congruence; lia.
  - intros r Member. destruct clear.
    + destruct Member as [<-|[]]. exact (RegionRoot write_objects (fun _ => false)
        (global_id 8192) write_dest eq_refl).
    + destruct Member as [<-|[<-|[]]].
      * exact (RegionRoot write_objects (fun _ => false) (global_id 8192) write_dest eq_refl).
      * exact (RegionRoot write_objects (fun _ => false) (global_id 12288) write_src eq_refl).
Qed.

(** ## Two disjoint arrays

    We place the arrays at 16384 and 20480. The caller
    does not use boxes. The second slot in the first
    array is eight bytes above its base. *)

Definition write_storage :=
  ShadowStorage (fun b => if b =? 8192 then 16384 else 20480) (fun _ => False).

Lemma write_zone clear dst src mark hole p n :
  16384 <= p -> 0 <= n -> p+n <= 32768 ->
  metadata_zone (write_bounds clear) (write_world dst src mark hole) p n.
Proof.
  intros Lo Size Hi.
  assert (SP : sp (write_world dst src mark hole) = 4104) by reflexivity.
  assert (TP : thread (write_world dst src mark hole) = 6144) by reflexivity.
  unfold metadata_zone. rewrite SP, TP. repeat (split; [lia|]).
  intros b obj Found. destruct (write_regions _ _ Found) as [[-> ->]|[-> ->]];
    cbn [write_dest write_src r_end addr global_id]; right; lia.
Qed.

Lemma write_shadow clear dst src mark hole :
  shadow_layout (write_bounds clear) (write_world dst src mark hole) write_storage.
Proof.
  constructor.
  - intros b obj Found. destruct (write_regions _ _ Found) as [[-> ->]|[-> ->]]; reflexivity.
  - intros b obj Found Array. destruct (write_regions _ _ Found) as [[-> ->]|[-> ->]];
      apply write_zone; vm_compute; discriminate.
  - intros b obj p Found Array Begin End Aligned.
    destruct (write_regions _ _ Found) as [[-> ->]|[-> ->]]; cbn [addr global_id] in Begin.
    + change (p+8 <= 8208) in End.
      pose proof (Z.div_mod p 8 ltac:(lia)).
      assert (Cases : p = 8192 \/ p = 8200) by lia.
      destruct Cases as [->| ->]; vm_compute; congruence.
    + change (p+8 <= 12296) in End. replace p with 12288 by lia. vm_compute. congruence.
  - contradiction.
Qed.

Lemma write_separate dst src mark hole b obj :
  object_region b (m_regions write_objects) = Some obj ->
  separate_shadow (write_world dst src mark hole) write_storage b obj.
Proof.
  intro Found. split; [|contradiction].
  intros c other Region Apart Present.
  destruct (write_regions _ _ Found) as [[-> ->]|[-> ->]];
    destruct (write_regions _ _ Region) as [[-> ->]|[-> ->]]; try contradiction.
  - left. vm_compute. discriminate.
  - right. vm_compute. discriminate.
Qed.

Theorem write_layout clear dst src mark hole :
  store_layout (write_bounds clear) (write_world dst src mark hole) write_storage.
Proof.
  constructor.
  - apply write_shadow.
  - intros r Member. destruct clear.
    + destruct Member as [<-|[]]. reflexivity.
    + destruct Member as [<-|[<-|[]]]; reflexivity.
  - intros root p Grant. split.
    + unfold write_storage. cbn [array_base]. destruct (_ =? _); discriminate.
    + intros obj Found. now apply write_separate.
Qed.

(** ## The returning barrier

    Our test barrier clobbers the scratch registers used
    in the pointer store. The procedure must recover
    its arguments and saved array after the call. *)

Definition write_clobber v :=
  set_reg S64 RAX 51 (set_reg S64 RCX 52 (set_reg S64 RDX 53
   (set_reg S64 RSI 54 (set_reg S64 RDI 55 (set_reg S64 R8 56 (set_reg S64 R9 57 v)))))).

Definition write_linkage :=
  mkLinkage (fun label => if String.eqb label marking_symbol then Some 28672 else Some 49152)
    (fun name v => if String.eqb name barrier_helper then Some (write_clobber v) else None) no_stops.

Lemma marking_separate dst src mark hole x :
  28672 <= x < 28676 -> ~shadow_byte (write_world dst src mark hole) write_storage x.
Proof.
  intros Inside [(b & obj & Found & Array & Byte)|(box & [] & Byte)].
  destruct (write_regions _ _ Found) as [[-> ->]|[-> ->]].
  - change (16384 <= x < 16384+16) in Byte. lia.
  - change (20480 <= x < 20480+8) in Byte. lia.
Qed.

Theorem write_runtime clear dst src mark hole :
  store_runtime (write_bounds clear) (write_world dst src mark hole) write_storage write_linkage.
Proof.
  constructor.
  - intros v t Thread Call. discriminate Call.
  - exists 28672. split; [reflexivity|]. split; [apply write_zone; lia|apply marking_separate].
  - intros v t Inputs Call. change (Some (write_clobber v) = Some t) in Call.
    injection Call as <-. split.
    + intros r Other. destruct r; try reflexivity; exfalso; apply Other;
        unfold caller_saved; simpl; tauto.
    + split; [apply preserves_same; reflexivity|intros x Inside; reflexivity].
Qed.

Lemma write_x87 helpers : x87_contract helpers write_linkage.
Proof.
  intros name v t Member Call.
  cbn [write_linkage call_helper] in Call.
  destruct (String.eqb name barrier_helper) in Call; [|discriminate].
  injection Call as <-. reflexivity.
Qed.
