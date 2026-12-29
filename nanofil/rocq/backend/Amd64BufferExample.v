(** We give a buffer sixteen bytes whose values are their
    offsets. Changing the pointer or leaving a single byte
    unmapped lets us test the normal return, a denied check
    and a fault in an otherwise authorized transfer. We prove
    that the caller satisfies the hypotheses in each case. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory Validate.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64ProcedureExamples
  Amd64NativeHeap Amd64NativeLoopHeapExamples Amd64AuditWorld Amd64AuditCount
  Amd64AuditCheck Amd64AuditArea Amd64LocationEntry Amd64PatchCode
  Amd64BufferCaller Amd64BufferReport Amd64BufferImage.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition sample_range x := (8192 <=? x) && (x <? 8208).
Definition sample_bytes x :=
  if sample_range x then x - 8192 else read_back_bytes 2048 x.

Definition sample_memory :=
  mkMem sample_bytes [mkRegion (global_id 8192) 8208 Heap Live] (fun _ => CNone).

Definition sample_machine p hole :=
  let v := read_back_machine p 2048 in
  mkMachine (regs v) (flags v) sample_bytes
    (fun x => if sample_range x then negb (x =? hole) else read_back_mapped x).

Definition sample_world p hole :=
  World (sample_machine p hole) sample_memory writable_objects
    (fun r => match r with RCX => Obj (global_id 8192) | _ => CNone end).

Definition sample_linkage :=
  mkLinkage (fun name =>
    if String.eqb name buffer_origin then Some 12288
    else if String.eqb name (buffer_descriptor 16) then Some 12352
    else None) (fun _ _ => None) no_stops.

Definition sample_flags (_ _ : nat) : havoc := fun _ => false.

Lemma sample_layout p hole : well_placed patch_bounds_abi (sample_world p hole).
Proof.
  assert (SP : sp (sample_world p hole) = 4104) by reflexivity.
  assert (TP : thread (sample_world p hole) = 6144) by reflexivity.
  constructor.
  - rewrite SP. change (8 <= 72 <= 4104). lia.
  - rewrite SP. vm_compute. discriminate.
  - rewrite TP. vm_compute. discriminate.
  - rewrite SP,TP. right. lia.
  - intros b r Here. destruct (example_region _ _ Here) as [-> ->]. rewrite SP. right. cbn [addr global_id]; lia.
  - intros b r Here. destruct (example_region _ _ Here) as [-> ->]. rewrite TP. right. cbn [addr global_id]; lia.
  - exact (objects_apart _ _ (count_layout (read_back_machine 8192 2048)
      eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl)).
  - intros b r Here. destruct (example_region _ _ Here) as [-> ->]. vm_compute. discriminate.
  - intros b r Here. destruct (example_region _ _ Here) as [-> ->].
    constructor; try reflexivity; try discriminate; cbn [addr global_id]; lia.
  - intros r [<-|[]].
    exact (RegionRoot sample_memory writable_objects (global_id 8192) (mkRegion (global_id 8192) 8208 Heap Live) eq_refl).
Qed.


Lemma sample_ready p hole : frame_ready 72 (sample_world p hole).
Proof.
  constructor.
  - intros x Range. change (4104 - 72 <= x < 4104 + 8) in Range.
    change ((if sample_range x then negb (x =? hole) else read_back_mapped x) = true).
    unfold sample_range, read_back_mapped.
    rewrite (proj2 (Z.leb_gt 8192 x) ltac:(lia)). cbn [andb].
    rewrite !orb_true_iff, !andb_true_iff, !Z.leb_le, !Z.ltb_lt. lia.
  - intros x Range. change (6144 <= x < 6144 + 24) in Range.
    change ((if sample_range x then negb (x =? hole) else read_back_mapped x) = true).
    unfold sample_range, read_back_mapped.
    rewrite (proj2 (Z.leb_gt 8192 x) ltac:(lia)). cbn [andb].
    rewrite !orb_true_iff, !andb_true_iff, !Z.leb_le, !Z.ltb_lt. lia.
  - vm_compute. reflexivity.
Qed.

Lemma sample_poll p hole :
  poll_contract patch_bounds_abi (sample_world p hole) sample_linkage.
Proof. apply identity_contract. intros v t Call. discriminate Call. Qed.

Lemma sample_linked : buffer_linked sample_linkage 16 12352.
Proof. split; [now exists 12288|reflexivity]. Qed.

Lemma sample_image p hole :
  payload_image (sample_world p hole) sample_memory (sample_machine p hole).
Proof.
  intros x (b & r & Found & Bounds).
  destruct (example_region _ _ Found) as [-> ->]. change (8192 <= x < 8208) in Bounds.
  split; [reflexivity|]. change (0 <= sample_bytes x < 256).
  unfold sample_bytes, sample_range. rewrite (proj2 (Z.leb_le _ _) (proj1 Bounds)),
    (proj2 (Z.ltb_lt _ _) (proj2 Bounds)). cbn [andb]. lia.
Qed.
