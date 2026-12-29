(** The caller supplies a buffer that begins with
    the letters ABCDEFGH. We can request a poll on
    each backedge, leave a hole in the mapping or
    move the pointer past the last usable address.
    These choices leave the layout assumptions true. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory Validate.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64ProcedureExamples
  Amd64NativeHeap Amd64NativeLoopHeapExamples Amd64AuditWorld Amd64AuditCount
  Amd64AuditCheck Amd64AuditArea Amd64LocationEntry Amd64PatchCode
  Amd64BufferCaller Amd64BufferReport Amd64BufferImage Amd64BufferExample Amd64Poll Amd64EmitResume
  Amd64CopyCode Amd64CopyStart Amd64CopyDenied Amd64CountedNative Amd64CopyPoll.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition letter_at x := if x <? 8200 then 65 + x - 8192 else 46.

Definition letter_bytes (slow : bool) x :=
  if sample_range x then letter_at x
  else if x =? 6152 then (if slow then 2 else 0)
  else read_back_bytes 2048 x.

Definition letter_memory slow :=
  mkMem (letter_bytes slow) [mkRegion (global_id 8192) 8208 Heap Live] (fun _ => CNone).

Definition letter_mapped hole x :=
  if sample_range x then negb (x =? hole)
  else ((4000 <=? x) && (x <? 4112)) || read_back_mapped x.

Definition letter_machine count p slow hole :=
  let v := set_reg S64 R8 count (read_back_machine p 2048) in
  mkMachine (regs v) (flags v) (letter_bytes slow) (letter_mapped hole).

Definition letters count p slow hole :=
  World (letter_machine count p slow hole) (letter_memory slow) writable_objects
    (fun r => match r with RCX => Obj (global_id 8192) | _ => CNone end).

Lemma letter_stack depth count p slow hole :
  8 <= depth <= 104 -> well_placed (CallBounds depth [RCX]) (letters count p slow hole).
Proof.
  intro Depth.
  set (w := letters count p slow hole).
  assert (SP : sp w = 4104) by reflexivity.
  assert (TP : thread w = 6144) by reflexivity.
  constructor.
  - rewrite SP. change (8 <= depth <= 4104). lia.
  - rewrite SP. vm_compute. discriminate.
  - rewrite TP. vm_compute. discriminate.
  - rewrite SP,TP. right. lia.
  - intros b r Here. destruct (example_region _ _ Here) as [-> ->]. rewrite SP. right. cbn [addr global_id]; lia.
  - intros b r Here. destruct (example_region _ _ Here) as [-> ->]. rewrite TP. right. cbn [addr global_id]; lia.
  - exact (objects_apart _ _ (sample_layout p hole)).
  - intros b r Here. destruct (example_region _ _ Here) as [-> ->]. vm_compute. discriminate.
  - intros b r Here. destruct (example_region _ _ Here) as [-> ->].
    constructor; try reflexivity; try discriminate; cbn [addr global_id]; lia.
  - intros r [<-|[]].
    exact (RegionRoot (letter_memory slow) writable_objects (global_id 8192) (mkRegion (global_id 8192) 8208 Heap Live) eq_refl).
Qed.

Lemma letter_layout count p slow hole :
  well_placed copy_bounds (letters count p slow hole).
Proof. apply letter_stack. lia. Qed.

Lemma letter_stack_mapped depth count p slow hole :
  8 <= depth <= 104 -> frame_ready depth (letters count p slow hole).
Proof.
  intro Depth.
  constructor.
  - intros x Range. change (4104 - depth <= x < 4104 + 8) in Range.
    change (letter_mapped hole x = true). unfold letter_mapped, sample_range.
    rewrite (proj2 (Z.leb_gt 8192 x) ltac:(lia)). cbn [andb].
    apply orb_true_iff. left. rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. lia.
  - intros x Range. change (6144 <= x < 6144 + 24) in Range.
    change (letter_mapped hole x = true). unfold letter_mapped, sample_range.
    rewrite (proj2 (Z.leb_gt 8192 x) ltac:(lia)). cbn [andb].
    apply orb_true_iff. right. unfold read_back_mapped.
    rewrite !orb_true_iff, !andb_true_iff, !Z.leb_le, !Z.ltb_lt. lia.
  - change (2048 < 4104 - depth + 16). lia.
Qed.

Lemma letter_ready count p slow hole : frame_ready 88 (letters count p slow hole).
Proof. apply letter_stack_mapped. lia. Qed.

Lemma letter_image count p slow hole :
  payload_image (letters count p slow hole) (letter_memory slow) (letter_machine count p slow hole).
Proof.
  intros x (b & r & Found & Bounds).
  destruct (example_region _ _ Found) as [-> ->]. change (8192 <= x < 8208) in Bounds.
  split; [reflexivity|]. change (0 <= letter_bytes slow x < 256).
  unfold letter_bytes, sample_range. rewrite (proj2 (Z.leb_le _ _) (proj1 Bounds)),
    (proj2 (Z.ltb_lt _ _) (proj2 Bounds)). cbn [andb].
  unfold letter_at. destruct (x <? 8200); lia.
Qed.

(** ## Two helpers

    One helper returns immediately. The other
    replaces the first letter with X. Both obey the
    safety contract because the caller gave the
    function write access to this object. *)

Definition letter_names name :=
  if String.eqb name copy_origin then Some 12288
  else if String.eqb name copy_location then Some 12352
  else if String.eqb name (copy_descriptor 9) then Some 12416
  else None.

Definition poll_letters (edit : bool) v :=
  if edit then set_bytes (fun x => if x =? 8192 then 88 else bytes v x) v else v.

Definition letter_runtime edit :=
  mkLinkage letter_names (fun name v =>
    if String.eqb name poll_helper then Some (poll_letters edit v) else None) no_stops.

Lemma letters_linked edit : copy_linked (letter_runtime edit).
Proof. now exists 12288. Qed.

Lemma letters_resume w edit : copy_resumes w (letter_runtime edit).
Proof.
  exists 12352. split; [reflexivity|]. intros v _ _ _. eexists. reflexivity.
Qed.

Lemma letters_poll count p slow hole edit :
  poll_contract copy_bounds (letters count p slow hole) (letter_runtime edit).
Proof.
  destruct edit; [|apply identity_contract; intros v t Call; now injection Call].
  intros v t Thread Call.
  change (Some (poll_letters true v) = Some t) in Call. injection Call as <-.
  split; [now intros r Other|]. split.
  - constructor.
    + split; [reflexivity|]. intros b r Here x Range.
      destruct (example_region _ _ Here) as [-> ->]. cbn [addr global_id] in Range.
      change ((if x =? 8192 then 88 else bytes v x) = bytes v x).
      now rewrite (proj2 (Z.eqb_neq x 8192) ltac:(lia)).
    + intros x Range. change (4104 <= x < 4104 + 8) in Range.
      change ((if x =? 8192 then 88 else bytes v x) = bytes v x).
      now rewrite (proj2 (Z.eqb_neq x 8192) ltac:(lia)).
    + intros b r Here Protected. destruct (example_region _ _ Here) as [-> ->].
      exfalso. exact (Protected RCX (or_introl eq_refl) eq_refl).
  - intros x Range. change (4104 - 88 <= x < 4104) in Range.
    change ((if x =? 8192 then 88 else bytes v x) = bytes v x).
    now rewrite (proj2 (Z.eqb_neq x 8192) ltac:(lia)).
Qed.

Lemma letters_quiet w : quiet_poll w (letter_runtime false).
Proof. intros v t _ Call. injection Call as <-. now intros x Cell. Qed.

Example letters_changed : ~ quiet_poll (letters 2 8192 true 0) (letter_runtime true).
Proof.
  intro Quiet. set (w := letters 2 8192 true 0).
  assert (Cell : payload_cell w 8192).
  { exists (global_id 8192),(mkRegion (global_id 8192) 8208 Heap Live). split; [reflexivity|]. cbn [r_end addr global_id]. lia. }
  pose proof (Quiet (initial w) (poll_letters true (initial w)) eq_refl eq_refl 8192 Cell) as Same.
  vm_compute in Same. discriminate.
Qed.
