(** We construct a caller and an allocator for the
    [widths] example. The caller has no objects and
    cannot initially access the new payload. A successful
    call supplies sixteen zeroed bytes and maps the
    header and payload. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Plan Layout Checks Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Checks Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64Poll Amd64AuditWorld Amd64AuditCheck Amd64AuditRegisters Amd64AuditAlloc
  Amd64AuditAllocFresh Amd64AuditAllocExamples Amd64AuditAllocWitness.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The starting machine

    We reserve space for the actual frame. The argument
    selects the returned value. Both loads take place
    before the procedure examines the argument. *)

Definition widths_bounds := CallBounds 104 [].

Definition widths_input (upper : bool) :=
  mkMachine (fun r => match r with
    | RSP => 4104 | RBP => 4608 | RDI => 6144
    | RDX => if upper then 1 else 0
    | RAX => 37 | RBX => 17 | R12 => 18 | R13 => 19 | R14 => 20 | R15 => 21
    | _ => 0
    end) (fun _ => false)
    (write_at S64 (fun _ => 0) 4104 16384)
    (fun x => ((4000 <=? x) && (x <? 4112)) || ((6144 <=? x) && (x <? 6168))).

Definition widths_world upper :=
  World (widths_input upper) (mkMem (fun _ => 0) [] (fun _ => CNone) (fun _ => None))
    (fun _ => false) (fun _ => CNone).

Lemma widths_placed upper : well_placed widths_bounds (widths_world upper).
Proof.
  constructor.
  - change (8 <= 104 <= 4104). lia.
  - vm_compute. discriminate.
  - vm_compute. discriminate.
  - right. vm_compute. discriminate.
  - intros b reg Region. discriminate.
  - intros b reg Region. discriminate.
  - intros b reg d obj Region. discriminate.
  - intros b reg Region. discriminate.
  - intros b reg Region. discriminate.
  - intros r [].
Qed.

(** ## The allocation request

    The procedure requests sixteen bytes. This helper
    accepts just that request. It returns a header at
    address 8176 and adds a mapping for the new object. *)

Definition widths_runtime :=
  mkLinkage (fun name =>
    if String.eqb name ".Lwidths..origin_c" then Some 12288 else None)
    (fun name v =>
      if String.eqb name alloc_plain && (get_reg S64 RSI v =? 16)
      then Some (new_block v) else None) no_stops.

Lemma widths_poll a w : poll_contract a w widths_runtime.
Proof. intros v t Thread Call. discriminate. Qed.

Lemma widths_result upper v :
  get_reg S64 RSI v = 16 ->
  allocation_result widths_bounds (widths_world upper)
    (Allocation alloc_plain v (new_block v)).
Proof.
  intro Size. set (e := Allocation alloc_plain v (new_block v)).
  assert (Base : allocation_base e = 8192) by reflexivity.
  assert (Extent : allocation_limit e = 8208).
  { unfold allocation_limit. rewrite Base. unfold allocation_request, e.
    cbn [before_alloc]. now rewrite Size. }
  assert (Start : allocation_start e = 8176) by reflexivity.
  constructor.
  - change (get_reg S64 RSI v <= max_allocation_size). rewrite Size. vm_compute. discriminate.
  - reflexivity.
  - rewrite Extent. lia.
  - right. change (4104 + 8 <= allocation_start e). lia.
  - right. change (6144 + 24 <= allocation_start e). lia.
  - intros b reg Region. discriminate.
  - rewrite Base. unfold allocation_region,allocation_id. rewrite Base, Extent.
    constructor; try reflexivity; try discriminate; lia.
  - intros x Range. rewrite Base, Extent in Range.
    assert (Mapped : new_area x = true).
    { unfold new_area. rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. lia. }
    change (new_area x || mapped v x = true /\ new_byte v x = 0).
    unfold new_byte. rewrite Mapped, (proj2 (Z.eqb_neq x 8176) ltac:(lia)),
      (proj2 (Z.eqb_neq x 8177) ltac:(lia)). now split.
  - intros r Saved. unfold e, new_block. cbn [after_alloc before_alloc].
    rewrite get_set_reg_other; [reflexivity|]. intros ->. apply Saved. now left.
  - intros x Was. change (new_area x || mapped v x = true). apply orb_true_iff. right. exact Was.
  - intros x Range. change (4104 - 104 <= x < 4104 + 8) in Range.
    change (new_byte v x = bytes v x). unfold new_byte, new_area.
    rewrite (proj2 (Z.leb_gt 8176 x) ltac:(lia)). reflexivity.
  - intros b reg Region. discriminate.
Qed.

Theorem widths_contract upper :
  allocation_contract widths_bounds (widths_world upper) widths_runtime.
Proof.
  split; [reflexivity|]. intros [name v t] (_ & _ & Call).
  cbn [widths_runtime call_helper before_alloc after_alloc allocator] in Call.
  destruct (_ && _) eqn:Test; [|discriminate]. injection Call as <-.
  rewrite andb_true_iff, String.eqb_eq, Z.eqb_eq in Test. destruct Test as [-> Size].
  split; [exact (widths_result _ _ Size)|apply widths_poll].
Qed.
