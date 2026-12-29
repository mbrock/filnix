(** We construct a caller and an allocation helper for
    the compiled word store. The caller has no objects
    and cannot initially access the memory that the
    helper will return. We prove that the helper meets
    its contract and run the emitted procedure back to
    the caller with the word it just stored.

    The helper models one size and two alignments. It
    declines every other request. This example tests
    the contract without assuming that the external
    allocator has itself been verified. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Plan Layout Checks Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Checks Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64Poll Amd64AuditWorld Amd64AuditCheck Amd64AuditRegisters Amd64AuditAlloc
  Amd64AuditAllocFresh Amd64AuditAllocExamples.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The input

    The stack pointer addresses a return word. A separate
    three-word thread record contains an empty stack link.
    No heap byte has a mapping at entry. *)

Definition make_word_input :=
  mkMachine (fun r => match r with
    | RSP => 4104 | RBP => 4608 | RDI => 6144 | RDX => 8
    | RBX => 17 | R12 => 18 | R13 => 19 | R14 => 20 | R15 => 21
    | _ => 0
    end) (fun _ => false)
    (write_at S64 (fun _ => 0) 4104 16384)
    (fun x => ((4032 <=? x) && (x <? 4112)) || ((6144 <=? x) && (x <? 6168))).

Definition make_word_world :=
  World make_word_input (mkMem (fun _ => 0) [] (fun _ => CNone) (fun _ => None))
    (fun _ => false) (fun _ => CNone).

Lemma make_word_layout : well_placed make_word_bounds make_word_world.
Proof.
  constructor.
  - change (8 <= 72 <= 4104). lia.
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

(** ## A helper that adds a mapping

    The new payload starts at 8192. The allocator rounds
    the eight-byte request up to sixteen and writes the
    upper bound of 8208 into the first header word. It
    clears the remaining bytes, including the flag bits. *)

Definition new_area x := (8176 <=? x) && (x <? 8208).
Definition new_byte v x :=
  if new_area x then
    if x =? 8176 then 16 else if x =? 8177 then 32 else 0
  else bytes v x.

Definition new_block v :=
  set_reg S64 RAX 8176 (mkMachineState (regs v) (flags v) (new_byte v)
    (fun x => new_area x || mapped v x) (x87 v) (xmm_bits v)).

Definition make_word_runtime :=
  mkLinkage (fun name =>
    if String.eqb name ".Lmake_word..origin_c" then Some 12288
    else if String.eqb name ".Lmake_word..chk.8.1.1" then Some 12352 else None)
    (fun name v =>
      if (get_reg S64 RSI v =? 8) &&
         (String.eqb name alloc_plain ||
          (String.eqb name alloc_aligned && (get_reg S64 RDX v =? 64)))
      then Some (new_block v) else None) no_stops.

Lemma make_word_poll a w : poll_contract a w make_word_runtime.
Proof.
  intros v t Thread Call. cbn [make_word_runtime call_helper] in Call.
  destruct (get_reg S64 RSI v =? 8); discriminate.
Qed.

Lemma make_word_result name v :
  get_reg S64 RSI v = 8 ->
  (name = alloc_plain \/ (name = alloc_aligned /\ get_reg S64 RDX v = 64)) ->
  allocation_result make_word_bounds make_word_world (Allocation name v (new_block v)).
Proof.
  intros Size Name. set (e := Allocation name v (new_block v)).
  assert (Base : allocation_base e = 8192) by reflexivity.
  assert (Extent : allocation_limit e = 8208).
  { unfold allocation_limit. rewrite Base. unfold allocation_request, e.
    cbn [before_alloc]. now rewrite Size. }
  assert (Alignment : req_align (allocation_request e) = 16 \/
                      req_align (allocation_request e) = 64).
  { unfold allocation_request, e. cbn [before_alloc allocator].
    destruct Name as [-> | [-> Align]]; [now left|]. rewrite Align. now right. }
  assert (Start : 8128 <= allocation_start e).
  { unfold allocation_start. lia. }
  constructor.
  - change (get_reg S64 RSI v <= max_allocation_size). rewrite Size. vm_compute. discriminate.
  - rewrite Base. destruct Alignment as [->| ->]; reflexivity.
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
  - intros x Range. change (4104 - 72 <= x < 4104 + 8) in Range.
    change (new_byte v x = bytes v x). unfold new_byte, new_area.
    rewrite (proj2 (Z.leb_gt 8176 x) ltac:(lia)). reflexivity.
  - intros b reg Region. discriminate.
Qed.

Theorem make_word_contract :
  allocation_contract make_word_bounds make_word_world make_word_runtime.
Proof.
  split; [reflexivity|]. intros [name v t] (_ & _ & Call).
  cbn [make_word_runtime call_helper before_alloc after_alloc allocator] in Call.
  destruct (_ && _) eqn:Test; [|discriminate]. injection Call as <-.
  split; [|apply make_word_poll]. apply make_word_result.
  - apply andb_true_iff in Test as [Size _]. now apply Z.eqb_eq.
  - apply andb_true_iff in Test as [_ Names].
    rewrite orb_true_iff, andb_true_iff, !String.eqb_eq, Z.eqb_eq in Names. exact Names.
Qed.

(** ## Returning the stored word

    Both compiled procedures call the helper, initialize
    a word at the new address and reload it without a
    second runtime check. We observe the return register,
    the bytes in memory and the restored stack pointer. *)

Definition make_word_run hs align :=
  match run_loop 100 make_word_runtime hs make_word_entry
      (make_word_code align false) make_word_input with
  | Some (Returned target,t,trace) =>
      Some (target,get_reg S64 RSP t,get_reg S64 RDX t,mapped t 8192,read_at S64 (bytes t) 8192)
  | _ => None
  end.

Example newly_mapped_return hs :
  mapped make_word_input 8192 = false /\
  make_word_run hs 8 = Some (16384,4112,23,true,23) /\
  make_word_run hs 64 = Some (16384,4112,23,true,23).
Proof. vm_compute. repeat split. Qed.

(** This procedure audit keeps every header, even after free. Its
    separation condition therefore rules out reusing this address.
    The selection proof instead tracks which objects remain reachable. *)

Definition stale_world :=
  World make_word_input
    (mkMem (fun _ => 0) [mkRegion (Oid 8192 O) 8192 Heap Freed] (fun _ => CNone) (fun _ => None))
    (fun _ => false) (fun _ => CNone).

Example reused_address_refused name v :
  ~ allocation_result make_word_bounds stale_world (Allocation name v (new_block v)).
Proof.
  intro Result. set (e := Allocation name v (new_block v)) in *.
  pose proof (alloc_separate _ _ _ Result (Oid 8192 O) (mkRegion (Oid 8192 O) 8192 Heap Freed) eq_refl) as Apart.
  pose proof (allocation_extent e). assert (allocation_base e = 8192) by reflexivity.
  cbn [addr r_end] in Apart. lia.
Qed.
