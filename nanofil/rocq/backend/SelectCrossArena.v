(** A fifth integer argument needs a stack slot. We place a live heap
    object below the stack and check that the runtime can keep both
    the object and the argument available. *)

From Stdlib Require Import List String ZArith Lia Bool.
From Nanofil Require Import Term Syntax Values Memory Semantics IRNotation.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Procedure Amd64File
  SelectTerms SelectHeap SelectFootprint SelectRep SelectRuntime PlainHandles SelectPublication SelectCrossProtect.
Import ListNotations PublishedData.
Local Open Scope Z_scope.

Definition fifth := ir_fn{ "export" "f"(L %"a", L %"b", L %"c", L %"d", L %"e") -> (RClass L) {
  @"start": => ret %"e"
} }.
Definition first := mkFunctionCall (call_label caller) fifth (repeat (WInt 0) 5) memory state.
Definition arena := World (valid_call model) (borrows model)
  (fun v m => represents_memory model v m /\ forall x, 131408 <= x < 131416 -> mapped v x = true)
  (lock_state model) (getter_pair model) table (origin_table model) 2064 (function_lower model)
  (outside_function model) (issued model) (fast_object model) (imported model) [] empty_frame (0,0).

Example nonempty : stack_space arena first /\ overflow_backed arena first /\
  represents_memory arena state memory /\ stack_end first = 131416 /\
  (forall x, 131408 <= x < 131416 -> lent first x /\ mapped state x = true) /\
  object_region (Oid 64 O) (m_regions memory) = Some obj /\
  heap_on (SelectFootprint.plain (fun _ => True)) memory (fun _ => false) (fun _ => 0) state.
Proof.
  split.
  - intros v m [[_ [Regions [_ [Zero _]]]] _] K ro arr Heap Auth x X.
    assert (Only : forall b r, K b -> object_region b (m_regions m) = Some r ->
      b = Oid 64 O /\ r = obj /\ arr b = 0).
    { intros b r B Found. pose proof (proj2 (array_on _ _ _ _ _ Heap _ _ B Found)) as Eq.
      rewrite Regions in Found. destruct (SelectPublication.only _ _ Found) as [-> ->].
      split; [reflexivity|]. split; [reflexivity|]. now rewrite <- Eq. }
    split; [|split].
    + intros b r B Found. destruct (Only _ _ B Found) as (-> & -> & A).
      split; [right|split; [intros [Bad _]|intros a q (o & _ & _ & Bad & _)]; contradiction].
      change (98304 <= x < 131416) in X. change (80 <= x). lia.
    + intros lw cap (b & r & p & B & Found & P & NZ & _). destruct (Only _ _ B Found) as (_ & _ & Bad). contradiction.
    + intros (k & i & Held & _). contradiction (Auth k i Held).
  - split; [intros v m [_ Map] x X; exact (Map x X)|]. split.
    + split; [|intros; reflexivity]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [reflexivity|]. intros x X. destruct published_hit as (_ & _ & _ & _ & H).
      exact (proj1 (payload_on _ _ _ _ _ H (Oid 64 O) obj I eq_refl x X)).
    + split; [reflexivity|]. split.
      * intros x X. split; [left; change (98304 <= x < 131416); lia|reflexivity].
      * split; [reflexivity|]. exact (proj2 (proj2 (proj2 (proj2 published_hit)))).
Qed.

(** The machine keeps the live local in its frame. The IR gives it
    address 16, but the zero word at address zero rules out a heap
    header there. The collector can still retain the heap object at 64. *)
From Backend Require Import Gimso SelectLocalPath SelectLocalWitness.

Definition during := allocated (allocated ArenaEntry.m (heap_req 8 16) 64) (local_req 8) 16.

Example local_at_poll : stack_space arena_world c /\ overflow_backed arena_world c /\
  object_region (Oid 16 O) (m_regions during) = Some (mkRegion (Oid 16 O) 24 Stack Live) /\
  exists v, amd64_reaches link c 39 v /\ represents_memory arena_world v during /\
    heap_on (plain (fun id => slot_base (Values.addr id))) during (fun _ => false) (fun _ => 0) v.
Proof.
  split.
  - intros v m Hist K ro arr Heap Auth x X. change (98304 <= x < 131408) in X. split; [|split].
    + intros b r B Found. pose proof (arena_no_array _ _ _ _ _ _ _ Hist Heap B Found) as Zero.
      destruct (arena_retained _ _ _ _ _ Hist Heap b r B Found) as [Slot [_ ->]].
      split; [right|split; [intros [Bad _]|intros a q (o & _ & _ & Bad & _)]; contradiction].
      cbn [slot_object r_end]. destruct Slot; lia.
    + intros lw cap (b & r & p & B & Found & P & NZ & _).
      exact (False_ind _ (NZ (arena_no_array _ _ _ _ _ _ _ Hist Heap B Found))).
    + intros (k & i & Held & _). contradiction (Auth k i Held).
  - split; [intros v m Hist x X; change (131408 <= x < 131408) in X; lia|].
    split; [reflexivity|].
    assert (Trace : match run 34 5 s with
      | Some (pc,v) => pc = 39%nat /\ cursor v = 96 /\ word_at v 0 = 0 /\
          forallb (fun i => (bytes v (Z.of_nat i) =? arena_byte (Z.of_nat i)) && mapped v (Z.of_nat i))
            (seq 32 80) = true
      | None => False end) by (vm_compute; repeat split).
    destruct (run 34 5 s) as [[pc v]|] eqn:First; [|contradiction].
    destruct Trace as (-> & Cursor & Zero & Bytes).
    exists v. split.
    + assert (Start : arrives link quiet (call_label c) s O 5 s) by (apply at_entry; reflexivity).
      destruct (executed _ _ _ _ _ _ Start First) as [k At].
      now exists quiet,k.
    + assert (Hist : arena_history v during).
      { clear First. assert (Clean : forall x, m_bytes during x = 0 /\ m_aux during x = CNone).
        { intro x. cbn [during allocated m_bytes m_aux ArenaEntry.m]. repeat destruct (_ && _)%bool; now split. }
        constructor; [|intros x _; rewrite (proj1 (Clean x)), (proj2 (Clean x)); split; [lia|split; [reflexivity|now left]]| |exact Zero|].
        3: { intros x _. cbn [during allocated atomic_address ArenaEntry.m].
             repeat destruct (_ && _)%bool; reflexivity. }
        - intros x X. apply forallb_forall with (x:=Z.to_nat x) in Bytes; [|apply in_seq; lia].
          rewrite Z2Nat.id, Bool.andb_true_iff, Z.eqb_eq in Bytes by lia.
          now rewrite (proj1 (Clean x)), Z.add_0_r.
        - intros b r. change (m_regions during) with ([mkRegion (Oid 16 O) 24 Stack Live;slot_object 64]).
          cbn [object_region slot_object r_id]. destruct (oid_eqb (Oid 16 O) b) eqn:B.
          + apply oid_eqb_eq in B; subst b. intro E. injection E as <-. left. cbn [r_end Values.addr]. lia.
          + destruct (oid_eqb (Oid 64 O) b) eqn:C; [apply oid_eqb_eq in C|discriminate]. intro E. injection E as <-.
            subst b. right. split; [now left|]. rewrite Cursor. split; [cbn [Values.addr]; lia|reflexivity]. }
      split; [exact Hist|]. apply arena_heap; [exact Hist|apply plain_authorized|]. auto.
Qed.
