(** In the example frame, p points at the second word of an object,
    v supplies the value to store and d receives the result of the
    next load. We show that d gets both words of v even when the
    allocator and the write barrier overwrite the scratch registers.

    The example runtime leaves the marking flag alone. We can
    therefore predict the entire call trace from the initial
    array address and marking state. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Nanofil Require Import Term Syntax Values Memory.
From Backend Require Import Plan Layout Amd64Word Amd64Memory Amd64Machine
  Amd64Frame Amd64Flight Amd64Flow Amd64Shadow Amd64PointerStore Amd64PointerLoad
  Amd64PointerExamples Amd64StoreWitness Amd64RoundTrip.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** The result slots lie at offsets 24 and 48 in the same frame
    used for the store. No condition on the intermediate machine
    state is needed to read the pointer back. *)
Theorem sample_round_trip present mark hs :
  let s := sample_state present mark in
  let code := pointer_round_trip pointer_frame (TAtom "start") 0 (TAtom "p") None
                (Tmp (TAtom "v")) (TAtom "d") in
  exists t trace,
    run_flow pointer_runtime hs code s = Some (None, t, trace) /\
    observe_calls trace = sample_calls present mark /\
    get_reg S64 RAX t = 24584 /\ get_reg S64 RCX t = 24576 /\
    pointer_slot pointer_frame t (TAtom "d") 24584 24576.
Proof.
  intros s code.
  set (x := mkPtr 24584 (Obj (global_id 24576))).
  destruct (sample_operands present mark) as [Dest Value].
  assert (Enc : frame_encodable pointer_frame) by (change (80 <= 2147483648); lia).
  assert (Input : store_inputs pointer_runtime pointer_frame s (sample_memory present)
      (TAtom "p") 8200 8192 (Tmp (TAtom "v")) x (fun _ => 0) 32768 40 20480).
  { split; [exact Value|]. split.
    - change (0 <= 24576 < 2 ^ 48 /\ 24576 mod 2 = 0 /\
                (24576 = 0 -> Obj (global_id 24576) = CNone)).
      split; [lia|]. split; [reflexivity|discriminate].
    - intros [i g] r Lower Region. cbn in Lower; subst i. destruct g; [|discriminate].
      change (Some sample_region = Some r) in Region.
      injection Region as <-. apply sample_requirements. }
  assert (Slots : slot pointer_frame (KTmp (TAtom "d")) = Some 24 /\
                  slot pointer_frame (KLower (KTmp (TAtom "d"))) = Some 48 /\ 24 <> 48).
  { vm_compute. split; [reflexivity|]. split; [reflexivity|discriminate]. }
  destruct (pointer_round_trip_correct pointer_runtime hs pointer_frame (TAtom "start")
      0 s (sample_memory present) (TAtom "p") 8200 8192 (Obj (global_id 8192)) None
      (Tmp (TAtom "v")) x (fun _ => 0) 32768 40 20480 (TAtom "d") 24 48
      pointer_frame_layout Enc (sample_frame present mark) Dest
      (sample_operand present mark) (fun _ => conj Input Slots))
    as [t [trace Result]].
  change (access_res (sample_memory present) 8200 (Obj (global_id 8192)) 8 Write 8) with (Some ok) in Result.
  destruct Result as (Run & _ & _ & _ & Calls & u & id & r & _ & _ & _ & _ & _ & Pair).
  exists t, trace. split; [exact Run|]. split; [now apply sample_trace|].
  destruct Pair as [D A B _ _ _]. exact (conj A (conj B D)).
Qed.

(** In particular, when marking is active and the object lacks
    an array, both calls happen. The allocator receives the header
    address and the barrier receives the new [[lower]] bound. *)
Example round_trip_both_calls hs :
  let code := pointer_round_trip pointer_frame (TAtom "start") 0 (TAtom "p") None
                (Tmp (TAtom "v")) (TAtom "d") in
  exists t trace,
    run_flow pointer_runtime hs code (sample_state false 1) = Some (None, t, trace) /\
    observe_calls trace =
      [("filc_object_ensure_aux_ptr_outline", 32768, 8176);
       ("filc_store_barrier_for_lower_slow", 32768, 24576)] /\
    get_reg S64 RAX t = 24584 /\ get_reg S64 RCX t = 24576 /\
    pointer_slot pointer_frame t (TAtom "d") 24584 24576.
Proof. exact (sample_round_trip false 1 hs). Qed.
