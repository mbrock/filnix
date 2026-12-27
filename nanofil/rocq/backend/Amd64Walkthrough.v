(** The pointer-store walkthrough shows the state after each
    assembly line of a store and a load. We obtain each view by
    executing a prefix of the same code as the round-trip proof.
    A pending jump explains why some lines have no effect.

    The program puts the address 24584 and the [[lower]] bound
    24576 in separate words. The load must recover both words
    even if two helpers have overwritten the scratch registers. *)

From Stdlib Require Import String ZArith List Bool.
From Nanofil Require Import Term Syntax.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine
  Amd64Frame Amd64Flight Amd64Flow Amd64Aux Amd64PointerExamples
  Amd64StoreWitness Amd64RoundTrip Amd64RoundTripWitness.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The state after each line

    We number the initial state zero. A branch sets a pending
    target, which the execution model clears when it finds the
    label. Each view records the arguments of every call so far. *)

Definition walkthrough_code :=
  pointer_round_trip pointer_frame (TAtom "start") 0 (TAtom "p") None
    (Tmp (TAtom "v")) (TAtom "d").

Definition view_words t :=
  let word := read_at S64 (bytes t) in
  [get_reg S64 RAX t; get_reg S64 RCX t; get_reg S64 RDX t;
   get_reg S64 RDI t; get_reg S64 RSI t; get_reg S64 R8 t; get_reg S64 R9 t;
   aux_address (bytes t) 8192; word 8200; word 12296;
   word (slot_address 24 t); word (slot_address 48 t)].

Definition observe_run (out : flow_result) :=
  match out with
  | None => None
  | Some (pending, t, trace) => Some (pending, view_words t, observe_calls trace)
  end.

Definition walkthrough hs s :=
  map (fun n => observe_run (run_flow pointer_runtime hs (firstn n walkthrough_code) s))
      (seq 0 (S (List.length walkthrough_code))).

Lemma final_view hs s :
  nth_error (walkthrough hs s) (List.length walkthrough_code) =
    Some (observe_run (run_flow pointer_runtime hs walkthrough_code s)).
Proof.
  unfold walkthrough. rewrite nth_error_map, nth_error_seq.
  rewrite (proj2 (Nat.ltb_lt _ _) (Nat.lt_succ_diag_r _)).
  cbn [option_map Nat.add]. now rewrite firstn_all.
Qed.

(** The first two words on the display are the return registers
    of the load. The last two are the address and root of the
    destination in the frame. The round-trip theorem identifies
    both pairs and the complete call history for any flag choices. *)
Theorem walkthrough_result hs present mark :
  exists words,
    nth_error (walkthrough hs (sample_state present mark)) (List.length walkthrough_code) =
      Some (Some (None, words, sample_calls present mark)) /\
    firstn 2 words = [24584; 24576] /\ skipn 10 words = [24584; 24576].
Proof.
  destruct (sample_round_trip present mark hs)
    as [t [trace [Run [Calls [A [C [off [root [Slot [Root [X Y]]]]]]]]]]].
  change (Some 24 = Some off) in Slot. injection Slot as <-.
  change (Some 48 = Some root) in Root. injection Root as <-.
  rewrite final_view. unfold walkthrough_code. rewrite Run.
  exists (view_words t). cbn [observe_run]. rewrite Calls.
  split; [reflexivity|]. unfold view_words. cbn [firstn skipn].
  rewrite A, C. split; [reflexivity|].
  now rewrite X, Y.
Qed.

(** ## Changing the destination

    Only the original destination can receive the store. A
    read-only object still has room, whereas a freed object has
    its upper bound reset to the lower bound. We vary the initial
    array and marking state independently of the destination. *)

Inductive destination_case :=
| InBounds | PastEnd | Misaligned | NoLower | ReadOnly | AfterFree.

Definition example_input where_ (present marking : bool) :=
  let mark := if marking then 1 else 0 in
  let aux := if present then 12288 else 0 in
  let entry := if present then 28672 else 0 in
  match where_ with
  | InBounds => sample_state present mark
  | PastEnd => pointer_state 8208 8192 aux entry mark
  | Misaligned => pointer_state 8193 8192 aux entry mark
  | NoLower => pointer_state 8200 0 aux entry mark
  | ReadOnly => pointer_state 8200 8192 (aux + 2 * 2 ^ 48) entry mark
  | AfterFree =>
      let s := pointer_state 8200 8192 (aux + 4 * 2 ^ 48) entry mark in
      set_bytes (write_at S64 (bytes s) 8176 8192) s
  end.

Definition displayed_run where_ present marking :=
  walkthrough (fun _ _ => true) (example_input where_ present marking).

(** At a rejected destination both the primary and shadow words
    keep their original values. Neither a helper nor the following
    load runs before control leaves the displayed fragment. *)
Example walkthrough_rejected where_ present marking :
  where_ <> InBounds ->
  let s := example_input where_ present marking in
  exists words,
    nth_error (displayed_run where_ present marking) (List.length walkthrough_code) =
      Some (Some (Some ".Lf..fail.8.1.8", words, [])) /\
    skipn 7 words = skipn 7 (view_words s).
Proof.
  intro Invalid. unfold displayed_run. rewrite final_view.
  destruct where_; [contradiction| | | | |]; destruct present, marking;
    vm_compute; eexists; split; reflexivity.
Qed.
