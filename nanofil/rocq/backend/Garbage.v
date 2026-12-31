(** A [[snapshot]] can outlive the last frame that points to it.
    A valid stack map classifies each slot, but it does not promise
    that every object left in memory has a slot.
    No top-level theorem uses this counterexample. *)
From Stdlib Require Import List ZArith.
From Nanofil Require Import Values Memory.
From Backend Require Import SelectFootprint SelectRep SelectRuntime SelectContext SelectFramedSafety
  SelectTerms SelectCrossMap.
From Backend Require Import RelayFirst.
From Backend Require RelayControl.
Import ListNotations RelayFirst.Pair.
Local Open Scope Z_scope.

Definition garbage := mkFunctionCall (call_label first) send (call_arguments first) promoted input.
Definition heap := Context input (lent first) 0 [] empty_frame (plain (fun _ => True))
  (fun _ => true) (fun _ => 0) [].

(** A null link ends the chain before the collector can visit a frame. *)
Lemma empty o p r : ~ frame_chain input 0 o p r.
Proof. intro H. induction H; contradiction. Qed.

(** The empty chain satisfies every obligation on suspended frames. *)
Lemma valid : valid_context w heap garbage.
Proof.
  split; [intros p o H;exfalso;exact (empty _ _ _ H)|].
  split; [intros p cap Bad;contradiction|]. split; [intros x Bad;contradiction|].
  split; [split; [exists [];reflexivity|]|split;[|split]];
    intros p o H;exfalso;exact (empty _ _ _ H).
Qed.

(** Neither the stack nor a global supplies a [[root]] for tracing. *)
Lemma untraced b : ~ traced w (kept heap) input (saved_origin input) promoted b.
Proof.
  intro H. induction H as [b (p & o & Link & _)|b (p & o & Link & _)|n g flag Row Hit|];
    [exact (empty _ _ _ Link)|exact (empty _ _ _ Link)|discriminate|assumption].
Qed.

(** The retained snapshot therefore refutes the stronger claim. *)
Lemma not_roots : ~ caller_roots w (kept heap) input promoted.
Proof.
  intros (_ & _ & (_ & _ & Root) & _). apply (untraced RelayControl.snapshot_id).
  exact (Root RelayControl.snapshot_id RelayControl.snapshot_region I eq_refl).
Qed.
