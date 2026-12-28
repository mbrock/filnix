(** A function object includes a getter and a
    generic entry that converts a packet of words
    to a fast call. We prove that the names this
    code defines belong to that function. The proof
    allows any number of arguments and any return
    convention of the nonvariadic adapter. *)

From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Syntax Maps.
From Backend Require Import Text Asm Plan PlanTerm Layout EmitObject Amd64Labels Amd64EmitSymbols.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Passing arguments

    A load from a snapshot can branch around the
    load of a missing lower bound. We allow this
    private label even though ordinary nonvariadic
    functions do not need it. *)

Definition extends_name (P : string -> Prop) (g : string) :=
  forall suffix, P (g ++ suffix)%string.

Lemma load_labels P k o g :
  extends_name P g -> labels_obey P (adapter_load k o g).
Proof.
  intro Extend. unfold adapter_load. apply labels_append. split.
  - destruct o; try solve [constructor]. constructor; [now apply Extend|constructor].
  - destruct (is_single k); constructor.
Qed.

Lemma stack_labels P ts ls g :
  extends_name P g -> labels_obey P (adapter_stack ts ls g).
Proof.
  intro Extend. revert ls. induction ts as [|[k o] ts IH]; intros [|l ls]; try solve [constructor].
  cbn [adapter_stack]. apply labels_append. split; [|apply IH].
  destruct l, o; try solve [constructor]. apply labels_append. split; [now apply load_labels|constructor].
Qed.

Lemma register_labels P ts ls g :
  extends_name P g -> labels_obey P (adapter_registers ts ls g).
Proof.
  intro Extend. revert ls. induction ts as [|[k o] ts IH]; intros [|l ls]; try solve [constructor].
  cbn [adapter_registers]. apply labels_append. split; [|apply IH].
  destruct l, o as [[| |]|]; try solve [constructor].
  all: try destruct (is_single k); try solve [constructor].
  all: apply labels_append; split; [now apply load_labels|constructor].
Qed.

(** ## Returning the result

    The result adapter can move words through
    integer registers, floating point registers
    or a buffer. Its only label is the continuation
    for an exceptional return. *)

Lemma zero_labels P zeros : labels_obey P (generic_zeroings zeros).
Proof. induction zeros; [constructor|exact IHzeros]. Qed.

Lemma store_labels P offs rs : labels_obey P (generic_reg_stores offs rs).
Proof.
  revert rs. induction offs as [|off offs IH]; intros [|r rs]; try solve [constructor]. apply IH.
Qed.

Lemma buffer_labels P dests off : labels_obey P (generic_buffer_copies dests off).
Proof.
  revert off. induction dests as [|d dests IH]; intro off; [constructor|apply IH].
Qed.

Lemma typed_labels P rs offs :
  labels_obey P (generic_typed_gprs rs offs) /\ labels_obey P (generic_typed_xmms rs offs).
Proof.
  revert offs. induction rs as [|r rs IH]; intros [|off offs]; try solve [split; constructor].
  destruct r; exact (IH offs).
Qed.

Lemma result_labels P c dests zeros : labels_obey P (generic_reg_results c dests zeros).
Proof.
  unfold generic_reg_results. destruct c.
  - destruct dests; [apply zero_labels|constructor].
  - destruct dests as [|x [|y ds]], zeros as [|z [|w zs]]; constructor.
  - destruct (result_registers _ _ _) as [rs|]; [|constructor].
    rewrite !labels_append. destruct (typed_labels P rs dests) as [Gprs Xmms].
    split; [exact Gprs|]. split; [exact Xmms|]. split; [constructor|apply zero_labels].
  - apply labels_append. split; [apply store_labels|apply zero_labels].
  - constructor.
Qed.


Lemma call_labels (P : string -> Prop) res pop done :
  P done -> labels_obey P (generic_entry_call res pop done).
Proof.
  intro End.
  assert (Release : labels_obey P (stack_release pop)).
  { unfold stack_release. destruct (pop >? 0); constructor. }
  unfold generic_entry_call.
  destruct (channel_offsets (ar_copies res)), (channel_offsets (ar_zeros res)); try solve [constructor].
  destruct (ar_return res).
  - destruct (ar_channel res); rewrite !labels_append.
    all: split; [constructor|]; split; [exact Release|].
    all: try solve [constructor; [exact End|constructor]].
    all: split; [constructor|]; split; [apply result_labels|constructor; [exact End|constructor]].
  - rewrite !labels_append. split; [constructor|]. split; [exact Release|].
    split; [constructor|]. split; [apply buffer_labels|]. split; [apply zero_labels|].
    split; [constructor; [exact End|constructor]|constructor].
Qed.

(** ## The public function object

    The fast entry and its public alias refer to
    the same implementation. The labels in the
    adapter itself all extend the private name of
    the generic entry. *)

Lemma generic_labels (P : string -> Prop) g need ws res :
  P g -> extends_name P g -> labels_obey P (generic_entry g need ws res).
Proof.
  intros Generic Extend. unfold generic_entry. destruct (typed_locations _ _) as [[ls ns] _].
  cbn zeta. rewrite !labels_append.
  split; [constructor; [exact Generic|constructor]|].
  split; [destruct (ar_return res); constructor|].
  split; [unfold reserve_stack; destruct (_ >? 0); constructor|].
  split; [now apply stack_labels|]. split; [now apply register_labels|].
  split; [apply call_labels; now apply Extend|].
  split; [constructor|]. constructor; [now apply Extend|constructor].
Qed.

Lemma join_texts a b c : ((a ++ b) ++ c = a ++ b ++ c)%string.
Proof. induction a; [reflexivity|cbn; now rewrite IHa]. Qed.

Theorem object_labels n lk sig need ws res impl :
  labels_obey (owns n) (function_object n lk sig need ws res impl).
Proof.
  unfold function_object. cbn zeta. rewrite !labels_append.
  split; [destruct lk; constructor|].
  split; [constructor; [apply OwnGetter|constructor]|].
  split.
  - apply generic_labels; [exact (OwnLocal _ ".generic")|].
    intro suffix. rewrite !join_texts. exact (OwnLocal _ (".generic" ++ suffix)%string).
  - split; [destruct lk; constructor|]. split; [constructor|].
    constructor; [apply OwnObject|constructor].
Qed.
