(** A data definition can add code and local symbols
    to the file before a function. We show that its
    labels come from the name of the data item or
    use one of the prefixes reserved for data.
    Symbols that appear in a relocation are references
    and cannot capture a jump. *)

From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Text Asm Plan Layout Abi EmitObject EmitData
  Amd64Labels Amd64EmitSymbols.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Payloads and relocations

    The payload itself contributes no labels. The
    relocation table has a local definition for
    each node that needs an addend. *)

Lemma payload_labels P it off rs : labels_obey P (fst (fst (payload_item it off rs))).
Proof.
  destruct it; try solve [constructor].
  all: try solve [destruct w; constructor].
  - cbn [payload_item fst]. destruct (forallb is_byte codes); constructor.
  - cbn [payload_item fst]. destruct (off mod eight =? 0); constructor.
Qed.

Lemma payloads_labels P items off rs : labels_obey P (fst (fst (payload_items items off rs))).
Proof.
  revert off rs. induction items as [|it items IH]; intros off rs; [constructor|].
  cbn [payload_items]. pose proof (payload_labels P it off rs) as First.
  destruct (payload_item it off rs) as [[ls off1] rs1].
  specialize (IH off1 rs1). destruct (payload_items items off1 rs1) as [[more off2] rs2].
  apply labels_append. exact (conj First IH).
Qed.

Lemma reloc_labels rs n : labels_obey (defines n) (relocations rs n).
Proof.
  unfold relocations. apply labels_append. split; generalize 0.
  - induction rs as [|r rs IH]; intro i; [constructor|].
    cbn [reloc_entries]. destruct (r_addend r =? 0); apply IH.
  - induction rs as [|r rs IH]; intro i; [constructor|].
    cbn [reloc_nodes]. apply labels_append. split; [|apply IH].
    destruct (r_addend r =? 0); [constructor|].
    constructor; [apply DataPrivate|constructor].
Qed.

Lemma linkage_labels P lk name : labels_obey P (data_linkage_globl lk name).
Proof. unfold data_linkage_globl. destruct (linkage_of lk); constructor. Qed.

Lemma aux_labels rs n size : labels_obey (defines n)
    (aux_array rs (data_aux_symbol n) size (".Lpizlonated_" ++ n ++ "..relocs") n).
Proof.
  destruct rs; [constructor|]. apply labels_append. split; [|apply reloc_labels].
  constructor; [apply DataStorage|]. constructor; [apply DataPrivate|constructor].
Qed.


(** ## Globals and thread locals

    A getter provides the public symbol for the
    object. The code that performs initialization
    and the tables it consults have private names. *)

Lemma global_labels n lk align items :
  labels_obey (defines (name_text n)) (data_object n lk align items).
Proof.
  unfold data_object. destruct (linkage_flags lk) as [[l flags]|]; [|constructor].
  pose proof (payloads_labels (defines (name_text n)) items 0 []) as Payload.
  destruct (payload_items items 0 []) as [[ls size] rs]. cbn [fst] in Payload.
  cbn zeta. rewrite !labels_append.
  split; [constructor|]. split; [destruct (_ >? 0); constructor|].
  split; [constructor; [apply DataStorage|constructor]|].
  split; [exact Payload|]. split; [destruct (_ >? 0); constructor|].
  split; [constructor|]. split; [constructor; [apply DataPrivate|constructor]|].
  split; [apply aux_labels|]. split; [constructor|]. split; [apply linkage_labels|].
  split.
  - unfold labels_obey. cbn [type_line Emit.p2align ins ins0 label symbolic_labels].
    constructor; [apply PublicName, OwnGetter|].
    constructor; [apply DataPrivate|constructor].
  - split; [destruct (rev' rs); constructor|].
    unfold labels_obey. cbn [ins ins0 label symbolic_labels].
    constructor; [apply DataPrivate|constructor].
Qed.

Lemma todo_labels P ls : labels_obey P (filter is_todo ls).
Proof.
  induction ls as [|l ls IH]; [constructor|]. cbn [filter].
  destruct l as [| | |]; try exact IH.
  destruct (is_todo _); exact IH.
Qed.

Lemma tls_labels n lk align items :
  labels_obey (defines (name_text n)) (thread_local_object n lk align items).
Proof.
  unfold thread_local_object.
  pose proof (payloads_labels (defines (name_text n)) items 0 []) as Payload.
  destruct (payload_items items 0 []) as [[ls size] rs]. cbn [fst] in Payload.
  cbn zeta. rewrite !labels_append.
  split; [constructor|]. split; [apply linkage_labels|].
  split; [constructor; [apply ThreadStorage|constructor]|].
  split.
  - destruct (template_needed items); [|apply todo_labels].
    apply labels_append. split; [constructor; [apply DataPrivate|constructor]|exact Payload].
  - split.
    + destruct (rev' rs); [constructor|]. apply labels_append.
      split; [constructor; [apply DataPrivate|constructor]|apply reloc_labels].
    + split; [constructor|]. split; [apply linkage_labels|]. split.
      * unfold labels_obey. cbn [type_line Emit.p2align ins ins0 label symbolic_labels].
        constructor; [apply PublicName, OwnGetter|].
        constructor; [apply DataPrivate|]. constructor; [apply DataPrivate|constructor].
      * split; [destruct (template_needed items); constructor|].
        split; [destruct (rev' rs); constructor|constructor].
Qed.


(** ## The data emitter

    An initializer has a local forwarder. A weak
    declaration contributes a directive without
    defining a label. An alias defines only its
    own getter. *)

Lemma init_labels n kind prio f :
  labels_obey (defines (name_text n)) (init_entry n kind prio f).
Proof.
  unfold init_entry. destruct (init_runtime kind) as [[ctor run]|]; [|constructor].
  cbn zeta. rewrite !labels_append.
  split.
  - unfold labels_obey. cbn [section_line Emit.p2align type_line ins ins0 label symbolic_labels].
    constructor; [apply PublicName; exact (OwnLocal _ ".forwarder")|constructor].
  - split; [destruct (init_priority prio); constructor|constructor].
Qed.

Lemma weak_no_labels n align items :
  symbolic_labels (data_lines n LExternWeak align items) = [].
Proof. destruct items; reflexivity. Qed.

Theorem data_labels n lk align items :
  labels_obey (defines (name_text n)) (data_lines n lk align items).
Proof.
  destruct lk; try apply global_labels.
  - apply tls_labels.
  - destruct items as [|[| |s [| |]| |] [|i rest]]; try apply global_labels.
    apply init_labels.
  - unfold labels_obey. rewrite weak_no_labels. constructor.
  - destruct items; constructor.
Qed.

Theorem alias_labels sy n lk target :
  labels_obey (defines (name_text n)) (alias_lines sy n lk target).
Proof.
  unfold alias_lines. cbn zeta. rewrite !labels_append.
  split; [constructor|]. split; [apply linkage_labels|].
  constructor; [apply PublicName, OwnGetter|constructor].
Qed.
