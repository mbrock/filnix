(** A caller reads a signature and chooses between two addresses in
    a function object. The loader must fix those words before the call.
    A library can do this by making the object read-only after relocation.
    The contract still asks each supplier to justify its own table. *)
From Stdlib Require Fin.
From Stdlib Require Import List ZArith.
From Nanofil Require Import Term Syntax.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Machine Amd64Step Amd64Flow Amd64File Amd64ProcedureLoop SelectRuntime SelectDriver SelectImport.
Local Open Scope Z_scope.

(** The signature and adapter occupy offsets sixteen and eight. When
    the caller can use a fast entry, it also reads the first word. *)
Definition header w b (fast : option Z) generic tag :=
  b + 24 <= size_modulus S64 /\ forall v m, represents_memory w v m ->
    accessible S64 (b+16) v = true /\ word_at v (b+16) = tag /\
    accessible S64 (b+8) v = true /\ match fast with
    | None => word_at v (b+8) = generic
    | Some entry => word_at v (b+8) = generic /\ accessible S64 b v = true /\ word_at v b = entry end.

Lemma generic_only w b q : header w b None q 0 <-> generic_header w b q.
Proof. reflexivity. Qed.

(** The variadic adapter reads a separate word to enter the body.
    Both named calls and calls through pointers use this slot. *)
Definition body w md {rt code} (a : addresses rt code) n g slot :=
  forall v m, represents_memory w v m -> accessible S64 slot v = true /\
    forall pl pc, Abi.lower_function (Abi.module_symbols md) g = Some pl ->
      label_pc code (impl_symbol (pl_sig pl) (name_text n)) = Some pc -> word_at v slot = address_of a pc.

(** The client fixes the demands. A loader cannot choose an empty list
    of objects or change the destination after inspecting memory. *)
Definition law {count:nat} (world_at : Fin.t count -> world)
    (checked : Fin.t count -> list (list (list line)) -> plan_item -> Prop)
    (needs : Fin.t count -> plan_item -> Z -> option Z -> Z -> Z -> Prop) :=
  forall i os x, checked i os x -> forall b fast generic tag,
    needs i x b fast generic tag -> header (world_at i) b fast generic tag.

(** A library can return a function pointer even to a program that never
    calls through one. Its table covers every registered lower address.
    The checker can read the signature without inspecting a machine. *)
Definition supplied w (outside : Z -> Prop) (table : Z -> option (Z * Z * Z)) :=
  forall b, outside b -> match table b with
  | Some (fast,generic,tag) => header w b (Some fast) generic tag
  | None => False end.
Lemma registered w outside table b : supplied w outside table -> outside b ->
  exists fast generic tag, table b = Some (fast,generic,tag) /\ header w b (Some fast) generic tag.
Proof.
  intros Load Member. specialize (Load b Member).
  destruct (table b) as [[[fast generic] tag]|]; [|contradiction]. now exists fast,generic,tag.
Qed.
