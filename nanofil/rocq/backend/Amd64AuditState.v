(** We track machine words that still have a known relation
    to the input registers of a procedure. A word can move
    through registers and stack slots. At a join we keep
    only the facts that both paths establish.

    Register arithmetic wraps at 64 bits. Stack offsets
    measure ordinary byte distances from the stack
    pointer at entry. The proof of a stack access must show
    that its machine address agrees with that distance. *)

From Stdlib Require Import List ZArith Bool Lia.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The meaning of an origin

    An origin names an input register and a displacement.
    We add displacements as integers and wrap the result
    when interpreting a machine word. *)

Inductive origin := Origin (input : gpr) (delta : Z).

Definition origin_eqb a b :=
  match a, b with
  | Origin r d, Origin r' d' => gpr_eqb r r' && (d =? d')
  end.

Definition word_of (s : machine) (o : origin) :=
  match o with Origin input delta => wrap S64 (get_reg S64 input s + delta) end.

Definition offset_origin (o : option origin) (delta : Z) :=
  match o with
  | Some (Origin input old) => Some (Origin input (old + delta))
  | None => None
  end.

Record facts := Facts {
  known_reg : gpr -> option origin;
  slots : list (Z * origin)
}.

Record holds (s v : machine) (a : facts) : Prop := {
  holds_reg : forall r o, known_reg a r = Some o -> get_reg S64 r v = word_of s o;
  holds_slot : forall d o, In (d,o) (slots a) ->
    read_at S64 (bytes v) (get_reg S64 RSP s + d) = word_of s o
}.

Definition slots_inside (depth : Z) a :=
  forall d o, In (d,o) (slots a) -> -depth <= d /\ d + 8 <= 0.

(** ## Updating registers and slots

    Entry establishes one fact for each register. A write
    forgets every overlapping word, including words that
    overlap only one byte of a narrower store. *)

Definition initial_facts := Facts (fun r => Some (Origin r 0)) [].

Definition forget (a : facts) (written : list gpr) :=
  Facts (fun r => if existsb (gpr_eqb r) written then None else known_reg a r) (slots a).

Definition remember_reg (a : facts) r value :=
  Facts (fun q => if gpr_eqb q r then value else known_reg a q) (slots a).

Definition known_slot (a : facts) d :=
  option_map snd (find (fun p => fst p =? d) (slots a)).

Definition separate_word d width (p : Z * origin) :=
  (fst p + 8 <=? d) || (d + width <=? fst p).

Definition store_slot (a : facts) d width (value : option origin) :=
  let rest := filter (separate_word d width) (slots a) in
  Facts (known_reg a)
    (match value with
     | Some o => if width =? 8 then (d,o) :: rest else rest
     | None => rest
     end).

(** ## Comparing two states

    Each fact required at a destination must occur in the
    incoming state. Intersecting two states gives a common
    destination for either branch. *)

Definition all_regs :=
  [RAX; RCX; RDX; RBX; RSP; RBP; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15].

Definition has_origin o (known : option origin) :=
  match known with Some other => origin_eqb o other | None => false end.

Definition contains_slot (a : facts) p :=
  existsb (fun q => (fst p =? fst q) && origin_eqb (snd p) (snd q)) (slots a).

Definition facts_weaken (strong weak : facts) : bool :=
  forallb (fun r =>
    match known_reg weak r with
    | Some o => has_origin o (known_reg strong r)
    | None => true
    end) all_regs &&
  forallb (contains_slot strong) (slots weak).

Definition facts_meet (a b : facts) :=
  Facts (fun r =>
    match known_reg a r with
    | Some o => if has_origin o (known_reg b r) then Some o else None
    | None => None
    end)
    (filter (contains_slot b) (slots a)).

(** An origin cannot change its value when a zero displacement
    is added. This is the case for a simple register copy. *)
Lemma offset_zero src : offset_origin src 0 = src.
Proof. destruct src as [[r d]|]; [cbn [offset_origin]; now rewrite Z.add_0_r|reflexivity]. Qed.
