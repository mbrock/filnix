(** A linked call can bypass a weak [[thunk]]. The instance records the
    instruction address and destination it read from the linked bytes.
    We check those observations against the listing and use the first
    observation of each name to resolve every call to that name. *)
From Stdlib Require Import List String ZArith.
From Stdlib Require Fin.
From Backend Require Import Asm Amd64Flow Amd64File SelectCrossEdge.
Import ListNotations.
Local Open Scope string_scope.

Section Replay.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.

Definition sightings := list (id * nat * Z * Z).

Definition called i p := match nth_error (code (files i)) p with
  | Some l => match helper_form l with
      | Ins "call" None [OPlt (LSym name)] => Some name | _ => None end
  | None => None end.

Definition relocate_of (seen : sightings) i name :=
  match find (fun '(j,p,_,_) => if Fin.eq_dec i j then
      match called i p with Some n => String.eqb n name | None => false end else false) seen with
  | Some (_,_,_,x) => Some x
  | None => symbol_address (rt (files i)) name end.

Definition replayed (seen : sightings) :=
  (forall i p name, called i p = Some name -> exists pc x, In (i,p,pc,x) seen) /\
  forall i p pc x, In (i,p,pc,x) seen -> address_of (addr (files i)) p = pc /\
    exists name, called i p = Some name /\ relocate_of seen i name = Some x.

(** Each direct call has an observation at its own address. Even when
    another call supplies the first observation of the same name, the
    two destinations must agree. *)
Lemma observed seen i p name x : replayed seen -> called i p = Some name ->
  (relocate_of seen i name = Some x <-> In (i,p,address_of (addr (files i)) p,x) seen).
Proof.
  intros [All Sound] Call. split.
  - intro Link. destruct (All i p name Call) as (pc & y & Hit).
    destruct (Sound i p pc y Hit) as (Address & n & Target & Destination).
    rewrite Call in Target. injection Target as <-. rewrite Link in Destination.
    injection Destination as <-. now rewrite Address.
  - intro Hit. destruct (Sound _ _ _ _ Hit) as (_ & n & Target & Destination).
    rewrite Call in Target. now injection Target as <-.
Qed.
End Replay.
