(** The graph starts at files that allocate locals. A cycle back to
    an allocating file counts as a second allocation. *)
From Stdlib Require Import List Bool.
Import ListNotations.
(** We follow at least one edge from each allocating file and reject any allocating destination we reach. *)
Definition suspended (has : nat -> bool) (edges : nat -> list nat) (nodes : list nat) :=
  let seed := filter has nodes in
  let expand visits := filter (fun j => existsb (fun i =>
    existsb (Nat.eqb j) (edges i)) (seed ++ visits)) nodes in
  let marked := Nat.iter (length nodes) expand [] in
  forallb (fun j => negb (has j)) marked.

(** A recursive call alone can suspend an allocation across another allocation. *)
Example self_edge : suspended (fun _ => true) (fun n => [n]) [0] = false.
Proof. reflexivity. Qed.
