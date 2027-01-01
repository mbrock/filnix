(** Two files can use the same private name for different strings.
    Each file needs its own names and permissions for helper calls.
    Both files must still protect the same cache words and scan the
    same [[origin]] records when the collector walks the stack. *)
From Stdlib Require Import List String ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term.
From Backend Require Import Amd64Machine Amd64File SelectTerms SelectRuntime.

Definition cache_map := name -> option (cache * bool).
Definition origin_rows := list (option (string * string) * Z * Z).
Definition has_row (t : cache_map) r := exists n, t n = Some r.
Definition has_origin (t : origin_rows) o info := exists k, In (k,o,info) t.

Section Image.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).

(** A file can authorize a library [[getter]] without authorizing it
    in another file. If that other file does not list the getter, its
    contract would require the call to leave every cache word untouched. *)
Record views := Views {
  shared_world : world;
  valid_of : id -> string -> machine -> Prop;
  borrows_of : id -> function_call -> string -> machine -> Prop;
  rows_of : id -> cache_map;
  imports_of : id -> list name;
  origins_of : id -> origin_rows;
  (** Each view keeps a row for every cache, even if it must use a
      fresh name for a private object from another file. *)
  same_rows : forall i j r, has_row (rows_of i) r <-> has_row (rows_of j) r;
  same_origins : forall i j o info,
    has_origin (origins_of i) o info <-> has_origin (origins_of j) o info
}.

Definition at_file (V : views) i := let w := shared_world V in
  World (valid_of V i) (borrows_of V i) (represents_memory w) (lock_state w)
    (getter_pair w) (rows_of V i) (origins_of V i) (singleton w)
    (function_lower w) (outside_function w) (issued w) (fast_object w) (imported w) (imports_of V i)
    (registered_frame w) (local_space w).
Definition active_world V i D := rebind (at_file V i) D.

(** When all files use the same names and permissions, the caller
    and callee recover the original world at every index. *)
Definition constant (w : world) := Views w (fun _ => valid_call w) (fun _ => borrows w)
  (fun _ => data_cache w) (fun _ => imported_data_names w) (fun _ => origin_table w)
  (fun _ _ _ => iff_refl _) (fun _ _ _ _ => iff_refl _).
Lemma constant_file w i : at_file (constant w) i = w.
Proof. destruct w. reflexivity. Qed.
End Image.
