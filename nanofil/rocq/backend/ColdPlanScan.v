(** The loader needs to know which files call a table's [[getter]].
    Instead of searching the assembly for each table, we collect the
    getter symbols once per file from the IR. The loader
    still checks each request against the original name and provider. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term.
From Backend Require Import SelectCrossEdge ImageViews.
From Backend Require ColdSourcePlan ColdScan DirectProvider Frozen Gimso ImageBuild ImageEnvironment Ownership.
Import ListNotations.

Section Scan.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Context (raw : id -> file) (locate : Z -> option (id * nat))
  (relocate : id -> string -> option Z) (V : @views count)
  (providers : list (name * id)) (T : ImageEnvironment.table)
  (data : list Frozen.object) (hs : list Frozen.handle) (s : Frozen.store)
  (frames : list Frozen.frame) (gs : list Frozen.global).

(** Two declarations can name the same table. Each gets its own turn
    in declaration order, even if the file calls the getter many times.
    When there are no candidates, we can skip the scan altogether. *)
Definition requests :=
  match ColdScan.names raw V providers with
  | [] => []
  | names => flat_map (fun i =>
      let targets := ColdSourcePlan.inventory (program (raw i)) in
      flat_map (fun n => if existsb (String.eqb (DirectProvider.sym_of n)) targets
        then ColdScan.request raw locate relocate V providers T data hs s frames gs i n
        else []) names) (Ownership.enumerate count)
  end.

Definition inventory := ColdScan.gather requests.

Hypothesis compiled : forall i, Gimso.compiles_to_amd64 (program (raw i)) (code (raw i)).

(** Equality of lists preserves the order and multiplicity of requests
    before the loader checks for conflicting descriptions of one table. *)
Theorem requests_exact :
  requests = ColdScan.requests raw locate relocate V providers T data hs s frames gs.
Proof.
  unfold requests,ColdScan.requests. destruct (ColdScan.names raw V providers) as [|n ns].
  - induction (Ownership.enumerate count); simpl; auto.
  - apply flat_map_ext. intro i. apply flat_map_ext. intro k.
    now rewrite <- (ColdSourcePlan.calls_exact raw V providers i k (compiled i)).
Qed.

Theorem inventory_exact :
  inventory = ColdScan.inventory raw locate relocate V providers T data hs s frames gs.
Proof. unfold inventory,ColdScan.inventory. now rewrite requests_exact. Qed.
End Scan.

(** The loader has already replayed compilation when it builds the
    files. That replay supplies the premise of both equalities before
    we make any assumptions about the runtime or the linker. *)
Lemma from_build T base src lines points count
    (ok : ImageBuild.check T base src lines points count = true) choose runtime imports :
  let raw := ImageBuild.files T base src lines points count ok choose runtime imports in
  forall i, Gimso.compiles_to_amd64 (program (raw i)) (code (raw i)).
Proof.
  intros raw i. pose proof (ImageBuild.row_ok _ _ _ _ _ _ ok i) as H.
  unfold ImageBuild.check_file in H. rewrite !andb_true_iff in H.
  destruct H as [[[Replay _] _] _]. exact (proj2 (proj2 (ImageBuild.compiled _ _ Replay))).
Qed.
