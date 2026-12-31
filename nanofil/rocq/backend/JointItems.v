(** Fixed and variadic callers share a check on each instruction in
    the file. We recover the cases that the two proofs need from the
    same successful check. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Syntax.
From Backend Require Import Regs Amd64Compiled SelectDriver SelectFamilies SelectCrossEdge ImageViews.
From Backend Require DirectManifest NextChoice LibraryOffer Joint DirectFrame SelectScope ImageLocalBindings
  Ownership Dispatch ImageLibraryLines DirectGetter.
Import ListNotations.
Section Items.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable units : id -> nat.
Variable V : @views count.
Variable providers : list (name * id).
Variable locate : Z -> option (id * nat).
Variable relocate : id -> string -> option Z.
Variable library : id -> LibraryOffer.manifest.
Variable provide : id -> name -> bool.
Variable protected_leaf : id -> bool.
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Let choose := Joint.choose_route raw units V providers locate relocate library protected_leaf.
Section Dynamic.
Variables dyn local : id -> list (list (list Asm.line)) -> plan_item -> bool.
Let selected := Joint.selected_by raw units V providers locate relocate library provide protected_leaf dyn.
Hypothesis Pass : Joint.checked_with raw units V providers locate relocate library provide protected_leaf dyn local = true.
Variable i : id.
Let md := program (files i).
Variable os : list (list (list Asm.line)).
Hypothesis Built : force_pieces (module_code_allocated md) = Some os.

(** The file check accepts either a flat file or one whose local calls
    stay in the file. Both branches check every instruction. *)
Lemma rows : (DirectFrame.flat md (fun _ => true) = true \/
  SelectScope.closed_calls md (fun _ => true) = true /\ ImageLocalBindings.checked_by (local i os) md (code (files i)) (fun _ => true) = true) /\
  all_in_family (selected i os) md = true.
Proof.
  pose proof (proj1 (forallb_forall _ _) Pass i (Ownership.full _ i)) as T.
  unfold Joint.file_check_with in T. apply andb_true_iff in T as [_ T]. fold files md in T.
  rewrite Built in T. now rewrite andb_true_iff, orb_true_iff, andb_true_iff in T.
Qed.

(** The ordinary selection rules need only the common part of the check. *)
Lemma family : SelectScope.all_on (family_with true false) md (fun _ => true) = true.
Proof.
  rewrite SelectScope.all_functions. pose proof (proj2 rows) as H.
  unfold all_in_family in *. rewrite forallb_forall in *. intros part Hit. specialize (H part Hit).
  destruct part; [|discriminate]. rewrite forallb_forall in *. intros x X. specialize (H x X).
  unfold selected,Joint.selected_by in H. apply andb_true_iff in H as [H _]. now apply andb_true_iff in H as [H _].
Qed.

(** Once an instruction emits code, the caller must know which rule
    handles it. A call that leaves the file needs a separate route. *)
Lemma active_by x : In x (items md) -> fam_silent x = false ->
  dyn i os x = true \/
  Dispatch.handles md x = true \/
  (fam_return x = true /\ ImageLibraryLines.ordinary (emitted x) = true) \/
  DirectGetter.accepts (provide i) os md x = true \/ (fam_call_for true md x = true /\
    forallb (ImageLocalBindings.local_line (code (files i))) (emitted x) = true) \/
  (choose i x <> Joint.internal /\ choose i x <> Joint.reject /\ resumes os md x = []).
Proof.
  intros X Active. pose proof (checked _ _ _ (proj2 rows) X) as H. unfold selected,Joint.selected_by in H.
  apply andb_true_iff in H as [_ H]. fold choose in H. destruct (choose i x).
  { rewrite Active,orb_false_r,!orb_true_iff,!andb_true_iff in H. intuition. }
  all: try discriminate.
  all: do 5 right; split; [discriminate|]; split; [discriminate|]; now destruct (resumes os md x).
Qed.
End Dynamic.
Hypothesis Pass : Joint.JointChecked raw units V providers locate relocate library provide protected_leaf = true.
Variable i : id.
Let md := program (files i).
Variable os : list (list (list Asm.line)).
Hypothesis Built : force_pieces (module_code_allocated md) = Some os.
Lemma active x : In x (items md) -> fam_silent x = false ->
  Dispatch.handles md x = true \/
  (fam_return x = true /\ ImageLibraryLines.ordinary (emitted x) = true) \/
  DirectGetter.accepts (provide i) os md x = true \/ (fam_call_for true md x = true /\
    forallb (ImageLocalBindings.local_line (code (files i))) (emitted x) = true) \/
  (choose i x <> Joint.internal /\ choose i x <> Joint.reject /\ resumes os md x = []).
Proof.
  intros X Active. destruct (active_by Joint.disabled Joint.disabled Pass i os Built x X Active); [discriminate|assumption].
Qed.
End Items.
