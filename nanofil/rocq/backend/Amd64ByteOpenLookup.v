(** A function can occur anywhere in the validated IR.
    To call it by name we must rule out an earlier definition
    that would take precedence. We extract this fact from
    the validator's shared symbol table, including its
    treatment of weak declarations. *)

From Stdlib Require Import List String Bool.
From Nanofil Require Import Term Maps Syntax Semantics Validate.
Import ListNotations.
Local Open Scope list_scope.

(** ## The names seen so far

    The validator inserts each defined name once. If it sees
    the same name twice, the scan fails and stays failed.
    A successful scan therefore leaves no earlier definition
    of a later function's name. *)

Local Definition record_name (acc : option (nmap unit)) it :=
  match acc with
  | None => None
  | Some seen =>
      match defined_name it with
      | Some n => if nm_mem n seen then None else Some (nm_add n tt seen)
      | None => Some seen
      end
  end.

Local Lemma failed_names items : fold_left record_name items None = None.
Proof. induction items as [|it rest IH]; [reflexivity|exact IH]. Qed.

Local Lemma absent_before seen it next n :
  record_name (Some seen) it = Some next -> nm_mem n next = false ->
  nm_mem n seen = false /\ defined_name it <> Some n.
Proof.
  unfold record_name. destruct (defined_name it) as [key|].
  - destruct (nm_mem key seen); [discriminate|].
    intro Recorded. injection Recorded as <-.
    rewrite nm_mem_add, orb_false_iff. intros [Apart Missing]. split; [exact Missing|].
    intro Same. injection Same as ->. unfold name_eqb in Apart.
    now rewrite term_eqb_refl in Apart.
  - intro Recorded. injection Recorded as <-. intro Missing.
    split; [exact Missing|discriminate].
Qed.

Local Lemma skip_other_definition n it rest :
  defined_name it <> Some n ->
  find_direct n (it :: rest) = find_direct n rest.
Proof.
  destruct it; cbn [defined_name find_direct]; try reflexivity.
  all: intro Other; destruct (name_eqb _ _) eqn:Same; [|reflexivity];
    apply term_eqb_eq in Same; congruence.
Qed.

Local Lemma scan_finds_function items seen result f :
  fold_left record_name items (Some seen) = Some result -> In (IFunc f) items ->
  nm_mem (fn_name f) seen = false /\
  find_direct (fn_name f) items = Some (Defined f).
Proof.
  revert seen. induction items as [|it rest IH]; intros seen Scan Here; [contradiction|].
  cbn [fold_left] in Scan.
  destruct (record_name (Some seen) it) as [next|] eqn:Recorded;
    [|rewrite failed_names in Scan; discriminate].
  destruct Here as [->|Later].
  - unfold record_name in Recorded. cbn [defined_name] in Recorded.
    destruct (nm_mem (fn_name f) seen); [discriminate|]. split; [reflexivity|].
    cbn [find_direct]. unfold name_eqb. now rewrite term_eqb_refl.
  - destruct (IH next Scan Later) as [Missing Found].
    destruct (absent_before _ _ _ _ Recorded Missing) as [Before Other].
    rewrite skip_other_definition by exact Other. now split.
Qed.

(** ## Looking up the selected function

    The entry name resolves directly to the member of
    the validated module. No alias lookup is needed, and
    neither globals nor the runtime affect the answer. *)

Theorem valid_member_direct md f :
  valid md = Some true -> In (IFunc f) md ->
  find_direct (fn_name f) md = Some (Defined f).
Proof.
  unfold valid, valid_items. destruct (existsb _ _); [discriminate|].
  intro Valid. injection Valid as Valid. apply andb_true_iff in Valid as [Names _].
  change (match fold_left record_name md (Some nm_empty) with
    | Some _ => true | None => false end = true) in Names.
  destruct (fold_left _ _ _) as [result|] eqn:Scan; [|discriminate].
  intro Here. exact (proj2 (scan_finds_function _ _ _ _ Scan Here)).
Qed.

Theorem valid_member_lookup ge f :
  valid (ge_module ge) = Some true -> In (IFunc f) (ge_module ge) ->
  find_fn ge (fn_name f) = Some (Defined f).
Proof.
  intros Valid Here. unfold find_fn. now rewrite (valid_member_direct _ _ Valid Here).
Qed.
