(** We check every function in a file against its own
    argument layout. A direct call must name one of these
    functions. The caller must pass each lower word from its
    own inputs and use only what the callee proves about the
    result. A callee always starts with fresh register facts. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Regs.
From Backend Require Import Asm Layout Amd64Machine Amd64Flow Amd64Labels
  Amd64Procedure Amd64ProcedureLoop Amd64AuditWorld Amd64AuditClaims
  Amd64AuditDecode Amd64AuditABIRun Amd64AuditInterface Amd64AuditTable
  Amd64AuditInfer Amd64FipStack Amd64FipFacts Amd64FipCheck
  Amd64FipCatalogue Amd64FipRoots.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Looking up a callee

    The procedure model uses a name and a frame depth.
    We keep that same file and retain the full interface
    alongside each entry. Each profile also says whether
    the callee must restore the lower word in RCX. *)

Record profile := Profile {
  inputs : interface;
  gives_lower : bool
}.

Definition profile_name p := symbol (inputs p).
Definition profile_bounds p := bounds (inputs p).

Record rooted_file := RootedFile {
  body_lines : list line;
  profiles : list profile
}.

Definition image file :=
  Assembly (body_lines file) (map (fun p => origin_entry (inputs p)) (profiles file)).

Definition select_profile file name :=
  find (fun p => String.eqb name (profile_name p)) (profiles file).

Lemma profile_found file name p :
  select_profile file name = Some p ->
  In p (profiles file) /\ name = profile_name p.
Proof.
  unfold select_profile. intro Found. apply find_some in Found.
  now rewrite String.eqb_eq in Found.
Qed.

Lemma profile_resolves file name p :
  select_profile file name = Some p ->
  resolve (image file) name = Some (origin_entry (inputs p)).
Proof.
  unfold select_profile, resolve, image. cbn [catalogue].
  induction (profiles file) as [|q rest IH]; [discriminate|].
  cbn [map find origin_entry entry]. unfold profile_name.
  destruct (String.eqb name (symbol (inputs q))); [|exact IH].
  intro Same. now injection Same as ->.
Qed.

(** ## Private labels

    Direct calls to a local function use its private label.
    If the typed entry loads arguments from the stack before
    that label, a direct call skips those loads. We accept the
    private label only when it immediately follows the typed
    label in this file. *)

Definition private_alias file name p :=
  if String.eqb name (Regs.private_label (cx_name (context (inputs p)))) then
    match label_pc (body_lines file) (profile_name p), label_pc (body_lines file) name with
    | Some i, Some j => Nat.eqb (S i) j
    | _, _ => false
    end
  else false.

Definition select_target file name :=
  match select_profile file name with
  | Some p => Some p
  | None => find (private_alias file name) (profiles file)
  end.

Lemma typed_target file name p :
  select_profile file name = Some p -> select_target file name = Some p.
Proof. unfold select_target. now intros ->. Qed.

Lemma target_found file name p :
  select_target file name = Some p ->
  In p (profiles file) /\ (name = profile_name p \/ private_alias file name p = true).
Proof.
  unfold select_target. destruct (select_profile file name) as [q|] eqn:Selected.
  - intros Same. injection Same as ->. apply profile_found in Selected. tauto.
  - intros Found. apply find_some in Found. tauto.
Qed.

(** ## Checking profiles

    We inspect the original file at every call site.
    For every other instruction we check the ordinary ABI
    and the memory operand. On a return we also test any
    promise about the result. *)

Definition profile_step file p pc k op :=
  match call_site (image file) pc with
  | Some name =>
      match select_target file name with
      | Some callee =>
          if ready_inputs (profile_bounds p) (profile_bounds callee) k
          then Some (resumed_facts (profile_bounds p) (gives_lower callee) k)
          else None
      | None => None
      end
  | None =>
      if check_lower (profile_bounds p) (gives_lower p) k op
      then abi_transfer (profile_bounds p) (body_lines file) (context (inputs p)) pc k op
      else None
  end.

Definition profile_table rounds file p :=
  infer_table rounds (rows (image file)) (profile_name p) starts weaker
    (profile_step file p) common.

Definition profile_control rounds file p :=
  check_control (rows (image file)) (profile_name p) starts weaker
    (profile_step file p) (profile_table rounds file p).

Definition check_profile rounds limit file p :=
  let d := stack_depth (profile_bounds p) in
  String.prefix "pizlonatedFIP" (profile_name p) &&
  (24 <=? d)%Z && (d <=? limit)%Z && (d mod 16 =? 8)%Z &&
  profile_control rounds file p.

Definition checked_profiles rounds limit file :=
  unique_labels (body_lines file) && forallb (check_profile rounds limit file) (profiles file).

Lemma profile_frame rounds limit file p :
  checked_profiles rounds limit file = true -> In p (profiles file) ->
  (24 <= stack_depth (profile_bounds p) <= limit)%Z /\
  (stack_depth (profile_bounds p) mod 16 = 8)%Z /\
  profile_control rounds file p = true.
Proof.
  unfold checked_profiles. rewrite andb_true_iff, forallb_forall.
  intros [_ Accepted] Here. specialize (Accepted _ Here).
  unfold check_profile in Accepted. cbv zeta in Accepted.
  rewrite !andb_true_iff, !Z.leb_le, Z.eqb_eq in Accepted. tauto.
Qed.

(** ## Recovering checked edges

    A call records the resolved callee and the facts that
    will hold after it returns. A branch records all possible
    destinations. Every successor must have a checked row. *)

Definition profile_row rounds file p :=
  path_row (image file) weaker (profile_step file p) (profile_table rounds file p).

Definition profile_next rounds file p :=
  path_to (image file) weaker (profile_step file p) (profile_table rounds file p).

Lemma profile_call rounds file p pc k l name :
  profile_control rounds file p = true -> profile_row rounds file p pc k ->
  nth_error (body_lines file) pc = Some l -> direct_target l = Some name ->
  exists callee, select_target file name = Some callee /\
    ready_inputs (profile_bounds p) (profile_bounds callee) k = true /\
    profile_next rounds file p (resumed_facts (profile_bounds p) (gives_lower callee) k) (S pc).
Proof.
  intros Control Row At Direct.
  destruct (path_call _ _ _ _ _ _ Control _ _ _ _ Row At Direct) as (post & Accepted & Next).
  unfold profile_step, call_site in Accepted. cbn [image code] in Accepted.
  rewrite At, Direct in Accepted.
  destruct (select_target file name) as [callee|]; [|discriminate].
  destruct (ready_inputs _ _ _) eqn:Ready; [|discriminate]. injection Accepted as <-.
  exists callee. exact (conj eq_refl (conj Ready Next)).
Qed.

Lemma profile_instruction rounds file p pc k name suffix args :
  profile_control rounds file p = true -> profile_row rounds file p pc k ->
  nth_error (body_lines file) pc = Some (Ins name suffix args) ->
  direct_target (Ins name suffix args) = None ->
  exists op post,
    audit_decode (Ins name suffix args) = Some op /\
    check_lower (profile_bounds p) (gives_lower p) k op = true /\
    abi_transfer (profile_bounds p) (body_lines file) (context (inputs p)) pc k op = Some post /\
    forall dst next, In dst (successors op) -> next_pc (body_lines file) pc dst = Some next ->
      profile_next rounds file p post next.
Proof.
  intros Control Row At Ordinary.
  destruct (path_instruction _ _ _ _ _ _ Control _ _ _ _ _ Row At Ordinary)
    as (op & post & Decode & Accepted & Edges).
  unfold profile_step, call_site in Accepted. cbn [image code] in Accepted.
  rewrite At, Ordinary in Accepted.
  destruct (check_lower _ _ _ _) eqn:Lower in Accepted; [|discriminate].
  exists op,post. exact (conj Decode (conj Lower (conj Accepted Edges))).
Qed.
