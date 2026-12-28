(** We construct a profile for each function in the final
    IR. The compiler's own calling convention supplies the
    argument registers and the symbol for the typed entry.
    We reject duplicate entries and check every function
    against the complete assembly file. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Plan Abi Layout Emit Regs Amd64Lowering
  Amd64Labels Amd64AuditInterface Amd64AuditCompiler Amd64FipCheck
  Amd64FipCatalogue Amd64FipProfiles.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Function types

    Four argument words fit in the integer registers.
    Each pointer takes two of them. A function that
    returns a pointer must prove that its lower word
    comes from the incoming RCX register. *)

Definition register_signature f :=
  negb (variadic_func f) &&
  (List.length (fast_params (fn_params f)) <=? 4) &&
  forallb (fun p => match fst p with P => true | k => integer_class k end) (fn_params f) &&
  match fn_ret f with
  | RVoid | RClass P => true
  | RClass k => integer_class k
  | RTuple ks => (List.length ks <=? 2) && forallb integer_class ks
  | RData => false
  end.

Definition pointer_result f := match fn_ret f with RClass P => true | _ => false end.

Definition describe_function sy f :=
  if register_signature f then
    option_map (fun spec => Profile spec (pointer_result f)) (function_interface sy f)
  else None.

Lemma profile_origin sy f p :
  describe_function sy f = Some p ->
  register_signature f = true /\ function_interface sy f = Some (inputs p) /\
  gives_lower p = pointer_result f.
Proof.
  unfold describe_function. destruct (register_signature f); [|discriminate].
  destruct (function_interface _ _) as [spec|]; [|discriminate].
  intro Same. injection Same as <-. repeat split.
Qed.

Definition defined_functions (md : Syntax.module) :=
  flat_map (fun it => match it with IFunc f => [f] | _ => [] end) md.

Lemma defined_member md f :
  In f (defined_functions md) <-> In (IFunc f) md.
Proof.
  unfold defined_functions. rewrite in_flat_map. split.
  - intros ([body| | |] & Here & Where); try contradiction.
    destruct Where as [<-|[]]. exact Here.
  - intros Here. exists (IFunc f). split; [exact Here|now left].
Qed.

Definition describe_module md :=
  Plan.all_some (describe_function (module_symbols md)) (defined_functions md).

(** ## Resolving entries

    We use the label checker on the list of entry names.
    The same lookup that checks each call then recovers
    the exact interface for any function in the file. *)

Definition unique_profiles ps :=
  unique_labels (map (fun p => Label (LSym (profile_name p))) ps).

Lemma profile_names ps :
  unique_profiles ps = true -> NoDup (map profile_name ps).
Proof.
  unfold unique_profiles. rewrite unique_labels_spec.
  assert (Names : symbolic_labels (map (fun p => Label (LSym (profile_name p))) ps) =
                  map profile_name ps).
  { induction ps as [|p rest IH]; [reflexivity|]. cbn [map symbolic_labels]. now rewrite IH. }
  now rewrite Names.
Qed.

Lemma own_profile file p :
  unique_profiles (profiles file) = true -> In p (profiles file) ->
  select_profile file (profile_name p) = Some p.
Proof.
  unfold select_profile.
  intros Unique. apply profile_names in Unique.
  induction (profiles file) as [|q rest IH]; [contradiction|].
  cbn [map] in Unique. apply NoDup_cons_iff in Unique as [Fresh Later].
  cbn [find]. intros [<-|Here]; [now rewrite String.eqb_refl|].
  destruct (String.eqb (profile_name p) (profile_name q)) eqn:Same.
  - apply String.eqb_eq in Same. exfalso. apply Fresh. rewrite <- Same. now apply in_map.
  - exact (IH Later Here).
Qed.

(** ## Checking all emitted instructions

    Every selected callee comes from the module. Conversely
    each function in the module has an entry in the checked
    file. We retain the exact assembly and reject placeholders. *)

Definition audit_profiles rounds limit md outputs :=
  let lines := output_lines outputs in
  match describe_module md with
  | Some ps =>
      let file := RootedFile lines ps in
      if negb (existsb is_todo lines) && unique_profiles ps && checked_profiles rounds limit file
      then Some file else None
  | None => None
  end.

Theorem audited_profiles rounds limit md outputs file :
  audit_profiles rounds limit md outputs = Some file ->
  body_lines file = output_lines outputs /\ checked_profiles rounds limit file = true /\
  (forall l, In l (body_lines file) -> is_todo l = false) /\
  (forall f, In (IFunc f) md ->
    exists p, describe_function (module_symbols md) f = Some p /\
      select_profile file (profile_name p) = Some p) /\
  forall name p, select_profile file name = Some p ->
    exists f, In (IFunc f) md /\ describe_function (module_symbols md) f = Some p.
Proof.
  unfold audit_profiles. cbv zeta.
  destruct (describe_module md) as [ps|] eqn:Built; [|discriminate].
  destruct (_ && _ && _) eqn:Test; [|discriminate]. intro Same. injection Same as <-.
  rewrite !andb_true_iff, negb_true_iff in Test.
  destruct Test as [[Ready Unique] Checked].
  split; [reflexivity|]. split; [exact Checked|]. split.
  - intros l Member. destruct (is_todo l) eqn:Todo; [|reflexivity].
    assert (Bad : existsb is_todo (output_lines outputs) = true).
    { apply existsb_exists. exists l. now split. } congruence.
  - unfold describe_module in Built. split.
    + intros f Member. apply defined_member in Member.
      destruct (all_some_in _ _ _ _ Built Member) as (p & Good & Here).
      exists p. split; [exact Good|]. apply own_profile; assumption.
    + intros name p Selected.
      destruct (all_some_out _ _ _ _ Built (proj1 (profile_found _ _ _ Selected)))
        as (f & Here & Good).
      exists f. split; [now apply defined_member|exact Good].
Qed.
