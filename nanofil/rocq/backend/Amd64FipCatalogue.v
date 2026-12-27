(** We take the symbol and stack depth of each direct entry
    from the same plan as the register allocator. The checker
    currently uses this interface for functions with scalar
    register arguments and at most two integer return words.
    It rejects a whole file if a function lies outside this
    fragment. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Plan Abi Layout Emit Regs Amd64AuditWorld
  Amd64AuditInterface Amd64AuditCompiler Amd64FipStack Amd64FipCheck.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Constructing the catalogue

    An entry has no heap authority. Up to four integer
    inputs fit in the typed calling convention after the
    two reserved argument registers. A result in a buffer
    would require a separate memory contract. *)

Definition integer_class k :=
  match k with W | L => true | _ => false end.

Definition scalar_signature f :=
  negb (variadic_func f) &&
  (List.length (fn_params f) <=? 4) &&
  forallb (fun p => integer_class (fst p)) (fn_params f) &&
  match fn_ret f with
  | RVoid => true
  | RClass k => integer_class k
  | RTuple ks => (List.length ks <=? 2) && forallb integer_class ks
  | RData => false
  end.

Definition origin_entry spec :=
  Routine (symbol spec) (stack_depth (bounds spec)).

Definition for_function sy f :=
  match function_interface sy f with
  | Some spec =>
      if scalar_signature f then
        match root_registers (bounds spec) with
        | [] => Some (origin_entry spec)
        | _ => None
        end
      else None
  | None => None
  end.

Fixpoint gather sy (md : Syntax.module) :=
  match md with
  | [] => Some []
  | IFunc f :: rest =>
      match for_function sy f, gather sy rest with
      | Some proc, Some procs => Some (proc :: procs)
      | _,_ => None
      end
  | _ :: rest => gather sy rest
  end.

Lemma function_origin sy f proc :
  for_function sy f = Some proc ->
  exists spec, function_interface sy f = Some spec /\ scalar_signature f = true /\
    bounds spec = scalar_bounds (depth proc) /\ symbol spec = entry proc.
Proof.
  unfold for_function. destruct (function_interface sy f) as [spec|]; [|discriminate].
  destruct (scalar_signature f); [|discriminate].
  destruct (root_registers (bounds spec)) eqn:NoRoots; [|discriminate].
  intro Same. injection Same as <-. exists spec. split; [reflexivity|].
  split; [reflexivity|]. split; [|reflexivity].
  unfold origin_entry, scalar_bounds. cbn [depth].
  destruct (bounds spec) as [d roots]. cbn in NoRoots. now subst roots.
Qed.

Lemma gathered_function sy md procs f :
  gather sy md = Some procs -> In (IFunc f) md ->
  exists proc, In proc procs /\ for_function sy f = Some proc.
Proof.
  revert procs. induction md as [|it rest IH]; intros procs Found Member; [contradiction|].
  destruct it as [head | | | ]; cbn [gather] in Found;
    try solve [destruct Member as [Bad|Later]; [discriminate|exact (IH _ Found Later)]].
  destruct (for_function sy head) as [proc|] eqn:Here; [|discriminate].
  destruct (gather _ _) as [others|]; [|discriminate]. injection Found as <-.
  destruct Member as [Same|Later].
  - injection Same as ->. exists proc. split; [now left|exact Here].
  - destruct (IH _ eq_refl Later) as (p & InTail & Spec).
    exists p. split; [now right|exact Spec].
Qed.

Lemma gathered_entry sy md procs proc :
  gather sy md = Some procs -> In proc procs ->
  exists f, In (IFunc f) md /\ for_function sy f = Some proc.
Proof.
  revert procs. induction md as [|it rest IH]; intros procs Found Member.
  - injection Found as <-. contradiction.
  - destruct it as [head | | | ]; cbn [gather] in Found;
      try solve [destruct (IH _ Found Member) as (f & Later & Good); exists f; split; [now right|exact Good]].
    destruct (for_function sy head) as [p|] eqn:Here; [|discriminate].
    destruct (gather _ _) as [others|]; [|discriminate]. injection Found as <-.
    destruct Member as [<-|Later].
    + eexists. split; [left; reflexivity|exact Here].
    + destruct (IH _ eq_refl Later) as (g & InTail & Good).
      exists g. split; [now right|exact Good].
Qed.

(** ## Checking all emitted lines

    The catalogue must resolve each symbol back to its own
    frame depth. We also reject placeholders and require the
    control table for every function to pass. *)

Definition names_match file proc :=
  match resolve file (entry proc) with
  | Some other => Z.eqb (depth other) (depth proc)
  | None => false
  end.

Lemma names_match_sound file proc :
  names_match file proc = true -> resolve file (entry proc) = Some proc.
Proof.
  unfold names_match. destruct (resolve file _) as [other|] eqn:Found; [|discriminate].
  pose proof (proj2 (resolved _ _ _ Found)) as Same.
  rewrite Z.eqb_eq. destruct proc,other. cbn in *. congruence.
Qed.

Definition audit_file rounds limit md outputs :=
  let lines := output_lines outputs in
  match gather (module_symbols md) md with
  | Some procs =>
      let file := Assembly lines procs in
      if negb (existsb is_todo lines) && forallb (names_match file) procs &&
         checked_file rounds limit file
      then Some file else None
  | None => None
  end.

Theorem audited_catalogue rounds limit md outputs file :
  audit_file rounds limit md outputs = Some file ->
  code file = output_lines outputs /\ checked_file rounds limit file = true /\
  (forall l, In l (code file) -> is_todo l = false) /\
  (forall f, In (IFunc f) md ->
    exists proc, resolve file (entry proc) = Some proc /\
      for_function (module_symbols md) f = Some proc) /\
  forall proc, In proc (catalogue file) ->
    exists f, In (IFunc f) md /\ for_function (module_symbols md) f = Some proc.
Proof.
  unfold audit_file. cbv zeta.
  destruct (gather _ _) as [procs|] eqn:Gather; [|discriminate].
  destruct (_ && _ && _) eqn:Test; [|discriminate]. intro Same. injection Same as <-.
  rewrite !andb_true_iff, negb_true_iff, forallb_forall in Test.
  destruct Test as [[Ready Matches] Checked].
  split; [reflexivity|]. split; [exact Checked|]. split.
  - intros l Member. destruct (is_todo l) eqn:Todo; [|reflexivity].
    assert (Bad : existsb is_todo (output_lines outputs) = true).
    { apply existsb_exists. exists l. now split. } congruence.
  - split.
    + intros f Member. destruct (gathered_function _ _ _ _ Gather Member)
        as (proc & Here & Spec).
      exists proc. split; [exact (names_match_sound _ _ (Matches _ Here))|exact Spec].
    + intros proc. exact (gathered_entry _ _ _ _ Gather).
Qed.
