(** The compiler can check direct calls between procedures
    that take pointer arguments in registers. It first
    emits the ordinary allocated assembly. The checker
    reads this file, including the actual instructions at
    each call site and inside every callee.

    The proof concerns the typed entries of this file.
    The original caller supplies the [[capability]] layout,
    the linked continuation addresses, the stack reservation
    and the poll contract. The file supplies its own callees. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Abi Layout Emit Regs Checks Compile Amd64Labels
  Amd64Compiled Amd64CompiledMemory Amd64AuditCompiler Amd64AuditInterface
  Amd64AuditOptimized Amd64AuditWorld Amd64FipStack Amd64FipCheck Amd64FipModel
  Amd64FipCompiler Amd64FipProfiles Amd64FipPositions Amd64FipNested
  Amd64FipProtection Amd64FipDirectory.
Import ListNotations.
Local Open Scope list_scope.

Definition rooted_compile optimized rounds limit mode source :=
  match allocate_ir optimized mode source with
  | Pieces ps =>
      match force_pieces ps, final_ir optimized mode source with
      | Some outputs, Some md =>
          option_map (fun file => (md,outputs,file)) (audit_profiles rounds limit md outputs)
      | _,_ => None
      end
  | _ => None
  end.

(** ## Guarantees for each entry

    A return must pop the actual continuation and restore
    the caller's live words. The second clause covers
    every earlier instruction, including an attempt that
    faults within a nested call. *)

Definition profile_guarantee limit file p :=
  forall area height rt link w,
  stride area = limit ->
  rooted_stack area (profile_bounds p) height w -> stack_poll area w rt ->
  (forall target t, execution (image file) rt link height (profile_name p) (initial w) target t ->
     profile_result area p w target t) /\
  forall inside u pc v,
    reached (image file) rt link height (profile_name p) (initial w) inside u pc v ->
    protected_visit area file rt link p w inside u pc v.

Lemma checked_guarantee rounds limit file p :
  checked_profiles rounds limit file = true ->
  select_profile file (profile_name p) = Some p ->
  profile_guarantee limit file p.
Proof.
  intros Checked Found area height rt link w <- Layout Poll. split.
  - intros target t. exact (profile_execution _ _ _ _ _ _ _ _ _ _ Checked Found Layout Poll).
  - intros inside u pc v. exact (profile_safe _ _ _ _ _ _ _ _ _ _ _ _ Checked Found Layout Poll).
Qed.

Record rooted_program limit md outputs file : Prop := {
  profile_memory : memory_guarantees md outputs;
  profile_output : body_lines file = output_lines outputs;
  profile_labels : NoDup (symbolic_labels (body_lines file));
  profile_complete : forall l, In l (body_lines file) -> is_todo l = false;
  profile_function : forall f, In (IFunc f) md ->
    exists p, function_interface (module_symbols md) f = Some (inputs p) /\
      register_signature f = true /\ gives_lower p = pointer_result f /\
      select_profile file (profile_name p) = Some p /\ profile_guarantee limit file p;
  profile_callee : forall name p, select_profile file name = Some p ->
    exists f, In (IFunc f) md /\ function_interface (module_symbols md) f = Some (inputs p) /\
      register_signature f = true /\ gives_lower p = pointer_result f /\
      profile_name p = name
}.

Theorem audited_profile_program rounds limit md outputs file :
  memory_guarantees md outputs -> audit_profiles rounds limit md outputs = Some file ->
  rooted_program limit md outputs file.
Proof.
  intros Memory Accepted.
  destruct (audited_profiles _ _ _ _ _ Accepted) as (Lines & Checked & Ready & Entries & Origins).
  constructor; [exact Memory|exact Lines| |exact Ready| |].
  - apply unique_labels_spec. unfold checked_profiles in Checked.
    now apply andb_true_iff in Checked as [Labels _].
  - intros f Member. destruct (Entries _ Member) as (p & Good & Found).
    destruct (profile_origin _ _ _ Good) as [Kind [Spec Promise]].
    exists p. exact (conj Spec (conj Kind (conj Promise (conj Found
      (checked_guarantee _ _ _ _ Checked Found))))).
  - intros name p Selected. destruct (Origins _ _ Selected) as (f & Here & Good).
    destruct (profile_origin _ _ _ Good) as [Kind [Spec Promise]].
    exists f. exact (conj Here (conj Spec (conj Kind (conj Promise
      (eq_sym (proj2 (profile_found _ _ _ Selected))))))).
Qed.

(** ## Agreement with ordinary compilation

    The optimized and unoptimized paths use their usual
    final IR. A successful check leaves the emitted pieces
    unchanged and gives every compiled function the safety
    guarantee above. *)

Theorem rooted_compile_sound optimized rounds limit mode source md outputs file :
  rooted_compile optimized rounds limit mode source = Some (md,outputs,file) ->
  final_ir optimized mode source = Some md /\
  allocate_ir optimized mode source = Pieces (module_code_allocated md) /\
  force_pieces (module_code_allocated md) = Some outputs /\
  rooted_program limit md outputs file.
Proof.
  unfold rooted_compile.
  destruct (allocate_ir _ _ _) as [| |parts] eqn:Build; try discriminate.
  destruct (force_pieces parts) as [pieces|] eqn:Forced; [|discriminate].
  destruct (allocated_final _ _ _ _ Build) as (final & Final & Valid & Same).
  rewrite Final. destruct (audit_profiles _ _ _ _) as [candidate|] eqn:Test; [|discriminate].
  intro Success. injection Success as <- <- <-. subst parts.
  split; [reflexivity|]. split; [reflexivity|]. split; [exact Forced|].
  exact (audited_profile_program _ _ _ _ _ (validated_memory _ _ Valid Forced) Test).
Qed.
