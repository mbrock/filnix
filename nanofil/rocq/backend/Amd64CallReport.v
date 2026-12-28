(** We expose two checks on calls in the output of the
    ordinary register allocator. The first checks direct
    calls between functions in the file. The second looks
    at one function that gets a pointer to a global object.

    A passing check of a single getter says nothing about
    unrelated entry points. Only the whole file check can
    release assembly to the caller of the compiler. *)

From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Abi Layout Emit Regs Checks Compile Amd64Word
  Amd64Compiled Amd64AuditInterface Amd64AuditCompiler Amd64AuditCompilerExplain
  Amd64AuditOptimized Amd64FipModel Amd64FipCompiler Amd64FipProfiles
  Amd64FipDirectory Amd64FipChecked Amd64FipArguments Amd64FipStride
  Amd64GetterCompiler.
Import ListNotations.
Local Open Scope Z_scope.

(** ## The listing that the checker receives

    Both checks need the final module and the complete
    assembly file. We report compilation errors separately
    from the checker's refusal to justify a call. *)

Inductive inspection (A : Type) :=
| Unavailable (issue : compiler_issue)
| Unconfirmed
| Confirmed (answer : A).

Arguments Unavailable {A}.
Arguments Unconfirmed {A}.
Arguments Confirmed {A} _.

Definition inspect {A : Type} mode source
    (check : Syntax.module -> list (list (list line)) -> option A) :=
  match compile_allocated_checks mode source with
  | Refused why => Unavailable (CompilerRefused why)
  | Outside why => Unavailable (CompilerOutside why)
  | Pieces ps =>
      match force_pieces ps, final_module mode source with
      | None,_ => Unavailable EmissionFailed
      | Some _,None => Unavailable MissingFinalModule
      | Some outputs,Some md =>
          match check md outputs with
          | Some answer => Confirmed answer
          | None => Unconfirmed
          end
      end
  end.

Lemma inspected {A : Type} mode source check (answer : A) :
  inspect mode source check = Confirmed answer ->
  exists ps md outputs, compile_allocated_checks mode source = Pieces ps /\
    force_pieces ps = Some outputs /\ final_module mode source = Some md /\
    check md outputs = Some answer.
Proof.
  unfold inspect. destruct (compile_allocated_checks _ _) as [| |ps]; try discriminate.
  destruct (force_pieces ps) as [outputs|] eqn:Emit; [|discriminate].
  destruct (final_module _ _) as [md|]; [|discriminate].
  destruct (check _ _) as [value|] eqn:Checked; [|discriminate].
  intro H. injection H as ->. exists ps,md,outputs. repeat split; assumption.
Qed.

(** ## Every compiled function

    We first allow any frame size in the machine's
    address space. The reported stride then suffices for
    every checked frame. The caller chooses how many
    nested calls to reserve space for. *)

Definition report_calls rounds mode source :=
  inspect mode source (fun md outputs =>
    option_map (fun file => (md,outputs,file))
      (audit_profiles rounds (size_modulus S64) md outputs)).

Lemma calls_checked rounds mode source md outputs file :
  report_calls rounds mode source = Confirmed (md,outputs,file) ->
  (exists ps, compile_allocated_checks mode source = Pieces ps /\ force_pieces ps = Some outputs) /\
  rooted_compile false rounds (required_stride file) mode source = Some (md,outputs,file).
Proof.
  intro Accepted. unfold report_calls in Accepted.
  destruct (inspected _ _ _ _ Accepted) as (ps & m & lines & Build & Emit & Final & Checked).
  destruct (audit_profiles _ _ _ _) as [p|] eqn:Profiles; [|discriminate].
  injection Checked as <- <- <-. split; [now exists ps|].
  apply (rooted_compile_tight false rounds (size_modulus S64)).
  unfold rooted_compile. cbn [allocate_ir final_ir].
  now rewrite (allocated_entry _ _ _ Build), Emit, Final, Profiles.
Qed.

Theorem calls_safe rounds mode source md outputs file :
  report_calls rounds mode source = Confirmed (md,outputs,file) ->
  compile_allocated_checks mode source = Pieces (module_code_allocated md) /\
  force_pieces (module_code_allocated md) = Some outputs /\
  rooted_program (required_stride file) md outputs file /\
  forall f, In (IFunc f) md ->
  exists p, function_interface (module_symbols md) f = Some (inputs p) /\
    select_profile file (profile_name p) = Some p /\
    safe_profile (module_symbols md) f (required_stride file) file p.
Proof.
  intro Accepted. destruct (calls_checked _ _ _ _ _ _ Accepted)
    as [(ps & Build & Emit) Checked].
  destruct (rooted_compile_sound _ _ _ _ _ _ _ _ Checked)
    as (_ & Same & Forced & Program).
  cbn [allocate_ir] in Same.
  rewrite (allocated_entry _ _ _ Build) in Same. injection Same as ->.
  exact (conj Build (conj Forced (conj Program (rooted_memory_safety _ _ _ _ _ _ _ _ Checked)))).
Qed.

(** ## A single global getter

    The data and function indices refer to the final
    module. The guarantee requires an initialized cache
    and applies only to the selected caller. *)

Definition report_getter rounds mode source data caller :=
  inspect mode source (getter_select rounds data caller).

Theorem inspected_getter rounds mode source data caller program :
  report_getter rounds mode source data caller = Confirmed program ->
  exists md outputs, final_module mode source = Some md /\
    compile_allocated_checks mode source = Pieces (module_code_allocated md) /\
    force_pieces (module_code_allocated md) = Some outputs /\
    getter_origin md outputs data caller program.
Proof.
  intro Accepted.
  destruct (inspected _ _ _ _ Accepted) as (ps & m & lines & Build & Emit & Final & Checked).
  assert (Ready : getter_compile false rounds mode source data caller = Some program).
  { unfold getter_compile. cbn [allocate_ir final_ir].
    now rewrite (allocated_entry _ _ _ Build), Emit, Final. }
  destruct (getter_compile_sound _ _ _ _ _ _ _ Ready)
    as (md & outputs & Module & Same & Forced & Origin).
  cbn [allocate_ir] in Same.
  rewrite (allocated_entry _ _ _ Build) in Same. injection Same as ->.
  exists md,outputs. exact (conj Module (conj Build (conj Forced Origin))).
Qed.
