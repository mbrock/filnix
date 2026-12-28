(** We start at the C driver's input and check calls
    between functions in the resulting assembly file.
    If the audit succeeds, each function has its own
    entry contract. The checker follows the caller's
    [[capability]] into the callee and protects the
    suspended stack frame.

    The theorem covers what the native instructions
    can access. It does not give the C source a meaning
    or prove that the optimizer preserved that meaning. *)

From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Plan Abi Layout Emit Regs Checks Compile Amd64Word
  Amd64Compiled Amd64AuditInterface Amd64AuditCompiler Amd64AuditOptimized
  Amd64FipModel Amd64FipProfiles Amd64FipChecked Amd64FipArguments Amd64FipStride.
From Opt Require Import Opt.
From Frontend Require Import CAst CLex CParse CLowerState CAudit.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** ## Checking the selected IR

    The frontend can supply unoptimized IR or run its
    own optimization passes first. We check the actual
    output of the selected path. In both cases extra
    file scope assembly stops the audit. *)

Inductive call_audit :=
| CallInputFailed (message : string)
| CallFileAssembly
| CallsUnconfirmed
| CallsAudited (md : Syntax.module) (outputs : list (list (list line))) (file : rooted_file).

Definition check_calls rounds mode input :=
  match input with
  | InputFailed message => CallInputFailed message
  | InputAssembly => CallFileAssembly
  | InputIR passes source =>
      match rooted_compile passes rounds (size_modulus S64) mode source with
      | None => CallsUnconfirmed
      | Some (md,outputs,file) => CallsAudited md outputs file
      end
  end.

Definition calls_tokens opts levels rounds mode tokens :=
  check_calls rounds mode (prepare_tokens opts levels tokens).

Definition calls_chars opts levels rounds mode c23 filename chars :=
  check_calls rounds mode (prepare_chars opts levels c23 filename chars).

(** ## The safety statement

    The caller reserves space for the desired nesting
    depth using the largest frame in the file. The
    proof covers visits that stop inside a callee as
    well as ordinary returns. *)

Definition call_guarantee md outputs file :=
  rooted_program (required_stride file) md outputs file /\
  forall f, In (IFunc f) md ->
  exists p, function_interface (module_symbols md) f = Some (inputs p) /\
    select_profile file (profile_name p) = Some p /\
    safe_profile (module_symbols md) f (required_stride file) file p.

Theorem checked_tokens opts levels rounds mode tokens md outputs file :
  calls_tokens opts levels rounds mode tokens = CallsAudited md outputs file ->
  ordinary_translation opts levels mode tokens md outputs /\
  call_guarantee md outputs file.
Proof.
  unfold calls_tokens, check_calls.
  destruct (prepare_tokens _ _ _) as [message| |passes source] eqn:Ready; try discriminate.
  destruct (rooted_compile _ _ _ _ _) as [[[m pieces] candidate]|] eqn:Build; [|discriminate].
  intro Success. injection Success as <- <- <-.
  pose proof (rooted_compile_tight _ _ _ _ _ _ _ _ Build) as Accepted.
  destruct (rooted_compile_sound _ _ _ _ _ _ _ _ Accepted) as (_ & Same & Emit & Program).
  split.
  - exact (prepared_translation _ _ _ _ _ _ _ _ Ready Same Emit).
  - exact (conj Program (rooted_memory_safety _ _ _ _ _ _ _ _ Accepted)).
Qed.

Theorem checked_source opts levels rounds mode c23 filename chars md outputs file :
  calls_chars opts levels rounds mode c23 filename chars = CallsAudited md outputs file ->
  (exists tokens, lex_chars filename chars = COk tokens /\
    ordinary_translation opts levels mode (if c23 then c23_tokens tokens else tokens) md outputs) /\
  call_guarantee md outputs file.
Proof.
  unfold calls_chars, prepare_chars.
  destruct (lex_chars filename chars) as [tokens|] eqn:Lex; [|discriminate].
  intro Success.
  destruct (checked_tokens opts levels rounds mode (if c23 then c23_tokens tokens else tokens)
    _ _ _ Success) as [Translation Safe].
  split; [|exact Safe]. exists tokens. exact (conj eq_refl Translation).
Qed.
