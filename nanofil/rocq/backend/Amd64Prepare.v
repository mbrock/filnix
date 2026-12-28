(** A client that needs the final IR can keep it
    when the compiler prepares the assembly pieces.
    This saves a second run of promotion, copy
    propagation, check insertion and optimization.
    We prove that the result agrees with the ordinary
    compiler, including its reasons for refusal. *)

From Stdlib Require Import List String Bool.
From Nanofil Require Import Term Syntax Validate ValidFast.
From Nanofil Require Transport.
From Backend Require Import Pizlonate Copy Promote Regs Checks Compile Amd64Compiled.
Import ListNotations.
Local Open Scope string_scope.

Inductive preparation :=
| InvalidSource (why : string)
| OutsideSource (why : string)
| ReadySource (md : Syntax.module).

Definition prepared_code (result : preparation) :=
  match result with
  | InvalidSource why => Refused why
  | OutsideSource why => Outside why
  | ReadySource md => Pieces (module_code_allocated md)
  end.

(** ## The last IR pass

    The compiler can reuse its first validation
    when the selected passes preserve the verdict.
    Otherwise it validates the optimized IR before
    giving it to the backend. *)

Definition prepare_checks mode md :=
  let final := checks_module mode md in
  if match mode with CMReference => true | _ => can_skip_recheck mode md end
  then ReadySource final
  else match valid_fast final with
       | Some true => ReadySource final
       | _ => InvalidSource "the check passes made the module invalid"
       end.

Definition prepare_checked mode source :=
  match pizlonate_module source with
  | Some checked =>
      match Transport.decode_module checked with
      | Some md =>
          match valid_fast md with
          | None => OutsideSource "a function is outside the subset"
          | Some false => InvalidSource "the checked module is not valid"
          | Some true => prepare_checks mode md
          end
      | None => InvalidSource "the checked module does not read back"
      end
  | None => InvalidSource "an item is not of the unchecked grammar"
  end.

Lemma prepared_checks mode source :
  prepared_code (prepare_checked mode source) = checked_lines_allocated_checks mode source.
Proof.
  unfold prepare_checked, checked_lines_allocated_checks, checked_code, checked_code_with.
  destruct (pizlonate_module _); [|reflexivity].
  destruct (Transport.decode_module _) as [md|]; [|reflexivity].
  destruct (valid_fast md) as [[]|]; try reflexivity.
  unfold prepare_checks. destruct mode; cbn beta iota zeta; try reflexivity.
  all: try destruct (can_skip_recheck _ md); try reflexivity.
  all: destruct (valid_fast _) as [[]|]; reflexivity.
Qed.

Lemma prepared_final mode source md :
  prepare_checked mode source = ReadySource md -> checked_final mode source = Some md.
Proof.
  unfold prepare_checked, checked_final.
  destruct (pizlonate_module _); [|discriminate].
  destruct (Transport.decode_module _) as [initial|]; [|discriminate].
  destruct (valid_fast initial) as [[]|]; try discriminate.
  unfold prepare_checks. cbn zeta.
  destruct (match mode with CMReference => true | _ => can_skip_recheck mode initial end).
  - intro Done. now injection Done as <-.
  - destruct (valid_fast _) as [[]|]; try discriminate. intro Done. now injection Done as <-.
Qed.


(** ## Two entry points

    The optimizing frontend asks for check insertion
    directly after promotion and copy propagation.
    The backend command also checks the input's
    shape and declines plain modules. *)

Definition prepare_cc mode source :=
  match promote_module source with
  | None => InvalidSource "promotion refuses the module"
  | Some promoted =>
      match copy_module promoted with
      | None => InvalidSource "copy propagation refuses the module"
      | Some copied => prepare_checked mode copied
      end
  end.

Definition prepare_file mode source :=
  match source with
  | TApp f [TList items] =>
      if negb (String.eqb f "module") then InvalidSource "not a module"
      else if negb (forallb func_named_by_atom items) then
        InvalidSource "a function's name is not an atom"
      else if negb (module_filc items) then OutsideSource "a plain module"
      else prepare_cc mode source
  | _ => InvalidSource "not a module"
  end.

Lemma prepared_cc mode source :
  prepared_code (prepare_cc mode source) = cc_allocated_checks mode source.
Proof.
  unfold prepare_cc, cc_allocated_checks, promoted_code.
  destruct (promote_module _); [|reflexivity].
  destruct (copy_module _); [apply prepared_checks|reflexivity].
Qed.

Theorem prepared_ordinary mode source :
  prepared_code (prepare_file mode source) = compile_allocated_checks mode source.
Proof.
  unfold prepare_file, compile_allocated_checks.
  destruct source as [| |f [|[| | |items] [|extra rest]]|]; try reflexivity.
  destruct (negb (String.eqb f "module")); [reflexivity|].
  destruct (negb (forallb func_named_by_atom items)); [reflexivity|].
  destruct (negb (module_filc items)); [reflexivity|apply prepared_cc].
Qed.

Theorem prepared_valid mode source md :
  prepare_file mode source = ReadySource md ->
  final_module mode source = Some md /\ valid md = Some true /\
  compile_allocated_checks mode source = Pieces (module_code_allocated md).
Proof.
  intro Ready. pose proof (prepared_ordinary mode source) as Code.
  rewrite Ready in Code. cbn [prepared_code] in Code. symmetry in Code.
  assert (Final : final_module mode source = Some md).
  { unfold prepare_file in Ready.
    destruct source as [| |f [|[| | |items] [|extra rest]]|]; try discriminate.
    destruct (negb (String.eqb f "module")); [discriminate|].
    destruct (negb (forallb func_named_by_atom items)); [discriminate|].
    destruct (negb (module_filc items)); [discriminate|].
    unfold prepare_cc in Ready. unfold final_module.
    destruct (promote_module _); [|discriminate].
    destruct (copy_module _); [now apply prepared_final|discriminate]. }
  destruct (allocated_valid _ _ _ (allocated_entry _ _ _ Code)) as (out & Found & Valid & _).
  rewrite Final in Found. injection Found as <-. exact (conj Final (conj Valid Code)).
Qed.

Theorem prepared_iff mode source md :
  prepare_file mode source = ReadySource md <->
    final_module mode source = Some md /\ exists ps, compile_allocated_checks mode source = Pieces ps.
Proof.
  split.
  - intro Done. destruct (prepared_valid _ _ _ Done) as (Final & _ & Run).
    split; [exact Final|]. eexists. exact Run.
  - intros (Final & ps & Done). rewrite <- prepared_ordinary in Done.
    destruct (prepare_file mode source) as [| |out] eqn:Ready; try discriminate.
    destruct (prepared_valid _ _ _ Ready) as [Other _]. congruence.
Qed.
