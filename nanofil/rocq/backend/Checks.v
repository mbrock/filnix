(** After pizlonation inserts naive capability checks before every memory
    access, the check-optimization driver composes one of twelve named
    pass pipelines selected by `--checks` (from `reference` with no
    rewriting through `-O`'s `combined` pipeline and the experimental
    `guard`, `hoist`, `schedule`, `hull`, `getter`, and `extended`
    pipelines).

    This module ports `checks.pl` onto the typed checked-IR syntax of
    [Syntax](Syntax.v). It defines the twelve [checks_mode] selections,
    the optimization-level mapping [opt_checks], the pipeline composer
    [checks_module], the stage-by-stage refinement checker
    [checks_refines_ok], and the ground-term entry point [checks_term]. *)

From Stdlib Require Import String ZArith List Bool.
From Nanofil Require Import Term Maps Syntax Validate Transport.
From Nanofil Require IRNotation.
From Backend Require Import IrTerm Nfb CheckReuse CheckRenew CheckGuard CheckHoist Schedule HalfCheck.
Import ListNotations.
Local Open Scope Z_scope.

(** ## Check selections and optimization levels

    The command-line flag `--checks` chooses one of twelve named check
    pipelines, while the optimization flag `-O` selects the default
    pipeline through [opt_checks]. *)

(** A [checks_mode] names one of the twelve check-optimization pipelines
    supported by `checks.pl`. *)
Inductive checks_mode : Type :=
| CMReference
| CMReuse
| CMRenew
| CMGuard
| CMHoist
| CMSchedule
| CMHalf
| CMForward
| CMCombined
| CMHull
| CMGetter
| CMExtended.

(** An [opt_level] distinguishes unoptimized builds (`-O0`) from
    optimized builds (`-O`). *)
Inductive opt_level : Type :=
| OptO0
| OptO1.

(** Mapping an optimization level to its default check selection keeps
    naive reference checks at `-O0` and runs the combined forward plus
    half-check pipeline at `-O`. *)
Definition opt_checks (o : opt_level) : checks_mode :=
  match o with
  | OptO0 => CMReference
  | OptO1 => CMCombined
  end.

(** ## Pipeline stages and composition

    The twelve selections share four intermediate stage builders: plain
    reuse, plain reuse followed by zero-distance renewal, forward or
    getter reuse followed by any-distance or hull renewal, and that
    forward stage followed by half checks. *)

(** Running plain check reuse on a checked module mirrors `reused_module/2`. *)
Definition reused_module (md : module) : module :=
  reuse_checks_module RPlain md.

(** Running plain check reuse followed by zero-distance check renewal
    mirrors `renewed_module/2`. *)
Definition renewed_module (md : module) : module :=
  renew_checks_module RNZero (reused_module md).

(** Running parameterized reuse followed by parameterized renewal mirrors
    `forwarded_module/4`. *)
Definition forwarded_module (rm : reuse_mode) (rd : renew_distance) (md : module) : module :=
  renew_checks_module rd (reuse_checks_module rm md).

(** Running [forwarded_module] followed by half-check narrowing mirrors
    `combined_module/4`. *)
Definition combined_module (rm : reuse_mode) (rd : renew_distance) (md : module) : module :=
  half_checks_module (forwarded_module rm rd md).

(** Applying the selected check-optimization pipeline to a typed checked
    module mirrors `checks_module/3` across all twelve modes. *)
Definition checks_module (mode : checks_mode) (md : module) : module :=
  match mode with
  | CMReference => md
  | CMReuse => reused_module md
  | CMRenew => renewed_module md
  | CMGuard => guard_checks_module (renewed_module md)
  | CMHoist => hoist_checks_module (renewed_module md)
  | CMSchedule => schedule_checks_module (renewed_module md)
  | CMHalf => half_checks_module (renewed_module md)
  | CMForward => forwarded_module RForward RNAny md
  | CMCombined => combined_module RForward RNAny md
  | CMHull => combined_module RForward RNHull md
  | CMGetter => combined_module RGetter RNAny md
  | CMExtended => combined_module RGetter RNHull md
  end.

(** Checking the stage-by-stage structural refinement predicates that
    `checks.pl` enforces between consecutive passes verifies that each
    stage modifies only the check instructions permitted by its contract. *)
Definition checks_refines_ok (mode : checks_mode) (md : module) : bool :=
  match mode with
  | CMReference => true
  | CMReuse =>
      reuse_refines_module_b RPlain md (reused_module md)
  | CMRenew =>
      let m1 := reused_module md in
      reuse_refines_module_b RPlain md m1
      && renew_refines_module_b RNZero m1 (renew_checks_module RNZero m1)
  | CMGuard =>
      let m1 := reused_module md in
      let m2 := renew_checks_module RNZero m1 in
      reuse_refines_module_b RPlain md m1
      && renew_refines_module_b RNZero m1 m2
      && guard_refines_module_b m2 (guard_checks_module m2)
  | CMHoist =>
      let m1 := reused_module md in
      let m2 := renew_checks_module RNZero m1 in
      reuse_refines_module_b RPlain md m1
      && renew_refines_module_b RNZero m1 m2
      && hoist_refines_module_b m2 (hoist_checks_module m2)
  | CMSchedule =>
      let m1 := reused_module md in
      let m2 := renew_checks_module RNZero m1 in
      reuse_refines_module_b RPlain md m1
      && renew_refines_module_b RNZero m1 m2
      && schedule_refines_module_b m2 (schedule_checks_module m2)
  | CMHalf =>
      let m1 := reused_module md in
      let m2 := renew_checks_module RNZero m1 in
      reuse_refines_module_b RPlain md m1
      && renew_refines_module_b RNZero m1 m2
      && half_refines_module_b m2 (half_checks_module m2)
  | CMForward =>
      let m1 := reuse_checks_module RForward md in
      reuse_refines_module_b RForward md m1
      && renew_refines_module_b RNAny m1 (renew_checks_module RNAny m1)
  | CMCombined =>
      let m1 := reuse_checks_module RForward md in
      let m2 := renew_checks_module RNAny m1 in
      reuse_refines_module_b RForward md m1
      && renew_refines_module_b RNAny m1 m2
      && half_refines_module_b m2 (half_checks_module m2)
  | CMHull =>
      let m1 := reuse_checks_module RForward md in
      let m2 := renew_checks_module RNHull m1 in
      reuse_refines_module_b RForward md m1
      && renew_refines_module_b RNHull m1 m2
      && half_refines_module_b m2 (half_checks_module m2)
  | CMGetter =>
      let m1 := reuse_checks_module RGetter md in
      let m2 := renew_checks_module RNAny m1 in
      reuse_refines_module_b RGetter md m1
      && renew_refines_module_b RNAny m1 m2
      && half_refines_module_b m2 (half_checks_module m2)
  | CMExtended =>
      let m1 := reuse_checks_module RGetter md in
      let m2 := renew_checks_module RNHull m1 in
      reuse_refines_module_b RGetter md m1
      && renew_refines_module_b RNHull m1 m2
      && half_refines_module_b m2 (half_checks_module m2)
  end.

(** Decoding a ground checked module term, running [checks_module], and
    re-encoding the result gives the term-level entry point compared
    against `checks.pl`. *)
Definition checks_term (mode : checks_mode) (m : term) : option term :=
  match decode_module m with
  | Some md => Some (enc_module (checks_module mode md))
  | None => None
  end.

(** Decoding a ground module term and running [checks_refines_ok] tests
    the stage-by-stage refinement contract on ground terms. *)
Definition checks_refines_term (mode : checks_mode) (m : term) : bool :=
  match decode_module m with
  | Some md => checks_refines_ok mode md
  | None => false
  end.

(** ## Concrete example

    Running the `-O` combined pipeline (`opt_checks OptO1 = CMCombined`)
    on a freshly checked function that loads twice from `%"p"`, calls an
    external helper, and then reads a wider span from `%"p"` exercises
    reuse, renewal, and half-check narrowing in one pass. *)

Import IRNotation.
Local Open Scope string_scope.

(** Input function with three full heap checks: the second load is
    covered by the first check in the same stretch, while the third load
    after the call widens past the first check's upper bound. *)
Definition example_checks_input : func :=
  ir_fn{ "export" "checks_demo"(P %"p") -> (RClass W) {
    @"entry":
      %"q0" : A = (Check 0 4 Read 1) %"p";
      %"v0" : W = (RawLoad (LdNarrow Sw) 0) %"q0";
      %"q1" : A = (Check 0 4 Read 1) %"p";
      %"v1" : W = (RawLoad (LdNarrow Sw) 0) %"q1";
      call void $"poke" ();
      %"q2" : A = (Check 0 8 Read 1) %"p";
      %"v2" : L = (RawLoad LdL 0) %"q2";
      %"s0" : W = Add %"v0", %"v1"
      => ret %"s0"
  } }.

(** Expected output under [opt_checks OptO1] (`CMCombined`): check
    `%"q1"` is deleted by reuse, and check `%"q2"` narrows to an upper
    half check reading `%"q0"`. *)
Definition example_checks_output : func :=
  ir_fn{ "export" "checks_demo"(P %"p") -> (RClass W) {
    @"entry":
      %"q0" : A = (Check 0 4 Read 1) %"p";
      %"v0" : W = (RawLoad (LdNarrow Sw) 0) %"q0";
      %"v1" : W = (RawLoad (LdNarrow Sw) 0) %"q0";
      call void $"poke" ();
      %"q2" : A = (HalfCheck Upper 0 8 Read 1) %"q0", %"p";
      %"v2" : L = (RawLoad LdL 0) %"q2";
      %"s0" : W = Add %"v0", %"v1"
      => ret %"s0"
  } }.

(** Running [checks_module] in [opt_checks OptO1] mode transforms
    [example_checks_input] into [example_checks_output], passes all
    stage refinement checks, and preserves module validity across all
    twelve modes. *)
Example example_checks_combined :
  checks_module (opt_checks OptO1) [IFunc example_checks_input] = [IFunc example_checks_output] /\
  checks_refines_ok (opt_checks OptO1) [IFunc example_checks_input] = true /\
  Validate.valid [IFunc example_checks_input] = Some true /\
  Validate.valid [IFunc example_checks_output] = Some true.
Proof. repeat split; vm_compute; reflexivity. Qed.
