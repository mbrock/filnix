(** Each individual check-optimization pass preserves module validity and
    its structural refinement relation under its own stage preconditions.
    This file composes the six pass proofs for reuse, renewal, range
    guards, limit hoisting, scheduled checks, and half checks into
    unified refinement, validity-preservation, and runtime-soundness
    theorems covering all twelve `--checks` selections of [Checks](Checks.v)
    from unchecked input through pizlonation and check optimization. *)

From Stdlib Require Import List Bool.
From Nanofil Require Import Syntax Validate ValidFast Values Memory Runtime Ops Semantics Machine Transport.
From Backend Require Import Checks CheckReuse CheckRenew CheckGuard CheckHoist Schedule HalfCheck
  Pizlonate PizlonateEvidenceProof PizlonateProof PizlonateSoundness
  CheckReuseProof CheckRenewProof CheckGuardProof CheckHoistProof ScheduleProof HalfCheckProof Compile.
Import ListNotations.

(** ## Stage refinement across all twelve selections

    Every pass invoked by [checks_module] satisfies its companion
    refinement relation when started from an unstaged checked module.
    Composing the six individual refinement theorems yields a single
    refinement guarantee for all twelve selections. *)

(** Every selection in [checks_mode] satisfies all of its intermediate
    structural refinement checks on any unstaged checked module. *)
Theorem checks_module_refines_ok : forall mode md,
  unstaged_checks_module md = true ->
  checks_refines_ok mode md = true.
Proof.
  intros mode md Hu.
  destruct mode; cbn [checks_refines_ok reused_module renewed_module forwarded_module combined_module].
  - reflexivity.
  - exact (reuse_checks_refines_b RPlain md).
  - apply andb_true_iff; split.
    + exact (reuse_checks_refines_b RPlain md).
    + apply renew_checks_refines_b, unstaged_implies_no_check_ahead, reuse_checks_preserves_unstaged, Hu.
  - repeat (apply andb_true_iff; split).
    + exact (reuse_checks_refines_b RPlain md).
    + apply renew_checks_refines_b, unstaged_implies_no_check_ahead, reuse_checks_preserves_unstaged, Hu.
    + exact (guard_checks_refines_b _).
  - repeat (apply andb_true_iff; split).
    + exact (reuse_checks_refines_b RPlain md).
    + apply renew_checks_refines_b, unstaged_implies_no_check_ahead, reuse_checks_preserves_unstaged, Hu.
    + exact (hoist_checks_refines_b _).
  - repeat (apply andb_true_iff; split).
    + exact (reuse_checks_refines_b RPlain md).
    + apply renew_checks_refines_b, unstaged_implies_no_check_ahead, reuse_checks_preserves_unstaged, Hu.
    + apply schedule_checks_refines_b, no_check_ahead_after_renew, Hu.
  - repeat (apply andb_true_iff; split).
    + exact (reuse_checks_refines_b RPlain md).
    + apply renew_checks_refines_b, unstaged_implies_no_check_ahead, reuse_checks_preserves_unstaged, Hu.
    + exact (half_checks_refines_b _).
  - apply andb_true_iff; split.
    + exact (reuse_checks_refines_b RForward md).
    + apply renew_checks_refines_b, unstaged_implies_no_check_ahead, reuse_checks_preserves_unstaged, Hu.
  - repeat (apply andb_true_iff; split).
    + exact (reuse_checks_refines_b RForward md).
    + apply renew_checks_refines_b, unstaged_implies_no_check_ahead, reuse_checks_preserves_unstaged, Hu.
    + exact (half_checks_refines_b _).
  - repeat (apply andb_true_iff; split).
    + exact (reuse_checks_refines_b RForward md).
    + apply renew_checks_refines_b, unstaged_implies_no_check_ahead, reuse_checks_preserves_unstaged, Hu.
    + exact (half_checks_refines_b _).
  - repeat (apply andb_true_iff; split).
    + exact (reuse_checks_refines_b RGetter md).
    + apply renew_checks_refines_b, unstaged_implies_no_check_ahead, reuse_checks_preserves_unstaged, Hu.
    + exact (half_checks_refines_b _).
  - repeat (apply andb_true_iff; split).
    + exact (reuse_checks_refines_b RGetter md).
    + apply renew_checks_refines_b, unstaged_implies_no_check_ahead, reuse_checks_preserves_unstaged, Hu.
    + exact (half_checks_refines_b _).
Qed.

(** ## Validity preservation across all twelve selections

    A freshly pizlonated module satisfies [Validate.valid],
    [fresh_checks_module], [unstaged_checks_module], and
    [unique_proof_defs_module]. Those four invariants suffice to carry
    module validity through every single check-optimization pipeline. *)

(** Running [forwarded_module] preserves [Validate.valid] for every reuse
    mode and renewal distance on any valid, fresh, unstaged module. *)
Local Lemma forwarded_module_preserves_valid : forall rm rd md,
  Validate.valid md = Some true ->
  fresh_checks_module md = true ->
  unstaged_checks_module md = true ->
  Validate.valid (forwarded_module rm rd md) = Some true.
Proof.
  intros rm rd md Hv Hf Hu. unfold forwarded_module.
  apply renew_checks_preserves_valid.
  - exact (reuse_checks_preserves_valid rm md Hv Hf).
  - exact (unstaged_implies_no_renew_readers _ (reuse_checks_preserves_unstaged rm md Hu)).
Qed.

(** Running [checks_module] preserves [Validate.valid] across all twelve
    selections of [checks_mode]. *)
Theorem checks_module_preserves_valid : forall mode md,
  Validate.valid md = Some true ->
  fresh_checks_module md = true ->
  unstaged_checks_module md = true ->
  unique_proof_defs_module md = true ->
  Validate.valid (checks_module mode md) = Some true.
Proof.
  intros mode md Hv Hf Hu Huniq.
  destruct mode; cbn [checks_module reused_module renewed_module combined_module].
  - exact Hv.
  - exact (reuse_checks_preserves_valid RPlain md Hv Hf).
  - exact (forwarded_module_preserves_valid RPlain RNZero md Hv Hf Hu).
  - exact (guard_checks_preserves_valid _ (forwarded_module_preserves_valid RPlain RNZero md Hv Hf Hu)).
  - exact (hoist_checks_preserves_valid _ (forwarded_module_preserves_valid RPlain RNZero md Hv Hf Hu)).
  - apply schedule_checks_preserves_valid.
    + exact (forwarded_module_preserves_valid RPlain RNZero md Hv Hf Hu).
    + exact (schedule_ready_after_renew md Hv Hf Hu Huniq).
  - exact (half_checks_preserves_valid _ (forwarded_module_preserves_valid RPlain RNZero md Hv Hf Hu)).
  - exact (forwarded_module_preserves_valid RForward RNAny md Hv Hf Hu).
  - exact (half_checks_preserves_valid _ (forwarded_module_preserves_valid RForward RNAny md Hv Hf Hu)).
  - exact (half_checks_preserves_valid _ (forwarded_module_preserves_valid RForward RNHull md Hv Hf Hu)).
  - exact (half_checks_preserves_valid _ (forwarded_module_preserves_valid RGetter RNAny md Hv Hf Hu)).
  - exact (half_checks_preserves_valid _ (forwarded_module_preserves_valid RGetter RNHull md Hv Hf Hu)).
Qed.

(** ## Skipping the second validation

    The compiler can recognize when the combined passes preserve the
    first verdict without running the [[validator]] again. If the input
    already contains optimized checks, the compiler keeps both validation
    steps. This fallback lets the compiler accept the same inputs even
    when it receives IR from another producer. *)

(** The combined passes reuse checks, [[renew]] them and narrow them to
    [[half_check|half checks]]. Their proofs need only the two tests that
    [can_skip_recheck] performs on a valid input. Only scheduling needs
    the additional test for unique proof definitions. *)
Lemma can_skip_recheck_sound : forall mode md,
  valid_fast md = Some true ->
  can_skip_recheck mode md = true ->
  valid_fast (checks_module mode md) = Some true.
Proof.
  intros mode md. rewrite !valid_fast_eq. intros Hv Hskip.
  destruct mode; try discriminate Hskip.
  apply andb_true_iff in Hskip as [Hf Hu].
  exact (half_checks_preserves_valid _
           (forwarded_module_preserves_valid RForward RNAny md Hv Hf Hu)).
Qed.

(** The compiler returns exactly the same result as it would if it
    validated every rewritten module. This equality covers any input
    term, including malformed terms and modules outside the model. *)
Theorem checked_code_eq : forall mode code m,
  checked_code mode code m = checked_code_with true mode code m.
Proof.
  intros mode code m. unfold checked_code, checked_code_with.
  destruct (pizlonate_module m) as [checked|]; [|reflexivity].
  destruct (decode_module checked) as [md|]; [|reflexivity].
  destruct (valid_fast md) as [ [] |] eqn:Hv; try reflexivity.
  destruct (can_skip_recheck mode md) eqn:Hskip.
  - rewrite (can_skip_recheck_sound mode md Hv Hskip). reflexivity.
  - reflexivity.
Qed.

(** Each load in the original function has its own check. Running the
    combined passes once lets the second load reuse the first check.
    If the compiler sees that output as input, it validates again. *)
Example combined_recheck_cases :
  can_skip_recheck CMCombined [IFunc example_checks_input] = true /\
  can_skip_recheck CMCombined [IFunc example_checks_output] = false.
Proof. split; reflexivity. Qed.

(** ## End-to-end runtime soundness

    Connecting [checks_module_preserves_valid] with
    [PizlonateProof.pizlonate_module_valid],
    [PizlonateProof.pizlonate_module_fresh_checks],
    [PizlonateProof.pizlonate_module_unstaged_checks],
    [PizlonateProof.pizlonate_module_unique_proofs], and
    [PizlonateSound] establishes that no valid unchecked module compiled
    through pizlonation and any of the twelve `--checks` pipelines can
    ever reach an [[unchecked]] outcome under any [Runtime]. *)

Module ChecksSound (R : Runtime).

  Module PS := PizlonateSound R.

  (** Any reachable execution of a valid, fresh, unstaged, unique-proof
      checked module optimized under any [checks_mode] never reaches an
      unchecked outcome. *)
  Theorem valid_checks_no_unchecked : forall mode md ge f xs fr m fuel s0 c s w,
    Validate.valid md = Some true ->
    fresh_checks_module md = true ->
    unstaged_checks_module md = true ->
    unique_proof_defs_module md = true ->
    ge_module ge = checks_module mode md ->
    ge_free ge = R.free ->
    In (IFunc f) (checks_module mode md) ->
    call_frame f xs = Some fr ->
    R.ready s0 m ->
    PS.S.GD.G.H.P.I.RM.mreachable ge (mkConfig fr [] m fuel, s0) (c, s) ->
    step ge c <> Done (Unchecked w).
  Proof.
    intros mode md ge f xs fr m fuel s0 c s w Hv Hf Hu Huniq.
    exact (PS.valid_module_no_unchecked ge (checks_module mode md) f xs fr m fuel s0 c s w
             (checks_module_preserves_valid mode md Hv Hf Hu Huniq)).
  Qed.

  (** Any valid unchecked module compiled by pizlonation and optimized
      under any of the twelve selections of [checks_mode] never reaches
      an unchecked outcome. *)
  Theorem pizlonate_checks_no_unchecked : forall mode m_in m_out md ge f xs fr m fuel s0 c s w,
    valid_unchecked_module m_in ->
    Pizlonate.pizlonate_module m_in = Some m_out ->
    Transport.decode_module m_out = Some md ->
    ge_module ge = checks_module mode md ->
    ge_free ge = R.free ->
    In (IFunc f) (checks_module mode md) ->
    call_frame f xs = Some fr ->
    R.ready s0 m ->
    PS.S.GD.G.H.P.I.RM.mreachable ge (mkConfig fr [] m fuel, s0) (c, s) ->
    step ge c <> Done (Unchecked w).
  Proof.
    intros mode m_in m_out md ge f xs fr m fuel s0 c s w Hin Hrun Hdec.
    destruct (pizlonate_module_valid _ _ Hin Hrun) as [out [Hdec' Hv]].
    rewrite Hdec in Hdec'. injection Hdec' as <-.
    exact (valid_checks_no_unchecked mode md ge f xs fr m fuel s0 c s w Hv
             (pizlonate_module_fresh_checks _ _ _ Hin Hrun Hdec)
             (pizlonate_module_unstaged_checks _ _ _ Hin Hrun Hdec)
             (pizlonate_module_unique_proofs _ _ _ Hin Hrun Hdec)).
  Qed.

  (** Both optimization levels (`-O0` and `-O`) preserve memory safety
      from unchecked input through pizlonation and [opt_checks]. *)
  Theorem pizlonate_opt_checks_no_unchecked : forall opt m_in m_out md ge f xs fr m fuel s0 c s w,
    valid_unchecked_module m_in ->
    Pizlonate.pizlonate_module m_in = Some m_out ->
    Transport.decode_module m_out = Some md ->
    ge_module ge = checks_module (opt_checks opt) md ->
    ge_free ge = R.free ->
    In (IFunc f) (checks_module (opt_checks opt) md) ->
    call_frame f xs = Some fr ->
    R.ready s0 m ->
    PS.S.GD.G.H.P.I.RM.mreachable ge (mkConfig fr [] m fuel, s0) (c, s) ->
    step ge c <> Done (Unchecked w).
  Proof.
    intros opt. exact (pizlonate_checks_no_unchecked (opt_checks opt)).
  Qed.

End ChecksSound.

Module InterpChecksSound := ChecksSound InterpRuntime.

(** Under the concrete interpreter runtime, any valid unchecked module
    compiled through pizlonation and any of the twelve [checks_mode]
    selections never reaches an unchecked outcome. *)
Corollary interp_pizlonate_checks_no_unchecked :
  forall mode m_in m_out md globals f xs fr m fuel s0 c s w,
    let md' := checks_module mode md in
    let ge := mkGenv md' globals InterpRuntime.free in
    valid_unchecked_module m_in ->
    Pizlonate.pizlonate_module m_in = Some m_out ->
    Transport.decode_module m_out = Some md ->
    In (IFunc f) md' ->
    call_frame f xs = Some fr ->
    InterpRuntime.ready s0 m ->
    InterpChecksSound.PS.S.GD.G.H.P.I.RM.mreachable ge (mkConfig fr [] m fuel, s0) (c, s) ->
    step ge c <> Done (Unchecked w).
Proof.
  intros mode m_in m_out md globals f xs fr m fuel s0 c s w md' ge Hin Hrun Hdec.
  exact (InterpChecksSound.pizlonate_checks_no_unchecked mode m_in m_out md ge f xs fr m fuel s0 c s w
           Hin Hrun Hdec eq_refl eq_refl).
Qed.

(** Under the concrete interpreter runtime, both optimization levels
    (`OptO0` and `OptO1`) exclude unchecked outcomes after pizlonation. *)
Corollary interp_pizlonate_opt_checks_no_unchecked :
  forall opt m_in m_out md globals f xs fr m fuel s0 c s w,
    let md' := checks_module (opt_checks opt) md in
    let ge := mkGenv md' globals InterpRuntime.free in
    valid_unchecked_module m_in ->
    Pizlonate.pizlonate_module m_in = Some m_out ->
    Transport.decode_module m_out = Some md ->
    In (IFunc f) md' ->
    call_frame f xs = Some fr ->
    InterpRuntime.ready s0 m ->
    InterpChecksSound.PS.S.GD.G.H.P.I.RM.mreachable ge (mkConfig fr [] m fuel, s0) (c, s) ->
    step ge c <> Done (Unchecked w).
Proof.
  intros opt. exact (interp_pizlonate_checks_no_unchecked (opt_checks opt)).
Qed.

(** Running [example_checks_input] through any of the twelve
    [checks_mode] selections produces a checked module that never
    reaches an unchecked outcome under the interpreter runtime. *)
Example example_checks_all_modes_no_unchecked :
  forall mode globals f xs fr m fuel s0 c s w,
    let md' := checks_module mode [IFunc example_checks_input] in
    let ge := mkGenv md' globals InterpRuntime.free in
    In (IFunc f) md' ->
    call_frame f xs = Some fr ->
    InterpRuntime.ready s0 m ->
    InterpChecksSound.PS.S.GD.G.H.P.I.RM.mreachable ge (mkConfig fr [] m fuel, s0) (c, s) ->
    step ge c <> Done (Unchecked w).
Proof.
  intros mode globals f xs fr m fuel s0 c s w md' ge.
  apply (InterpChecksSound.valid_checks_no_unchecked mode [IFunc example_checks_input] ge f xs fr m fuel s0 c s w);
    try reflexivity; vm_compute; reflexivity.
Qed.
