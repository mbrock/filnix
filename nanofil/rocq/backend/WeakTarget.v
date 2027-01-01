(** A scalar call in the emitted plan already has a strong binding.
    We recover the compiler's direct target from the source call and
    identify its label in the same file. This works before the caller
    checks the argument moves or the callee's frame. *)
From Stdlib Require Import List String Bool.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Compiled Amd64AuditCompiler Amd64Survives
  SelectDriver SelectInvoke SelectImportLane SelectFamilies.
From Backend Require Gimso ScalarInventory SelectDirectPlan SelectDirectTarget
  SelectPollStep ResultRow WeakFile.
Import ListNotations.
Local Open Scope string_scope.

Lemma strong md f sig tag : valid md = Some true -> In (IFunc f) md ->
  direct_target (module_symbols md) (fn_name f) sig = Some (TImplementation (fn_name f) tag) ->
  fn_linkage f <> TAtom "weak".
Proof.
  intros V F. unfold direct_target,weak_defined. rewrite (ResultRow.own_symbol _ _ V F).
  cbn [ResultRow.entry_of fe_linkage]. intros Target Weak. rewrite Weak in Target.
  destruct (fe_variadic _); discriminate.
Qed.

Theorem nonweak md ls x : valid md = Some true -> Gimso.compiles_to_amd64 md ls ->
  In x (items md) -> forall name, ScalarInventory.target x = Some name ->
  ~ In (Dir (DWeak (LSym name))) ls.
Proof.
  intros V (os & Built & -> & U) M name. unfold ScalarInventory.target.
  destruct (action x) as [| |j eb off op| |] eqn:A; try discriminate.
  destruct (decode_scalar op) as [[[[[idx d] n] tag] args]|] eqn:Dec; [|discriminate].
  injection 1 as <-. destruct (private_callee _ _); [exact (WeakFile.private _ _ _ Built)|].
  apply decode_spec in Dec. subst op. unfold scalar_op,named_op in A.
  pose proof (SelectDirectPlan.source _ _ _ _ _ _ _ _ (TImplementation n tag) Registers (fast_args args)
    V Built M A (or_intror (or_intror (or_introl eq_refl)))) as Source.
  destruct Source as (_ & Caller & b & dst & actual & sig & c & _ & _ & _ & _ & T & _).
  change (direct_target (module_symbols md) n sig = Some (TImplementation n tag)) in T.
  destruct (SelectDirectTarget.implementation _ _ _ _ _ _ _ _ _ V Built Caller T)
    as (g & pl & rc & G & N & _ & _ & _ & L & C & Tag & _).
  subst n tag. pose proof (WeakFile.implementation _ _ _ _ _ Built U G L C (strong _ _ _ _ V G T)) as Safe.
  unfold WeakFile.symbol,entry_plan,share_param_lowers in Safe.
  rewrite (SelectPollStep.context_name _ _ _ _ L C) in Safe. destruct (shared_flights g); exact Safe.
Qed.
