(** The producer reads the width of each check from the
    selected instructions. It also distinguishes a fresh
    guard from a store that uses a previous permission.
    We prove that the resulting rows pass the checker
    on the actual output of the allocated compiler. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Fuse Abi Layout Emit Regs Amd64Machine
  Amd64AuditClaims Amd64AuditABIRun Amd64AuditInterface Amd64AuditSafety
  Amd64Survives Amd64StaticUsesLines Amd64ByteFamily
  Amd64EmitSafety Amd64EmitBounds Amd64EmitPair
  Amd64Patch Amd64PatchValid Amd64PatchFuse Amd64PatchPlan Amd64PatchBlocks
  Amd64PatchBody Amd64PatchCode Amd64PatchEntry Amd64PatchStore Amd64PatchPath Amd64PatchCertificate
  Amd64EmitBuffer Amd64EmitValidate Amd64Compiled Amd64BufferModule
  Amd64Overlay Amd64OverlayFinal Amd64OverlayFuse Amd64OverlayFrame
  Amd64OverlayBlocks Amd64OverlayCode Amd64OverlayTable Amd64Access Amd64TwinWords Amd64TwinValid Amd64TwinFuse
  Amd64TwinPlan Amd64TwinBlocks Amd64TwinLayout Amd64TwinBody Amd64TwinCode
  Amd64TwinEntry Amd64TwinStores Amd64TwinTable Amd64TwinCertificate
  Amd64WriteChecks Amd64WriteFuse Amd64WritePlan Amd64WriteBlocks Amd64WriteLayout
  Amd64WriteBody Amd64WriteContext Amd64WriteKinds Amd64WriteCode Amd64WriteTable.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition read_action ei :=
  match ei with
  | EPlain _ (PInst (FFused (Check 0 8 Write 1)
      (AStore Wl 0 (Const v) (AtValue (Tmp (TAtom "p")))))) =>
      Some (Action true (Base,v))
  | EPlain _ (PInst (FFused (Check 0 8 Write 1)
      (AStore Wl 0 (Const v) (AtValue (Tmp (TAtom "a")))))) =>
      Some (Action true (Derived,v))
  | _ => option_map (Action false) (read_destination ei)
  end.

Definition more_writes form x n ins :=
  match ins with
  | EFlightFused _ _ _ Add [_;FValue (Const d)] _ (mkKind m true 1)
      (AStore Wl 0 (Const y) _) :: rest =>
      option_map (write_table form x d y n m) (all_some read_action rest)
  | EPlain _ (PInst (FPlain (Flight _ Add [_;FValue (Const d)] _))) ::
    EPlain _ (PInst (FFused (Check 0 m Write 1) (AStore Wl 0 (Const y) _))) :: rest =>
      option_map (write_table form x d y n m) (all_some read_action rest)
  | _ => None
  end.

Definition explain_full rc blocks :=
  match read_form rc,blocks with
  | Some form,[mkEBlock _ []
       (EPlain _ (PInst (FFused (Check 0 n Write 1) (AStore Wl 0 (Const x) _))) :: ins)
       (EJumpPlain (PReturnVoid Registers))] => more_writes form x n ins
  | _,_ => None
  end.

Definition certify_full (_ : Syntax.module) (_ : func) pl rc (_ : list line) (_ : interface) :=
  explain_full rc (allocated_blocks pl).

Lemma reads_actions i steps :
  all_some read_action (later_selected i steps) = Some steps.
Proof.
  revert i. induction steps as [|[again [to x]] steps IH]; intro i; [reflexivity|].
  destruct again,to; cbn [later_selected all_some]; now rewrite IH.
Qed.

Lemma reads_write_form sy form cls :
  read_form (write_rc sy false form cls) = Some form.
Proof. exact (reads_form sy form). Qed.

Lemma write_produced md sy cls code it x d y n m a b steps :
  let form := write_form steps in
  certify_full md (write_function x d y n m a b steps) (write_plan x d y n m steps)
    (write_rc sy false form cls) code it = Some (write_table form x d y n m steps).
Proof.
  intro form. unfold certify_full, explain_full. rewrite write_selected, reads_write_form.
  cbn [write_eblocks write_choices patch_check].
  destruct (combines None (map write steps)).
  - cbn [more_writes write_combined word_store]. now rewrite reads_actions.
  - cbn [more_writes flight test_word word_store]. now rewrite reads_actions.
Qed.


(** ## From IR to checked assembly

    The IR shape includes the two full guards. Their
    widths alone suffice for the native proof because
    every later store selects one of the same words.
    The annotations on the guards can vary without
    changing this argument. *)

Theorem full_writes_certified : certifies full_writes certify_full.
Proof.
  intros md _ (x & d & y & n & m & a & b & steps & Fits & First & Second & ->)
    f [Member|[]] sy.
  injection Member as <-.
  destruct (write_context sy x d y n m a b steps Fits) as (cls & Classes & Ctx).
  set (form := write_form steps).
  exists (write_plan x d y n m steps), (write_rc sy false form cls),
    (write_listing form x d y n m steps), (twin_interface form),
    (write_table form x d y n m steps).
  split; [now apply write_lower|].
  split; [exact Ctx|].
  split; [now apply write_emitted|].
  split; [now apply write_compiled|].
  split; [now apply write_contract|].
  split; [apply write_produced|].
  apply write_checked; [exact Fits|exact First|exact Second|apply stores_retained].
Qed.

Theorem full_writes_safe md :
  valid md = Some true -> full_writes md ->
  forall f, In (IFunc f) md ->
  let sy := module_symbols md in
  exists code it, item_code_allocated sy (IFunc f) = Some code /\
    function_interface sy f = Some it /\ safe_entry sy f it code.
Proof. exact (certified_safe _ _ full_writes_certified md). Qed.
