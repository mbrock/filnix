(** We run the cursor analysis on one emitted procedure.
    The compiler supplies the final module and the actual
    allocation of that procedure. The existing entry check
    confines the caller to its lines even when the procedure
    appears in a file with many other functions. *)

From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Plan Abi Layout Regs Checks Compile Amd64Compiled
  Amd64StaticUsesLines Amd64NativeReuseSetup Amd64AuditInterface Amd64AuditABIRun
  Amd64AuditPiece Amd64AuditSelected Amd64AuditSafety Amd64Location
  Amd64CursorTransfer Amd64CursorAudit.
Import ListNotations.
Local Open Scope list_scope.

(** ## The selected procedure

    We recover the chosen register or spill for each
    temporary. The stack emitter uses a different layout.
    We decline that case here. *)

Definition cursor_entry rounds md p :=
  let f := entry_function p in
  let sy := module_symbols md in
  let spec := entry_spec p in
  match lower_function sy f with
  | Some pl =>
      match cursor_emitter sy f pl with
      | Some (ReuseAllocated rc) =>
          cursor_abi rounds sy md f pl rc (bounds spec) (entry_code p) (symbol spec)
            (context spec)
      | _ => false
      end
  | None => false
  end.

Theorem cursor_entry_rows rounds md p :
  cursor_entry rounds md p = true ->
  let f := entry_function p in
  let sy := module_symbols md in
  let spec := entry_spec p in
  let a := bounds spec in
  let code := entry_code p in
  let entry := symbol spec in
  procedure_abi a code entry /\
  exists pl rc, lower_function sy f = Some pl /\
    cursor_emitter sy f pl = Some (ReuseAllocated rc) /\
    location_table a code entry (cursor_rows rounds sy md f pl rc a code entry (context spec)).
Proof.
  unfold cursor_entry. cbv zeta.
  destruct (lower_function _ _) as [pl|] eqn:Lower; [|discriminate].
  destruct (cursor_emitter _ _ _) as [[rc|cx]|] eqn:Chosen; try discriminate.
  intro Checked. apply cursor_abi_sound in Checked as [Locations ABI].
  split; [exact ABI|]. exists pl,rc. now auto.
Qed.

Lemma cursor_control_sound rounds md outputs item p :
  selected_control outputs item p -> cursor_entry rounds md p = true ->
  let a := bounds (entry_spec p) in
  let entry := symbol (entry_spec p) in
  procedure_abi a (entry_code p) entry /\ procedure_abi a (entry_file p) entry.
Proof.
  intros Control Checked.
  pose proof (proj1 (cursor_entry_rows _ _ _ Checked)) as Local.
  destruct Control as (Whole & _ & _ & Confined & _).
  split; [exact Local|]. rewrite Whole. exact (piece_abi _ _ _ _ _ Confined Local).
Qed.

(** ## Compilation and selection

    We check the actual piece at the selected index.
    A successful result retains the same final module,
    emitted pieces and control guarantees as the ordinary
    compiler. We also obtain memory safety for the
    selected procedure in the whole file. *)

Definition inspect_cursor rounds mode source item result :=
  match result with
  | Pieces ps =>
      match force_pieces ps, final_module mode source with
      | Some outputs, Some md => select_entry rounds (cursor_entry rounds md) md outputs item
      | _,_ => None
      end
  | _ => None
  end.

Definition compile_cursor rounds mode source item :=
  inspect_cursor rounds mode source item (compile_allocated_checks mode source).

Definition cc_cursor rounds mode source item :=
  inspect_cursor rounds mode source item (cc_allocated_checks mode source).

Definition compiled_cursor mode source item result p :=
  let f := entry_function p in
  let spec := entry_spec p in
  selected_program mode source item result p /\
  procedure_abi (bounds spec) (entry_code p) (symbol spec) /\
  procedure_abi (bounds spec) (entry_file p) (symbol spec) /\
  forall md, final_module mode source = Some md ->
    safe_entry (module_symbols md) f spec (entry_file p).

Theorem inspect_cursor_sound rounds mode source item result p :
  (compile_allocated_checks mode source = result \/ cc_allocated_checks mode source = result) ->
  inspect_cursor rounds mode source item result = Some p ->
  compiled_cursor mode source item result p.
Proof.
  intros Build.
  destruct result as [| |ps]; try discriminate.
  unfold inspect_cursor.
  destruct (force_pieces ps) as [outputs|] eqn:Forced; [|discriminate].
  destruct (final_module mode source) as [md|] eqn:Final; [|discriminate].
  intro Found.
  assert (Selected : inspect_selected rounds (cursor_entry rounds md) mode source
      item (Pieces ps) = Some p).
  { unfold inspect_selected. now rewrite Forced, Final. }
  split; [exact (proj1 (inspect_selected_sound _ _ _ _ _ _ _ Build Selected))|].
  destruct (select_entry_sound _ _ _ _ _ _ Found) as ((_ & _ & Spec & _) & Control & Test).
  destruct (cursor_control_sound _ _ _ _ _ Control Test) as [Local File].
  split; [exact Local|]. split; [exact File|].
  intros other Match. rewrite Final in Match. injection Match as <-.
  exact (entry_permissions _ _ _ _ Spec File).
Qed.

Theorem compile_cursor_sound rounds mode source item p :
  compile_cursor rounds mode source item = Some p ->
  compiled_cursor mode source item (compile_allocated_checks mode source) p.
Proof. exact (inspect_cursor_sound _ _ _ _ _ _ (or_introl eq_refl)). Qed.

Theorem cc_cursor_sound rounds mode source item p :
  cc_cursor rounds mode source item = Some p ->
  compiled_cursor mode source item (cc_allocated_checks mode source) p.
Proof. exact (inspect_cursor_sound _ _ _ _ _ _ (or_intror eq_refl)). Qed.
