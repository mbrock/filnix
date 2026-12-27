(** We run the existing assembly audit first on each
    function. If it refuses the procedure, we try the
    cursor rules for the same piece. We report the final
    IR indices of the functions that needed this second
    check. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Labels
  Amd64AuditInterface Amd64AuditCompiler Amd64AuditCompilerExplain
  Amd64AuditSelected Amd64CursorEntry.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Trying one extra check

    A missing interface or an unexpected piece still
    fails. The alternative uses the same label, branch
    target and floating point checks as the first audit. *)

Definition cursor_fallback rounds md sy it piece :=
  match it,piece with
  | IFunc f,[code] =>
      match function_interface sy f with
      | Some spec => test_entry rounds (cursor_entry rounds md) (SelectedEntry f spec code code)
      | None => false
      end
  | _,_ => false
  end.

Definition cursor_piece rounds md sy item it piece : bool + compiler_issue :=
  match diagnose_piece rounds md sy item it piece with
  | None => inl false
  | Some why =>
      if cursor_fallback rounds md sy it piece then inl true else inr why
  end.

Lemma cursor_piece_ok rounds md sy item it piece used :
  cursor_piece rounds md sy item it piece = inl used ->
  (check_piece rounds sy it piece = true \/ cursor_fallback rounds md sy it piece = true) /\
  (used = true <-> check_piece rounds sy it piece = false).
Proof.
  unfold cursor_piece. destruct (diagnose_piece _ _ _ _ _ _) as [why|] eqn:Basic.
  - destruct (cursor_fallback _ _ _ _ _) eqn:Alt; [|discriminate].
    intro Pass. injection Pass as <-. split; [now right|].
    destruct (check_piece _ _ _ _) eqn:Checked; [|now split].
    apply (proj2 (diagnose_piece_spec _ md _ item _ _)) in Checked. congruence.
  - intro Pass. injection Pass as <-. apply diagnose_piece_spec in Basic.
    rewrite Basic. intuition discriminate.
Qed.

(** ## Scanning in module order

    The index advances past data and aliases as well as
    functions. A failure reports the ordinary checker's
    diagnostic at the first piece that fails both checks. *)

Fixpoint scan_cursors rounds md sy item items outputs : list nat + compiler_issue :=
  match items,outputs with
  | [],_ => inl []
  | _::_,[] => inr (MissingPiece item)
  | it::tail,piece::rest =>
      match cursor_piece rounds md sy item it piece with
      | inr why => inr why
      | inl used =>
          match scan_cursors rounds md sy (S item) tail rest with
          | inl sites => inl (if used then item::sites else sites)
          | inr why => inr why
          end
      end
  end.

Definition cursor_output rounds md outputs :=
  let lines := output_lines outputs in
  if unique_labels lines then
    if existsb is_todo lines then inr UnfinishedInstruction
    else scan_cursors rounds md (module_symbols md) 0 md outputs
  else inr RepeatedSymbol.

Lemma cursor_indices rounds md sy item items outputs sites i :
  scan_cursors rounds md sy item items outputs = inl sites ->
  In i sites -> item <= i < item + List.length items.
Proof.
  revert outputs sites item. induction items as [|it tail IH]; intros outputs sites item.
  - intro Done. injection Done as <-. contradiction.
  - destruct outputs as [|piece rest]; [discriminate|].
    cbn [scan_cursors List.length].
    destruct (cursor_piece _ _ _ _ _ _) as [used|]; [|discriminate].
    destruct (scan_cursors _ _ _ _ _ _) as [more|] eqn:Scanned; [|discriminate].
    intro Done. injection Done as <-. specialize (IH rest more _ Scanned).
    destruct used; cbn [In]; intuition lia.
Qed.

Theorem cursor_scanned rounds md sy item items outputs sites j it :
  scan_cursors rounds md sy item items outputs = inl sites ->
  nth_error items j = Some it ->
  exists piece, nth_error outputs j = Some piece /\
    (check_piece rounds sy it piece = true \/ cursor_fallback rounds md sy it piece = true) /\
    (In (item+j) sites <-> check_piece rounds sy it piece = false).
Proof.
  revert outputs sites item j. induction items as [|head tail IH];
    intros outputs sites item j Checked At.
  - destruct j; discriminate.
  - destruct outputs as [|piece rest]; [discriminate|].
    cbn [scan_cursors] in Checked.
    destruct (cursor_piece _ _ _ _ _ _) as [used|] eqn:Test; [|discriminate].
    destruct (scan_cursors _ _ _ _ _ _) as [more|] eqn:Later; [|discriminate].
    injection Checked as <-. destruct j as [|j].
    + injection At as ->. exists piece. split; [reflexivity|].
      destruct (cursor_piece_ok _ _ _ _ _ _ _ Test) as [Pass Reason].
      split; [exact Pass|]. rewrite Nat.add_0_r, <- Reason.
      assert (~ In item more).
      { intro Member. pose proof (cursor_indices _ _ _ _ _ _ _ _ Later Member). lia. }
      destruct used; cbn [In]; intuition discriminate.
    + destruct (IH _ _ _ _ Later At) as (found & Here & Pass & Reason).
      exists found. split; [exact Here|]. split; [exact Pass|].
      rewrite <- Reason. replace (item+S j) with (S item+j) by lia.
      destruct used; cbn [In]; intuition lia.
Qed.

Corollary cursor_output_piece rounds md outputs sites j it :
  cursor_output rounds md outputs = inl sites ->
  nth_error md j = Some it ->
  exists piece, nth_error outputs j = Some piece /\
    (check_piece rounds (module_symbols md) it piece = true \/
     cursor_fallback rounds md (module_symbols md) it piece = true) /\
    (In j sites <-> check_piece rounds (module_symbols md) it piece = false).
Proof.
  unfold cursor_output. cbv zeta.
  destruct (unique_labels _); [|discriminate].
  destruct (existsb _ _); [discriminate|].
  intros Checked At. exact (cursor_scanned _ _ _ _ _ _ _ _ _ Checked At).
Qed.
