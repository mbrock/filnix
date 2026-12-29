(** A thunk entry cannot precede the end of the ordinary items.
    We check the spelling of each label before that boundary. *)
From Stdlib Require Import List String Ascii Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Labels Amd64EmitSymbols Amd64Compiled
  Amd64AuditCompiler Amd64ProcedureLoop Amd64LoopPredecessor SelectNames OrdinaryCheck SelectWindows.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Lemma reserved sig n : ~ OrdinaryCheck.apart (entry_symbol sig n).
Proof.
  intro Test. specialize (Test ""). destruct sig as [k|r a].
  - pose proof (decimal_excludes "P"%char k eq_refl) as Digits.
    unfold entry_symbol in Test. destruct (Text.decimal k) as [|d ds]; [destruct Test; discriminate|].
    destruct Test as [No|P]; [discriminate|]. change (Some d = Some "P"%char) in P.
    injection P as Eq. subst d. discriminate.
  - destruct Test; discriminate.
Qed.

Lemma ordinary sy items rest os :
  force_pieces (map (item_piece_allocated sy) items ++ rest) = Some os ->
  Forall OrdinaryCheck.apart (symbolic_labels (output_lines (firstn (List.length items) os))).
Proof.
  unfold force_pieces,output_lines. revert os. induction items as [|it items IH]; intros os Built; [constructor|].
  cbn [map app all_some] in Built. destruct (item_piece_allocated sy it tt) as [ls|] eqn:Piece; [|discriminate].
  destruct (all_some _ _) as [tail|] eqn:Tail; [|discriminate]. injection Built as <-.
  cbn [List.length firstn List.concat]. rewrite concat_app,symbolic_labels_app,(item_names_exact _ _ _ Piece).
  apply Forall_app. split; [apply OrdinaryCheck.item_labels|now apply IH].
Qed.

Lemma before_thunks md os sig n p : force_pieces (module_code_allocated md) = Some os ->
  label_pc (output_lines os) (entry_symbol sig n) = Some p -> file_offset os (List.length md) <= p.
Proof.
  intros Built At. destruct (label_pc_source _ _ _ At) as (q & -> & Label).
  pose proof (ordinary (module_symbols md) md [_;_] os Built) as Clean.
  destruct (le_dec (file_offset os (List.length md)) (S q)); [assumption|]. exfalso. unfold file_offset in *.
  rewrite <- (firstn_skipn (List.length md) os) in Label. unfold output_lines in *.
  rewrite !concat_app,nth_error_app1 in Label by lia.
  apply nth_error_split in Label as (pre & post & Eq & _). rewrite Eq,symbolic_labels_app in Clean.
  apply Forall_app in Clean as [_ Tail]. exact (reserved sig n (Forall_inv Tail)).
Qed.
