(** Two accounts of a call can start from different IR names. They
    still enter the same machine instruction. Each function emits its
    own [[fast-generic-convention|adapter]] label, so uniqueness of assembly labels identifies
    the function without any assumption about how names print. *)
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax Semantics Steps.
From Backend Require Import Amd64ProcedureLoop Asm Plan Layout Regs Emit EmitObject Amd64Compiled Amd64AuditCompiler
  Amd64EmitListing Amd64Labels Amd64Survives Amd64StaticUsesLines Gimso SelectCrossEdge FunctionImage.
From Backend Require BufferEntry BufferedEvent Amd64WordFile SelectPollStep.
Import ListNotations.
Local Open Scope list_scope.

Lemma object_label f cx pl impl key : cx_name cx = name_text (fn_name f) ->
  Abi.public_object f = Some (pl_object pl) -> BufferEntry.label f = Some key ->
  In key (symbolic_labels (function_object_lines cx pl impl)).
Proof.
  intros Name Obj. unfold BufferEntry.label, function_object_lines. rewrite Obj,Name.
  destruct (pl_object pl); injection 1 as <-.
  - unfold function_object. rewrite !symbolic_labels_app. do 2 (apply in_or_app; right).
    apply in_or_app. left. unfold generic_entry. destruct (typed_locations _ _) as [[? ?] ?]. now left.
  - unfold variadic_object. rewrite !symbolic_labels_app. do 2 (apply in_or_app; right).
    apply in_or_app. left. unfold variadic_adapter. destruct (typed_locations _ _) as [[? ?] ?]. now left.
Qed.

(** A function that calls setjmp keeps its stack listing. Both
    emitters put the function object after the body and its handlers. *)
Lemma emitted md os f k key : force_pieces (module_code_allocated md) = Some os ->
  nth_error md k = Some (IFunc f) -> BufferEntry.label f = Some key ->
  exists ls, nth_error os k = Some [ls] /\ In key (symbolic_labels ls).
Proof.
  intros Built At Label. destruct (emitted_function_piece _ _ _ _ Built At) as (pl & ls & Low & Code & Out).
  exists ls. split; [exact Out|]. destruct (Amd64WordFile.lowered_public _ _ _ Low) as [Name Obj].
  destruct (setjmp_func f).
  - injection Code as <-. unfold function_code. rewrite !symbolic_labels_app.
    do 11 (apply in_or_app; right). apply in_or_app. left. eapply object_label; [| |exact Label].
    + unfold plan_ctx. destruct (fold_left _ _ _) as [[? ?] ?]. destruct (fold_left _ _ _) as [? ?].
      cbn [cx_name]. now rewrite Name.
    + unfold entry_plan, share_param_lowers in Obj. now destruct (shared_flights f).
  - rewrite allocation_listing in Code. destruct (allocated_context _ _ _) as [rc|] eqn:Ctx; [|discriminate].
    injection Code as <-. unfold allocated_listing, allocated_tail. rewrite !symbolic_labels_app.
    do 8 (apply in_or_app; right). apply in_or_app. left.
    exact (object_label _ _ _ _ _ (SelectPollStep.context_name _ _ _ _ Low Ctx) Obj Label).
Qed.

Lemma apart os j xs ys key : NoDup (symbolic_labels xs ++ symbolic_labels (output_lines os)) ->
  nth_error os j = Some [ys] -> In key (symbolic_labels xs) -> In key (symbolic_labels ys) -> False.
Proof.
  intros Good Y A B. apply nth_error_In in Y. apply in_split in Y as (pre & post & ->).
  assert (Present : In key (symbolic_labels (output_lines (pre ++ [ys] :: post)))).
  { unfold output_lines. rewrite concat_app,concat_app. cbn [List.concat app]. rewrite !symbolic_labels_app.
    apply in_or_app. right. apply in_or_app. now left. }
  apply in_split in Present as (l & r & Eq). rewrite Eq,app_assoc in Good. apply NoDup_remove_2 in Good.
  apply Good. apply in_or_app. left. apply in_or_app. now left.
Qed.

Lemma one_piece os i j xs ys key : unique_labels (output_lines os) = true ->
  nth_error os i = Some [xs] -> nth_error os j = Some [ys] ->
  In key (symbolic_labels xs) -> In key (symbolic_labels ys) -> i = j.
Proof.
  revert i j. induction os as [|piece os IH]; intros [|i] [|j] Good X Y A B; try discriminate; try reflexivity.
  all: unfold output_lines in Good; cbn [List.concat] in Good; rewrite concat_app in Good; fold (output_lines os) in Good.
  all: rewrite unique_labels_spec,symbolic_labels_app in Good.
  - injection X as ->. cbn [List.concat] in Good. rewrite app_nil_r in Good.
    exfalso. exact (apart _ _ _ _ _ Good Y A B).
  - injection Y as ->. cbn [List.concat] in Good. rewrite app_nil_r in Good.
    exfalso. exact (apart _ _ _ _ _ Good X B A).
  - f_equal. eapply IH; [|exact X|exact Y|exact A|exact B]. rewrite unique_labels_spec. now apply NoDup_app_remove_l in Good.
Qed.

Theorem same B n m f g a b q : built B ->
  find_fn (env B) n = Some (Semantics.Defined f) -> find_fn (env B) m = Some (Semantics.Defined g) ->
  BufferEntry.label f = Some a -> BufferEntry.label g = Some b ->
  label_pc (code B) a = Some q -> label_pc (code B) b = Some q -> f = g.
Proof.
  intros (_ & _ & (os & Build & Lines & Unique) & Env) F G A B0 P Q.
  pose proof (BufferedEvent.label_at _ _ _ P) as X. rewrite (BufferedEvent.label_at _ _ _ Q) in X.
  injection X as <-. apply find_fn_in in F,G. rewrite (proj1 (environment_base _ _ _ Env)) in F,G.
  destruct (In_nth_error _ _ F) as [i I]. destruct (In_nth_error _ _ G) as [j J].
  destruct (emitted _ _ _ _ _ Build I A) as (xs & U & K). destruct (emitted _ _ _ _ _ Build J B0) as (ys & V & H).
  rewrite Lines in Unique. pose proof (one_piece _ _ _ _ _ _ Unique U V K H). congruence.
Qed.
