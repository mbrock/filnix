(** The compiler emits each adapter after the last block of its
    function. No ordinary instruction or call in a block resumes
    inside the adapter, including its argument-size reporter. *)

From Stdlib Require Import String List Bool ZArith Lia.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics Steps.
From Backend Require Import Asm Plan Layout Regs Emit EmitObject Amd64Word Amd64Flow
  Amd64ProcedureLoop Amd64Compiled Amd64AuditCompiler Amd64StaticUsesLines Amd64Survives
  Amd64EmitListing Amd64Labels Amd64LoopGuard SelectLayout SelectDriver SelectWindows SelectReport
  SelectFunctionGet.
From Backend Require SelectPollStep Amd64WordFile.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Lemma adapter_position os md n f obj name body :
  force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  function_ok md n = true -> find_direct n md = Some (Semantics.Defined f) ->
  Abi.public_object f = Some obj ->
  (forall l impl, exists pre rest, (match obj with
   | FastAndGeneric tag need ws res => function_object (name_text n) l tag need ws res impl
   | GenericOnly need ws res => variadic_object (name_text n) l need ws res impl
   end) = pre ++ label name :: body ++ rest) ->
  exists dst, label_pc (output_lines os) name = Some dst /\ placed_at (output_lines os) dst body /\
    forall j, dst <= j < dst + length body -> cuts os md j = false.
Proof.
  intros Built Unique Test Find Object Piece. unfold function_ok in Test. rewrite Find in Test.
  destruct (Abi.getter_target _ _); try discriminate.
  apply andb_true_iff in Test as [Name Plain]. apply negb_true_iff in Plain. apply term_eqb_eq in Name.
  destruct (In_nth_error _ _ (find_direct_in _ _ _ Find)) as [i At].
  destruct (emitted_listing _ _ _ _ Built At Plain) as (pl & rc & Plan & Ctx & _).
  pose proof (proj2 (Amd64WordFile.lowered_public _ _ _ Plan)) as Obj. rewrite Object in Obj. injection Obj as Obj.
  set (x := Item i f pl rc Entry). assert (X : In x (items md)).
  { apply item_origin. exists i,f,pl,rc. split; [exact At|]. split; [exact Plain|].
    split; [exact Plan|]. split; [exact Ctx|now left]. }
  set (prefix := head os i f pl rc ++ reblocks_lines_acc rc (allocated_blocks pl) []).
  destruct (proj1 (tail_listing os md x Built X)) as [post File].
  change (output_lines os = prefix ++ allocated_tail f pl rc ++ post) in File.
  assert (Split : exists pre rest, allocated_tail f pl rc = pre ++ label name :: body ++ rest).
  { unfold allocated_tail,function_object_lines. cbn zeta. rewrite (SelectPollStep.context_name _ _ _ _ Plan Ctx),Name,<- Obj.
    match goal with |- context [match obj with
      | FastAndGeneric _ _ _ _ => function_object _ ?l _ _ _ _ ?impl
      | GenericOnly _ _ _ => _ end] => destruct (Piece l impl) as (pre & rest & Eq) end.
    rewrite Eq. repeat rewrite app_assoc.
    match goal with |- context [?a ++ (label name :: _)] => exists a end.
    rewrite <- !app_assoc. cbn [app]. eexists. now rewrite <- !app_assoc. }
  destruct Split as (pre & rest & Split). set (before := prefix ++ pre).
  rewrite Split, <- !app_assoc, (app_assoc prefix pre) in File. fold before in File.
  exists (S (length before)). split; [exact (label_pc_at _ _ _ _ Unique File)|]. split.
  - pose proof (placed_in_piece (before ++ [label name]) body (rest ++ post)) as Here.
    rewrite length_app, <- app_assoc, Nat.add_1_r in Here. rewrite File. cbn [app]. rewrite <- app_assoc. exact Here.
  - intros j Range. apply (tail_interior os md x Built X).
    change (length prefix < j < length prefix + length (allocated_tail f pl rc)).
    unfold before in Range. rewrite Split,length_app. rewrite length_app in Range. cbn [length]. rewrite length_app. lia.
Qed.

Lemma position os md n f tag need ws res :
  let name := (".L" ++ name_text n ++ "..generic")%string in
  let body := tl (tl (generic_entry name need ws res)) in
  force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  function_ok md n = true -> find_direct n md = Some (Semantics.Defined f) ->
  Abi.public_object f = Some (FastAndGeneric tag need ws res) ->
  exists dst, label_pc (output_lines os) name = Some dst /\ placed_at (output_lines os) dst body /\
    forall j, dst <= j < dst + length body -> cuts os md j = false.
Proof.
  intros name body Built Unique Test Find Object. apply (adapter_position _ _ _ _ _ _ _ Built Unique Test Find Object).
  intros l impl. cbn iota. unfold function_object. cbn zeta.
  assert (Body : generic_entry name need ws res = Dir (DSection SText) :: label name :: body).
  { unfold body,generic_entry. now destruct (typed_locations _ _) as [[ls ns] nx]. }
  fold name. rewrite Body. repeat rewrite app_assoc.
  match goal with |- context [?a ++ (Dir (DSection SText) :: label name :: body)] =>
    exists (a ++ [Dir (DSection SText)]) end.
  rewrite <- !app_assoc. cbn [app]. eexists. rewrite <- ?app_assoc. reflexivity.
Qed.

Lemma variadic_position os md n f need ws res :
  let name := impl_symbol 0 (name_text n) in
  let body := tl (tl (tl (variadic_adapter name (name ++ ".body")%string need ws res))) in
  force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  function_ok md n = true -> find_direct n md = Some (Semantics.Defined f) ->
  Abi.public_object f = Some (GenericOnly need ws res) ->
  exists dst, label_pc (output_lines os) name = Some dst /\ placed_at (output_lines os) dst body /\
    forall j, dst <= j < dst + length body -> cuts os md j = false.
Proof.
  intros name body Built Unique Test Find Object. apply (adapter_position _ _ _ _ _ _ _ Built Unique Test Find Object).
  intros l impl. cbn iota. unfold variadic_object. cbn zeta.
  assert (Body : variadic_adapter name (name ++ ".body")%string need ws res =
    Dir (DSection SText) :: Dir (DType (LSym name) (LSym "function")) :: label name :: body).
  { unfold body,variadic_adapter. now destruct (typed_locations _ _) as [[ls ns] nx]. }
  fold name. rewrite Body. repeat rewrite app_assoc.
  match goal with |- context [?a ++ (Dir (DSection SText) :: ?ty :: label name :: body)] =>
    exists (a ++ [Dir (DSection SText); ty]) end.
  rewrite <- !app_assoc. cbn [app]. eexists. rewrite <- ?app_assoc. reflexivity.
Qed.
