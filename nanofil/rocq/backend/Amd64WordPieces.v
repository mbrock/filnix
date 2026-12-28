(** We prove that the ordinary compiler produces
    all the pieces of the assembly file. Each
    function contributes an explanation at its
    position in the file. The module may also
    contain data objects and aliases. *)

From Stdlib Require Import List Bool.
From Nanofil Require Import Syntax Validate.
From Backend Require Import Plan Abi EmitModule Regs RegsLiveTotal Amd64Compiled
  Amd64AuditInterface Amd64AuditSafety Amd64AuditPiece Amd64AuditModule
  Amd64WordSubset Amd64WordCompiler Amd64WordProduce Amd64WordModule
  Amd64WordFusion Amd64WordTotal.
Import ListNotations.
Local Open Scope list_scope.

(** ## Items and thunks

    The backend can refuse a function or fail to
    build a thunk for a direct call. We isolate
    these obligations for any module, then use
    the instruction predicate to discharge both. *)

Lemma ordinary_pieces md :
  (forall it, In it md -> exists code, item_code_allocated (module_symbols md) it = Some code) ->
  (exists ts, lower_thunks (module_symbols md) md = Some ts) ->
  exists outputs, force_pieces (module_code_allocated md) = Some outputs.
Proof.
  intros Items [ts Thunks]. unfold force_pieces. apply all_produced.
  intros piece Member. unfold module_code_allocated in Member. apply in_app_or in Member.
  destruct Member as [Item|[<-|[<-|[]]]].
  - apply in_map_iff in Item as (it & <- & Here).
    destruct (Items it Here) as (code & Lines).
    unfold item_piece_allocated. rewrite Lines. eexists. reflexivity.
  - unfold thunks_piece_allocated. rewrite Thunks. eexists. reflexivity.
  - eexists. reflexivity.
Qed.

Lemma no_outsiders md :
  valid md = Some true -> forall n t, ~ In (IOutside n t) md.
Proof.
  unfold valid. intros Valid n t Member.
  destruct (existsb _ md) eqn:Outside; [discriminate|].
  assert (SomeOutside : existsb (fun it => match it with IOutside _ _ => true | _ => false end) md = true).
  { apply existsb_exists. now exists (IOutside n t). }
  congruence.
Qed.

Lemma none_collected {A B : Type} (collect : A -> list B) xs :
  (forall x, In x xs -> collect x = []) -> flat_map collect xs = [].
Proof.
  intro Absent. induction xs as [|x xs IH]; [reflexivity|].
  cbn [flat_map]. rewrite (Absent x (or_introl eq_refl)).
  exact (IH (fun a H => Absent a (or_intror H))).
Qed.

Lemma no_word_thunks md sy :
  valid md = Some true -> word_functions md -> lower_thunks sy md = Some [].
Proof.
  intros Valid Functions.
  assert (Calls : module_thunk_calls sy md = []).
  { unfold module_thunk_calls. apply none_collected. intros it Member.
    destruct it as [f|n t| |]; try reflexivity.
    - destruct (Functions f Member) as (p & Sub). apply none_collected. intros b Here.
      apply none_collected. intros i At. now destruct (supported_member _ _ _ _ Sub Here At).
    - contradiction (no_outsiders _ Valid n t Member). }
  unfold lower_thunks. now rewrite Calls.
Qed.


(** ## Compiling the complete module

    Every word function in range has a plan and an
    accepted allocation. The converse uses the index
    of a function in the source to recover the
    corresponding successful lowering. *)

Lemma encodable_member md f :
  encodable_module md -> In (IFunc f) md -> encodable_function f.
Proof.
  intros All Here. apply Forall_forall with (x := IFunc f) in All; assumption.
Qed.

Theorem module_total md :
  valid md = Some true -> encodable_module md ->
  exists outputs, force_pieces (module_code_allocated md) = Some outputs.
Proof.
  intros Valid All. apply ordinary_pieces.
  - intros it Here. destruct it as [f|n t| |]; try solve [eexists; reflexivity].
    + destruct (all_words_safe _ Valid All f Here) as (code & spec & Lines & _). now exists code.
    + contradiction (no_outsiders _ Valid n t Here).
  - exists []. apply no_word_thunks; [exact Valid|].
    intros f Member. exact (proj2 (proj1 (encodable_member _ _ All Member))).
Qed.

Definition word_domain md :=
  forall f, In (IFunc f) md -> supported_native f /\ within_rounds (fn_blocks f).

Theorem module_compilation_iff md :
  valid md = Some true -> word_domain md ->
  ((exists outputs, force_pieces (module_code_allocated md) = Some outputs) <-> encodable_module md).
Proof.
  intros Valid Domain. split; [|exact (module_total _ Valid)].
  intros [outputs Done]. apply Forall_forall. intros it Here.
  destruct it as [f| | |]; try exact I.
  destruct (Domain f Here) as (Shape & Small). destruct (proj2 Shape) as (p & Sub).
  split; [exact Shape|]. split; [exact Small|].
  destruct (In_nth_error _ _ Here) as (index & At).
  destruct (emitted_function_piece _ _ _ _ Done At) as (pl & code & Lower & _).
  apply (word_plan_iff _ _ _ (module_symbols md) Valid Here Sub Small).
  now exists pl.
Qed.

(** ## The explanations in file order

    We produce a table for every function. Execution
    in the whole file agrees with execution in the
    piece if earlier definitions cannot capture its
    labels. *)

Theorem module_explanations md :
  valid md = Some true -> encodable_module md ->
  exists outputs, force_pieces (module_code_allocated md) = Some outputs /\
    forall index f, nth_error md index = Some (IFunc f) ->
    exists e, explained_at md outputs index f e /\
      safe_entry (module_symbols md) f (convention e) (listing e) /\
      (separated_piece (lines_before outputs index) (listing e) ->
        safe_in_file md outputs index f e).
Proof.
  intros Valid All. destruct (module_total _ Valid All) as (outputs & Done).
  exists outputs. split; [exact Done|]. intros index f At.
  destruct (emitted_explanation _ _ _ _ Valid Done At
    (proj1 (encodable_member _ _ All (nth_error_In _ _ At)))) as (e & Made & Safe).
  exists e. exact (conj Made (conj Safe (explained_in_file _ _ _ _ _ Made))).
Qed.
