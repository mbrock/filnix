(** The linker sees the printed names of global objects. The C frontend
    gives each definition a string name, and optimization preserves
    that property. We still check the names that function bodies use
    when they copy a global address.

    Before local promotion, a store can supply the address for a later
    copy. The optimized path has already promoted locals, so we can
    skip stores on that path. *)
From Stdlib Require Import List String Bool.
From Nanofil Require Import Term Syntax Transport.
From Backend Require Import Promote GetterSource.
From Backend Require GetterPromotion SelectGetterLink SelectValidated CertifiedShared
  Amd64Compiled Amd64AuditCompiler Compile Encode ImageEnvironment.
From Frontend Require Import CAst CTypeAst CLowerState CLowerAsm CLower CAudit CKeys CModuleKeys.
From Frontend Require Import COptFunctions COptKeys.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition is_string (n : term) := match n with TAtom _ => true | _ => false end.
Definition copied i := match dinst i with
  | Some (Let _ P Copy [Global n]) => is_string n | _ => true end.
Definition stored i := match store_parts i with
  | Some (_,v,_) => match dvalue v with Some (Global n) => is_string n | _ => true end
  | _ => true end.
Definition instruction (opt : bool) i := copied i && (opt || stored i).
Definition block opt b := match b with
  | TApp _ [_;_;TList xs;_] => forallb (instruction opt) xs | _ => true end.
Definition item (opt : bool) i := match i with
  | TApp f [_;_;_;_;TList bs] => if String.eqb f "func" then forallb (block opt) bs else true
  | _ => true end.
Definition residual opt src := match src with
  | TApp _ [TList xs] => forallb (item opt) xs | _ => true end.

Definition needed (opt : bool) := if opt then original atom else GetterPromotion.input atom.
Lemma string_spec n : is_string n = true <-> atom n.
Proof. destruct n; unfold atom; cbn [is_string]; split; intros; try discriminate; reflexivity. Qed.

Lemma copied_spec i : copied i = true <-> original atom i.
Proof.
  unfold copied,original. split.
  - intros H d n E. rewrite E in H. now apply string_spec.
  - intro H. repeat match goal with |- (match ?x with _ => _ end) = _ => destruct x eqn:?; try reflexivity end.
    apply string_spec. eapply H; reflexivity.
Qed.
Lemma stored_spec i : stored i = true <->
  forall w v a, store_parts i = Some (w,v,a) -> GetterPromotion.operand atom v.
Proof.
  unfold stored. split.
  - intros H w v a S n V. rewrite S,V in H. now apply string_spec.
  - intro H. destruct (store_parts i) as [[[w v] a]|]; [|reflexivity].
    destruct (dvalue v) as [[| |n]|] eqn:D; try reflexivity. apply string_spec. exact (H w v a eq_refl n D).
Qed.
Lemma instruction_spec opt i : instruction opt i = true <-> needed opt i.
Proof.
  unfold instruction. rewrite andb_true_iff,copied_spec. destruct opt; cbn [orb needed];
    [tauto|rewrite stored_spec; reflexivity].
Qed.
Lemma every {X} (test : X -> bool) (P : X -> Prop) xs :
  (forall x, In x xs -> (test x = true <-> P x)) -> (forallb test xs = true <-> Forall P xs).
Proof.
  intro H. rewrite forallb_forall,Forall_forall. split; intros A x I; apply (H x I); auto.
Qed.
Lemma block_spec opt b : block opt b = true <-> in_block (needed opt) b.
Proof.
  destruct b as [| |f [|l [|ph [|[| | |xs] [|j [|]]]]]|]; try easy.
  apply every. intros. apply instruction_spec.
Qed.
Lemma item_spec opt i : key i -> (item opt i = true <-> entry atom (needed opt) i).
Proof.
  destruct i as [| |f [|n [|lk [|r [|p [|bs [|]]]]]]|]; try easy; intro K; cbn [key] in K.
  - destruct bs; try easy. cbn [item entry]. destruct (String.eqb _ _); [|easy].
    rewrite (every _ _ _ (fun b _ => block_spec opt b)). tauto.
  - destruct bs; easy.
Qed.

Lemma residual_spec opt src : named src ->
  (residual opt src = true <-> source atom (needed opt) src).
Proof.
  destruct src as [| |f [|[| | |xs] [|]]|]; try easy. intro K. apply every.
  intros i I. apply item_spec. exact (proj1 (Forall_forall _ _) K i I).
Qed.

Theorem prepared_keys opts levels items opt src : prepare_translation opts levels items = InputIR opt src -> named src.
Proof.
  unfold prepare_translation. destruct (c_module_opts opts items) as [res|] eqn:L; [|discriminate].
  destruct (c_toplevel_asm items) as [[|a asm]|]; try discriminate.
  assert (K : named (source_ir res)) by exact (lowered _ _ _ L).
  destruct (levels _) as [passes|].
  - destruct (choose_ir _ _) as [m|] eqn:E; [|discriminate]. intros [= <- <-].
    exact (optimize_keys passes _ _ K E).
  - intros [= <- <-]. exact K.
Qed.

Theorem handoff opts levels items opt src : prepare_translation opts levels items = InputIR opt src ->
  (residual opt src = true <-> source atom (needed opt) src).
Proof. intro E. apply residual_spec. exact (prepared_keys _ _ _ _ _ E). Qed.

Theorem tokens opts levels ts opt src : prepare_tokens opts levels ts = InputIR opt src ->
  (residual opt src = true <-> source atom (needed opt) src).
Proof. unfold prepare_tokens. destruct (CParse.c_parse ts); [apply handoff|discriminate]. Qed.

(** Suppose the ordinary compiler produced an object from preprocessed
    C and the linker accepted its table. If the remaining operands
    use string names, no [[getter]] can make certification fail.
    Only the function bodies can still cause a refusal. *)
Theorem certification opts levels c23 file input opt src mode ps os pad obj md T H i ge rt :
  prepare_chars opts levels c23 file input = InputIR opt src ->
  residual opt src = true ->
  (if opt then Compile.checked_lines_allocated_checks else Compile.cc_allocated_checks) mode src = Compile.Pieces ps ->
  Amd64Compiled.force_pieces ps = Some os ->
  Encode.encode_lines pad (Amd64AuditCompiler.output_lines os) = inl obj ->
  (if opt then Amd64Compiled.checked_final else Amd64Compiled.final_module) mode src = Some md ->
  ImageEnvironment.candidate T H i md = Some (ge,rt) ->
  ((if opt then CertifiedShared.copied else CertifiedShared.full) mode src = Some (Amd64AuditCompiler.output_lines os) <->
    SelectValidated.bodies false false md).
Proof.
  unfold prepare_chars. destruct (CLex.lex_chars file input); try discriminate.
  intros Ready Names Ordinary Built Enc Final Table.
  apply (tokens _ _ _ _ _ Ready) in Names.
  destruct opt.
  - exact (SelectGetterLink.copied Names Ordinary Built Enc Final Table).
  - exact (SelectGetterLink.full Names Ordinary Built Enc Final Table).
Qed.
