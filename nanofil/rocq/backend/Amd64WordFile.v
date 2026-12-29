(** We prove memory safety for every fast entry
    in the assembled file. From a validated module
    of word functions with suitable global names
    we produce the ordinary compiler output, the
    explanations and a proof about execution in
    the combined list of AMD64 lines. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Fuse Abi Layout EmitObject Regs Compile
  Amd64Survives Amd64StaticUsesLines Amd64Compiled
  Amd64AuditInterface Amd64AuditSafety Amd64AuditCompiler Amd64AuditModule
  Amd64EmitAllocation Amd64EmitListing Amd64EmitFunction Amd64EmitAgreement
  Amd64EmitSymbols Amd64EmitObjectLabels Amd64EmitGraphLabels Amd64EmitGlobals
  Amd64WordSubset Amd64WordContract Amd64WordBody Amd64WordControl Amd64WordEmitter
  Amd64WordCompiler Amd64WordProduce Amd64WordModule Amd64WordTotal Amd64WordPieces.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## From a source symbol to a listing

    The lowering pass preserves the function name
    and selects a public object. Register allocation
    may change the frame but preserves both choices. *)

Lemma lowered_public sy f pl :
  lower_function sy f = Some pl ->
  pl_name pl = fn_name f /\ public_object f = Some (pl_object (entry_plan f pl)).
Proof.
  unfold lower_function. destruct (fused_blocks _ _); [|discriminate].
  destruct (signature _ _); [|discriminate]. destruct (return_protocol _); [|discriminate].
  destruct (frame_of _ _ _ _); [|discriminate]. destruct (all_some _ _); [|discriminate].
  destruct (public_object _); [|discriminate]. intro Done. injection Done as <-.
  split; [reflexivity|]. unfold entry_plan, share_param_lowers. now destruct (shared_flights f).
Qed.

(** The word subset takes one pointer and at most two integers. Its
    signature therefore selects the ordinary two-entry object. *)
Lemma public_labels cx f init impl p :
  supported_function p f -> public_object f = Some (pl_object init) ->
  labels_obey (owns (cx_name cx)) (function_object_lines cx init impl).
Proof.
  intros Sub Object. unfold public_object in Object. rewrite (proj1 (proj2 (supported_convention _ _ Sub))) in Object.
  destruct (adapter_return _); [|discriminate]. destruct (signature _ _) as [sig|] eqn:Sig; [|discriminate].
  assert (Fast : Z.eqb sig never_signature = false).
  { destruct Sub as ((tail & Args & Kinds & Size) & Ret & _). rewrite Args in Sig.
    change (List.length tail <= 2) in Size. destruct tail as [|[k x] [|[j y] [|z rest]]]; cbn in Size; try lia.
    all: repeat match goal with
         | H : Forall _ (_ :: _) |- _ => inversion H; clear H; subst
         | H : Amd64EmitArguments.integer_argument (?k,_) |- _ => destruct H as [H|H]; cbn in H; subst k
         end.
    all: destruct Ret as [R|[R|R]]; rewrite R in Sig; injection Sig as <-; reflexivity. }
  rewrite Fast in Object.
  unfold function_object_lines. injection Object as <-. apply object_labels.
Qed.

Lemma named_words md f p sy pl rc tm rm :
  supported_function p f -> lower_function sy f = Some pl ->
  ready_blocks md f p pl rc tm rm ->
  labels_obey (owns (name_text (fn_name f))) (allocated_listing f pl rc).
Proof.
  intros Sub Lower Ready. destruct (lowered_public _ _ _ Lower) as (Name & Public).
  pose proof (checked_body _ _ _ _ _ _ _ Ready) as Body.
  pose proof (assigned_words _ _ _ _ _ _ _ Body) as Assigned.
  rewrite <- Name, <- (table_name _ _ _ _ _ _ Assigned).
  eapply listing_labels.
  - exact (word_function_layout _ _ _ _ _ _ _ Ready).
  - exact (ordinary_frame _ _ _ _ _ _ _ Body).
  - exact (word_function_proofs _ _ _ _ _ _ _ _ Ready).
  - apply tail_labels.
    exact (public_labels _ _ _ _ _ Sub Public).
Qed.

Theorem ordinary_names md sy :
  valid md = Some true -> native_functions md -> function_names md sy.
Proof.
  intros Valid Functions f code Member Emit.
  destruct (Functions _ Member) as (Fits & p & Sub).
  cbn [item_code_allocated] in Emit.
  destruct (lower_function sy f) as [pl|] eqn:Lower; [|discriminate].
  rewrite (proj1 (supported_convention _ _ Sub)) in Emit.
  destruct (allocated_body_at _ _ _ _ Emit) as (rc & tail & Built & Choice & _).
  rewrite allocation_listing, Built in Emit. injection Emit as <-.
  destruct (chosen_registers _ _ _ _ Choice)
    as (tm & cm & ns & count & rm & Numbers & Chosen & Alloc & Same).
  rewrite Same.
  exact (named_words _ _ _ _ _ _ _ _ Sub Lower (validated_blocks_ready _ _ _ _ _ _ _ _ _ _
    (rc_framed rc) Valid Member Sub Fits Lower Numbers Alloc)).
Qed.


(** ## Execution in the combined listing

    The machine resolves labels from the start of
    the file. The name theorem makes lookup agree
    with the function's own table. Thus we can
    enter any function, including one that follows
    other code and data. *)

Definition word_file md := encodable_module md /\ clear_globals md = true.

Theorem file_explanations md :
  valid md = Some true -> word_file md ->
  exists outputs, force_pieces (module_code_allocated md) = Some outputs /\
    forall index f, nth_error md index = Some (IFunc f) ->
    exists e, explained_at md outputs index f e /\ safe_in_file md outputs index f e.
Proof.
  intros Valid [All Names].
  assert (Functions : native_functions md).
  { intros f Member. exact (proj1 (encodable_member _ _ All Member)). }
  destruct (module_explanations _ Valid All) as (outputs & Built & Every).
  exists outputs. split; [exact Built|].
  intros index f Fn. destruct (Every _ _ Fn) as (e & Made & _ & Whole).
  exists e. split; [exact Made|]. apply Whole.
  pose proof (explain_checked _ _ _ _ Valid (nth_error_In _ _ Fn) (proj1 Made)) as Checked.
  exact (separated_function _ _ _ _ _ Valid Names (ordinary_names _ _ Valid Functions)
    Built Fn (proj1 Checked)).
Qed.

Theorem word_file_safe md :
  valid md = Some true -> word_file md ->
  exists outputs, force_pieces (module_code_allocated md) = Some outputs /\
    forall f, In (IFunc f) md ->
    let sy := module_symbols md in
    exists spec, function_interface sy f = Some spec /\
      safe_entry sy f spec (output_lines outputs).
Proof.
  intros Valid Shape. destruct (file_explanations _ Valid Shape) as (outputs & Done & Every).
  exists outputs. split; [exact Done|]. intros f Member sy.
  destruct (In_nth_error _ _ Member) as (index & Fn).
  destruct (Every _ _ Fn) as (e & (_ & _ & Spec & _) & _ & Safe).
  exists (convention e). exact (conj Spec Safe).
Qed.
