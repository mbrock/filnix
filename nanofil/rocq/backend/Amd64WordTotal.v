(** We prove that the ordinary AMD64 compiler produces
    safe code for a class of validated functions. We
    specify the class by inspecting the parameters,
    instructions and jumps of the source function.
    The compiler chooses the frame, registers and
    machine instructions. The proof covers every
    graph in the class, including loops. *)

From Stdlib Require Import List.
From Nanofil Require Import Syntax Validate.
From Backend Require Import Fuse Abi Regs RegsLiveTotal Amd64AuditInterface Amd64AuditSafety
  Amd64WordSubset Amd64WordCompiler Amd64WordProduce Amd64WordAllocation
  Amd64WordPlan Amd64WordEncoding Amd64WordFusion.

(** ## When the compiler succeeds

    We bound the space for the frame and the number
    of blocks that the liveness solver can visit.
    Within these limits the remaining reasons for
    refusal come from the encoding of checks and
    their uses. *)

Definition encodable_function f :=
  supported_native f /\ within_rounds (fn_blocks f) /\ fits_instructions f.

Theorem word_plan_iff md f p sy :
  valid md = Some true -> In (IFunc f) md -> supported_function p f ->
  within_rounds (fn_blocks f) ->
  ((exists pl, lower_function sy f = Some pl) <-> fits_instructions f).
Proof.
  intros Valid Fn Sub Small. rewrite <- (word_fusion_iff _ _ _ Valid Fn Sub). split.
  - intros [pl Lower]. unfold lower_function in Lower.
    destruct (fused_blocks _ _) as [fs|]; [now exists fs|discriminate].
  - intros [fs Fused]. exact (fused_plan _ _ _ _ _ Valid Fn Sub Small Fused).
Qed.

Theorem ordinary_total md f sy :
  valid md = Some true -> In (IFunc f) md -> encodable_function f ->
  exists pl, lower_function sy f = Some pl /\ emitted_safely md sy f pl.
Proof.
  intros Valid Fn [Shape [Small Fits]]. destruct (proj2 Shape) as [p Sub].
  destruct (proj2 (word_plan_iff _ _ _ sy Valid Fn Sub Small) Fits) as [pl Lower].
  exists pl. split; [exact Lower|]. exact (planned_words_safe _ _ _ _ Valid Fn Shape Small Lower).
Qed.

Theorem word_compilation_iff md f sy :
  valid md = Some true -> In (IFunc f) md -> supported_native f ->
  within_rounds (fn_blocks f) ->
  ((exists code, item_code_allocated sy (IFunc f) = Some code) <-> fits_instructions f).
Proof.
  intros Valid Fn Shape Small. split.
  - intros [code Emit]. destruct (ordinary_checked _ _ _ _ Valid Fn Shape Emit) as (pl & _ & _ & _ & Lower & _).
    destruct (proj2 Shape) as [p Sub]. apply (word_plan_iff _ _ _ sy Valid Fn Sub Small). now exists pl.
  - intro Fits. destruct (ordinary_total _ _ sy Valid Fn (conj Shape (conj Small Fits)))
      as (pl & Lower & tm & cm & ns & count & rm & rc & e & _ & _ & _ & _ & _ & Emit & _).
    now exists (listing e).
Qed.

(** ## Safety at the native entry

    We expose the same listing twice so that a caller
    can use the ordinary compiler or ask for an
    explanation. The checker accepts the explanation
    and every execution from the function's entry
    obeys the native memory policy. *)

Corollary validated_words_safe md f sy :
  valid md = Some true -> In (IFunc f) md -> encodable_function f ->
  exists e, explain md sy f = Some e /\
    item_code_allocated sy (IFunc f) = Some (listing e) /\
    function_interface sy f = Some (convention e) /\
    accepts e = true /\ safe_entry sy f (convention e) (listing e).
Proof.
  intros Valid Fn Shape. destruct (ordinary_total _ _ sy Valid Fn Shape)
    as (pl & Lower & tm & cm & ns & count & rm & rc & e & _ & _ & _ & _ & _ & Emit & Explain & Rest).
  exists e. exact (conj Explain (conj Emit Rest)).
Qed.

Definition encodable_module (md : Syntax.module) :=
  Forall (fun it => match it with IFunc f => encodable_function f | _ => True end) md.

Corollary all_words_safe md :
  valid md = Some true -> encodable_module md ->
  forall f, In (IFunc f) md ->
  let sy := module_symbols md in
  exists code spec, item_code_allocated sy (IFunc f) = Some code /\
    function_interface sy f = Some spec /\ safe_entry sy f spec code.
Proof.
  intros Valid Shape f Fn sy. apply Forall_forall with (x := IFunc f) in Shape; [|exact Fn].
  destruct (validated_words_safe _ _ sy Valid Fn Shape) as (e & _ & Emit & Spec & _ & Safe).
  exists (listing e), (convention e). exact (conj Emit (conj Spec Safe)).
Qed.
