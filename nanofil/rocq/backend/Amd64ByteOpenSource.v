(** We can recognize the byte function in the ordinary
    compiler input without fixing the rest of the module.
    We follow its checks to the final IR and prove that
    a lookup by name finds that function. The surrounding
    items can include other functions, calls and globals. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Semantics Validate.
From Backend Require Import Asm Plan Abi Layout Regs Checks Compile Amd64Compiled
  Amd64ByteOpenReuse Amd64ByteOpenItems Amd64ByteOpenLookup.
From Backend Require CheckReuse CheckRenew HalfCheck Promote Copy Pizlonate.
From Nanofil Require Transport.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Tracking the result of the pipeline

    We allow any source that contains the function and
    makes it through the passes. The range of the load
    is the only arithmetic premise. In particular we need
    no information about the literal's machine encoding. *)

Theorem final_contains_byte source md nm n d :
  0 <= d < 8 -> module_has (byte_item nm n d) source ->
  final_module CMCombined source = Some md ->
  In (IFunc (named_byte nm n d)) md.
Proof.
  intros Range Member Final. unfold final_module, checked_final in Final.
  destruct (Promote.promote_module source) as [promoted|] eqn:Promote; [|discriminate].
  destruct (Copy.copy_module promoted) as [copied|] eqn:Copy; [|discriminate].
  destruct (Pizlonate.pizlonate_module copied) as [checked|] eqn:Pizlo; [|discriminate].
  destruct (Transport.decode_module checked) as [typed|] eqn:Decode; [|discriminate].
  injection Final as <-.
  pose proof (passes_keep_byte _ _ _ _ _ _ (or_introl eq_refl) Member Promote) as First.
  pose proof (passes_keep_byte _ _ _ _ _ _ (or_intror eq_refl) First Copy) as Second.
  pose proof (decoded_byte _ _ _ _ _ _ Second Pizlo Decode) as Before.
  change (In (IFunc (named_byte nm n d)) (checks_module CMCombined typed)).
  rewrite combined_items, <- (combined_byte nm n d Range). now apply in_map.
Qed.

Theorem compiled_member source ps nm n d :
  0 <= d < 8 -> module_has (byte_item nm n d) source ->
  compile_allocated_checks CMCombined source = Pieces ps ->
  exists md i,
    final_module CMCombined source = Some md /\ valid md = Some true /\
    ps = module_code_allocated md /\
    nth_error md i = Some (IFunc (named_byte nm n d)) /\
    forall globals runtime,
      find_fn (mkGenv md globals runtime) (TAtom nm) = Some (Semantics.Defined (named_byte nm n d)).
Proof.
  intros Range Member Build.
  destruct (allocated_valid _ _ _ (allocated_entry _ _ _ Build))
    as (md & Final & Valid & Pieces).
  pose proof (final_contains_byte _ _ _ _ _ Range Member Final) as Here.
  destruct (In_nth_error _ _ Here) as [i At].
  exists md,i. split; [exact Final|]. split; [exact Valid|].
  split; [exact Pieces|]. split; [exact At|]. intros globals runtime.
  exact (valid_member_lookup (mkGenv md globals runtime) (named_byte nm n d) Valid Here).
Qed.

(** ## A module with one definition

    The singleton case needs no compilation hypothesis.
    The two middle-end passes leave the body alone, and
    the load reuses the check for every displacement in
    the word. *)

Definition byte_singleton nm n d := TApp "module" [TList [byte_item nm n d]].

Theorem byte_singleton_final nm n d :
  0 <= d < 8 ->
  final_module CMCombined (byte_singleton nm n d) = Some [IFunc (named_byte nm n d)].
Proof.
  intro Range.
  change (Some [combined_item (IFunc (before_reuse nm n d))] =
          Some [IFunc (named_byte nm n d)]).
  now rewrite (combined_byte _ _ _ Range).
Qed.
