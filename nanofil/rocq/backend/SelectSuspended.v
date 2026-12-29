(** The collector visits suspended functions through their frame links.
    Each link must identify the function whose call left that frame on
    the stack. The suffix after the call tells us which pointers the
    caller will need when it resumes. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Semantics.
From Backend Require Import Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Located LocatedAllocation SelectRep SelectStack Amd64StaticUsesLines.
From Backend Require SelectRuntime.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition call_suffix lf := exists b pre i rest,
  In b (fn_blocks (lf_fn lf)) /\ b_insts b = pre ++ i :: rest /\
  (match i with Call _ _ _ | RawCall _ _ _ => True | _ => False end) /\
  lf_at lf = Exec (b_label b) rest (b_jump b).

Definition caller md rt v (saved : lframe * pending) p :=
  let lf := fst saved in let f := lf_fn lf in let sy := Abi.module_symbols md in
  In (IFunc f) md /\ call_suffix lf /\
  (forall pl rc, Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
    rc_framed rc = true) /\
  exists which, In which ["n";"c"] /\
    symbol_address rt (origin_label (name_text (fn_name f)) which) = Some (SelectRuntime.word_at v (p+8)).

(** A local write can change the active frame. The origin of each
    suspended function lies above the active return address. *)
Lemma keep_callers md rt outer cs s u ls v : chain md outer cs s u ls ->
  Forall2 (caller md rt u) cs ls ->
  (forall p, stack s <= p < stack outer + 8 -> bytes v p = bytes u p) -> Forall2 (caller md rt v) cs ls.
Proof.
  intro Chain. induction Chain as [u|lf pd cs parent before t addr u ls pl rc sy f
    Chain IH Plan Ctx Body Range Order TLS Limit Top Base Regs Keep Args Bounds Link]; [constructor|].
  intros All Same. rewrite pushed_stack in Same by lia.
  remember (if rc_framed rc then frame_link rc parent :: ls else ls) as nodes eqn:Eq in All.
  destruct nodes as [|p tail]; inversion All as [|? ? ? ? Head Rest]; subst.
  destruct Head as (Member & Suffix & Framed & which & Kind & Origin).
  pose proof (Framed _ _ Plan Ctx) as Frame. rewrite Frame in Eq. injection Eq as -> ->.
  rewrite Frame. constructor.
  - split; [exact Member|]. split; [exact Suffix|]. split; [exact Framed|]. exists which. split; [exact Kind|].
    rewrite Origin. f_equal. apply read_at_agree. intros i I. cbn in I.
    specialize (Bounds (frame_link rc parent + 8) (or_intror (or_intror (conj Frame eq_refl)))).
    pose proof (proj1 (chain_bounds _ _ _ _ _ _ Chain)). symmetry. apply Same. lia.
  - apply IH; [exact Rest|]. intros. apply Same. lia.
Qed.
