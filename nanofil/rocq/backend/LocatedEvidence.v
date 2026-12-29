(** When the compiler emits a full check for a [[renew]], the selection
    proof must explain why the IR can trust the earlier check. We state
    the facts it needs at the instruction, after any address calculation
    that the compiler folded into the access. *)

From Stdlib Require Import List.
From Nanofil Require Import Term Syntax Values Semantics Renew.
From Backend Require Import Located SelectDriver SelectLiveness.
From Backend Require SelectRuntime.
Import ListNotations.

(** The earlier checks must supply pointers with the same [[capability]]
    as the pointer about to be checked. The validator must also rule out
    an unchecked access if the full check fails. *)
Definition reuse_evidence_at w md ge c l := forall b rest j q op ns p ptr,
  let fr := frame_of (layout_of md) (lc_frame l) in
  let i := Let q A op (map Tmp ns ++ [Tmp p]) in
  SelectRuntime.ready w md c -> reached md ge c l ->
  fr_doomed fr = None -> fr_at fr = Exec b (i :: rest) j ->
  (match op, ns with
   | Renew _ _ _ _, [_] | HalfCheck _ _ _ _ _, [_] | RenewHull _ _ _ _, [_;_] => True
   | _, _ => False end) ->
  lookup p (fr_env fr) = Some (WPtr ptr) ->
  (forall why, inst_step ge fr (lc_mem l) i <> Some (IStop (Unchecked why))) /\
  Forall (fun n => exists prev, lookup n (fr_env fr) = Some (WPtr prev) /\ ptr_cap prev = ptr_cap ptr) ns.

Definition reuse_evidence w md ge := forall c l, reuse_evidence_at w md ge c l.

(** The validator recognizes all three shapes that selection uses. *)
Lemma selected_reuse q op ns p :
  (match op, ns with
   | Renew _ _ _ _, [_] | HalfCheck _ _ _ _ _, [_] | RenewHull _ _ _ _, [_;_] => True
   | _, _ => False end) -> reuse_form (Let q A op (map Tmp ns ++ [Tmp p])).
Proof.
  destruct op; try contradiction; intros _; unfold reuse_form;
    solve [left; repeat eexists | right; left; repeat eexists | right; right; repeat eexists].
Qed.
