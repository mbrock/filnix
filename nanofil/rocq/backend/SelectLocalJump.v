(** A jump can never restart the allocation prefix. The source has
    already run all its declarations, and the target lies outside the
    entry [[block]]. A loop therefore reuses the same local objects. *)
From Stdlib Require Import List ZArith Bool.
From Nanofil Require Import Term Syntax Semantics Dominance Walk.
From Backend Require Import Located LocatedAllocation LocatedLive SelectLocalPrefix SelectLocalState Fuse.
From Backend Require Import Amd64AuditCompiler Amd64StaticUsesLines Amd64File Gimso SelectCopy SelectFragment SelectLiveness SelectInv
  SelectLocalKeep SelectMoves SelectRep SelectDriver.
Import ListNotations.

Definition clear f dst := once f = true -> forall target,
  find_block dst (fn_blocks f) = Some target -> declarations (b_insts target) = [].

Lemma destination f D b ins j t : LocatedLive.ready f D (Exec b ins j) -> In t (jump_targets j) -> clear f (edge_label t).
Proof.
  intros At Edge Once target Found. inversion At as [| |src k xs Here]; subst.
  destruct (fn_blocks f) as [|first blocks] eqn:Blocks; [discriminate|].
  destruct (entry_only _ _ _ Once Blocks) as [Only Avoid].
  destruct (find_block_in _ _ _ Found) as [[Eq|Member] Label].
  - subst target. exfalso. refine (Avoid src t _ Edge (eq_sym Label)).
    rewrite Blocks. exact (proj1 (find_block_in _ _ _ Here)).
  - unfold local_objects in Only. rewrite Blocks in Only. cbn [flat_map] in Only.
    assert (Empty : flat_map (fun block => declarations (b_insts block)) blocks = []).
    { apply (app_inv_head (declarations (b_insts first))). rewrite app_nil_r. exact Only. }
    destruct (declarations (b_insts target)) as [|o os] eqn:E; [reflexivity|].
    assert (There : In o (flat_map (fun block => declarations (b_insts block)) blocks)).
    { apply in_flat_map. exists target. rewrite E. now auto with datatypes. }
    now rewrite Empty in There.
Qed.

Lemma prepared xs : declarations xs = declarations (prepared_insts xs).
Proof.
  induction xs as [|i xs IH]; [reflexivity|]. destruct i; try exact IH.
  - unfold prepared_insts at 1. cbn [flat_map app]. fold (prepared_insts xs).
    unfold prepared_check. repeat match goal with |- context [match ?a with _ => _ end] => destruct a end; exact IH.
  - simpl. now rewrite IH.
Qed.

Lemma target_of w md ge c f st locals cs b ins j m fuel t : program_ok md ge -> SelectRuntime.ready w md c ->
  reached md ge c (at_inst f st locals cs b ins j m fuel) -> In t (jump_targets j) -> clear f (edge_label t).
Proof.
  intros (Valid & Plain & Reads & Env) Ready Path Edge.
  destruct (reached_ready _ _ _ _ _ Valid Plain Reads Env Ready Path) as (_ & D & At).
  exact (destination f D b ins j t At Edge).
Qed.

(** The move schedule writes only temporary homes. A poll can also
    update the saved origin, which lies outside the local's slots. *)
Lemma cross w md os {rt} (a : addresses rt (output_lines os)) c s l u next v :
  active_frame w md os a c s l u -> live w md c l u ->
  (forall b, lf_at (lc_frame l) <> Enter b None) -> (forall b, lf_at (lc_frame next) <> Enter b None) ->
  lc_mem next = lc_mem l -> lc_callers next = lc_callers l -> lf_fn (lc_frame next) = lf_fn (lc_frame l) ->
  lf_locals (lc_frame next) = lf_locals (lc_frame l) ->
  (once (lf_fn (lc_frame l)) = true -> pending_locals next = pending_locals l) ->
  (forall pl rc, let f := lf_fn (lc_frame l) in Abi.lower_function (Abi.module_symbols md) f = Some pl ->
    allocated_context (Abi.module_symbols md) f pl = Some rc -> local_words rc (allocated_placement f pl rc) s u v) ->
  active md s next v -> live w md c next v.
Proof.
  intros State Old A B Mem CS Fn Local Later Words After.
  destruct (local_objects (lf_fn (lc_frame l))) eqn:E.
  { unfold live. rewrite Fn,E. contradiction. }
  destruct (Old ltac:(rewrite E; discriminate)) as (_ & _ & Body).
  eapply carry; [exact Old|exact Fn|exact CS|exact Local|exact A|exact B| |now rewrite Mem|
    exact (active_base _ _ _ _ (here _ _ _ _ _ _ _ _ State))|exact (active_base _ _ _ _ After)|].
  - apply Later. destruct (lf_at (lc_frame l)) as [|b [pred|]|]; try exact (proj1 Body). now elim (A b).
  - intros pl rc f Plan Ctx x n Check. rewrite Mem.
    exact (kept_binding _ _ _ _ _ _ _ _ _ _ Check (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) (Words _ _ Plan Ctx)).
Qed.

Lemma by_moves w md os {rt} (a : addresses rt (output_lines os)) c s l u next v :
  active_frame w md os a c s l u -> live w md c l u ->
  (forall b, lf_at (lc_frame l) <> Enter b None) -> (forall b, lf_at (lc_frame next) <> Enter b None) ->
  lc_mem next = lc_mem l -> lc_callers next = lc_callers l -> lf_fn (lc_frame next) = lf_fn (lc_frame l) ->
  lf_locals (lc_frame next) = lf_locals (lc_frame l) ->
  (once (lf_fn (lc_frame l)) = true -> pending_locals next = pending_locals l) ->
  untouched_words (lo_place (layout_of md) (lf_fn (lc_frame l))) s u v -> active md s next v -> live w md c next v.
Proof.
  intros State Old A B Mem CS Fn Local Later Words After.
  eapply cross; [exact State|exact Old|exact A|exact B|exact Mem|exact CS|exact Fn|exact Local|exact Later| |exact After].
  intros pl rc f Plan Ctx d Slot Free _. unfold layout_of in Words. cbn [allocated_layout lo_place] in Words.
  unfold function_placement in Words. fold f in Words. rewrite Plan,Ctx in Words.
  exact (Words d (slot_align _ _ _ _ Slot) Free).
Qed.
