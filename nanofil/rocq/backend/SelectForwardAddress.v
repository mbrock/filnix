(** Between a [[check]] and a load, the compiler can reuse a register
    for another value. If the program still needs the pointer after
    the load, the register must still hold its address. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Machine Amd64Memory Amd64Step
  Amd64Asm Amd64Flow Amd64File Amd64AllocatedHome Amd64StaticUsesLines Amd64LoopGuard Amd64LoopAttempt Located LocatedAllocation
  LocatedLive LocatedNeed Gimso SelectRep SelectDriver SelectFragment SelectRetained SelectRuntime
  SelectScalar SelectFootprint SelectFile SelectMoves SelectAccessSetup.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(** The pointer's address is in a register and its [[lower]] is in a
    stack slot. We need both words even though the processor reads
    only the address. *)
Lemma forward_home w md K m ro u fr n ptr d src rc s :
  let f := lf_fn fr in let pm := lo_place (layout_of md) f in
  demands w md K m ro u fr (get_reg S64 RBP u) [] -> body pm rc s (lf_store fr) u ->
  In (n,P) (function_temps f) -> (forall k, In (n,k) (function_temps f) -> k = P) ->
  needed f (lf_at fr) n -> lookup n (view pm (lf_store fr)) = Some (WPtr ptr) ->
  pm_home pm n = HReg src -> pm_lower pm n = HSlot d ->
  get_reg S64 (home_register src) u = ptr_addr ptr /\
  lower_on K m ro u (word_at u (get_reg S64 RBP u-d)) (ptr_cap ptr).
Proof.
  intros f pm Roots [Homes _] Member Unique Need Input Home Slot.
  assert (Inventory : pm_temps pm = function_temps f) by (unfold pm,layout_of; apply allocated_inventory).
  assert (Read : read_temp pm (lf_store fr) n P = Some (WPtr ptr)).
  { rewrite <- Input. symmetry. apply view_read.
    - rewrite Inventory. exact (in_map fst _ _ Member).
    - intros k Kind. rewrite Inventory in Kind. now rewrite (Unique _ Kind). }
  split.
  - rewrite <- Inventory in Member. destruct (Homes n P (HReg src) Member (or_introl (eq_sym Home))) as [_ Bits].
    unfold read_temp in Read. rewrite Home,Slot in Read.
    destruct (lf_store fr (HReg src)) as [[x| |]| |]; try discriminate.
    destruct (lf_store fr (HSlot d)); try discriminate. injection Read as <-. exact Bits.
  - exact (proj1 (home_evidence _ _ _ _ _ _ _ (Roots n ptr Member Need ltac:(simpl; tauto) Read d Slot))).
Qed.

(** The processor computes the address in RAX. The next line can
    read or write the payload without changing any allocated home
    to account for this addition. *)
Lemma forward_move {functions : FileCall.table} {rt code} (a : addresses rt code) hs ge lo cut rep c l next u pc src off tail :
  let run := segment FileCall.owned (FileCall.result functions) a hs ge lo cut rep c in
  let x := raw_address (get_reg S64 (home_register src) u) off in
  let v := set_reg S64 RAX x u in
  fits_signed S32 off = true -> placed_at code pc (ins "lea" "q" [Layout.mem off (hreg64 src);reg "rax"] :: tail) ->
  lreachable ge lo l next -> cut (S pc) = false ->
  (placed_at code (S pc) tail -> get_reg S64 RAX v = x -> run false next (S pc) v) ->
  run false l pc u.
Proof.
  intros run x v Fits Here Path Inside Next.
  destruct (displaced_move a c lo l u src off Fits) as (op & suf & args & Line & Permit & Step).
  injection Line as <- <- <-. destruct (placed_tail _ _ _ _ Here) as [At Rest].
  eapply line_rule; [exact At|exact Permit|]. intro h. rewrite Step. exists next. split; [exact Path|].
  rewrite Inside. apply Next; [exact Rest|]. unfold v. rewrite get_set_reg_same by easy. apply wrap_wrap.
Qed.
