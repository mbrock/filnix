(** What happens if a program writes a number over a pointer in a local?
    The address changes, but its [[lower]] stays in the shadow array.
    We compare that word with the IR [[capability]] separately from
    the bytes that hold the address. *)
From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Word Amd64Machine Amd64Memory Amd64StaticUsesLines
  Located LocatedAllocation Gimso SelectRep SelectRuntime SelectMap SelectLocalInit
  SelectDriver SelectLocalKeep SelectReturn SelectMoves.
Local Open Scope Z_scope.

(** The collector reads a full final word even when the payload ends
    partway through it. No aligned pointer store can reach that word. *)
Definition local_cap m b n i := if 8*i+8 <=? n then m_aux m (addr b+8*i) else CNone.

Definition local_homes w md (c : function_call) l u K ro :=
  let fr := lc_frame l in let f := lf_fn fr in let sy := module_symbols md in
  forall pl rc, lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
    rc_framed rc = true -> forall x n b obj root,
    In (x,n) (local_objects f) -> lookup x (lf_locals fr) = Some (Some b) ->
    layout_ok f pl rc x n = true -> storage rc x = Some (obj,root) ->
    forall i, 0 <= i < ls_padded obj/8 ->
    home_lower w K (lc_mem l) ro u (read_at S64 (bytes u) (get_reg S64 RBP u-(ls_aux obj-8-8*i)))
      (local_cap (lc_mem l) b n i).

Lemma absent w md c l u K ro : local_objects (lf_fn (lc_frame l)) = nil ->
  local_homes w md c l u K ro.
Proof. intros Empty pl rc P C F x n b o r Member. now rewrite Empty in Member. Qed.

Lemma keep_homes w md c l u K ro next v K' ro' s :
  let f := lf_fn (lc_frame l) in let sy := module_symbols md in
  get_reg S64 RBP u = stack s - 8 -> get_reg S64 RBP v = stack s - 8 ->
  local_homes w md c l u K ro -> lf_fn (lc_frame next) = f ->
  lf_locals (lc_frame next) = lf_locals (lc_frame l) ->
  (forall pl rc, lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
    rc_framed rc = true -> exit_area rc s u /\ local_words rc (allocated_placement f pl rc) s u v) ->
  (forall x n b, In (x,n) (local_objects f) -> lookup x (lf_locals (lc_frame l)) = Some (Some b) ->
    forall i, 0 <= i -> 8*i+8 <= n -> m_aux (lc_mem next) (addr b+8*i) = m_aux (lc_mem l) (addr b+8*i)) ->
  (forall lw cap, home_lower w K (lc_mem l) ro u lw cap -> home_lower w K' (lc_mem next) ro' v lw cap) ->
  local_homes w md c next v K' ro'.
Proof.
  intros f sy Before After Old Fn Locals Words Same Move. unfold local_homes. cbn zeta. rewrite Fn,Locals,After.
  intros pl rc Plan Ctx F x n b obj root Member At Test X i I.
  specialize (Old pl rc Plan Ctx F x n b obj root Member At Test X i I).
  destruct (Words pl rc Plan Ctx F) as [Area Keep]. unfold layout_ok in Test. rewrite X in Test.
  rewrite !andb_true_iff in Test. destruct Test as [[_ Cells] _].
  apply forallb_forall with (x:=Z.to_nat i) in Cells; [|apply in_seq; lia].
  rewrite Z2Nat.id in Cells by lia. apply andb_true_iff in Cells as [_ Slot].
  destruct (local_slot_ok _ _ _ _ _ Slot Area) as (Good & Free & Scratch).
  rewrite Before in Old. specialize (Keep _ Good Free Scratch). unfold contents,at_slot in Keep.
  rewrite Keep. apply Move. unfold local_cap in *.
  destruct (8*i+8 <=? n) eqn:Fit; [|exact Old]. apply Z.leb_le in Fit.
  now rewrite (Same _ _ _ Member At i (proj1 I) Fit).
Qed.
