(** Writing a load result can reuse a register only after its
    previous occupant dies. We recover that fact from the
    allocator's check at the instruction. A separate comparison
    of offsets covers the temporaries that have no register. *)

From Stdlib Require Import ZArith List Bool.
From Nanofil Require Import Term Syntax Maps.
From Backend Require Import Plan Abi Regs RegsProof Amd64Survives Amd64AllocatedChoice.
Import ListNotations.
Local Open Scope list_scope.

(** ## The live set at a write

    The allocation checker works backwards from the end of each
    block. We stop it just before the instruction in question.
    The set it returns contains the registers' live indices
    immediately after that instruction. *)

Definition register_live_after rm rbs rb tail :=
  let keep := Some (rm_dom_map rm) in
  match rblock_liveness keep rbs with
  | Some (_,lout,_) =>
      let end_set := nset_union (nset_at (rb_idx rb) lout)
         (nset_of_list (filter_keep_acc keep (rb_jump_uses rb) [])) in
      match check_rinsts_rev rm keep (rev tail) end_set with
      | Some live => live
      | None => []
      end
  | None => []
  end.

Local Lemma union_keeps_live xs ys x :
  In x xs -> In x (nset_union xs ys).
Proof.
  unfold nset_union.
  enough (forall fuel xs ys acc, In x acc \/ In x xs ->
            In x (nset_union_acc fuel xs ys acc)) by auto.
  intro fuel. induction fuel as [|fuel IH]; intros [|a xs'] [|b ys'] acc H;
    cbn [nset_union_acc];
    try (rewrite rev_append_rev, in_app_iff, <- in_rev;
         try rewrite in_app_iff; cbn [In] in *; tauto).
  destruct (Nat.compare_spec a b); apply IH; cbn [In] in *; subst; tauto.
Qed.

Local Opaque rblock_liveness.

Lemma validated_destination cm params rbs rm rb pre ri tail d slots after :
  valid_alloc cm params rbs rm = true -> In rb rbs ->
  rb_insts rb = pre ++ ri :: tail -> In d (ri_defs ri) ->
  mapped_incl rm after (register_live_after rm rbs rb tail) ->
  unmapped_slot_ok rm slots [d] after ->
  dest_no_collision rm slots d after.
Proof.
  intros Valid Block At Def Needed Spills. split.
  2: intros t Here Other; exact (Spills d t (or_introl eq_refl) Here Other).
  intros r t Here Other Dest Temp.
  assert (Mapped : zmap_find_nat t rm <> None) by (rewrite Temp; discriminate).
  specialize (Needed t Mapped Here).
  unfold valid_alloc in Valid. unfold register_live_after, rm_dom_map in Needed.
  destruct (ZMap.elements rm) as [|pair rest] eqn:Entries.
  - apply zmap_find_in_elements in Dest. rewrite Entries in Dest. contradiction.
  - destruct (negb (classes_eligible _ _)) in Valid; [discriminate Valid|].
    destruct (rblock_liveness _ _) as [[[lin lout] across]|] in Valid, Needed; [|discriminate Valid].
    apply andb_true_iff in Valid as [_ Blocks].
    destruct (check_rblocks_in _ _ _ _ _ _ _ Blocks Block) as [live [_ [Checked _]]].
    unfold rev' in Checked. rewrite <- rev_alt, At, rev_app_distr in Checked.
    cbn [rev] in Checked. rewrite <- app_assoc in Checked.
    destruct (check_rinsts_rev_app_some _ _ _ _ _ _ Checked) as [mid [Live Check]].
    rewrite Live in Needed. cbn [app check_rinsts_rev] in Check.
    destruct (negb (no_dup_hregs _ _)) eqn:Unique in Check; [discriminate Check|].
    apply negb_false_iff in Unique.
    eapply no_dup_hregs_inj; [exact Unique| | |exact Other|exact Temp|exact Dest].
    + now apply union_keeps_live.
    + apply Amd64Survives.union_keeps_uses, (proj2 (nset_of_list_spec _)).
      rewrite <- Entries. apply filter_keep_dom_iff. split; [exact Def|rewrite Dest; discriminate].
Qed.

(** ## Applying the check to a selected instruction

    The live set in the allocation check omits spilled values.
    For a spilled destination we therefore compare its offset
    to the offsets of the other live spills. *)

Definition free_slot (rm : ZMap.t hreg) (slots : nat -> Z) d after :=
  match zmap_find_nat d rm with
  | Some _ => true
  | None =>
      forallb (fun t =>
        match zmap_find_nat t rm with
        | Some _ => true
        | None => Nat.eqb t d || negb (Z.eqb (slots d) (slots t))
        end) after
  end.

Lemma free_slot_sound rm slots d after :
  free_slot rm slots d after = true -> unmapped_slot_ok rm slots [d] after.
Proof.
  intros Check x t [<-|[]] Here Other Dest Temp.
  unfold free_slot in Check. rewrite Dest in Check.
  apply forallb_forall with (x := t) in Check; [|exact Here].
  apply Nat.eqb_neq in Other. rewrite Temp, Other in Check. cbn in Check.
  now apply negb_true_iff, Z.eqb_neq in Check.
Qed.

Definition numbered_blocks plan tm :=
  let ebs := allocated_blocks plan in
  eblocks_to_r_acc tm (number_eblocks_labels ebs O nm_empty) O ebs [].

(** The same assignment that produced the lines also passed
    the register test at this destination. A client can check
    the remaining slot condition by computation. *)
Theorem accepted_destination f plan tm cm rm eb ei n d :
  accepted_map f plan tm cm rm ->
  In eb (allocated_blocks plan) -> In ei (eb_insts eb) ->
  In n (einst_defs ei) -> nm_find n tm = Some d ->
  let rbs := numbered_blocks plan tm in
  let ri := mkRInst (names_to_tids tm (einst_uses ei))
                    (names_to_tids tm (einst_defs ei)) (einst_call ei) in
  exists rb pre tail,
    In rb rbs /\ rb_insts rb = pre ++ ri :: tail /\
    forall slots after,
      mapped_incl rm after (register_live_after rm rbs rb tail) ->
      free_slot rm slots d after = true ->
      dest_no_collision rm slots d after.
Proof.
  intros [_ Valid] Block Inst Def Id rbs ri.
  set (bm := number_eblocks_labels (allocated_blocks plan) O nm_empty).
  destruct (Amd64Survives.numbered_block tm bm eb _ Block) as [rb [InBlock Is]].
  pose proof (Amd64Survives.numbered_instruction tm _ _ Inst) as InInst.
  rewrite <- Is in InInst. apply in_split in InInst as [pre [tail At]].
  exists rb,pre,tail. split; [exact InBlock|]. split; [exact At|].
  intros slots after Needed Check.
  eapply validated_destination; [exact Valid|exact InBlock|exact At| |exact Needed|].
  - exact (Amd64Survives.numbered_use _ _ _ _ Id Def).
  - now apply free_slot_sound.
Qed.
