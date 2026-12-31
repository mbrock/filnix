(** The allocator checks a graph of numbered blocks. We connect
    that graph to every function the ordinary backend emits from
    valid IR. The proof follows the blocks through fusion and
    instruction selection without choosing an allocation. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg.
From Nanofil Require Validate.
From Backend Require Import Asm Plan Fuse Abi Layout Regs RegsProof Amd64Layout
  Amd64Lowering Amd64Survives Amd64AllocatedChoice Amd64AllocatedCollision
  Amd64AllocatedClasses Amd64AllocatedDefs Amd64AllocatedState Amd64AllocatedSpill
  Amd64StaticUsesLines Amd64EmitListing.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The entry block

    The [[validator]] forbids edges back to the entry block.
    It also requires a predecessor for every [[phi]], so the
    first block enters the allocator without phis. *)

Lemma validated_function md f :
  Validate.valid md = Some true -> In (IFunc f) md ->
  Validate.valid_func md f = true.
Proof.
  unfold Validate.valid. intros Valid Fn.
  destruct (existsb _ md); [discriminate|]. injection Valid as Items.
  unfold Validate.valid_items in Items. apply andb_true_iff in Items as [_ Items].
  rewrite forallb_forall in Items. exact (Items _ Fn).
Qed.

Lemma validated_entry md f :
  Validate.valid md = Some true -> In (IFunc f) md ->
  exists b bs, fn_blocks f = b :: bs /\ b_phis b = [].
Proof.
  intros Valid Fn. pose proof (validated_function _ _ Valid Fn) as Good.
  unfold Validate.valid_func in Good.
  destruct (fn_blocks f) as [|b bs] eqn:Body; [discriminate|].
  destruct (block_intervals (b :: bs)); [|discriminate].
  repeat rewrite andb_true_iff in Good.
  destruct Good as [[[[[[_ NoEdge] _] _] _] All] _].
  exists b,bs. split; [reflexivity|].
  apply forallb_forall with (x := b) in All; [|now left].
  apply andb_true_iff in All as [_ Pred].
  unfold Validate.preds_of in Pred. rewrite Body in Pred.
  apply negb_true_iff in NoEdge.
  assert (Empty : forall (xs : list block) test,
    existsb test xs = false -> filter test xs = []).
  { induction xs as [|x xs IH]; intros test Check; [reflexivity|].
    cbn [existsb] in Check. apply orb_false_iff in Check as [Head Tail].
    cbn [filter]. now rewrite Head, (IH test Tail). }
  rewrite (Empty _ _ NoEdge) in Pred.
  destruct (b_phis b); [reflexivity|discriminate].
Qed.


(** ## Following the blocks

    A source block has a definite position in each list.
    We keep both instruction transformations at that position
    so an instruction predicate can follow the same path. *)

Definition block_lowered sy f ret payload reads b pb :=
  let single := single_proofs (fn_params f) (map prepared_block (fn_blocks f)) in
  pb_label pb = b_label b /\ pb_phis pb = b_phis b /\
  pb_jump pb = lower_jump (fn_ret f) ret (b_jump b) /\
  exists ins,
    fused_insts single (prepared_insts (b_insts b)) proofs_empty [] = Some ins /\
    all_some (lower_inst sy payload reads) ins = Some (pb_insts pb).

(** A plan determines a common table of reads across
    all the fused blocks. Keeping this table in the
    conclusion lets us justify the instructions that
    lowering erases. *)
Lemma lowering_source sy f pl :
  lower_function sy f = Some pl ->
  exists payload fs, fused_blocks (fn_params f) (fn_blocks f) = Some fs /\
    return_protocol (fn_ret f) = Some (pl_return pl) /\
    Forall2 (block_lowered sy f (pl_return pl) payload (auxiliary_reads fs))
      (fn_blocks f) (pl_blocks pl).
Proof.
  unfold lower_function. intro Done.
  destruct (fused_blocks _ _) as [fs|] eqn:Fused; [|discriminate].
  destruct (signature _ _); [|discriminate].
  destruct (return_protocol _) as [ret|] eqn:Ret; [|discriminate].
  destruct (frame_of _ _ _ _) as [fr|]; [|discriminate].
  destruct (all_some _ _) as [bs|] eqn:Lower; [|discriminate].
  destruct (public_object _); [|discriminate]. injection Done as <-.
  exists (snd (fst fr)),fs. split; [reflexivity|]. split; [reflexivity|].
  cbn [pl_blocks pl_return]. unfold fused_blocks in Fused.
  unfold block_lowered.
  set (single := single_proofs _ _) in *.
  set (reads := auxiliary_reads fs) in *.
  clearbody single reads.
  revert bs fs Fused Lower. induction (fn_blocks f) as [|b rest IH]; intros bs fs Fused Lower.
  - injection Fused as <-. injection Lower as <-. constructor.
  - cbn [map all_some prepared_block b_label b_phis b_insts b_jump] in Fused.
    destruct (fused_insts _ _ _ _) as [ins|] eqn:Body; [|discriminate].
    destruct (all_some _ _) as [fs'|] eqn:Tail; [|discriminate].
    injection Fused as <-. cbn [all_some] in Lower.
    unfold lower_block at 1 in Lower. cbn [fb_insts fb_label fb_phis fb_jump] in Lower.
    destruct (all_some (lower_inst _ _ _) _) as [pis|] eqn:Insts; [|discriminate].
    destruct (all_some _ fs') as [pbs|] eqn:Blocks in Lower; [|discriminate]. injection Lower as <-.
    constructor.
    + split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      exists ins. split; [exact Body|exact Insts].
    + exact (IH _ _ eq_refl Blocks).
Qed.


Lemma lowered_blocks sy f pl :
  lower_function sy f = Some pl ->
  exists payload reads, return_protocol (fn_ret f) = Some (pl_return pl) /\
    Forall2 (block_lowered sy f (pl_return pl) payload reads) (fn_blocks f) (pl_blocks pl).
Proof.
  intro Lower. destruct (lowering_source _ _ _ Lower) as (payload & fs & _ & Proof).
  exists payload,(auxiliary_reads fs). exact Proof.
Qed.

Lemma fused_member_block f fs b ins :
  fused_blocks (fn_params f) (fn_blocks f) = Some fs -> In b (fn_blocks f) ->
  fused_insts (single_proofs (fn_params f) (map prepared_block (fn_blocks f)))
    (prepared_insts (b_insts b)) proofs_empty [] = Some ins ->
  In (mkFBlock (b_label b) (b_phis b) ins (b_jump b)) fs.
Proof.
  unfold fused_blocks. set (single := single_proofs _ _). clearbody single.
  revert fs. induction (fn_blocks f) as [|first rest IH]; intros fs Fused Here Code; [contradiction|].
  cbn [map all_some prepared_block b_label b_phis b_insts b_jump] in Fused.
  destruct (fused_insts single (prepared_insts (b_insts first)) proofs_empty []) as [xs|] eqn:Start; [|discriminate].
  destruct (all_some _ _) as [tail|] eqn:More; [|discriminate].
  injection Fused as <-. destruct Here as [<-|Here].
  - rewrite Start in Code. injection Code as ->. now left.
  - right. exact (IH _ eq_refl Here Code).
Qed.

Lemma allocated_blocks_map pl :
  allocated_blocks pl =
    map (build_eblock (plan_read_counts_acc (pl_blocks pl) nm_empty)) (pl_blocks pl).
Proof.
  unfold allocated_blocks. set (reads := plan_read_counts_acc _ _).
  enough (forall bs acc, build_eblocks_acc reads bs acc =
    rev acc ++ map (build_eblock reads) bs) as Map by (rewrite Map; reflexivity).
  induction bs as [|b rest IH]; intro acc.
  - cbn [build_eblocks_acc map]. unfold rev'. now rewrite <- rev_alt, app_nil_r.
  - cbn [build_eblocks_acc map]. rewrite IH. cbn [rev]. now rewrite <- app_assoc.
Qed.

Lemma selected_header reads b :
  eb_label (build_eblock reads b) = pb_label b /\
  eb_phis (build_eblock reads b) = pb_phis b.
Proof.
  unfold build_eblock.
  remember (build_einsts_rev reads 0 (pb_insts b) []) as eis.
  repeat match goal with
  | |- eb_label (match ?x with _ => _ end) = _ /\ _ => destruct x
  end.
  all: split; reflexivity.
Qed.

Theorem validated_numbering md f sy pl tm :
  Validate.valid md = Some true -> In (IFunc f) md ->
  lower_function sy f = Some pl -> rblocks_wf (numbered_blocks pl tm).
Proof.
  intros Valid Fn Lower. unfold numbered_blocks. apply eblocks_to_r_wf.
  destruct (validated_entry _ _ Valid Fn) as (b & bs & Entry & Empty).
  destruct (lowered_blocks _ _ _ Lower) as (payload & reads & _ & Blocks).
  rewrite Entry in Blocks. rewrite allocated_blocks_map.
  inversion Blocks as [|x pb xs pbs Head Tail E Rest].
  cbn [map eblocks_entry_no_phis]. rewrite (proj2 (selected_header _ _)).
  destruct Head as [_ [Phis _]]. now rewrite Phis.
Qed.


(** ## Separating the register and frame obligations

    The register checker filters its entry set to the domain
    of the register map. Adding arbitrary spilled inputs to
    this set leaves its answer unchanged. We can therefore use
    its soundness theorem to reason about registers even when
    the frame proof for a particular spill layout is separate. *)

Definition missing (rm : ZMap.t hreg) t :=
  match zmap_find_nat t rm with None => true | Some _ => false end.

Lemma register_inputs cm params bs rm need :
  valid_alloc cm (params ++ filter (missing rm) need) bs rm =
  valid_alloc cm params bs rm.
Proof.
  assert (Same : filter_keep_acc (Some (rm_dom_map rm))
    (params ++ filter (missing rm) need) [] =
    filter_keep_acc (Some (rm_dom_map rm)) params []).
  { rewrite !filter_keep_acc_eq, filter_app.
    enough (Empty : filter (keep_pred (Some (rm_dom_map rm))) (filter (missing rm) need) = [])
      by (rewrite Empty, app_nil_r; reflexivity).
    induction need as [|t ts IH]; [reflexivity|].
    cbn [filter]. destruct (missing rm t) eqn:Miss; [|exact IH].
    cbn [filter keep_pred].
    destruct (zmap_find_nat t (rm_dom_map rm)) as [[]|] eqn:Found; [|exact IH].
    apply rm_dom_find in Found. unfold missing in Miss.
    destruct (zmap_find_nat t rm); [discriminate|contradiction]. }
  unfold valid_alloc. unfold rm_dom_map in Same. now rewrite Same.
Qed.

Lemma allocation_agrees cm params bs rm slots (tr : list (@cfg_edge_step Z)) last ms :
  rblocks_wf bs -> valid_alloc cm params bs rm = true ->
  cfg_trace_valid bs 0 tr last -> cfg_trace_slot_ok rm slots bs 0 tr ->
  (forall t, In t (cfg_trace_need bs 0 tr) -> zmap_find_nat t rm <> None -> In t params) /\
  cfg_trace_agrees rm slots bs 0 tr last (read_mach rm slots ms) ms.
Proof.
  intros Wf Pass Path Slots. set (need := cfg_trace_need bs 0 tr).
  rewrite <- (register_inputs _ _ _ _ need) in Pass.
  destruct (valid_alloc_sound _ _ _ _ _ _ _ Wf Pass Path Slots) as (_ & Inputs & Reads).
  - intros t Absent Here. apply in_or_app. right. apply filter_In.
    split; [exact Here|]. unfold missing. now rewrite Absent.
  - split.
    + intros t Here Mapped. apply Inputs in Here. rewrite in_app_iff in Here.
      destruct Here as [Param|Spill]; [exact Param|].
      apply filter_In in Spill as [_ Spill]. unfold missing in Spill.
      destruct (zmap_find_nat t rm); [discriminate|contradiction].
    + apply Reads. intros t _. reflexivity.
Qed.

(** Numbered slots distinguish all spilled values in this
    abstract execution. They let us test which registers a
    path can overwrite. The actual frame can share slots and
    requires its own argument. *)
Lemma numbered_slots rm bs pos (tr : list (@cfg_edge_step Z)) :
  cfg_trace_slot_ok rm Z.of_nat bs pos tr.
Proof.
  assert (Distinct : forall ds live, unmapped_slot_ok rm Z.of_nat ds live).
  { intros ds live d t _ _ Diff _ _ Eq. apply Diff. symmetry. now apply Nat2Z.inj. }
  assert (Body : forall ins live, insts_slot_ok rm Z.of_nat ins live).
  { induction ins; intro live; [exact I|]. split; [apply Distinct|apply IHins]. }
  revert pos. induction tr as [|e tr IH]; intro pos.
  - cbn [cfg_trace_slot_ok]. destruct (nth_error bs pos); [apply Body|exact I].
  - cbn [cfg_trace_slot_ok]. destruct (nth_error bs pos); [|exact I].
    destruct (nth_error bs (ces_succ e)); [|exact I].
    split; [apply Body|]. split; [apply Distinct|apply IH].
Qed.


(** ## The assignment behind the emitted lines

    The result applies to any map that passes the register
    validator. We recover each temporary's actual home by name.
    The path property uses the numbered slots above to isolate
    the register part of the proof. *)

Definition parameters f tm := names_to_tids tm (map snd (body_params f)).

Definition numbering f := number_func_blocks (fn_blocks f)
  (number_params (body_params f) (nm_empty, ZMap.empty class, [], O)).

Definition assigned_context sy f pl names cm rm framed :=
  let built := build_rctx (entry_plan f pl) names cm rm in
  mkRCtx (rc_cx built) (rc_reg built) (rc_class built) (rc_saves built) framed sy.

Definition register_paths rm bs :=
  forall (tr : list (@cfg_edge_step Z)) last ms, cfg_trace_valid bs 0 tr last ->
    cfg_trace_agrees rm Z.of_nat bs 0 tr last (read_mach rm Z.of_nat ms) ms.

Record allocation_facts f pl rc tm cm names rm : Prop := {
  checked_map : valid_alloc cm (parameters f tm) (numbered_blocks pl tm) rm = true;
  checked_paths : register_paths rm (numbered_blocks pl tm);
  checked_inputs : forall (tr : list (@cfg_edge_step Z)) last t,
    cfg_trace_valid (numbered_blocks pl tm) 0 tr last ->
    In t (cfg_trace_need (numbered_blocks pl tm) 0 tr) ->
    zmap_find_nat t rm <> None -> In t (parameters f tm);
  checked_home : forall n k,
    In (n,k) (Validate.temp_defs f) -> Validate.proof_class k = false ->
    exists i, nm_find n tm = Some i /\ nth_error names i = Some n /\
      zmap_find_nat i cm = Some k /\
      numbered_home rc rm (computed_slot_of rc names) i n
}.

Theorem any_assignment md f sy pl tm cm ns count rm framed :
  Validate.valid md = Some true -> In (IFunc f) md ->
  lower_function sy f = Some pl -> numbering f = (tm,cm,ns,count) ->
  valid_alloc cm (parameters f tm) (numbered_blocks pl tm) rm = true ->
  let names := rev' ns in
  allocation_facts f pl (assigned_context sy f pl names cm rm framed) tm cm names rm.
Proof.
  intros Valid Fn Lower Numbers Pass names.
  pose proof (validated_numbering _ _ _ _ tm Valid Fn Lower) as Graph.
  unfold numbering in Numbers.
  constructor.
  - exact Pass.
  - intros tr last ms Path.
    exact (proj2 (allocation_agrees _ _ _ _ _ _ _ ms Graph Pass Path (numbered_slots _ _ _ _))).
  - intros tr last t Path.
    exact (proj1 (allocation_agrees _ _ _ _ _ _ _ (mkMach (fun _ => 0%Z) (fun _ => 0%Z))
      Graph Pass Path (numbered_slots _ _ _ _)) t).
  - intros n k Def Value.
    pose proof (validated_value_index _ _ _ _ Valid Fn Def Value) as Index.
    rewrite Numbers in Index.
    destruct Index as (i & Id & Name & Typed & Class).
    exists i. split; [exact Id|]. split; [exact Name|]. split; [exact Class|].
    eapply value_home; [|exact Typed|exact Name].
    intros live Types. pose proof (live_homes sy f pl rm live Lower) as Homes.
    rewrite Numbers in Homes. exact (Homes Types).
Qed.

(** The ordinary emitter obtains exactly such an assignment
    before it lays out the function. Its chosen frame flag
    does not affect the register map or spill slots. *)
Theorem emitted_allocation md f sy pl code :
  Validate.valid md = Some true -> In (IFunc f) md ->
  lower_function sy f = Some pl -> function_code_allocated sy f pl = Some code ->
  exists rc tm cm ns count rm,
    allocated_context sy f pl = Some rc /\ code = allocated_listing f pl rc /\
    numbering f = (tm,cm,ns,count) /\
    rc = assigned_context sy f pl (rev' ns) cm rm (rc_framed rc) /\
    allocation_facts f pl rc tm cm (rev' ns) rm.
Proof.
  intros Valid Fn Lower Emit.
  destruct (allocated_body_at _ _ _ _ Emit) as (rc & tail & Built & Choice & _).
  rewrite allocation_listing, Built in Emit. injection Emit as <-.
  unfold context_selection in Choice. fold (numbering f) in Choice.
  destruct (numbering f) as [[[tm cm] ns] count] eqn:Numbers.
  destruct Choice as (rm & Allocated & Context).
  exists rc,tm,cm,ns,count,rm. split; [exact Built|]. split; [reflexivity|].
  split; [reflexivity|]. split; [exact Context|].
  rewrite Context. eapply any_assignment; [exact Valid|exact Fn|exact Lower|exact Numbers|].
  exact (function_registers_valid _ _ _ _ _ _ Allocated).
Qed.
