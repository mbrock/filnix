(** The allocator checks sets of numbered [[temporary|temporaries]].
    At a call it checks that the registers survive. At a write it
    checks that the live values and the results have distinct
    registers. We recover both facts from the checks at the actual
    instruction or edge, without choosing a trace or a spill layout. *)

From Stdlib Require Import List Bool ZArith.
From Nanofil Require Import Term Maps Syntax Cfg Semantics Validate.
From Backend Require Import Asm Plan Abi Layout Regs RegsProof Amd64AllocatedState
  Amd64Survives Amd64StaticUsesLines Amd64AllocatedCollision Amd64EmitAllocation
  Amd64EmitLiveness Located LocatedAllocation LocatedLive LocatedNeed.
Import ListNotations.
Local Open Scope list_scope.

(** A cut records the live set just after an instruction. Running the
    checker over the suffix computes this set even when two different
    instructions in the same block have identical operands. *)
Definition mapped rm ns := nset_of_list (filter_keep_acc (Some (rm_dom_map rm)) ns []).
Definition finish rm outs b := nset_union (nset_at (rb_idx b) outs) (mapped rm (rb_jump_uses b)).
Definition cut rm bs outs i live := exists b suffix prefix,
  In b bs /\ rev' (rb_insts b) = suffix ++ i :: prefix /\
  check_rinsts_rev rm (Some (rm_dom_map rm)) suffix (finish rm outs b) = Some live.

(** A poll runs after the parallel copies. Its set includes the new
    [[phi]] results as well as the names that entered the block. *)
Inductive saved_cut rm bs ins outs : list nat -> Prop :=
| during_reads i live : cut rm bs outs i live -> ri_call i = RCallDuringReads ->
    saved_cut rm bs ins outs (nset_union (nset_sub live (mapped rm (ri_defs i))) (mapped rm (ri_uses i)))
| after_reads i live : cut rm bs outs i live -> ri_call i = RCallAfterReads ->
    saved_cut rm bs ins outs (nset_sub live (mapped rm (ri_defs i)))
| after_poll b next : In b bs -> In next bs -> In (rb_idx next, true) (rb_succs b) ->
    saved_cut rm bs ins outs (nset_union (nset_at (rb_idx next) ins)
      (rblock_phi_defs_acc (Some (rm_dom_map rm)) (rb_phis next) [])).

Inductive write_cut rm bs outs : list nat -> Prop :=
| result_cut i live : cut rm bs outs i live ->
    write_cut rm bs outs (nset_union live (mapped rm (ri_defs i)))
| phi_cut b live : In b bs ->
    check_rinsts_rev rm (Some (rm_dom_map rm)) (rev' (rb_insts b)) (finish rm outs b) = Some live ->
    write_cut rm bs outs (nset_union live (rblock_phi_defs_acc (Some (rm_dom_map rm)) (rb_phis b) [])).

Definition checked rm bs ins outs := check_rblocks rm (Some (rm_dom_map rm))
  (build_rb_map bs (ZMap.empty rblock)) ins outs bs = true.

Lemma cut_checks rm bs ins outs i live : checked rm bs ins outs -> cut rm bs outs i live ->
  let ds := mapped rm (ri_defs i) in
  let mid := nset_sub live ds in
  no_dup_hregs rm (nset_union live ds) = true /\
  (ri_call i = RCallAfterReads -> all_callee_saved rm mid = true) /\
  (ri_call i = RCallDuringReads -> all_callee_saved rm (nset_union mid (mapped rm (ri_uses i))) = true).
Proof.
  intros Pass (b & suffix & prefix & B & Split & Run).
  destruct (check_rblocks_in _ _ _ _ _ _ _ Pass B) as (start & _ & Check & _).
  rewrite Split in Check. destruct (check_rinsts_rev_app_some _ _ _ _ _ _ Check) as (after & A & H).
  unfold finish, mapped in Run. rewrite Run in A. injection A as <-.
  cbn [check_rinsts_rev] in H. destruct (negb (no_dup_hregs _ _)) eqn:W; [discriminate|].
  apply negb_false_iff in W. destruct (negb _) eqn:C; [discriminate|].
  apply negb_false_iff in C. destruct (negb _) eqn:D; [discriminate|].
  apply negb_false_iff, andb_true_iff in D as [D _].
  split; [exact W|]. split; intros E; [rewrite E in C; exact C|rewrite E in D; exact D].
Qed.

Lemma saved_checked rm bs ins outs ts : rblocks_wf bs -> checked rm bs ins outs ->
  saved_cut rm bs ins outs ts -> all_callee_saved rm ts = true.
Proof.
  intros [Indexed _] Pass Cut. destruct Cut as [i live At Call|i live At Call|b next B N Edge].
  - exact (proj2 (proj2 (cut_checks _ _ _ _ _ _ Pass At)) Call).
  - exact (proj1 (proj2 (cut_checks _ _ _ _ _ _ Pass At)) Call).
  - destruct (check_rblocks_in _ _ _ _ _ _ _ Pass B) as (start & Polls & _).
    pose proof (build_rb_map_in _ _ (ZMap.empty rblock) _ Indexed N) as Find.
    exact (proj2 (check_succs_polls_in _ _ _ _ _ _ _ _ Polls Edge Find) eq_refl).
Qed.

Lemma write_checked rm bs ins outs ts : checked rm bs ins outs ->
  write_cut rm bs outs ts -> no_dup_hregs rm ts = true.
Proof.
  intros Pass Cut. destruct Cut as [i live At|b live B Run].
  - exact (proj1 (cut_checks _ _ _ _ _ _ Pass At)).
  - destruct (check_rblocks_in _ _ _ _ _ _ _ Pass B) as (start & _ & Check & Unique).
    unfold finish, mapped in Run. rewrite Run in Check. now injection Check as <-.
Qed.

(** ## From homes to numbers

    The compiler numbers the IR before it fuses instructions. It
    rebuilds the register map by name after checking the numbered
    blocks. We follow this map back to the check that justified it. *)

Definition assignment f pl tm rm := exists cm names count,
  numbering f = (tm,cm,names,count) /\
  allocate_regs cm (nm_find FrameSlots.va_snapshot tm) (parameters f tm)
    (numbered_blocks pl tm) = Some rm.

Lemma register_number sy f pl rc : allocated_context sy f pl = Some rc ->
  exists tm rm, assignment f pl tm rm /\
    (forall n d t, nm_find n tm = Some t -> nm_find d tm = Some t -> n = d) /\
    forall n r, pm_home (allocated_placement f pl rc) n = HReg r ->
      exists t, nm_find n tm = Some t /\ zmap_find_nat t rm = Some r.
Proof.
  pose proof (function_numbered f) as Num. unfold allocated_context. cbn zeta.
  destruct (number_func_blocks _ _) as [[[tm cm] names] count] eqn:N.
  destruct Num as [_ [_ [Index Get]]].
  destruct (allocate_regs _ _ _ _) as [rm|] eqn:Alloc; [|discriminate].
  intro E. injection E as <-. exists tm, rm. split.
  - exists cm, names, count. now split.
  - split.
    + intros n d t A B. apply Index in A, B. congruence.
    + intros n r. cbn [allocated_placement pm_home]. unfold temp_home.
      destruct (has_home _ _ _); [|discriminate]. cbn [key_pm_loc rc_reg].
      rewrite build_rctx_regs. unfold rev'. rewrite <- rev_alt.
      destruct (nm_find n _) as [s|] eqn:R.
      * intro E. injection E as ->. exact (Get rm n r R).
      * destruct (slot _ _); discriminate.
Qed.

(** An empty register map passes without a liveness calculation.
    One register assignment rules out this case. *)
Lemma checked_assignment f pl tm rm t r : assignment f pl tm rm -> zmap_find_nat t rm = Some r ->
  exists ins outs extra, reg_sets rm (numbered_blocks pl tm) = Some (ins,outs,extra) /\
    checked rm (numbered_blocks pl tm) ins outs.
Proof.
  intros (cm & names & count & N & Alloc) Reg.
  pose proof (allocate_regs_valid _ _ _ _ _ Alloc) as Pass. unfold valid_alloc in Pass.
  destruct (ZMap.elements rm) as [|head rest] eqn:Entries.
  - apply zmap_find_in_elements in Reg. rewrite Entries in Reg. contradiction.
  - destruct (negb (classes_eligible _ _)); [discriminate|].
    rewrite <- Entries in Pass. fold (rm_dom_map rm) in Pass.
    unfold reg_sets. destruct (rblock_liveness _ _) as [[[ins outs] extra]|]; [|discriminate].
    apply andb_true_iff in Pass as [_ Pass]. exists ins, outs, extra. now split.
Qed.
