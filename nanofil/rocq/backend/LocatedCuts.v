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
  function_registers f cm (nm_find FrameSlots.va_snapshot tm) (parameters f tm)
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
  destruct (function_registers _ _ _ _ _) as [rm|] eqn:Alloc; [|discriminate].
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
  pose proof (function_registers_valid _ _ _ _ _ _ Alloc) as Pass. unfold valid_alloc in Pass.
  destruct (ZMap.elements rm) as [|head rest] eqn:Entries.
  - apply zmap_find_in_elements in Reg. rewrite Entries in Reg. contradiction.
  - destruct (negb (classes_eligible _ _)); [discriminate|].
    rewrite <- Entries in Pass. fold (rm_dom_map rm) in Pass.
    unfold reg_sets. destruct (rblock_liveness _ _) as [[[ins outs] extra]|]; [|discriminate].
    apply andb_true_iff in Pass as [_ Pass]. exists ins, outs, extra. now split.
Qed.

(** ## What fusion must preserve

    A helper can destroy registers before reading operands or after
    reading them. A poll can destroy registers after writing the phi
    results. In each case we need the number of the old or new value
    in a set on which the allocator checked the calling convention. *)

Inductive exposed (f : func) : name -> Prop :=
| before_helper D l i rest j n : ready f D (Exec l (i::rest) j) ->
    inst_call i = RCallDuringReads -> needed f (Exec l (i::rest) j) n -> exposed f n
| across_helper D l i rest j n : ready f D (Exec l (i::rest) j) ->
    inst_call i <> RCallNone -> needed f (Exec l rest j) n ->
    ~ In n (map fst (inst_temp_defs i)) -> exposed f n
| poll_edge D l from b n : ready f D (Enter l (Some from)) ->
    find_block l (fn_blocks f) = Some b -> polls_into f from l = true ->
    needed f (Exec l (b_insts b) (b_jump b)) n -> exposed f n.

Definition coexist f dst n d := exists D pt ds,
  ready f D pt /\ route f pt dst ds /\ needed f dst n /\ ~ In n ds /\ In d ds.

(** Only names with register homes need a numbered witness. The
    checker filters spills out of the sets, and a fused result may
    have a number but no machine home at all. *)
Definition covers_calls md := forall f pl rc tm rm ins outs extra n t r,
  In (IFunc f) md -> lower_function (module_symbols md) f = Some pl ->
  allocated_context (module_symbols md) f pl = Some rc -> assignment f pl tm rm ->
  reg_sets rm (numbered_blocks pl tm) = Some (ins,outs,extra) ->
  exposed f n -> pm_home (allocated_placement f pl rc) n = HReg r -> nm_find n tm = Some t ->
  exists ts, saved_cut rm (numbered_blocks pl tm) ins outs ts /\ In t ts.

Definition covers_writes md := forall f pl rc tm rm ins outs extra dst n d t u r s,
  In (IFunc f) md -> lower_function (module_symbols md) f = Some pl ->
  allocated_context (module_symbols md) f pl = Some rc -> assignment f pl tm rm ->
  reg_sets rm (numbered_blocks pl tm) = Some (ins,outs,extra) -> coexist f dst n d ->
  pm_home (allocated_placement f pl rc) n = HReg r -> pm_home (allocated_placement f pl rc) d = HReg s ->
  nm_find n tm = Some t -> nm_find d tm = Some u ->
  exists ts, write_cut rm (numbered_blocks pl tm) outs ts /\ In t ts /\ In u ts.

Lemma register_home sy f n k r : occupies (function_placement sy f) n k (HReg r) ->
  pm_home (function_placement sy f) n = HReg r.
Proof.
  intros [E|[_ E]]; [symmetry; exact E|]. unfold function_placement in E.
  destruct (lower_function _ _) as [pl|]; [|discriminate].
  destruct (allocated_context _ _ _) as [rc|]; [|discriminate].
  cbn [allocated_placement pm_lower] in E. unfold lower_home in E.
  destruct (has_home _ _ _); [destruct (slot _ _)|]; discriminate.
Qed.

Lemma exposed_spared md f n : valid md = Some true -> covers_calls md -> In (IFunc f) md ->
  exposed f n -> spares (function_placement (module_symbols md) f) n scratch_home.
Proof.
  intros V Cover M X k K h O (r & -> & Scratch).
  apply register_home in O. unfold function_placement in O.
  destruct (lower_function _ _) as [pl|] eqn:L; [|discriminate].
  destruct (allocated_context _ _ _) as [rc|] eqn:C; [|discriminate].
  destruct (register_number _ _ _ _ C) as (tm & rm & A & _ & Get).
  destruct (Get _ _ O) as (t & T & R).
  destruct (checked_assignment _ _ _ _ _ _ A R) as (ins & outs & extra & Sets & Pass).
  destruct (Cover _ _ _ _ _ _ _ _ _ _ _ M L C A Sets X O T) as (ts & Cut & Member).
  pose proof (validated_numbering _ _ _ _ tm V M L) as Wf.
  pose proof (saved_checked _ _ _ _ _ Wf Pass Cut) as Saved.
  pose proof (all_callee_saved_spec _ _ _ _ Saved Member R) as Safe.
  destruct Scratch as [<-|[<-|[]]]; discriminate.
Qed.

Lemma registers_separate md f dst n d r : covers_writes md -> In (IFunc f) md ->
  coexist f dst n d ->
  pm_home (function_placement (module_symbols md) f) n = HReg r ->
  pm_home (function_placement (module_symbols md) f) d = HReg r -> False.
Proof.
  intros Cover M Both. unfold function_placement.
  destruct (lower_function _ _) as [pl|] eqn:L; [|discriminate].
  destruct (allocated_context _ _ _) as [rc|] eqn:C; [|discriminate].
  intros N D. destruct (register_number _ _ _ _ C) as (tm & rm & A & Index & Get).
  destruct (Get _ _ N) as (t & T & R). destruct (Get _ _ D) as (u & U & S).
  destruct (checked_assignment _ _ _ _ _ _ A R) as (ins & outs & extra & Sets & Pass).
  destruct (Cover _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M L C A Sets Both N D T U) as (ts & Cut & I & J).
  eapply no_dup_hregs_inj; [exact (write_checked _ _ _ _ _ Pass Cut)|exact I|exact J| |exact R|exact S].
  intros ->. destruct Both as (? & ? & ? & _ & _ & _ & Old & Def).
  apply Old. now rewrite (Index _ _ _ T U).
Qed.

(** ## The remaining frame obligation

    Two different names cannot share a ghost cell. If the frame
    gives them the same slot, the layout must explain the alias and
    the IR history must justify the shared [[capability]]. *)

Definition slot_aliases md := forall f dst n d k j off,
  In (IFunc f) md -> coexist f dst n d ->
  let pm := function_placement (module_symbols md) f in
  In (n,k) (pm_temps pm) -> In (d,j) (pm_temps pm) ->
  occupies pm n k (HSlot off) -> occupies pm d j (HSlot off) ->
  pm_lower pm n = HSlot off /\ pm_lower pm d = HSlot off /\ k = P /\ j = P.

Definition shared_values md := forall f dst n d off e,
  In (IFunc f) md -> coexist f dst n d -> seen md f dst e ->
  let pm := function_placement (module_symbols md) f in
  In (n,P) (pm_temps pm) -> In (d,P) (pm_temps pm) ->
  pm_lower pm n = HSlot off -> pm_lower pm d = HSlot off ->
  exists a b c, lookup n e = Some (Values.WPtr (Values.mkPtr a c)) /\
                lookup d e = Some (Values.WPtr (Values.mkPtr b c)).

Lemma ghost_owner sy f n k x lower : occupies (function_placement sy f) n k (HGhost x lower) -> x = n.
Proof.
  unfold function_placement. destruct (lower_function _ _) as [pl|];
    [destruct (allocated_context _ _ _) as [rc|]|]; intros [E|[_ E]]; try now injection E.
  - cbn [allocated_placement pm_home] in E. unfold temp_home in E.
    destruct (has_home _ _ _); [destruct (key_pm_loc _ _) as [[]|]|]; congruence.
  - cbn [allocated_placement pm_lower] in E. unfold lower_home in E.
    destruct (has_home _ _ _); [destruct (slot _ _)|]; congruence.
Qed.

Lemma unique_class (xs : list (name * class)) n k j :
  NoDup (map fst xs) -> In (n,k) xs -> In (n,j) xs -> k = j.
Proof.
  induction xs as [|[x c] xs IH]; [contradiction|].
  intros U. inversion U as [|? ? Fresh Tail]. cbn in Fresh.
  intros [A|A] [B|B]; [congruence| | |now apply IH].
  - injection A as -> ->. exfalso. apply Fresh. exact (in_map fst _ _ B).
  - injection B as -> ->. exfalso. apply Fresh. exact (in_map fst _ _ A).
Qed.

Lemma writes_compatible md f dst n d e : NoDup (map fst (function_temps f)) ->
  covers_writes md -> slot_aliases md -> shared_values md ->
  In (IFunc f) md -> coexist f dst n d -> seen md f dst e ->
  compatible (function_placement (module_symbols md) f) n d e.
Proof.
  intros Unique Cover Slots Values M Both Seen k j [r|off|x lower] K J N D.
  - exfalso. exact (registers_separate _ _ _ _ _ _ Cover M Both
      (register_home _ _ _ _ _ N) (register_home _ _ _ _ _ D)).
  - destruct (Slots _ _ _ _ _ _ _ M Both K J N D) as (A & B & -> & ->).
    split; [symmetry; exact A|]. split; [symmetry; exact B|]. split; [reflexivity|]. split.
    + intros k' K'. eapply unique_class; [|exact K'|exact K].
      rewrite <- (allocated_inventory (module_symbols md) f) in Unique. exact Unique.
    + exact (Values _ _ _ _ _ _ M Both Seen K J A B).
  - pose proof (ghost_owner _ _ _ _ _ _ N). pose proof (ghost_owner _ _ _ _ _ _ D).
    destruct Both as (? & ? & ? & _ & _ & _ & Old & Def). exfalso. apply Old. congruence.
Qed.

(** ## Applying the simulation

    The next three lemmas isolate the steps that can lose a home.
    The final theorem leaves two questions about fusion and two about
    frame slots. None of them mentions a located run. *)

Section Allocation.
Context (md : module) (V : valid md = Some true) (Calls : covers_calls md).
Let lo := allocated_layout (module_symbols md).

Lemma allocated_early f D pt n : In (IFunc f) md -> ready f D pt -> needed f pt n ->
  spares (lo_place lo f) n (lost_before lo f pt).
Proof.
  intros M R Need k K h O. destruct pt as [| |l [|i rest] j]; try solve [intros []].
  intros [Call Scratch]. eapply (exposed_spared _ _ _ V Calls M); [|exact K|exact O|exact Scratch].
  eapply before_helper; eauto.
Qed.

Lemma allocated_poll f D pt dst ds n : In (IFunc f) md -> ready f D pt -> route f pt dst ds ->
  needed f dst n -> spares (lo_place lo f) n (lost_after lo f pt).
Proof.
  intros M R Path Need k K h O. destruct Path as [|l [from|] b B| |]; try solve [intros []].
  unfold lost_after. destruct (polls_into _ _ _) eqn:E; [|intros []].
  exact (exposed_spared _ _ _ V Calls M (poll_edge _ _ _ _ _ _ R B E Need) k K h O).
Qed.

Context (SSA : forall f, In (IFunc f) md -> NoDup (map fst (function_temps f)))
  (Writes : covers_writes md) (Slots : slot_aliases md) (Values : shared_values md).

Lemma allocated_across f D pt dst ds n : In (IFunc f) md -> ready f D pt -> route f pt dst ds ->
  needed f dst n -> ~ In n ds -> needed f pt n /\
    spares (lo_place lo f) n (lost_during lo f pt) /\
    (forall d e, In d ds -> seen md f dst e -> compatible (lo_place lo f) n d e).
Proof.
  intros M R Path Need Old. split; [eapply carry; eauto|]. split.
  - intros k K h O. destruct Path; try solve [intros []].
    intros [Call Scratch]. eapply (exposed_spared _ _ _ V Calls M); [|exact K|exact O|exact Scratch].
    eapply across_helper; eauto.
  - intros d e Def Seen. eapply writes_compatible;
      [exact (SSA f M)|exact Writes|exact Slots|exact Values|exact M| |exact Seen].
    exists D, pt, ds. auto.
Qed.

Theorem allocated_live : live_layout md lo needed.
Proof.
  constructor.
  - intros. apply allocated_inventory.
  - intros. apply allocated_reads.
  - exact allocated_early.
  - exact allocated_poll.
  - exact allocated_across.
  - intros f D l i rest j n M R Call Need Old.
    apply (exposed_spared _ _ _ V Calls M).
    eapply across_helper; [exact R| |exact Need|exact Old].
    destruct i; contradiction || discriminate.
Qed.
End Allocation.

(** The guards belong to the compiler lemmas that supply the four
    facts. The simulation uses only their conclusions. *)
Theorem allocation_from_cuts :
  (forall md, valid md = Some true -> plain_module md -> fully_materialized md ->
    no_dropped_reads md ->
    (forall f, In (IFunc f) md -> NoDup (map fst (function_temps f))) /\
    covers_calls md /\ covers_writes md /\ slot_aliases md /\ shared_values md) ->
  allocation_statement.
Proof.
  intros Bridge md V Plain Full Reads.
  destruct (Bridge md V Plain Full Reads) as (SSA & Calls & Writes & Slots & Values).
  apply live_sound; [exact V|]. exists needed. now apply allocated_live.
Qed.
