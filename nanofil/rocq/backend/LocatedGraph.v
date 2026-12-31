(** A use can keep a register live across many blocks. We follow the
    finite derivation of that demand backwards, using the allocator's
    fixed point at each edge. This works for loops as well as straight
    paths. The only local premise concerns one block at a time. *)

From Stdlib Require Import List Bool ZArith Permutation.
From Backend Require RegsColorSafe CheckRenewProof.
From Nanofil Require Import Term Maps Syntax Cfg Semantics Validate Walk Single.
From Backend Require Import Asm Plan Abi Layout Regs RegsProof Amd64Survives
  Amd64StaticUsesLines Amd64AllocatedCollision Amd64EmitAllocation Amd64EmitLiveness
  Amd64EmitEdges Located LocatedAllocation LocatedLive LocatedNeed LocatedCuts LocatedEdges.
Import ListNotations.
Local Open Scope list_scope.

(** The exit predicate includes demands from successors. The first
    instruction adds its operands and kills its own results. *)
Definition uses (i : inst) n := In n (inst_uses i).
Definition outputs_of i := map fst (inst_temp_defs i).
Fixpoint demand (xs : list inst) (last : Prop) n : Prop :=
  match xs with
  | [] => last
  | i :: rest => uses i n \/ (demand rest last n /\ ~ In n (outputs_of i))
  end.

Definition placed_number pm (tm : nmap nat) n t := nm_find n tm = Some t /\ exists r, pm_home pm n = HReg r.
Definition saved_at rm bs ins outs t := exists ts, saved_cut rm bs ins outs ts /\ In t ts.
Definition paired_at rm bs outs t u := exists ts, write_cut rm bs outs ts /\ In t ts /\ In u ts.

(** A block establishes a fact at its header and two facts inside
    its body. We ask about the suffix after a write because the
    destination can reuse the register of its last operand. *)
Record body_checks pm tm rm bs ins outs b rb start : Prop := {
  at_start_of_body : forall n t, placed_number pm tm n t ->
    demand (b_insts b) (In n (jump_uses (b_jump b)) \/ In t (nset_at (rb_idx rb) outs)) n -> In t start;
  at_helper : forall pre i rest n t, b_insts b = pre ++ i :: rest -> placed_number pm tm n t ->
    let last := In n (jump_uses (b_jump b)) \/ In t (nset_at (rb_idx rb) outs) in
    (inst_call i = RCallDuringReads /\ demand (i::rest) last n \/
     inst_call i <> RCallNone /\ demand rest last n /\ ~ In n (outputs_of i)) ->
    saved_at rm bs ins outs t;
  at_write : forall pre i rest n t d u, b_insts b = pre ++ i :: rest ->
    placed_number pm tm n t -> placed_number pm tm d u ->
    demand rest (In n (jump_uses (b_jump b)) \/ In t (nset_at (rb_idx rb) outs)) n ->
    ~ In n (outputs_of i) -> In d (outputs_of i) -> paired_at rm bs outs t u
}.

Record block_checks pm pl tm rm ins outs b rb start : Prop := {
  in_graph : In rb (numbered_blocks pl tm);
  graph_label : nm_find (b_label b) (block_numbers pl) = Some (rb_idx rb);
  graph_phis : rb_phis rb = phis_to_r_acc tm (block_numbers pl) (b_phis b) [];
  graph_edges : rb_succs rb = targets_to_succs_acc (block_numbers pl) (jump_targets (b_jump b)) [];
  graph_run : check_rinsts_rev rm (Some (rm_dom_map rm)) (rev' (rb_insts rb)) (finish rm outs rb) = Some start;
  graph_body : body_checks pm tm rm (numbered_blocks pl tm) ins outs b rb start
}.

Definition all_blocks f pm pl tm rm ins outs := forall b, In b (fn_blocks f) ->
  exists rb start, block_checks pm pl tm rm ins outs b rb start.

(** A placement and an assignment come from deterministic computations
    on the same function. Thus the register in the placement corresponds
    to the very number used in the liveness calculation. *)
Lemma mapped_number sy f pl rc tm rm : allocated_context sy f pl = Some rc ->
  assignment f pl tm rm -> forall n t, placed_number (allocated_placement f pl rc) tm n t ->
  zmap_find_nat t rm <> None.
Proof.
  intros C (cm & names & count & N & A) n t [T [r R]].
  destruct (register_number _ _ _ _ C) as (tm' & rm' & (cm' & ns & k & N' & A') & _ & Get).
  rewrite N in N'. injection N' as <- <- <- <-. rewrite A in A'. injection A' as <-.
  destruct (Get _ _ R) as (u & U & H). rewrite T in U. injection U as <-. congruence.
Qed.

(** The allocator skips the hidden snapshot before sorting candidates.
    Therefore the register scan needs only explicit operands. The frame
    scan protects the hidden pointer for the whole invocation. *)
Lemma snapshot_spilled f cm v params bs rm : function_registers f cm (Some v) params bs = Some rm ->
  zmap_find_nat v rm = None.
Proof.
  unfold function_registers. destruct (setjmp_func f); [injection 1 as <-; reflexivity|].
  assert (Skip : forall entries wm acc, ~ In v (map snd acc) ->
    ~ In v (map snd (collect_eligible_weighted entries (Some v) wm acc))).
  { induction entries as [|[z k] xs IH]; intros wm acc Absent; [exact Absent|].
    cbn [collect_eligible_weighted]. destruct (eligible_class k && _) eqn:Test; [|now apply IH].
    destruct (Z.gtb _ _); apply IH; auto. intros [Eq|Old]; [|contradiction].
    apply andb_true_iff in Test as [_ Test]. cbn in Eq. rewrite Eq, (proj2 (nat_eqb_spec v v) eq_refl) in Test.
    discriminate. }
  assert (Take : forall cap xs km acc, ~ In v (map snd xs) -> ~ In v acc ->
    ~ In v (snd (take_candidates_acc cap xs km acc))).
  { induction cap as [|cap IH]; intros [|[w t] xs] km acc SkipList Old;
      try solve [cbn [take_candidates_acc snd]; unfold rev'; now rewrite <- rev_alt, <- in_rev].
    cbn [take_candidates_acc]. apply IH; cbn [map snd In] in *; tauto. }
  unfold allocate_regs. cbn zeta. destruct (take_candidates_acc _ _ _ _) as [km ids] eqn:Pool.
  assert (Absent : ~ In v ids).
  { rewrite <- (f_equal (@snd _ _) Pool : snd _ = ids). apply Take; [|auto].
    intro I. apply in_map_iff in I as [x [<- Here]].
    apply (Permutation_in _ (CheckRenewProof.msort_perm _ _)) in Here.
    eapply (Skip _ _ []); [simpl; tauto|exact (in_map snd _ _ Here)]. }
  destruct ids as [|i ids]; [injection 1 as <-; reflexivity|].
  destruct (rblock_liveness _ _) as [[[ins outs] across]|]; [|discriminate].
  destruct (build_intervals_blocks _ _ _ _ _ _ _ _ _ _ _) as [[ivm calls] polls].
  destruct (valid_alloc _ _ _ _); [|discriminate]. injection 1 as <-.
  unfold zmap_find_nat. destruct (ZMap.find _ _) as [h|] eqn:Found; [|reflexivity].
  destruct (RegsColorSafe.colored_candidate (i::ids) ivm calls polls
    (collect_phi_partners bs (ZMap.empty (list nat))) _ _ Found) as (t & Eq & Here).
  apply Nat2Z.inj in Eq. subst t. contradiction.
Qed.

Section Graph.
Context (f : func) (pm : placement) (pl : plan) (tm : nmap nat) (rm : ZMap.t hreg)
  (ins outs extra : ZMap.t (list nat)).
Let bs := numbered_blocks pl tm.
Context (A : assignment f pl tm rm) (Wf : rblocks_wf bs)
  (Sets : rblock_liveness (Some (rm_dom_map rm)) bs = Some (ins,outs,extra))
  (Mapped : forall n t, placed_number pm tm n t -> zmap_find_nat t rm <> None)
  (Blocks : all_blocks f pm pl tm rm ins outs).

(** We describe the demand at a jump in terms of its own block's
    exit set. On entry the predecessor still holds the phi operands,
    so the induction hypothesis quantifies over incoming edges. *)
Definition leaving l t := forall i, nm_find l (block_numbers pl) = Some i -> In t (nset_at i outs).
Definition follows pt n t :=
  match pt with
  | Snapshot _ _ => True
  | Enter l from => forall p b target, from = Some p -> find_block p (fn_blocks f) = Some b ->
      In target (jump_targets (b_jump b)) -> edge_label target = l -> leaving p t
  | Exec l xs j => demand xs (In n (jump_uses j) \/ leaving l t) n
  end.

Lemma specialize_exit l i t n j xs : nm_find l (block_numbers pl) = Some i ->
  follows (Exec l xs j) n t -> demand xs (In n (jump_uses j) \/ In t (nset_at i outs)) n.
Proof.
  intros E. cbn [follows]. induction xs as [|x xs IH]; cbn [demand].
  - intros [Use|Out]; [now left|right; exact (Out _ E)].
  - tauto.
Qed.

Lemma body_entry b rb start n t : block_checks pm pl tm rm ins outs b rb start ->
  placed_number pm tm n t -> follows (Exec (b_label b) (b_insts b) (b_jump b)) n t ->
  In t start /\ (In t (phi_set rm rb) \/ In t (nset_at (rb_idx rb) ins)).
Proof.
  intros [B L P J Run [Entry _ _]] Reg Need.
  pose proof (Entry _ _ Reg (specialize_exit _ _ _ _ _ _ L Need)) as Start. split; [exact Start|].
  destruct (rblock_liveness_sound _ _ _ _ _ (proj1 Wf) Sets) as (_ & _ & _ & _ & Header).
  exact (proj2 (Header _ _ _ B Run) t Start).
Qed.

Lemma edge_out l target p pred b n t : find_block p (fn_blocks f) = Some pred ->
  In target (jump_targets (b_jump pred)) -> edge_label target = l ->
  find_block l (fn_blocks f) = Some b -> placed_number pm tm n t ->
  ((exists d k pairs, In (Phi d k pairs) (b_phis b) /\ lookup p pairs = Some (Tmp n)) \/
   (follows (Exec l (b_insts b) (b_jump b)) n t /\ ~ In n (map phi_name (b_phis b)))) ->
  leaving p t.
Proof.
  intros Pred Target Dest Find Reg Use idx Num.
  destruct (find_block_in _ _ _ Pred) as [I E]. destruct (find_block_in _ _ _ Find) as [J F].
  destruct (Blocks _ I) as (r & s & [B L _ Edges _ _]). rewrite E,Num in L. injection L as ->.
  destruct (Blocks _ J) as (next & start & Block). pose proof Block as [Next Label Ph _ _ _].
  rewrite F, <- Dest in Label. pose proof (numbered_target _ _ _ _ Target Label) as Edge.
  rewrite <- Edges in Edge.
  destruct (rblock_liveness_sound _ _ _ _ _ (proj1 Wf) Sets) as (_ & _ & Across & Phi & _).
  destruct Use as [(d & k & pairs & Def & Read)|[Need Old]].
  - eapply Phi; [exact B|exact Edge|exact Next|reflexivity|].
    exact (numbered_source _ _ _ _ _ _ _ _ _ _ _ _ _ A J Ph Def Read Num (proj1 Reg) (Mapped _ _ Reg)).
  - rewrite <- F in Need. destruct (body_entry _ _ _ _ _ Block Reg Need) as [_ [D|Live]].
    + exfalso. apply Old. exact (proj1 (phi_member _ _ _ _ _ _ _
        (proj1 (temporary_numbers _ _ _ _ A)) Ph (proj1 Reg) (Mapped _ _ Reg)) D).
    + exact (Across _ _ _ _ B Edge Live).
Qed.

Lemma explicit_number t : ~ placed_number pm tm va_snapshot t.
Proof.
  intros Reg. apply (Mapped _ _ Reg). destruct A as (cm & names & count & _ & Alloc).
  change (placed_number pm tm FrameSlots.va_snapshot t) in Reg.
  destruct Reg as [T _]. rewrite T in Alloc. exact (snapshot_spilled _ _ _ _ _ _ Alloc).
Qed.

Theorem demand_follows pt n t : placed_number pm tm n t -> needed f pt n -> follows pt n t.
Proof.
  intros Reg Need. induction Need as [pt n U|l p b d k pairs n Find Def Src| |D pt dst ds n R Path Need IH Old].
  - destruct pt as [| |l [|i rest] j]; try contradiction; now left.
  - intros q pred target E P T L. injection E as <-. eapply edge_out; eauto 8.
  - exact (False_rect _ (explicit_number _ Reg)).
  - specialize (IH Reg). destruct Path.
    + exact I.
    + intros p pred target E P T L. eapply edge_out; eauto.
    + right. auto.
    + right. inversion R; subst. eapply IH; eauto.
Qed.

(** The two kinds of helper use the same instruction position. A
    polling edge instead uses the successor's entry set together
    with its phi destinations. *)
Lemma current_body D l i rest j : ready f D (Exec l (i::rest) j) ->
  exists b rb pre start, b_label b = l /\ b_jump b = j /\ b_insts b = pre ++ i :: rest /\
    block_checks pm pl tm rm ins outs b rb start.
Proof.
  intro R. inversion R as [| |b k xs Find Reach Tail Bound Scope]; subst.
  destruct (Blocks _ (proj1 (find_block_in _ _ _ Find))) as (rb & start & Block).
  exists b, rb, (firstn k (b_insts b)), start. split; [reflexivity|]. split; [reflexivity|].
  split; [rewrite <- Tail; symmetry; apply firstn_skipn|exact Block].
Qed.

Theorem graph_saved n t : placed_number pm tm n t -> exposed f n -> saved_at rm bs ins outs t.
Proof.
  intros Reg X. destruct X as [D l i rest j n R Call Need|D l i rest j n R Call Need Old|D l p b n R Find Poll Need].
  - destruct (current_body _ _ _ _ _ R) as (b & rb & pre & start & <- & <- & Body & [_ L _ _ _ [_ H _]]).
    apply (H _ _ _ _ _ Body Reg). left. split; [exact Call|].
    exact (specialize_exit _ _ _ _ _ _ L (demand_follows _ _ _ Reg Need)).
  - destruct (current_body _ _ _ _ _ R) as (b & rb & pre & start & <- & <- & Body & [_ L _ _ _ [_ H _]]).
    apply (H _ _ _ _ _ Body Reg). right. split; [exact Call|]. split; [|exact Old].
    exact (specialize_exit _ _ _ _ _ _ L (demand_follows _ _ _ Reg Need)).
  - unfold polls_into in Poll. destruct (find_block p _) as [pred|] eqn:Pred; [|discriminate].
    apply existsb_exists in Poll as ([q|q] & Target & Equal); try discriminate.
    apply term_eqb_eq in Equal. subst q.
    destruct (find_block_in _ _ _ Find) as [I E]. subst l.
    destruct (Blocks _ I) as (rb & start & Block). pose proof Block as [B L _ _ _ _].
    destruct (Blocks _ (proj1 (find_block_in _ _ _ Pred))) as (r & s & [P _ _ Edges _ _]).
    pose proof (numbered_target _ _ _ _ Target L) as Edge. rewrite <- Edges in Edge.
    exists (nset_union (nset_at (rb_idx rb) ins) (phi_set rm rb)). split.
    + exact (after_poll _ _ _ _ _ _ P B Edge).
    + destruct (body_entry _ _ _ _ _ Block Reg (demand_follows _ _ _ Reg Need)) as [_ [Phi|Live]].
      * now apply Amd64Survives.union_keeps_uses.
      * now apply Amd64AllocatedCollision.union_keeps_live.
Qed.

Theorem graph_paired dst n d t u :
  placed_number pm tm n t -> placed_number pm tm d u -> coexist f dst n d -> paired_at rm bs outs t u.
Proof.
  intros N D (Dom & pt & ds & Ready & Path & Need & Old & Def).
  pose proof (demand_follows _ _ _ N Need) as Next.
  destruct Path as [|l from b Find|l i rest j|]; [| | |contradiction].
  - destruct Def as [<-|[]]. exact (False_rect _ (explicit_number _ D)).
  - destruct (find_block_in _ _ _ Find) as [I E]. subst l.
    destruct (Blocks _ I) as (rb & start & Block). pose proof Block as [B _ Ph _ Run _].
    exists (nset_union start (phi_set rm rb)). split; [exact (phi_cut _ _ _ _ _ B Run)|].
    split.
    + apply Amd64AllocatedCollision.union_keeps_live. exact (proj1 (body_entry _ _ _ _ _ Block N Next)).
    + apply Amd64Survives.union_keeps_uses. exact (proj2 (phi_member _ _ _ _ _ _ _
        (proj1 (temporary_numbers _ _ _ _ A)) Ph (proj1 D) (Mapped _ _ D)) Def).
  - destruct (current_body _ _ _ _ _ Ready) as (b & rb & pre & start & <- & <- & Body & [_ L _ _ _ [_ _ H]]).
    exact (H _ _ _ _ _ _ _ Body N D (specialize_exit _ _ _ _ _ _ L Next) Old Def).
Qed.
End Graph.

Definition blocks_statement md := forall f pl rc tm rm ins outs extra,
  In (IFunc f) md -> lower_function (module_symbols md) f = Some pl ->
  allocated_context (module_symbols md) f pl = Some rc -> assignment f pl tm rm ->
  reg_sets rm (numbered_blocks pl tm) = Some (ins,outs,extra) ->
  (exists t, zmap_find_nat t rm <> None) ->
  all_blocks f (allocated_placement f pl rc) pl tm rm ins outs.

(** We unfold the checker before supplying the graph. This keeps
    conversion from evaluating all forty rounds on a symbolic graph. *)
Lemma sets_function rm : reg_sets rm = rblock_liveness (Some (rm_dom_map rm)).
Proof. reflexivity. Qed.

Theorem calls_from_blocks md : valid md = Some true -> blocks_statement md -> covers_calls md.
Proof.
  intros V Build f pl rc tm rm ins outs extra n t r M L C A Sets X H T.
  assert (N : placed_number (allocated_placement f pl rc) tm n t) by (split; eauto).
  pose proof (mapped_number _ _ _ _ _ _ C A) as Map.
  pose proof (Build _ _ _ _ _ _ _ _ M L C A Sets (ex_intro _ t (Map _ _ N))) as Blocks.
  rewrite (sets_function rm) in Sets.
  exact (graph_saved _ _ _ _ _ _ _ _ A (validated_numbering _ _ _ _ _ V M L) Sets Map Blocks _ _ N X).
Qed.

Theorem writes_from_blocks md : valid md = Some true -> blocks_statement md -> covers_writes md.
Proof.
  intros V Build f pl rc tm rm ins outs extra dst n d t u r s M L C A Sets Both H K T U.
  assert (N : placed_number (allocated_placement f pl rc) tm n t) by (split; eauto).
  assert (D : placed_number (allocated_placement f pl rc) tm d u) by (split; eauto).
  pose proof (mapped_number _ _ _ _ _ _ C A) as Map.
  pose proof (Build _ _ _ _ _ _ _ _ M L C A Sets (ex_intro _ t (Map _ _ N))) as Blocks.
  rewrite (sets_function rm) in Sets.
  exact (graph_paired _ _ _ _ _ _ _ _ A (validated_numbering _ _ _ _ _ V M L) Sets Map Blocks
    _ _ _ _ _ N D Both).
Qed.
