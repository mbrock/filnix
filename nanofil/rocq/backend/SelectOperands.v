(** The located machine can read a temporary from a ghost home even
    after the compiler has erased its definition. A register operand
    that survives selection needs more: its definition must survive
    too. We follow that operand back through fusion and ABI lowering. *)

From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Semantics Validate Dominance.
From Backend Require Import Asm Plan Fuse Abi EmitInst Regs Amd64Survives Amd64StaticUsesLines
  Located LocatedAllocation Amd64EmitAllocation Amd64Lowering.
From Backend Require Amd64AllocatedDefs Amd64FullCheckSemantics LocatedAbi.
Import ListNotations.
Local Open Scope Z_scope.

(** ## The read that fusion consumes

    A fusion can hide a definition only when the plan reads its
    result once. We charge that read to the fused pair. Each retained
    instruction still pays for its own operands. *)
Section Reads.
Variable n : name.
Definition cost ns : Z := if existsb (name_eqb n) ns then 1 else 0.
Lemma cost_nonnegative ns : 0 <= cost ns.
Proof. unfold cost. destruct (existsb _ _); lia. Qed.
Lemma cost_use ns : In n ns -> cost ns = 1.
Proof.
  intro I. assert (existsb (name_eqb n) ns = true) by (apply existsb_exists; exists n; split; [exact I|now apply name_eqb_true]).
  unfold cost. now rewrite H.
Qed.

Fixpoint total {A} (uses : A -> list name) xs := match xs with
  | [] => 0 | x::rest => cost (uses x) + total uses rest end.
Lemma total_nonnegative {A} (uses : A -> list name) xs : 0 <= total uses xs.
Proof. induction xs; cbn [total]; [lia|pose proof (cost_nonnegative (uses a)); lia]. Qed.
Lemma total_rev {A} (uses : A -> list name) xs : total uses (rev xs) = total uses xs.
Proof.
  assert (Append : forall ys x, total uses (ys ++ [x]) = total uses ys + cost (uses x)).
  { induction ys; intro x; cbn [total app]; lia || (rewrite IHys; lia). }
  induction xs; [reflexivity|]. cbn [rev total]. rewrite Append. lia.
Qed.

Lemma bump m x : name_reads n (bump_name_count m x) = name_reads n m + cost [x].
Proof.
  unfold bump_name_count,name_reads,cost. rewrite nm_find_add. cbn [existsb].
  destruct (name_eqb n x) eqn:E; [apply name_eqb_true in E; subst x|]; destruct (nm_find n m); cbn; lia.
Qed.
Lemma bumps xs m : name_reads n m + cost xs <= name_reads n (bump_names_count xs m).
Proof.
  revert m. induction xs as [|x xs IH]; intro m; [unfold cost; cbn [existsb bump_names_count]; lia|].
  cbn [bump_names_count]. specialize (IH (bump_name_count m x)). rewrite bump in IH.
  unfold cost in *. cbn [existsb] in *. destruct (name_eqb n x), (existsb (name_eqb n) xs); cbn [orb] in *; lia.
Qed.
Lemma phi_count phis m : name_reads n m <= name_reads n (count_phis_reads phis m).
Proof.
  revert m. induction phis as [|[d k ps] phis IH]; intro m; [apply Z.le_refl|].
  cbn [count_phis_reads]. eapply Z.le_trans; [|apply IH]. clear IH. revert m.
  induction ps as [|[p v] ps IH]; intro m; [apply Z.le_refl|]. destruct v; cbn [count_phi_pairs]; try apply IH.
  eapply Z.le_trans; [|apply IH]. rewrite bump. pose proof (cost_nonnegative [n0]). lia.
Qed.
Lemma inst_count pis m : name_reads n m + total pinst_uses pis <= name_reads n (count_pinsts_reads pis m).
Proof.
  revert m. induction pis as [|p ps IH]; intro m; cbn [count_pinsts_reads total]; [lia|].
  specialize (IH (bump_names_count (pinst_uses p) m)). pose proof (bumps (pinst_uses p) m). lia.
Qed.

Definition plain_uses e := match e with EPlain _ p => pinst_uses p | _ => [] end.
Definition hidden reads before after used kept := used >= kept /\
  (In n before -> In n after \/ (name_reads n reads = 1 /\ used > kept)).

Lemma flight_cost reads i p j q e : try_fuse_flight reads i p j q = Some e ->
  plain_uses e = [] /\ (forall k v, e <> EPlain k v) /\
  hidden reads (pinst_defs p ++ pinst_defs q) (einst_defs e) (cost (pinst_uses p) + cost (pinst_uses q)) 0.
Proof.
  unfold try_fuse_flight. intro E. repeat match type of E with
  | (if ?x && ?y then _ else _) = _ => destruct (x && y) eqn:Guard
  | (match ?v with _ => _ end) = _ => destruct v
  end; try discriminate. injection E as <-. split; [reflexivity|]. split; [discriminate|].
  repeat rewrite andb_true_iff in Guard. destruct Guard as [[[Addr _] Once] _]. apply Z.eqb_eq in Once.
  destruct (access_place a) as [[x| |]|] eqn:Place; try discriminate. apply name_eqb_true in Addr. subst x.
  match goal with |- hidden _ _ _ (cost ?xs + cost ?ys) _ => pose proof (cost_nonnegative xs); pose proof (cost_nonnegative ys) end.
  split; [lia|]. intros [Eq|More]; [|now left]. right. cbn in Eq. subst d. split; [exact Once|].
  assert (Use : In n (access_uses a)).
  { destruct a; cbn [access_place] in Place; subst; cbn [access_uses];
      try apply in_or_app; cbn; auto. }
  cbn [pinst_uses finst_uses] in *. rewrite (cost_use _ Use). lia.
Qed.

Lemma expanded reads pis idx acc : exists es,
  build_einsts_rev reads idx pis acc = es ++ acc /\
  (forall k p, In (EPlain k p) es -> In p pis) /\
  hidden reads (flat_map pinst_defs pis) (flat_map einst_defs es) (total pinst_uses pis) (total plain_uses es).
Proof.
  remember (length pis) as fuel. assert (Bound : (length pis <= fuel)%nat) by lia. clear Heqfuel.
  revert pis idx acc Bound. induction fuel as [|fuel IH]; intros [|p [|q rest]] idx acc Bound;
    cbn [length] in Bound; try lia.
  1,2: exists []; split; [reflexivity|].
  1,2: split; [intros k v []|split; [apply Z.le_ge, Z.le_refl|intros []]].
  - exists [EPlain idx p]. split; [reflexivity|]. split; [intros k v [Eq|[]]; injection Eq as _ <-; now left|].
    split; [apply Z.le_ge, Z.le_refl|intros; now left].
  - cbn [build_einsts_rev]. destruct (try_fuse_flight _ _ _ _ _) as [e|] eqn:Fuse.
    + destruct (flight_cost _ _ _ _ _ _ Fuse) as (Empty & Not & Le & Gone).
      destruct (IH rest (idx+2) (e::acc) ltac:(lia)) as (es & Run & Back & Size & Keep).
      exists (es ++ [e]). split; [now rewrite Run, <- app_assoc|]. split.
      * intros k v H. apply in_app_iff in H as [H|[H|[]]]; [right; right; now apply (Back k)|contradiction (Not _ _ H)].
      * unfold hidden. rewrite flat_map_app. rewrite <- total_rev with (xs:=es ++ [e]),rev_app_distr.
        cbn [rev app total flat_map]. rewrite total_rev, Empty, app_nil_r, app_assoc. change (cost []) with 0.
        rewrite !in_app_iff. rewrite in_app_iff in Gone. split; [lia|]. intros [[Def|Def]|Def];
          [destruct (Gone (or_introl Def))|destruct (Gone (or_intror Def))|destruct (Keep Def)]; intuition lia.
    + destruct (IH (q::rest) (idx+1) (EPlain idx p::acc) ltac:(cbn; lia)) as (es & Run & Back & Size & Keep).
      exists (es ++ [EPlain idx p]). cbn [build_einsts_rev] in Run. split; [now rewrite Run, <- app_assoc|]. split.
      * intros k v H. apply in_app_iff in H as [H|[H|[]]]; [right; now apply (Back k)|injection H as _ <-; now left].
      * unfold hidden. rewrite flat_map_app. rewrite <- total_rev with (xs:=es ++ [_]),rev_app_distr.
        cbn [rev app total flat_map plain_uses einst_defs] in Size,Keep |- *. rewrite total_rev, app_nil_r.
        rewrite !in_app_iff. split; [lia|]. intros [Def|Def]; [auto|].
        rewrite in_app_iff in Keep. destruct (Keep Def); intuition lia.
Qed.

(** A branch can consume the last comparison and the operation that
    produced its left operand. The branch pays for the comparison and
    the comparison pays for the operation. *)
Definition charged reads es j tail := incl tail es /\
  hidden reads (flat_map einst_defs es) (flat_map einst_defs tail)
    (total plain_uses es + cost (pjump_uses j)) (total plain_uses tail).

Lemma charge_one reads es i d c k x y a b : name_reads d reads = 1 ->
  charged reads (EPlain i (PInst (FPlain (Let d W (Cmp c k) [x;y]))) :: es)
    (PJump (JBranch (Tmp d) a b)) es.
Proof.
  intro Once. split; [apply incl_tl, incl_refl|].
  change (hidden reads (d :: flat_map einst_defs es) (flat_map einst_defs es)
    (cost (value_temps [x;y]) + total plain_uses es + cost [d]) (total plain_uses es)).
  pose proof (cost_nonnegative (value_temps [x;y])). pose proof (cost_nonnegative [d]).
  split; [lia|]. intros [<-|I]; [right|now left]. rewrite (cost_use [d]) by now left. split; lia.
Qed.

Lemma charge_two reads es i j d c k x h o args y a b :
  name_reads d reads = 1 -> name_reads x reads = 1 ->
  charged reads (EPlain i (PInst (FPlain (Let d W (Cmp c k) [Tmp x;y]))) ::
    EPlain j (PInst (FPlain (Let x h o args))) :: es) (PJump (JBranch (Tmp d) a b)) es.
Proof.
  intros D X. split; [apply incl_tl, incl_tl, incl_refl|].
  cbn [flat_map einst_defs pinst_defs finst_defs inst_temp_defs map fst app total plain_uses pinst_uses finst_uses].
  pose proof (cost_nonnegative (inst_uses (Let d W (Cmp c k) [Tmp x;y]))).
  pose proof (cost_nonnegative (inst_uses (Let x h o args))).
  pose proof (cost_nonnegative (pjump_uses (PJump (JBranch (Tmp d) a b)))).
  split; [lia|]. intros [E|[E|I]]; [subst d|subst x|now left]; right; split; try assumption.
  - rewrite (cost_use (pjump_uses (PJump (JBranch (Tmp n) a b)))) by now left. lia.
  - rewrite (cost_use (inst_uses (Let d W (Cmp c k) [Tmp n;y]))) by now left. lia.
Qed.

Lemma branch_charge reads pb : charged reads (build_einsts_rev reads 0 (pb_insts pb) [])
  (pb_jump pb) (rev (eb_insts (build_eblock reads pb))).
Proof.
  unfold build_eblock. generalize (build_einsts_rev reads 0 (pb_insts pb) []).
  generalize (pb_jump pb). intros jump back.
  assert (Same : forall es j, charged reads es j es).
  { intros es j. split; [apply incl_refl|]. pose proof (cost_nonnegative (pjump_uses j)).
    split; [lia|auto]. }
  repeat match goal with
  | |- charged _ _ _ (rev (eb_insts (if ?x && ?y then _ else _))) => destruct (x && y) eqn:?
  | |- charged _ _ _ (rev (eb_insts (match ?v with _ => _ end))) => destruct v
  end; cbn [eb_insts]; unfold rev'; rewrite <- rev_alt, rev_involutive; try apply Same.
  all: repeat match goal with
  | H : _ && _ = true |- _ => apply andb_true_iff in H as [? ?]
  | H : name_eqb _ _ = true |- _ => apply term_eqb_eq in H; subst
  | H : (_ =? _) = true |- _ => apply Z.eqb_eq in H
  end; first [apply charge_one; assumption | apply charge_two; assumption].
Qed.

(** The definition and the retained read may occur in different
    blocks. We sum the lower bounds before using the single-use test. *)
Definition before_defs pb := flat_map pinst_defs (pb_insts pb).
Definition after_defs eb := flat_map einst_defs (eb_insts eb).
Definition retained eb := total plain_uses (eb_insts eb).

Lemma block_bound reads pb m :
  let eb := build_eblock reads pb in
  (forall i p, In (EPlain i p) (eb_insts eb) -> In p (pb_insts pb)) /\
  hidden reads (before_defs pb) (after_defs eb)
    (name_reads n (plan_read_counts_acc [pb] m) - name_reads n m) (retained eb).
Proof.
  intro eb. destruct (expanded reads (pb_insts pb) 0 []) as (es & Run & Back & Size & Gone).
  rewrite app_nil_r in Run. pose proof (branch_charge reads pb) as Branch.
  rewrite Run in Branch. fold eb in Branch. destruct Branch as (Sub & Less & Keep).
  split; [intros i p H; apply (Back i), Sub; now rewrite <- in_rev|].
  rewrite total_rev in Less,Keep. unfold retained,before_defs,after_defs. cbn [plan_read_counts_acc].
  pose proof (phi_count (pb_phis pb) m).
  pose proof (inst_count (pb_insts pb) (count_phis_reads (pb_phis pb) m)).
  pose proof (bumps (pjump_uses (pb_jump pb)) (count_pinsts_reads (pb_insts pb) (count_phis_reads (pb_phis pb) m))).
  split; [lia|]. intro D. destruct (Gone D) as [InEs|Lost]; [|right; lia].
  destruct (Keep InEs) as [InRev|Lost]; [|right; lia]. left.
  apply in_flat_map in InRev as (e & I & D'). apply in_flat_map. exists e. now rewrite in_rev.
Qed.

Lemma plan_bound reads bs m : hidden reads (flat_map before_defs bs)
  (flat_map after_defs (map (build_eblock reads) bs))
  (name_reads n (plan_read_counts_acc bs m) - name_reads n m)
  (fold_right Z.add 0 (map retained (map (build_eblock reads) bs))).
Proof.
  revert m. induction bs as [|pb bs IH]; intro m; [split; [cbn; lia|intros []]|].
  specialize (IH (plan_read_counts_acc [pb] m)). destruct IH as [Size Keep].
  destruct (block_bound reads pb m) as (_ & Less & Gone).
  unfold hidden. cbn [plan_read_counts_acc map flat_map fold_right] in *.
  rewrite !in_app_iff. split; [lia|]. intros [D|D]; [destruct (Gone D)|destruct (Keep D)]; intuition lia.
Qed.

Theorem retained_definition pl eb i p : In eb (allocated_blocks pl) ->
  In (EPlain i p) (eb_insts eb) -> In n (pinst_uses p) ->
  In n (flat_map before_defs (pl_blocks pl)) -> In n (flat_map after_defs (allocated_blocks pl)).
Proof.
  intros Block Inst Use Def. pose proof (plan_bound (plan_read_counts_acc (pl_blocks pl) nm_empty)
    (pl_blocks pl) nm_empty) as [_ Keep]. rewrite <- allocated_blocks_map in Keep.
  destruct (Keep Def) as [I|[One Extra]]; [exact I|].
  assert (Read : 1 <= retained eb).
  { unfold retained. induction (eb_insts eb) as [|e es IH]; [contradiction|].
    cbn [total]. destruct Inst as [->|I].
    - cbn [plain_uses]. rewrite cost_use by exact Use. pose proof (total_nonnegative plain_uses es). lia.
    - pose proof (cost_nonnegative (plain_uses e)). specialize (IH I). lia. }
  assert (Bound : 1 <= fold_right Z.add 0 (map retained (allocated_blocks pl))).
  { clear Extra Keep. induction (allocated_blocks pl) as [|b bs IH]; [contradiction|].
    cbn [map fold_right]. destruct Block as [->|I].
    - assert (0 <= fold_right Z.add 0 (map retained bs)).
      { clear IH. induction bs; cbn [map fold_right]; [lia|].
        pose proof (total_nonnegative plain_uses (eb_insts a)). unfold retained in *. lia. }
      lia.
    - specialize (IH I). pose proof (total_nonnegative plain_uses (eb_insts b)). unfold retained in *. lia. }
  change (name_reads n nm_empty) with 0 in Extra. lia.
Qed.
End Reads.

(** ## Results that survive ABI lowering

    The compiler can discard an unused [[span_test]] or [[limit]]
    before it counts plan reads. A retained instruction already read
    its operands in the fused block, so neither exception applies. *)

Lemma lowered_result sy payload fs fb fi p n :
  In fb fs -> In fi (fb_insts fb) -> LocatedAbi.covered_fused (auxiliary_reads fs) fi ->
  lower_inst sy payload (auxiliary_reads fs) fi = Some p ->
  In n (flat_map fused_reads fs) -> In n (map fst (finst_defs fi)) -> In n (pinst_defs p).
Proof.
  intros B I Good Lower Read Def.
  destruct (LocatedAbi.lower_covered _ _ _ _ _ Good Lower) as [[Eq _]|[-> _]]; [now rewrite <- Eq|].
  assert (Used : Amd64FullCheckSemantics.captured n fi -> nm_mem n (auxiliary_reads fs) = true).
  { intro C. now apply (Amd64FullCheckSemantics.auxiliary_reads_exact _ _ _ _ B I C). }
  unfold lower_inst in Lower. repeat match type of Lower with
  | (match ?v with _ => _ end) = _ => destruct v eqn:?
  end; try discriminate; try solve [destruct (small_copy _ _ _ _) in Lower; discriminate].
  all: destruct Def as [Eq|[]]; cbn in Eq; subst;
    specialize (Used ltac:(constructor)); congruence.
Qed.

Lemma source_read sy payload r ret fs bs pb i n :
  all_some (lower_block sy payload r ret (auxiliary_reads fs)) fs = Some bs -> In pb bs ->
  In (PInst (FPlain i)) (pb_insts pb) -> In n (inst_uses i) -> In n (flat_map fused_reads fs).
Proof.
  intros All B I Read. destruct (all_some_out _ _ _ _ All B) as (fb & Member & Lower).
  unfold lower_block in Lower. destruct (all_some _ _) as [pis|] eqn:Run in Lower; [|discriminate].
  injection Lower as <-. destruct (all_some_out _ _ _ _ Run I) as (fi & Here & Step).
  assert (Fi : fi = FPlain i).
  { unfold lower_inst in Step. repeat match type of Step with
    | (match ?v with _ => _ end) = _ => destruct v
    end; try discriminate; injection Step as <-; reflexivity. }
  subst fi. apply in_flat_map. exists fb. split; [exact Member|]. unfold fused_reads.
  apply in_or_app. right. apply in_or_app. right. apply in_flat_map. now exists (FPlain i).
Qed.

Lemma fused_plain md f pl rc fs : plain_module md -> no_dropped_reads md -> In (IFunc f) md ->
  lower_function (module_symbols md) f = Some pl -> allocated_context (module_symbols md) f pl = Some rc ->
  fused_blocks (fn_params f) (fn_blocks f) = Some fs ->
  forall fb, In fb fs -> forall fi, In fi (fb_insts fb) -> LocatedAbi.covered_fused (auxiliary_reads fs) fi.
Proof.
  intros Plain Keep Member Plan Context Fused fb B. specialize (Keep f pl rc fs).
  unfold fused_blocks in Fused. destruct (all_some_out _ _ _ _ Fused B) as (b & I & Run).
  apply in_map_iff in I as (src & <- & Here). destruct (fused_insts _ _ _ _) as [fis|] eqn:Steps in Run; [|discriminate].
  injection Run as <-. eapply LocatedAbi.fused_covered; [apply Nat.le_refl| | |exact Steps].
  2: intros v [].
  apply LocatedAbi.prepared_covered. intros i Inst. split; [|eapply Keep; eauto].
  specialize (Plain f Member). unfold plain_function in Plain. apply forallb_forall with (x:=src) in Plain; [|exact Here].
  unfold plain_block in Plain. apply andb_true_iff in Plain as [P _]. apply andb_true_iff in P as [_ P].
  now apply forallb_forall with (x:=i) in P.
Qed.

(** A read in the fused program rules out removal by the ABI pass.
    The caller shows separately that instruction selection preserves
    the definition, whether the read survives or moves into a branch. *)
Lemma read_materialized md f pl rc n k :
  plain_module md -> no_dropped_reads md -> In (IFunc f) md ->
  lower_function (module_symbols md) f = Some pl -> allocated_context (module_symbols md) f pl = Some rc ->
  In (n,k) (function_temps f) -> proof_class k = false ->
  (forall fs payload, fused_blocks (fn_params f) (fn_blocks f) = Some fs ->
    all_some (lower_block (module_symbols md) payload (fn_ret f) (pl_return pl) (auxiliary_reads fs)) fs = Some (pl_blocks pl) ->
    In n (flat_map fused_reads fs) /\ (In n (flat_map before_defs (pl_blocks pl)) ->
      In n (flat_map after_defs (allocated_blocks pl)))) -> In n (materialized f (allocated_blocks pl)).
Proof.
  intros Plain Keep Member Plan Context Def Class Evidence.
  assert (Origin : exists fs payload,
    fused_blocks (fn_params f) (fn_blocks f) = Some fs /\
    all_some (lower_block (module_symbols md) payload (fn_ret f) (pl_return pl) (auxiliary_reads fs)) fs = Some (pl_blocks pl)).
  { unfold lower_function in Plan. repeat match type of Plan with
    | (match ?v with _ => _ end) = _ => destruct v eqn:?
    end; try discriminate. injection Plan as <-. cbn [pl_blocks pl_return]. eauto. }
  destruct Origin as (fs & payload & Fuse & All).
  destruct (Evidence fs payload Fuse All) as [Read Retain].
  assert (Value : In (n,k) (Amd64AllocatedDefs.values_of (Amd64AllocatedDefs.original_temps (body_params f) (fn_blocks f)))).
  { apply filter_In. split; [exact Def|]. cbn [snd]. now rewrite Class. }
  rewrite (Amd64AllocatedDefs.fused_results_preserved _ _ _ _ Fuse) in Value.
  apply filter_In in Value as [Value _]. apply in_app_iff in Value as [Param|Body]; apply in_or_app.
  - left. apply in_map_iff in Param as ([t x] & Eq & H). injection Eq as <- <-.
    apply in_map_iff. now exists (t,x).
  - right. apply in_flat_map in Body as (fb & B & D).
    destruct (all_some_in _ _ _ _ All B) as (pb & Lower & P).
    unfold lower_block in Lower. destruct (all_some _ _) as [pis|] eqn:Run in Lower; [|discriminate].
    injection Lower as <-. apply in_app_iff in D as [Phi|Result].
    + apply in_flat_map. rewrite allocated_blocks_map. apply in_map with (f:=build_eblock (plan_read_counts_acc (pl_blocks pl) nm_empty)) in P.
      eexists. split; [exact P|]. apply in_or_app. left. rewrite (proj2 (selected_header _ _)).
      apply in_map_iff in Phi as ([d t ps] & Eq & H). injection Eq as <- <-. apply in_map_iff. now exists (Syntax.Phi d t ps).
    + apply in_flat_map in Result as (fi & I & R). destruct (all_some_in _ _ _ _ Run I) as (p & L & J).
      pose proof (fused_plain _ _ _ _ _ Plain Keep Member Plan Context Fuse fb B fi I) as Good.
      assert (Survives : In n (flat_map after_defs (allocated_blocks pl))).
      { apply Retain.
        apply in_flat_map. eexists. split; [exact P|]. apply in_flat_map. exists p. split; [exact J|].
        eapply lowered_result; [exact B|exact I|exact Good|exact L|exact Read|]. apply in_map_iff. now exists (n,k). }
      apply in_flat_map in Survives as (b & Here & H). apply in_flat_map. exists b. split; [exact Here|].
      apply in_or_app. now right.
Qed.

(** A surviving plain instruction can read a parameter, a [[phi]]
    result or an instruction result. In each case the emitted function
    still defines the operand, so placement cannot erase its home. *)
Theorem operand_materialized md f pl rc eb idx i n k :
  plain_module md -> no_dropped_reads md -> In (IFunc f) md ->
  lower_function (module_symbols md) f = Some pl -> allocated_context (module_symbols md) f pl = Some rc ->
  In eb (allocated_blocks pl) -> In (EPlain idx (PInst (FPlain i))) (eb_insts eb) ->
  In n (inst_uses i) -> In (n,k) (function_temps f) -> proof_class k = false ->
  In n (materialized f (allocated_blocks pl)).
Proof.
  intros Plain Keep Member Plan Context Block Inst Use Def Class.
  apply (read_materialized _ _ _ _ _ _ Plain Keep Member Plan Context Def Class).
  intros fs payload Fuse All. split.
  - rewrite allocated_blocks_map in Block. apply in_map_iff in Block as (pb & <- & B).
    eapply source_read; [exact All|exact B| |exact Use].
    exact (proj1 (block_bound n _ pb nm_empty) idx _ Inst).
  - eapply retained_definition; [exact Block|exact Inst|exact Use].
Qed.
