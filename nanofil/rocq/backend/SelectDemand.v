(** A [[poll]] takes place before the block reads its incoming
    values. The allocator can hide a definition only when the sole
    read follows that definition in the same block. We show that
    these two reads cannot be the same. *)

From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Semantics Validate Dominance Walk.
From Backend Require Import Asm Plan Fuse Abi EmitInst Regs Amd64Survives Amd64StaticUsesLines
  Amd64EmitAllocation Amd64Lowering Located LocatedAllocation LocatedNeed LocatedGraph
  LocatedStages LocatedFrameDemand SelectOperands.
From Backend Require LocatedBranch LocatedSlots LocatedPrepare LocatedFuse LocatedAbi LocatedCuts
  Amd64AllocatedClasses Amd64EmitExpand Amd64ProofPrefix LocatedLive.
Import ListNotations.
Local Open Scope Z_scope.

Section Incoming.
Variable n : name.
Fixpoint early (xs : list pinst) (last : Prop) := match xs with
  | [] => last
  | p::ps => In n (pinst_uses p) \/ (early ps last /\ ~ In n (pinst_defs p)) end.

(** The emitter builds its list backwards. If a comparison reads
    the incoming name, the prefix already built cannot define it. *)
Definition ordered es := match es with
  | [] => True
  | e::rest => In n (plain_uses e) -> ~ In n (flat_map einst_defs rest) end.

Lemma flight_read reads i p j q e : try_fuse_flight reads i p j q = Some e ->
  In n (pinst_defs p ++ pinst_defs q) -> In n (einst_defs e) \/
    (In n (pinst_defs p) /\ In n (pinst_uses q)).
Proof.
  unfold try_fuse_flight. intro E. repeat match type of E with
  | (if ?x && ?y then _ else _) = _ => destruct (x && y) eqn:Guard
  | (match ?v with _ => _ end) = _ => destruct v
  end; try discriminate. injection E as <-. intros [Eq|More]; [|now left].
  cbn in Eq. subst d. repeat rewrite andb_true_iff in Guard. destruct Guard as [[[Addr _] _] _].
  destruct (access_place a) as [[x| |]|] eqn:Place; try discriminate. apply name_eqb_true in Addr. subst x.
  right. split; [now left|]. change (In n (access_uses a)).
  destruct a; cbn [access_place] in Place; subst; cbn [access_uses]; try apply in_or_app; cbn; auto.
Qed.

Lemma scan_order reads pis idx acc jump :
  let last := In n (pjump_uses jump) in let es := build_einsts_rev reads idx pis acc in
  ordered acc -> total n pinst_uses pis + cost n (pjump_uses jump) <= 1 ->
  (early pis last /\ ~ In n (flat_map einst_defs acc) \/ total n pinst_uses pis + cost n (pjump_uses jump) = 0) ->
  ordered es /\ (last -> ~ In n (flat_map einst_defs es)) /\
  (In n (flat_map pinst_defs pis) \/ In n (flat_map einst_defs acc) -> In n (flat_map einst_defs es)).
Proof.
  intros last. remember (length pis) as fuel. assert (Bound : (length pis <= fuel)%nat) by lia. clear Heqfuel.
  revert pis idx acc Bound. induction fuel as [|fuel IH]; intros [|p ps] idx acc Bound es Ord Size State;
    cbn [length] in Bound; try lia.
  1,2: split; [exact Ord|]; split; [intro Use; destruct State as [[_ Miss]|Zero]; [exact Miss|];
    cbn [total] in Zero; rewrite (cost_use _ _ Use) in Zero; lia|intros [[]|Here]; exact Here].
  assert (Next : ordered (EPlain idx p::acc) /\ total n pinst_uses ps + cost n (pjump_uses jump) <= 1 /\
    (early ps last /\ ~ In n (flat_map einst_defs (EPlain idx p::acc)) \/ total n pinst_uses ps + cost n (pjump_uses jump) = 0)).
  { cbn [total early] in State,Size. pose proof (total_nonnegative n pinst_uses ps).
    pose proof (cost_nonnegative n (pjump_uses jump)). pose proof (cost_nonnegative n (pinst_uses p)).
    split; [intro Use; change (In n (pinst_uses p)) in Use; rewrite (cost_use _ _ Use) in State; intuition lia|].
    split; [lia|]. cbn [flat_map einst_defs]. rewrite in_app_iff.
    destruct State as [[[Read|[Tail Old]] Miss]|Zero]; [rewrite (cost_use _ _ Read) in Size| |]; intuition lia. }
  destruct Next as (Order & Small & Rest).
  pose proof (IH ps (idx+1) _ ltac:(lia) Order Small Rest) as (A & B & C).
  cbn [flat_map einst_defs] in C. rewrite in_app_iff in C. cbn [flat_map]. rewrite in_app_iff.
  destruct ps as [|q qs]; [split; [exact A|split; [exact B|tauto]]|].
  unfold es. cbn [build_einsts_rev]. destruct (try_fuse_flight _ _ _ _ _) as [e|] eqn:E.
  2: split; [exact A|split; [exact B|tauto]].
  destruct (flight_cost n _ _ _ _ _ _ E) as (Nil & _).
  cbn [total early] in State,Size,Rest,Small. pose proof (total_nonnegative n pinst_uses qs).
  pose proof (cost_nonnegative n (pjump_uses jump)). pose proof (cost_nonnegative n (pinst_uses q)).
  assert (Survives : In n (pinst_defs p ++ pinst_defs q) -> In n (einst_defs e)).
  { intro Def. destruct (flight_read _ _ _ _ _ _ E Def) as [D|[D Read]]; [exact D|].
    rewrite (cost_use _ _ Read) in Rest. cbn [flat_map einst_defs] in Rest. rewrite in_app_iff in Rest. intuition lia. }
  assert (Step : early qs last /\ ~ In n (flat_map einst_defs (e::acc)) \/ total n pinst_uses qs + cost n (pjump_uses jump) = 0).
  { destruct Rest as [[[Read|[Tail Old]] Miss]|Zero]; [rewrite (cost_use _ _ Read) in Small; right; lia| |right; lia].
    left. split; [exact Tail|]. cbn [flat_map einst_defs] in Miss |- *. rewrite in_app_iff in Miss |- *.
    unfold try_fuse_flight in E. repeat match type of E with
    | (if ?x then _ else _) = _ => destruct x
    | (match ?v with _ => _ end) = _ => destruct v
    end; try discriminate. injection E as <-. intros [Bad|Bad]; [exact (Old Bad)|tauto]. }
  destruct (IH qs (idx+2) (e::acc) ltac:(cbn in Bound; lia) ltac:(intro Use; rewrite Nil in Use; contradiction)
    ltac:(lia) Step) as (F & G & Kept). split; [exact F|]. split; [exact G|].
  cbn [flat_map] in Kept |- *. rewrite in_app_iff in Survives,Kept |- *. tauto.
Qed.

Definition charge pb := total n pinst_uses (pb_insts pb) + cost n (pjump_uses (pb_jump pb)).
Definition incoming pb := early (pb_insts pb) (In n (pjump_uses (pb_jump pb))) \/
  exists d k ps pred, In (Phi d k ps) (pb_phis pb) /\ lookup pred ps = Some (Tmp n).

Lemma block_order reads pb : charge pb <= 1 ->
  (early (pb_insts pb) (In n (pjump_uses (pb_jump pb))) \/ charge pb = 0) ->
  In n (before_defs pb) -> In n (after_defs (build_eblock reads pb)).
Proof.
  intros Size Case D.
  destruct (scan_order reads (pb_insts pb) 0 [] (pb_jump pb) I Size
    ltac:(destruct Case as [A|Z]; [left; split; [exact A|auto]|now right])) as (Ord & Jump & Def).
  specialize (Def (or_introl D)). pose proof (LocatedBranch.branch_choice reads pb) as Shape.
  unfold after_defs. apply in_flat_map. setoid_rewrite in_rev at 1.
  apply in_flat_map in Def. destruct Shape.
  - destruct Def as (e & I & E). exists e. now split.
  - destruct Def as (e & [<-|I] & E); [|now exists e]. destruct E as [<-|[]].
    exfalso. apply (Jump (or_introl eq_refl)). now left.
  - destruct Def as (e & [<-|[<-|I]] & E); [| |now exists e].
    + destruct E as [<-|[]]. exfalso. apply (Jump (or_introl eq_refl)). now left.
    + destruct E as [Eq|[]]. cbn in Eq. subst x. exfalso. apply (Ord (or_introl eq_refl)). now left.
Qed.

(** A phi reads its source before the first instruction. We count
    that read separately because the instruction list omits phis. *)
Lemma block_reads pb m :
  let diff := name_reads n (plan_read_counts_acc [pb] m) - name_reads n m in
  0 <= charge pb /\ charge pb <= diff /\ (incoming pb -> 1 <= diff /\
    (early (pb_insts pb) (In n (pjump_uses (pb_jump pb))) \/ charge pb < diff)).
Proof.
  cbn [plan_read_counts_acc]. unfold charge.
  pose proof (phi_count n (pb_phis pb) m).
  pose proof (inst_count n (pb_insts pb) (count_phis_reads (pb_phis pb) m)).
  pose proof (bumps n (pjump_uses (pb_jump pb)) (count_pinsts_reads (pb_insts pb) (count_phis_reads (pb_phis pb) m))).
  pose proof (total_nonnegative n pinst_uses (pb_insts pb)). pose proof (cost_nonnegative n (pjump_uses (pb_jump pb))).
  split; [lia|]. split; [lia|]. intros [Use|(d & k & ps & pred & I & Get)].
  - split; [|now left]. assert (1 <= total n pinst_uses (pb_insts pb) + cost n (pjump_uses (pb_jump pb))).
    { clear - Use H3. induction (pb_insts pb) as [|i xs IH].
      - cbn [early] in Use. rewrite (cost_use _ _ Use). cbn [total]. lia.
      - cbn [total]. destruct Use as [Read|[Next _]].
        + rewrite (cost_use _ _ Read). pose proof (total_nonnegative n pinst_uses xs). lia.
        + specialize (IH Next). pose proof (cost_nonnegative n (pinst_uses i)). lia. } lia.
  - assert (name_reads n m < name_reads n (count_phis_reads (pb_phis pb) m)).
    { clear - I Get. revert m. induction (pb_phis pb) as [|[a t xs] rest IH]; intros m; [contradiction|].
      cbn [count_phis_reads]. destruct I as [Eq|Tail].
      - injection Eq as <- <- <-. apply Z.lt_le_trans with (name_reads n (count_phi_pairs xs m)); [|apply phi_count].
        clear IH. revert m. induction xs as [|[p v] xs IH]; intro m; [discriminate|].
        cbn [count_phi_pairs lookup] in *. destruct (name_eqb pred p).
        + injection Get as ->. pose proof (phi_count n [Phi a t xs] (bump_name_count m n)) as More.
          cbn [count_phis_reads] in More. rewrite bump in More at 1. rewrite (cost_use n [n]) in More by now left. lia.
        + specialize (IH Get). destruct v as [x| |]; try apply IH. specialize (IH (bump_name_count m x)).
          rewrite bump in IH at 1. pose proof (cost_nonnegative n [x]). lia.
      - specialize (IH Tail (count_phi_pairs xs m)). pose proof (phi_count n [Phi a t xs] m) as More.
        cbn [count_phis_reads] in More. lia. }
    split; [lia|right; lia].
Qed.

Lemma unique_read bs m :
  let diff := name_reads n (plan_read_counts_acc bs m) - name_reads n m in
  0 <= diff /\ (forall b, In b bs -> charge b <= diff) /\
  ((exists b, In b bs /\ incoming b) -> 1 <= diff /\ (diff <= 1 -> forall b, In b bs ->
    early (pb_insts b) (In n (pjump_uses (pb_jump b))) \/ charge b = 0)).
Proof.
  revert m. induction bs as [|a bs IH]; intro m; [split; [cbn; lia|split; [intros b []|intros [b [[] _]]]]|].
  specialize (IH (plan_read_counts_acc [a] m)). destruct IH as (Pos & Bound & More).
  destruct (block_reads a m) as (Nonneg & Cost & Read).
  change (plan_read_counts_acc (a::bs) m) with (plan_read_counts_acc bs (plan_read_counts_acc [a] m)).
  cbv zeta. split; [lia|]. split; [intros b [<-|B]; [lia|specialize (Bound b B); lia]|].
  intros (b & [<-|B] & Use).
  - destruct (Read Use) as [One Early]. split; [lia|]. intros Small x [<-|X]; [intuition lia|].
    specialize (Bound x X). pose proof (proj1 (block_reads x m)). right. lia.
  - destruct (More (ex_intro _ b (conj B Use))) as [One Early]. split; [lia|].
    intros Small x [<-|X]; [right; lia|apply Early; [lia|exact X]].
Qed.

Lemma plan_order pl : (exists b, In b (pl_blocks pl) /\ incoming b) ->
  In n (flat_map before_defs (pl_blocks pl)) -> In n (flat_map after_defs (allocated_blocks pl)).
Proof.
  intros Use D. rewrite allocated_blocks_map. set (reads := plan_read_counts_acc (pl_blocks pl) nm_empty).
  destruct (proj2 (plan_bound n reads (pl_blocks pl) nm_empty) D) as [Kept|[Once _]]; [exact Kept|].
  destruct (unique_read (pl_blocks pl) nm_empty) as (_ & Size & More).
  change (name_reads n nm_empty) with 0 in Size,More. fold reads in Size,More.
  apply in_flat_map in D as (b & B & Def). apply in_flat_map. exists (build_eblock reads b).
  split; [now apply in_map|]. apply block_order; [specialize (Size b B); lia|apply (proj2 (More Use)); [lia|exact B]|exact Def].
Qed.

Lemma abi_early sy payload reads fis pis j r ret :
  (forall fi, In fi fis -> LocatedAbi.covered_fused reads fi) ->
  all_some (lower_inst sy payload reads) fis = Some pis -> FD fis (In n (jump_uses j)) n ->
  (In n (jump_uses j) \/ In n (flat_map finst_uses fis)) /\ early pis (In n (pjump_uses (lower_jump r ret j))).
Proof.
  revert pis. induction fis as [|fi fis IH]; intros pis Good Run Demand; cbn [all_some] in Run.
  - injection Run as <-. split; [now left|exact (proj2 (LocatedBranch.lowered_jump r ret j) n Demand)].
  - destruct (lower_inst _ _ _ _) as [p|] eqn:Step in Run; [|discriminate].
    destruct (all_some _ _) as [ps|] eqn:Tail in Run; [|discriminate]. injection Run as <-.
    pose proof (LocatedAbi.lower_covered _ _ _ _ _ (Good fi (or_introl eq_refl)) Step) as Choice.
    cbn [flat_map]. rewrite in_app_iff. destruct Demand as [Read|[Next Old]].
    + split; [tauto|]. left. destruct Choice as [(_ & _ & Use)|(_ & Nil & _)]; [now apply Use|rewrite Nil in Read; contradiction].
    + destruct (IH ps ltac:(intros i I; apply Good; now right) Tail Next) as [Use Early].
      split; [tauto|]. right. split; [exact Early|]. destruct Choice as [[Eq _]|[-> _]]; [now rewrite <- Eq|auto].
Qed.
End Incoming.

(** ## From the located machine to the read count *)

(** The preparation lemmas accept any register assignment. We give
    the pointer a test home to trace its reads through preparation,
    before we know whether it has a home in the real plan. *)
Section Source.
Context (md : module) (f : func) (pl : plan) (rc : rctx)
  (V : valid md = Some true) (Plain : plain_module md) (Reads : no_dropped_reads md)
  (M : In (IFunc f) md) (L : lower_function (module_symbols md) f = Some pl)
  (C : allocated_context (module_symbols md) f pl = Some rc).

Lemma pointer_demand fs b fis n : In (n,P) (function_temps f) -> In b (fn_blocks f) ->
  fused_blocks (fn_params f) (fn_blocks f) = Some fs -> fuses f b fis ->
  demand (b_insts b) (In n (jump_uses (b_jump b))) n -> FD fis (In n (jump_uses (b_jump b))) n.
Proof.
  intros N B Fuse Run Use.
  set (test := mkPlan (pl_name pl) (pl_linkage pl) (pl_ret pl) (pl_sig pl) (pl_frame pl) (pl_return pl)
    (pl_incoming pl) (pl_payload pl) [mkPBlock n [Phi n P []] [] (PJump (b_jump b))]
    (pl_object pl) (pl_nlocals pl) (pl_sites pl)).
  assert (K : keep f test n).
  { unfold keep,has_home. apply andb_true_iff. split.
    - apply existsb_exists. exists n. split; [apply in_or_app; right|apply term_eqb_refl].
      rewrite allocated_blocks_map. cbn [test pl_blocks map flat_map]. rewrite (proj2 (selected_header _ _)). now left.
    - destruct (lookup n _) as [t|] eqn:Look; [|reflexivity].
      apply lookup_some_in in Look as (q & Eq & Look). apply name_eqb_true in Eq. subst q.
      rewrite (LocatedCuts.unique_class _ _ _ _ (valid_function_temps _ _ V M) Look N). reflexivity. }
  pose proof (probe_home _ _ rc _ K) as Home.
  destruct (fuse_demand _ _ _ (In n (jump_uses (b_jump b))) _ _ _ _ Home
    (LocatedFuse.prepared_suitable _ _ _ _ _ V Plain M B) Run) as (code & -> & Follow).
  apply (entry_demand _ _ _ _ Follow). assert (Sub := incl_refl (b_insts b)).
  revert Sub Use. generalize (b_insts b) at 1 3 4. intros xs. induction xs as [|i xs IH]; [auto|].
  intros Sub Use. assert (Here : In i (b_insts b)) by (apply Sub; now left).
  specialize (IH ltac:(intros j I; apply Sub; now right)).
  rewrite Amd64ProofPrefix.prepared_cons. destruct (Amd64ProofPrefix.location i) eqn:Loc.
  - destruct i; try discriminate; destruct Use as [[]|[Next _]]; now apply IH.
  - destruct Use as [Read|[Next Old]].
    + left. exact (LocatedPrepare.prepared_reads _ _ _ _ _ _ _ _ V M (validated_inst _ _ _ _ V M B Here)
        (Reads _ _ _ _ _ _ M L C Fuse B Here) Home Read).
    + right. split; [now apply IH|]. unfold outputs_of. now rewrite Amd64EmitExpand.prepared_definitions.
Qed.

Lemma incoming_pointer b n : In (n,P) (function_temps f) -> In b (fn_blocks f) ->
  (demand (b_insts b) (In n (jump_uses (b_jump b))) n \/
    exists d k ps pred, In (Phi d k ps) (b_phis b) /\ lookup pred ps = Some (Tmp n)) ->
  In n (materialized f (allocated_blocks pl)).
Proof.
  intros N B Use. apply (read_materialized _ _ _ _ _ _ Plain Reads M L C N eq_refl).
  intros fs payload Fuse All. destruct (LocatedSlots.fused_member _ _ _ Fuse B) as (fis & Run & Here).
  destruct (all_some_in _ _ _ _ All Here) as (pb & Lower & Block).
  unfold lower_block in Lower. cbn [fb_insts] in Lower.
  destruct (all_some _ _) as [pis|] eqn:Steps in Lower; [|discriminate]. injection Lower as <-.
  split; [apply in_flat_map; eexists; split; [exact Here|]|apply plan_order; eexists; split; [exact Block|]].
  - unfold fused_reads. rewrite !in_app_iff. destruct Use as [Body|(d & k & ps & pred & I & Get)].
    + destruct (abi_early n _ _ _ _ _ _ (fn_ret f) (pl_return pl) (fused_plain _ _ _ _ _ Plain Reads M L C Fuse _ Here)
        Steps (pointer_demand _ _ _ _ N B Fuse Run Body)) as [[Jump|Inst] _]; [now left|right; now right].
    + right. left. apply in_flat_map. exists (Phi d k ps). split; [exact I|].
      apply lookup_some_in in Get as (p & _ & Pair). apply in_flat_map. exists (Tmp n).
      split; [exact (in_map snd _ _ Pair)|now left].
  - destruct Use as [Body|Phi]; [left|now right].
    exact (proj2 (abi_early n _ _ _ _ _ _ (fn_ret f) (pl_return pl) (fused_plain _ _ _ _ _ Plain Reads M L C Fuse _ Here)
      Steps (pointer_demand _ _ _ _ N B Fuse Run Body))).
Qed.

(** The backward walk stops at the first block boundary. Inside a
    block a fused pair can still need a ghost, so the second case
    keeps the remaining instructions until the walk reaches the header. *)
Lemma pointer_path pt n : needed f pt n -> In (n,P) (function_temps f) ->
  In n (materialized f (allocated_blocks pl)) \/ match pt with
    | Exec _ xs j => demand xs (In n (jump_uses j)) n
    | _ => False end.
Proof.
  intro Need. induction Need as [pt n Use|l pred b d k ps n Find Ph Get| |D pt dst ds n Ready Path Need IH Old]; intro N.
  - right. destruct pt as [| |l [|i xs] j]; try contradiction; [exact Use|now left].
  - left. apply (incoming_pointer b n N (proj1 (find_block_in _ _ _ Find))). right. now exists d,k,ps,pred.
  - left. apply in_or_app. left. unfold body_params in *. destruct (variadic_func f) eqn:Va.
    + rewrite map_app. apply in_or_app. right. now left.
    + unfold function_temps,body_params in N. rewrite Va in N. discriminate (Amd64AllocatedClasses.validated_name _ _ _ _ V M N).
  - destruct (IH N) as [Kept|Next]; [now left|]. destruct Path; try contradiction.
    + left. apply (incoming_pointer b n N (proj1 (find_block_in _ _ _ H))). now left.
    + right. right. now split.
Qed.

Theorem enter_pointer l pred n : needed f (Enter l pred) n -> In (n,P) (function_temps f) ->
  In n (materialized f (allocated_blocks pl)).
Proof. intros Need N. destruct (pointer_path _ _ Need N); tauto. Qed.

Theorem block_pointer b n : In b (fn_blocks f) ->
  needed f (Exec (b_label b) (b_insts b) (b_jump b)) n -> In (n,P) (function_temps f) ->
  In n (materialized f (allocated_blocks pl)).
Proof.
  intros B Need N. destruct (pointer_path _ _ Need N) as [Kept|Body]; [exact Kept|].
  apply (incoming_pointer b n N B). now left.
Qed.
End Source.
