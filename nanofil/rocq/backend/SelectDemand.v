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
Definition front (xs : list pinst) (last : Prop) := match xs with
  | [] => last | p::_ => In n (pinst_uses p) end.

(** Only adjacent instructions can fuse. A call therefore starts a
    fresh interval even if it defines the first name read on return. *)
Fixpoint early (xs : list pinst) (last : Prop) := match xs with
  | [] => last
  | p::ps => In n (pinst_uses p) \/ (early ps last /\
      (front ps last -> pinst_call p = RCallNone -> ~ In n (pinst_defs p))) end.

Definition clear_head es := match es with
  | EPlain _ p::_ => pinst_call p = RCallNone -> ~ In n (pinst_defs p)
  | _ => True end.

(** The emitter builds its list backwards. If a comparison reads
    the incoming name, the preceding operation cannot hide its definition. *)
Definition ordered es := match es with
  | [] => True
  | e::rest => In n (plain_uses e) -> clear_head rest end.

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
  (early pis last /\ (front pis last -> clear_head acc) \/ total n pinst_uses pis + cost n (pjump_uses jump) = 0) ->
  ordered es /\ (last -> clear_head es) /\
  (In n (flat_map pinst_defs pis) \/ In n (flat_map einst_defs acc) -> In n (flat_map einst_defs es)).
Proof.
  intros last. remember (length pis) as fuel. assert (Bound : (length pis <= fuel)%nat) by lia. clear Heqfuel.
  revert pis idx acc Bound. induction fuel as [|fuel IH]; intros [|p ps] idx acc Bound es Ord Size State;
    cbn [length] in Bound; try lia.
  1,2: split; [exact Ord|]; split; [intro Use; destruct State as [[_ Miss]|Zero]; [exact (Miss Use)|];
    cbn [total] in Zero; rewrite (cost_use _ _ Use) in Zero; lia|intros [[]|Here]; exact Here].
  assert (Next : ordered (EPlain idx p::acc) /\ total n pinst_uses ps + cost n (pjump_uses jump) <= 1 /\
    (early ps last /\ (front ps last -> clear_head (EPlain idx p::acc)) \/ total n pinst_uses ps + cost n (pjump_uses jump) = 0)).
  { cbn [total early] in State,Size. pose proof (total_nonnegative n pinst_uses ps).
    pose proof (cost_nonnegative n (pjump_uses jump)). pose proof (cost_nonnegative n (pinst_uses p)).
    split; [intro Use; cbn [plain_uses] in Use; destruct State as [[_ Miss]|Zero]; [exact (Miss Use)|rewrite (cost_use _ _ Use) in Zero; lia]|].
    split; [lia|]. cbn [clear_head].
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
    rewrite (cost_use _ _ Read) in Rest. destruct Rest as [[_ Miss]|Zero]; [|lia]. exfalso. apply (Miss Read); [|exact D].
    unfold try_fuse_flight in E. repeat match type of E with
    | (match ?v with _ => _ end) = _ => destruct v
    end; try discriminate; reflexivity. }
  assert (Step : early qs last /\ (front qs last -> clear_head (e::acc)) \/ total n pinst_uses qs + cost n (pjump_uses jump) = 0).
  { destruct Rest as [[[Read|[Tail Old]] Miss]|Zero]; [rewrite (cost_use _ _ Read) in Small; right; lia| |right; lia].
    left. split; [exact Tail|].
    unfold try_fuse_flight in E. repeat match type of E with
    | (if ?x then _ else _) = _ => destruct x
    | (match ?v with _ => _ end) = _ => destruct v
    end; try discriminate. injection E as <-. intro. exact I. }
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
    ltac:(destruct Case as [A|Z]; [left; split; [exact A|intro; exact I]|now right])) as (Ord & Jump & Def).
  specialize (Def (or_introl D)). pose proof (LocatedBranch.branch_choice reads pb) as Shape.
  unfold after_defs. apply in_flat_map. setoid_rewrite in_rev at 1.
  apply in_flat_map in Def. destruct Shape.
  - destruct Def as (e & I & E). exists e. now split.
  - destruct Def as (e & [<-|I] & E); [|now exists e]. destruct E as [<-|[]].
    exfalso. apply (Jump (or_introl eq_refl) eq_refl). now left.
  - destruct Def as (e & [<-|[<-|I]] & E); [| |now exists e].
    + destruct E as [<-|[]]. exfalso. apply (Jump (or_introl eq_refl) eq_refl). now left.
    + destruct E as [Eq|[]]. cbn in Eq. subst x. exfalso. apply (Ord (or_introl eq_refl)); [|now left].
      destruct h,o; try discriminate; reflexivity.
Qed.

Lemma early_cost pis ns : early pis (In n ns) -> 1 <= total n pinst_uses pis + cost n ns.
Proof.
  pose proof (cost_nonnegative n ns). induction pis as [|i xs IH]; intro Use.
  - cbn [early] in Use. rewrite (cost_use _ _ Use). cbn [total]. lia.
  - cbn [total]. destruct Use as [Read|[Next _]].
    + rewrite (cost_use _ _ Read). pose proof (total_nonnegative n pinst_uses xs). lia.
    + specialize (IH Next). pose proof (cost_nonnegative n (pinst_uses i)). lia.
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
  - split; [pose proof (early_cost _ _ Use); lia|now left].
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

Lemma plan_order pl : (exists b, In b (pl_blocks pl) /\ (charge b <= 1 -> incoming b)) ->
  In n (flat_map before_defs (pl_blocks pl)) -> In n (flat_map after_defs (allocated_blocks pl)).
Proof.
  intros (src & Here & Use) D. rewrite allocated_blocks_map. set (reads := plan_read_counts_acc (pl_blocks pl) nm_empty).
  destruct (proj2 (plan_bound n reads (pl_blocks pl) nm_empty) D) as [Kept|[Once _]]; [exact Kept|].
  destruct (unique_read (pl_blocks pl) nm_empty) as (_ & Size & More).
  change (name_reads n nm_empty) with 0 in Size,More. fold reads in Size,More.
  specialize (More (ex_intro _ src (conj Here (Use ltac:(pose proof (Size src Here); lia))))).
  apply in_flat_map in D as (b & B & Def). apply in_flat_map. exists (build_eblock reads b).
  split; [now apply in_map|]. apply block_order; [specialize (Size b B); lia|apply (proj2 More); [lia|exact B]|exact Def].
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
      split; [tauto|]. right. split; [exact Early|]. intros _ _. destruct Choice as [[Eq _]|[-> _]]; [now rewrite <- Eq|auto].
Qed.
End Incoming.

(** A call can absorb a function check. The fused instruction still
    calls, and fusion starts the remaining instructions with that
    call at the head of the reverse accumulator. *)
Lemma call_boundary pm single pre i rest pr acc fis : inst_call i <> RCallNone ->
  Forall (LocatedFuse.suitable pm) (pre ++ i::rest) ->
  fused_insts single (pre ++ i::rest) pr acc = Some fis ->
  exists call before next, LocatedScan.helper (fused_event call) <> RCallNone /\
    fused_insts single rest next (call::before) = Some fis.
Proof.
  intros Call. remember (length pre) as fuel. assert (Bound : (length pre <= fuel)%nat) by lia. clear Heqfuel.
  revert pre pr acc Bound. induction fuel as [|fuel IH]; intros [|x pre] pr acc Bound Good Done;
    cbn [length] in Bound; try lia; cbn [app fused_insts] in Done;
    inversion Good as [|? ? First Tail]; subst;
    destruct (fused_step _ _ _ _) as [[fi take]|] eqn:Step in Done; try discriminate;
    destruct (LocatedFuse.step_group _ _ _ _ _ _ _ First Tail Step) as [Reflect|j tail d k Eq Def Proof Silent Read Reflect].
  1,3: exists fi,acc; eexists; split; [rewrite <- (LocatedFuse.same_helper _ _ _ Reflect); exact Call|exact Done].
  1,2: contradiction.
  - eapply (IH pre); [lia|exact Tail|exact Done].
  - destruct pre as [|y pre]; injection Eq as <- <-; cbn [snd] in Done.
    + exists fi,acc; eexists; split; [rewrite <- (LocatedFuse.same_helper _ _ _ Reflect); exact Call|exact Done].
    + inversion Tail; subst. eapply (IH pre); [cbn in Bound; lia|eassumption|exact Done].
Qed.

Lemma abi_resume n sy payload reads pre call fis pis j r ret :
  let ns := pjump_uses (lower_jump r ret j) in let all := pre ++ call::fis in
  LocatedScan.helper (fused_event call) <> RCallNone ->
  (forall fi, In fi all -> LocatedAbi.covered_fused reads fi) ->
  all_some (lower_inst sy payload reads) all = Some pis -> FD fis (In n (jump_uses j)) n ->
  (In n (jump_uses j) \/ In n (flat_map finst_uses all)) /\
  (total n pinst_uses pis + cost n ns <= 1 -> early n pis (In n ns) /\ ~ front n pis (In n ns)).
Proof.
  intro ns. revert pis. induction pre as [|x pre IH]; intros pis all Call Good Run Demand;
    unfold all in *; cbn [app all_some] in Run;
    destruct (lower_inst _ _ _ _) as [p|] eqn:Step in Run; try discriminate;
    destruct (all_some _ _) as [ps|] eqn:Tail in Run; try discriminate; injection Run as <-;
    cbn [app flat_map total front]; rewrite in_app_iff; pose proof (cost_nonnegative n (pinst_uses p)).
  - destruct (abi_early n sy payload reads fis ps j r ret ltac:(intros i I; apply Good; now right) Tail Demand) as [Use Next].
    split; [tauto|]. intro Small. fold ns in Next. pose proof (early_cost _ _ _ Next).
    split; [right; split; [exact Next|]|intro Read; rewrite (cost_use _ _ Read) in Small; lia].
    intros _ Silent. destruct (LocatedAbi.lower_covered _ _ _ _ _ (Good call (or_introl eq_refl)) Step) as [(_ & Eq & _)|(_ & _ & Eq)]; congruence.
  - destruct (IH ps Call ltac:(intros i I; apply Good; now right) Tail Demand) as [Use Next].
    split; [tauto|]. intro Small. destruct (Next ltac:(lia)) as [Early Miss]. pose proof (early_cost _ _ _ Early).
    split; [right; split; [exact Early|tauto]|intro Read; rewrite (cost_use _ _ Read) in Small; lia].
Qed.

(** ## From the located machine to the read count *)

(** We need to know where the program reads a pointer before we
    can show that the compiler saves it. We first imagine that the
    pointer lives in RBX. Changing the register cannot change which
    instructions read the pointer. *)
Section Source.
Context (md : module) (f : func) (pl : plan) (rc : rctx)
  (V : valid md = Some true) (Plain : plain_module md) (Reads : no_dropped_reads md)
  (M : In (IFunc f) md) (L : lower_function (module_symbols md) f = Some pl)
  (C : allocated_context (module_symbols md) f pl = Some rc).

Lemma suffix_demand fs b fis n xs single pr acc : In (n,P) (function_temps f) -> In b (fn_blocks f) ->
  fused_blocks (fn_params f) (fn_blocks f) = Some fs -> incl xs (b_insts b) ->
  fused_insts single (prepared_insts xs) pr acc = Some fis ->
  demand xs (In n (jump_uses (b_jump b))) n -> exists code, fis = rev acc ++ code /\ FD code (In n (jump_uses (b_jump b))) n.
Proof.
  intros N B Fuse Sub Run Use.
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
  assert (Good : Forall (LocatedFuse.suitable (allocated_placement f test (probe rc n))) (prepared_insts xs)).
  { pose proof (LocatedFuse.prepared_suitable _ _ test (probe rc n) _ V Plain M B) as All.
    rewrite Forall_forall in *. intros x X. apply All. apply in_flat_map in X as (i & I & J).
    apply in_flat_map. exists i. split; [now apply Sub|exact J]. }
  destruct (fuse_demand _ _ _ (In n (jump_uses (b_jump b))) _ _ _ _ Home Good Run) as (code & Eq & Follow).
  exists code. split; [exact Eq|]. apply (entry_demand _ _ _ _ Follow). clear Good Run Follow.
  revert Sub Use. induction xs as [|i xs IH]; [auto|].
  intros Sub Use. assert (Here : In i (b_insts b)) by (apply Sub; now left).
  specialize (IH ltac:(intros j I; apply Sub; now right)).
  rewrite Amd64ProofPrefix.prepared_cons. destruct (Amd64ProofPrefix.location i) eqn:Loc.
  - destruct i; try discriminate; destruct Use as [[]|[Next _]]; now apply IH.
  - destruct Use as [Read|[Next Old]].
    + left. exact (LocatedPrepare.prepared_reads _ _ _ _ _ _ _ _ V M (validated_inst _ _ _ _ V M B Here)
        (Reads _ _ _ _ _ _ M L C Fuse B Here) Home Read).
    + right. split; [now apply IH|]. unfold outputs_of. now rewrite Amd64EmitExpand.prepared_definitions.
Qed.

Lemma pointer_demand fs b fis n : In (n,P) (function_temps f) -> In b (fn_blocks f) ->
  fused_blocks (fn_params f) (fn_blocks f) = Some fs -> fuses f b fis ->
  demand (b_insts b) (In n (jump_uses (b_jump b))) n -> FD fis (In n (jump_uses (b_jump b))) n.
Proof.
  intros N B Fuse Run Use. destruct (suffix_demand _ _ _ _ _ _ _ [] N B Fuse (incl_refl _) Run Use) as (code & -> & Next).
  exact Next.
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
  - intro Size. destruct Use as [Body|Phi]; [left|now right].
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

(** A suspended frame resumes after the call. Its first read may use
    the result of that very call, which the caller has not received
    yet. The result still has a home because no fusion crosses a call. *)
Theorem resume_pointer b pre i rest n : In b (fn_blocks f) -> b_insts b = pre ++ i::rest ->
  (match i with Call _ _ _ | RawCall _ _ _ => True | _ => False end) ->
  needed f (Exec (b_label b) rest (b_jump b)) n -> In (n,P) (function_temps f) ->
  In n (materialized f (allocated_blocks pl)).
Proof.
  intros B Eq Call Need N. destruct (pointer_path _ _ Need N) as [Kept|Body]; [exact Kept|].
  apply (read_materialized _ _ _ _ _ _ Plain Reads M L C N eq_refl).
  intros fs payload Fuse All. destruct (LocatedSlots.fused_member _ _ _ Fuse B) as (fis & Run & Here).
  pose proof (LocatedFuse.prepared_suitable _ _ pl rc _ V Plain M B) as Good.
  assert (Split : prepared_insts (b_insts b) = prepared_insts pre ++ i::prepared_insts rest).
  { rewrite Eq. unfold prepared_insts. rewrite flat_map_app. destruct i; try contradiction; reflexivity. }
  unfold fuses in Run. rewrite Split in Good,Run.
  destruct (call_boundary _ _ _ i _ _ _ _ ltac:(destruct i; try contradiction; discriminate) Good Run)
    as (call & before & next & Barrier & Tail).
  assert (Sub : incl rest (b_insts b)) by (rewrite Eq; intros j J; apply in_or_app; right; now right).
  destruct (suffix_demand _ _ _ _ _ _ _ _ N B Fuse Sub Tail Body) as (code & Parts & Read).
  cbn [rev] in Parts. rewrite <- app_assoc in Parts. subst fis.
  destruct (all_some_in _ _ _ _ All Here) as (pb & Lower & Block).
  unfold lower_block in Lower. cbn [fb_insts] in Lower.
  destruct (all_some _ _) as [pis|] eqn:Steps in Lower; [|discriminate]. injection Lower as <-.
  destruct (abi_resume n _ _ _ (rev before) call code pis (b_jump b) (fn_ret f) (pl_return pl) Barrier
    (fused_plain _ _ _ _ _ Plain Reads M L C Fuse _ Here) Steps Read) as [Use Early].
  split.
  - apply in_flat_map. eexists. split; [exact Here|]. unfold fused_reads. rewrite !in_app_iff.
    destruct Use; [now left|right; now right].
  - apply plan_order. eexists. split; [exact Block|]. intro Size. left. exact (proj1 (Early Size)).
Qed.
End Source.
