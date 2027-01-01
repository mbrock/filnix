(** A heap allocation must leave room for locals that the program has
    yet to allocate. We show that both an ordinary allocation and a
    snapshot of variadic arguments leave that space free. Each suspended
    [[frame]] keeps the objects it has already allocated. *)
From Stdlib Require Import List ZArith Lia Bool.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Semantics Machine Identity.
From Backend Require Import Abi Located LocatedAllocation Gimso SelectDriver SelectLiveness SelectRuntime
  SelectLocalSpace SelectLocalState SelectRetained SelectRep SelectLifetime SelectBank.
Import ListNotations.
Local Open Scope Z_scope.

Lemma older_names w md ge c l : validated md -> plain_module md -> no_dropped_reads md ->
  program_environment md ge -> ready w md c -> reached md ge c l ->
  Forall (fun p => named (lf_fn (fst p)) (lf_locals (fst p))) (lc_callers l).
Proof.
  intros V Plain Reads Env Ready Path.
  destruct (reached_live _ _ _ _ _ V Plain Reads Env Ready Path)
    as (d & Link & _ & fuel & init & first & (fr & st & Frame & _ & -> & _) & Run).
  assert (Start : stack_ok (mkConfig fr [] (call_memory c) fuel)).
  { unfold call_frame in Frame. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks _); [discriminate|].
    injection Frame as <-. split; [apply bindings_start|constructor]. }
  destruct (names_run _ _ _ Run Start) as [_ Names].
  destruct Link as [f e st' ls why pt cs ds m ticks D Member Stack].
  pose proof (LocatedLive.callers_match _ _ _ _ _ Stack) as Match.
  cbn [c_callers lc_callers] in Names |- *. clear -Match Names.
  induction Match as [|a b cs ds [[F [L _]] _] More IH]; constructor.
  - inversion Names; subst. rewrite <- F,<- L. unfold bindings_ok in *; tauto.
  - apply IH. now inversion Names.
Qed.

Definition local_rows w m (ls : list (name * option oid)) := forall b, In (Some b) (map snd ls) ->
  forall r, object_region b (m_regions m) = Some r -> r_life r = Live ->
  fst (local_space w) <= addr b < snd (local_space w) /\
  exists e, addr b <= e <= snd (local_space w) /\ r = mkRegion b e Stack Live.

Lemma waiting_rows w md K m ro v cs outer s links ls :
  SelectRep.chain md outer cs s v links -> waiting_all w md K m ro v cs ls ->
  Forall (fun p => named (lf_fn (fst p)) (lf_locals (fst p))) cs ->
  local_rows w m (flat_map (fun p => lf_locals (fst p)) cs).
Proof.
  intros Chain. revert ls. induction Chain as [v|lf pd cs parent before u pc v links pl rc sy f Chain IH Plan Context];
    intros ls Waiting Names b Member r Found Life; [contradiction|].
  destruct ls as [|link tail]; [contradiction|]. destruct Waiting as [(_ & _ & Cases) More].
  inversion Names as [|? ? Named Others]; subst. cbn [flat_map fst] in Member. rewrite map_app,in_app_iff in Member.
  destruct Member as [Here|There]; [|exact (IH tail More Others b There r Found Life)].
  apply in_map_iff in Here as ([x value] & Eq & At). cbn in Eq. subst value.
  destruct (Named x _ At) as (n & Decl & Read). cbn [fst] in Cases,Decl,Read.
  destruct (Cases ltac:(intro Nil; rewrite Nil in Decl; contradiction)) as (_ & _ & _ & Low & High & Layout).
  destruct (Layout pl rc Plan Context x n Decl) as [Test Case].
  destruct (existsb _ _) in Case; [destruct Case; congruence|].
  destruct Case as (base & obj & root & Read' & Installed & _).
  rewrite Read in Read'. injection Read' as <-. destruct Installed as (Span & End & _ & Row & _).
  rewrite Row in Found. injection Found as <-. cbn [fst snd] in Span,End.
  unfold used_end in Span,End. pose proof (budget_nonnegative (remaining (lf_at lf))).
  split; [lia|]. exists (addr b+n). split; [|reflexivity].
  unfold SelectLocalInit.layout_ok in Test. destruct (SelectLocalInit.storage _ _) as [[o p]|]; [|discriminate].
  repeat rewrite andb_true_iff in Test. assert (Nonneg : (0 <=? n) = true) by tauto. apply Z.leb_le in Nonneg. lia.
Qed.

Lemma clear_rows w u m ls lo hi n : stable w -> represents_memory w u m ->
  local_rows w m ls -> reserved lo hi n m ls -> exists t, represents_memory w u t /\ room (lo,hi) t n.
Proof.
  intros Stable. revert m. induction ls as [|[x opt] ls IH]; intros m Rep Rows (P & A & B & D & Clear).
  - exists m. split; [assumption|]. repeat split; try assumption.
    intros a Range i r Found Life. destruct (Clear a Range i r Found Life); [contradiction|assumption].
  - assert (Skip : (forall i r, opt = Some i -> object_region i (m_regions m) = Some r -> r_life r = Live -> False) ->
        exists t, represents_memory w u t /\ room (lo,hi) t n).
    { intro Dead. apply (IH m Rep); [intros i I; apply Rows; now right|].
      repeat split; try assumption. intros a Range i r Found Life.
      destruct (Clear a Range i r Found Life) as [[Hit|Tail]|Away]; [elim (Dead i r Hit Found Life)|now left|now right]. }
    destruct opt as [b|]; [|apply Skip; discriminate].
    destruct (object_region b (m_regions m)) as [r|] eqn:At; [|apply Skip; intros i o [= <-]; congruence].
    destruct (r_life r) eqn:Life.
    2: { apply Skip. intros i o [= <-]. congruence. }
    destruct (Rows b (or_introl eq_refl) r At Life) as ([Low High] & e & [Start End] & ->).
    set (dead := mkRegion b (addr b) Stack Freed). set (rs := dead :: remove_region b (m_regions m)).
    assert (Repl : replace_region b dead (m_regions m) = Some rs) by (unfold replace_region; now rewrite At).
    set (next := mkMem (m_bytes m) rs (m_aux m) (atomic_address m)).
    assert (Back : forall i o, object_region i (m_regions next) = Some o -> r_life o = Live ->
        i <> b /\ object_region i (m_regions m) = Some o).
    { intros i o F L. cbn [next m_regions] in F. rewrite (object_region_replace _ _ _ _ i Repl eq_refl) in F.
      destruct (oid_eqb i b) eqn:E; [injection F as <-; discriminate|now apply oid_eqb_neq in E]. }
    apply (IH next (Stable _ _ _ Rep (local_end _ _ _ _ _ Low High Start End At Repl))).
    + intros i I o F L. exact (Rows i (or_intror I) o (proj2 (Back i o F L)) L).
    + repeat split; try assumption. intros a Range i o F L. destruct (Back i o F L) as [Ne Old].
      destruct (Clear a Range i o Old L) as [[Eq|Tail]|Away]; [cbn in Eq; congruence|now left|now right].
Qed.

From Backend Require SelectVariadicStep.

(** Could a copy of the arguments use space reserved for a future local?
    Both areas start on a 16-byte boundary. If they overlapped, we could
    reserve just the first byte they shared. No live local can occupy
    that byte because the allocator gave it to the copy. *)
Lemma promote_spare w c m ls xs b :
  local_rows w m ls -> spare w c ls m ->
  (xs <> [] -> fresh m (SelectVariadicStep.packet_request xs) b) ->
  (stable w -> forall p n, fst (local_space w) <= p -> room (p,snd (local_space w)) m n ->
    room (p,snd (local_space w)) (SelectVariadicStep.promoted m xs b) n) ->
  spare w c ls (SelectVariadicStep.promoted m xs b).
Proof.
  intros Rows Bank Fresh Space. destruct xs as [|x xs]; [exact Bank|].
  intros High Stable lo n Start N Initial.
  pose proof (Bank High Stable lo n Start N Initial) as Slice.
  destruct Slice as (P & A & H & D & Clear).
  destruct (Fresh ltac:(discriminate)) as (_ & Align & _ & Apart).
  change (b mod 16 = 0) in Align.
  set (q := SelectVariadicStep.packet_request (x::xs)) in *.
  assert (Size : 0 < req_extent q).
  { change (0 < (8 * Z.of_nat (length (x::xs)) + 15) / 16 * 16).
    cbn [length]. assert (1 <= (8 * Z.of_nat (S (length xs)) + 15) / 16) by (apply Z.div_le_lower_bound; lia). lia. }
  repeat split; try assumption. intros a Range i r At Life.
  cbn [SelectVariadicStep.promoted] in At. rewrite snapshot_values_regions in At.
  cbn [allocated m_regions object_region r_id] in At. destruct (oid_eqb (new_id m b) i) eqn:E.
  2: { rewrite lookup_retire in At. destruct (object_region i _) as [s|] eqn:Old; [|discriminate].
       injection At as <-. fold q in Life |- *. unfold retire in Life |- *. destruct (victim q b s); [discriminate|exact (Clear a Range i s Old Life)]. }
  apply oid_eqb_eq in E. subst i. injection At as <-. right.
  change (a < b \/ b < a /\ b + req_extent q <= a).
  destruct (Z_lt_ge_dec a b); [now left|]. destruct (Z_le_gt_dec (b + req_extent q) a); [right; lia|].
  set (p := Z.max lo b).
  assert (Hit : lo <= p < lo+n /\ b <= p < b + req_extent q) by (unfold p; lia).
  assert (Aligned : p mod 16 = 0) by (unfold p; destruct (Z.max_spec lo b) as [[_ ->]|[_ ->]]; assumption).
  assert (Free : room (p,snd (local_space w)) m 1).
  { repeat split; try lia. intros z I d obj Found LiveR. replace z with p by lia.
    destruct (Clear p (proj1 Hit) d obj Found LiveR) as [InList|Away]; [|exact Away].
    destruct (Rows d InList obj Found LiveR) as (_ & e & Bounds & ->).
    specialize (Apart _ _ Found eq_refl).
    change ((b =? addr d) || ((b <? e) && (addr d <? b + req_extent q)) = true -> false = true)%bool in Apart.
    rewrite Bool.orb_true_iff,Bool.andb_true_iff,Z.eqb_eq,!Z.ltb_lt in Apart.
    assert (~ (b = addr d \/ b < e /\ addr d < b + req_extent q)) by (intro Bad; discriminate (Apart Bad)).
    change (p < addr d \/ addr d < p /\ e <= p). lia. }
  destruct (Space Stable p 1 ltac:(lia) Free) as (_ & _ & _ & _ & Avoid).
  specialize (Avoid p ltac:(lia) (new_id m b) (mkRegion (new_id m b) (b+req_extent q) Heap Live)).
  cbn [SelectVariadicStep.promoted] in Avoid. rewrite snapshot_values_regions in Avoid.
  specialize (Avoid ltac:(cbn [allocated m_regions object_region r_id]; now rewrite oid_eqb_refl) eq_refl).
  change (p < b \/ b < p /\ b+req_extent q <= p) in Avoid. lia.
Qed.

Lemma outside_packet xs a m p : p < a \/ a + 8 * Z.of_nat (length xs) <= p ->
  m_bytes (snapshot_values xs a m) p = m_bytes m p /\ m_aux (snapshot_values xs a m) p = m_aux m p.
Proof.
  revert a m. induction xs as [|x xs IH]; intros a m Away; [now split|].
  cbn [length] in Away.
  assert (Off : (a <=? p) && (p <? a+8) = false) by (rewrite andb_false_iff,Z.leb_gt,Z.ltb_ge; lia).
  destruct x; cbn [snapshot_values]; match goal with |- context [snapshot_values xs _ ?t] =>
    destruct (IH (a+8) t ltac:(lia)) as [Data Cap] end.
  all: rewrite Data,Cap; cbn [store_aux store_bytes m_bytes m_aux];
    rewrite ?Off,?(proj2 (Z.eqb_neq p a) ltac:(lia)); now split.
Qed.

Lemma promote_rows K m xs b : (xs <> [] -> fresh m (SelectVariadicStep.packet_request xs) b) ->
  keeps_rows K m (SelectVariadicStep.promoted m xs b).
Proof.
  intros Fresh. destruct xs as [|x xs]; [apply same_rows|]. specialize (Fresh ltac:(discriminate)).
  intros i n Out Row Own. split.
  - unfold SelectVariadicStep.promoted. rewrite snapshot_values_regions,(lookup_old _ _ _ _ _ Row). reflexivity.
  - intros j J. destruct (SelectLocalFrame.old_byte _ _ _ _ _ _ Fresh Row eq_refl eq_refl (Own j J)) as [New Both].
    split.
    + unfold SelectLocalFrame.exclusive,in_object,SelectVariadicStep.promoted. now rewrite snapshot_values_regions.
    + pose proof (SelectLocalFrame.outside_grant _ _ _ _ _ (addr i+j) Fresh Row eq_refl (or_intror eq_refl)
        ltac:(cbn [r_end]; lia)) as Away.
      rewrite andb_false_iff,Z.leb_gt,Z.ltb_ge in Away.
      set (q := SelectVariadicStep.packet_request (x::xs)) in *.
      assert (Length : 8 * Z.of_nat (length (x::xs)) <= req_extent q).
      { change (8 * Z.of_nat (length (x::xs)) <= (8 * Z.of_nat (length (x::xs))+15)/16*16).
        pose proof (Z.div_mod (8*Z.of_nat (length (x::xs))+15) 16 ltac:(lia)).
        pose proof (Z.mod_pos_bound (8*Z.of_nat (length (x::xs))+15) 16 ltac:(lia)). lia. }
      destruct (outside_packet (x::xs) b (allocated m q b) (addr i+j) ltac:(lia)) as [Data Cap].
      unfold SelectVariadicStep.promoted. fold q. now rewrite Data,Cap.
Qed.

Lemma extend w c ls m extra : spare w c ls m -> spare w c (extra ++ ls) m.
Proof.
  intros S H Stable lo n Start N R. destruct (S H Stable lo n Start N R) as (P & A & B & D & Clear).
  repeat split; try assumption. intros a Range i r Found Life. rewrite map_app,in_app_iff.
  destruct (Clear a Range i r Found Life); auto.
Qed.

(** The current frame writes and releases objects at or above its
    cursor. Each older frame ends at or below that cursor. *)
Lemma waiting_below w md K m ro u cs ls t :
  let p := local_cursor (fst (local_space w)) cs in
  waiting_all w md K m ro u cs ls -> region_step m t ->
  (forall b, addr b < p -> object_region b (m_regions t) = object_region b (m_regions m)) ->
  (forall a, a < p -> m_bytes t a = m_bytes m a /\ m_aux t a = m_aux m a) ->
  (forall lw cap, home_lower w K m ro u lw cap -> home_lower w K t ro u lw cap) ->
  waiting_all w md K t ro u cs ls.
Proof.
  cbn zeta. revert ls. induction cs as [|[fr pd] cs IH]; intros [|link ls] All Step Region Bytes Move;
    try contradiction; [exact I|].
  cbn [local_cursor] in Region,Bytes. destruct All as [[Temps [Done Cases]] More].
  split.
  2: { pose proof (budget_nonnegative (local_objects (lf_fn fr))). unfold cost in *.
       apply (IH ls More Step); [intros; apply Region; lia|intros; apply Bytes; lia|exact Move]. }
  split; [intros pl rc P C n p Class Need Skip Read d Low; apply Move; exact (Temps pl rc P C n p Class Need Skip Read d Low)|].
  split; [exact Done|]. intro Ne. destruct (Cases Ne) as (Once & Unique & Out & Lo & Hi & Layout).
  split; [exact Once|]. split; [exact Unique|]. split; [exact Out|]. split; [exact Lo|]. split; [exact Hi|].
  intros pl rc P C bp x n Member. destruct (Layout pl rc P C x n Member) as [Test Case].
  split; [exact Test|]. destruct (existsb _ _); [exact Case|].
  destruct Case as (b & obj & root & At & Installed & S & Homes).
  exists b,obj,root. split; [exact At|].
  destruct Installed as (Span & End & Align & Row & Own & o & d & Obj & Size & Root & Ptr & Count & Data).
  cbn [fst snd] in Span,End. unfold used_end in Span,End. pose proof (budget_nonnegative (remaining (lf_at fr))).
  rewrite <- Region in Row by lia.
  split.
  - split; [exact Span|]. split; [exact End|]. split; [exact Align|]. split; [exact Row|]. split.
    + intros i I. split; [eexists; eexists; split; [exact Row|cbn [r_end]; lia]|].
      intros h r F A. destruct (Step _ _ F) as (old & Was & [->|[_ ->]]);
        [exact (proj2 (Own i I) _ _ Was A)|cbn [r_end] in A; lia].
    + exists o,d. split; [exact Obj|]. split; [exact Size|]. split; [exact Root|]. split; [exact Ptr|].
      split; [exact Count|]. intros i I. rewrite (proj1 (Bytes (addr b+i) ltac:(lia))). exact (Data i I).
  - split; [exact S|]. intros j J. apply Move. specialize (Homes j J).
    unfold SelectLocalHomes.local_cap in *. destruct (8*j+8 <=? n) eqn:Inside; [|exact Homes].
    apply Z.leb_le in Inside. now rewrite (proj2 (Bytes (addr b+8*j) ltac:(lia))).
Qed.

Lemma local_low w md c l u pl rc x n b label ins j :
  lf_at (lc_frame l) = Exec label ins j -> live w md c l u ->
  lower_function (module_symbols md) (lf_fn (lc_frame l)) = Some pl ->
  Amd64StaticUsesLines.allocated_context (module_symbols md) (lf_fn (lc_frame l)) pl = Some rc ->
  In (x,n) (local_objects (lf_fn (lc_frame l))) -> lookup x (lf_locals (lc_frame l)) = Some (Some b) ->
  local_cursor (fst (local_space w)) (lc_callers l) <= addr b.
Proof.
  intros E Live Plan Ctx Member At. specialize (Live ltac:(intro Nil; rewrite Nil in Member; contradiction)).
  cbn zeta in Live. rewrite E in Live. destruct Live as (_ & _ & _ & _ & _ & _ & _ & _ & Layout).
  destruct (Layout pl rc Plan Ctx x n Member) as [_ Case]. destruct (existsb _ _) in Case; [destruct Case; congruence|].
  destruct Case as (i & Get & [Low _] & _). rewrite At in Get. injection Get as <-. exact Low.
Qed.
