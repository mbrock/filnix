(** A caller knows which names it will use after a call. The callee
    only needs to know which stack bytes and [[root]] words to preserve.
    We pair each saved frame with its own link before discarding names,
    so recursive calls can suspend the same instruction twice. *)

From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Nanofil Require Single.
From Backend Require Import SelectFootprint Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64Step Amd64Survives Amd64StaticUsesLines Amd64AllocatedHome Located LocatedAllocation LocatedNeed
  Gimso SelectRep SelectStack SelectRuntime SelectRetained SelectTrace SelectDriver SelectCollect SelectFramed.
From Backend Require SelectCold SelectRoots SelectSuspended SelectLocalInit SelectLocalHomes.
From Backend Require SelectLocalState SelectInstall SelectHomes SelectAuxSlot.
From Backend Require Import SelectMapOrigin SelectAuxLayout SelectAuxIndex.
From Backend Require SelectInv.
Import ListNotations.
Local Open Scope Z_scope.
From Backend Require Import SelectProjection.
From Backend Require RootSaved ProviderRoot PacketRoot RootScan SelectDemand.
Theorem suspended_word w md rt c b cs s v ls origin :
  validated md -> plain_module md -> no_dropped_reads md -> RootSaved.setup w md c b -> PacketRoot.backed c v ->
  chain md (call_machine b) cs s v ls -> Forall2 (SelectSuspended.caller md rt v) cs ls ->
  limit (call_machine c) - stack_slack + 8 <= stack s ->
  (forall q, In q ls -> linked_frame v origin q (word_at v (q+8))) ->
  forall k lf n, nth_error (map fst cs) k = Some lf -> In (n,P) (function_temps (lf_fn lf)) ->
    needed (lf_fn lf) (lf_at lf) n -> exists p, nth_error ls k = Some p /\ root_word md rt v origin lf n p.
Proof.
  intros Valid Plain Reads Ready Map Chain.
  pose proof (ProviderRoot.below _ _ (RootSaved.root _ _ _ _ Ready)) as Less.
  induction Chain as [v|lf pd cs parent before u addr v ls pl rc sy f
    Chain IH Plan Ctx Body Range Order TLS Limit Top Regs Keep Args Bounds Link]; [intros _ _ _ [|k] lf n; discriminate|].
  intros All Low Links k target n Member N Need. rewrite pushed_stack in Low by lia.
  remember (if rc_framed rc then frame_link rc parent :: ls else ls) as nodes eqn:Eq.
  destruct nodes as [|p tail]; inversion All as [|? ? ? ? Head Rest]; subst.
  destruct Head as (Fn & Suffix & Framed & which & Kind & Origin).
  pose proof (Framed _ _ Plan Ctx) as Frame. rewrite Frame in Eq. injection Eq as Node Tail. subst p tail.
  destruct k as [|k].
  - injection Member as <-. destruct Suffix as (block & pre & i & rest & B & Split & Call & Point).
    cbn [fst] in Point. rewrite Point in Need.
    pose proof (SelectDemand.resume_pointer md f pl rc Valid Plain Reads Fn Plan Ctx block pre i rest n B Split Call Need N) as Live.
    destruct (SelectRoots.ordinary_lower md f pl rc n Valid Fn Plan Ctx N Live) as (d & Slot & j & Bound & Off).
    assert (Here : occupies (allocated_placement f pl rc) n P (HSlot d)) by (right; auto).
    destruct (home_slot _ _ _ _ _ _ Here) as [key At].
    assert (Word : private_word rc parent (at_slot parent d)) by (left; now exists key,d).
    destruct (Bounds _ Word) as [Lo Hi]. pose proof (proj1 (chain_bounds _ _ _ _ _ _ Chain)) as Above.
    assert (Place : function_placement sy f = allocated_placement f pl rc) by (unfold function_placement; now rewrite Plan,Ctx).
    rewrite Place in Body. destruct (body_homes _ _ _ _ _ Body n P _ N Here) as (_ & _ & _ & Bits).
    exists (frame_link rc parent). split; [reflexivity|].
    exists pl,rc,(word_at v (frame_link rc parent+8)),which,j,parent,d.
    split; [exact Fn|]. split; [exact Plan|]. split; [exact Ctx|]. split; [apply Links; now left|].
    split; [exact Kind|]. split; [exact Origin|]. split; [reflexivity|].
    split; [fold f sy; now rewrite Place|]. split; [unfold frame_link,at_slot; lia|]. split; [exact Bound|].
    replace (frame_link rc parent+16+8*j) with (at_slot parent d) by (unfold frame_link,at_slot; lia).
    split; [apply (RootScan.stack_word w md c); [exact (RootSaved.ready _ _ _ _ Ready)|exact Map|lia|lia]|]. fold f sy. rewrite Place,Slot. unfold word_at.
    rewrite (read_at_agree S64 _ _ _ (Keep _ Word)). exact Bits.
  - cbn [map nth_error] in Member |- *. eapply IH; try eassumption; try reflexivity; [lia|].
    intros q Q. apply Links. now right.
Qed.
Theorem projected_trace w md rt c b l cs entry s ls K ro arrays :
  let base := call_machine c in
  validated md -> plain_module md -> no_dropped_reads md -> RootSaved.setup w md c b -> honest w rt -> PacketRoot.backed c s ->
  chain md (call_machine b) cs entry s ls -> stack s <= stack entry -> top s = top entry ->
  Forall2 (SelectSuspended.caller md rt s) cs ls ->
  limit base - stack_slack + 8 <= stack s -> retained_on w md c l s K ro arrays ->
  aux_rows w K (lc_mem l) s (tls base) (stack base+8) (top s) (word_at s (top s+8)) ->
  Forall2 (waiting w md K (lc_mem l) ro s) cs ls -> waiting_arrays w md K (lc_mem l) ro s cs ls ->
  registered w s ls (local_projection md cs ls (lc_mem l) base s).
Proof.
  intros base Valid Plain Reads Ready Honest Map Chain Below HeadEq Callers Low Heap Rows All Aux x cap Slot.
  pose proof (ProviderRoot.below _ _ (RootSaved.root _ _ _ _ Ready)) as Less. fold base in Less.
  pose proof (RootSaved.ready _ _ _ _ Ready) as G.
  assert (Links : forall q, In q ls -> linked_frame s (saved_origin s) q (word_at s (q+8))).
  { pose proof (chain_links _ _ _ _ _ _ Chain) as Prefix. destruct ls as [|p ls]; [intros q Q; contradiction|].
    destruct Prefix as [Eq [NZ Rest]]. change (top entry = p) in Eq. rewrite <- HeadEq in Eq. subst p.
    assert (Head : linked_frame s (saved_origin s) (top s) (word_at s (top s+8))).
    { unfold saved_origin. destruct (top s =? 0) eqn:Zero.
      - apply Z.eqb_eq in Zero. contradiction.
      - now apply current. }
    intros q [<-|Q]; [exact Head|]. eapply older; eassumption. }
  destruct Slot as [Slot|Slot].
  2: { destruct Slot as (k & fr & pd & p & pl & rc & name & n & id & obj & root & j & At & Pos & Plan & Ctx & Decl & Get & Store & J & -> & _).
       destruct (Aux _ _ _ _ _ _ _ _ _ _ _ _ At Pos Plan Ctx Decl Get Store J) as (Test & (space & _ & _ & _ & _ & _ & ob & r & Obj & _ & Slot & Ptr & Size & _) & _).
       destruct (caller_offset _ _ _ _ _ _ _ Chain Callers k _ _ _ _ _ At Pos Plan Ctx) as [(Fn & _ & _ & which & Kind & Symbol) Area].
       unfold SelectLocalInit.layout_ok in Test. rewrite Store in Test. rewrite !andb_true_iff in Test.
       destruct Test as [[[[_ D] _] Words] _].
       apply forallb_forall with (x:=Z.to_nat j) in Words; [|apply in_seq; lia].
       rewrite Z2Nat.id in Words by lia. apply andb_true_iff in Words as [_ Cell].
       assert (Bound : forall d, SelectLocalInit.local_slot rc (allocated_placement (lf_fn fr) pl rc) d = true ->
         stack entry + 8 <= p + cx_base (rc_cx rc) - d <= stack (call_machine b)).
       { intros d Good. apply Area. unfold SelectLocalInit.local_slot,SelectAuxSlot.aux_slot,SelectHomes.spare,SelectInstall.slot_test in Good.
         rewrite !andb_true_iff,!Z.leb_le in Good. tauto. }
       pose proof (Bound _ Cell) as Range. pose proof (Bound _ D) as Start.
       split; [intros i I; cbn [local_projection private]; lia|].
       split; [apply (RootScan.stack_word _ _ _ _ _ G Map); fold base; lia|].
       destruct (RootScan.loaded_origin w md rt c s _ _ _ _ G (linked_origins _ _ Honest) (metadata_at _ _ _ _ _ _ _ _ Heap)
         Fn Plan Kind Symbol) as (NZ & _ & Listed & _ & Total & Sites & Locals).
       unfold SelectLocalInit.storage in Store. rewrite Obj,Slot in Store. injection Store as <- <-.
       apply in_split in Decl as (before & after & Decl).
       pose proof (named_index _ _ _ _ _ _ _ _ _ Valid Fn Plan Ctx Decl Slot) as Depth.
       set (i := first_aux (entry_plan (lf_fn fr) pl)+Zlength before).
       assert (Member : In p ls) by (eapply nth_error_In; exact Pos).
       pose proof (Links p Member) as Path.
       assert (Top : top s <> 0) by (clear -Path; induction Path; assumption).
       unfold linked_frame,saved_origin in Path. rewrite (proj2 (Z.eqb_neq _ _) Top) in Path.
       assert (Index : aux_index s (word_at s (word_at s (p+8))) i).
       { destruct (suffix_layout _ _ _ Plan) as (pre & post & Roots & End & Count & _).
         unfold aux_index,i,first_aux. cbn zeta. cbn [fst] in Total,Sites,Locals.
         split; [apply (proj1 (Rows _ _ Path)); rewrite Locals,<- Count,Decl,Zlength_correct,length_app; cbn [length]; lia|].
         rewrite Total,Sites,Locals,Roots,<- End,<- Count,Decl,!Zlength_correct,!length_app,length_map,length_app.
         cbn [length]. lia. }
       exists p,(word_at s (p+8)),i. split; [exact Member|]. split; [now apply Links|].
       split; [exact NZ|]. split; [exact Listed|]. right. split; [exact Index|].
       replace (p+16+8*i) with (p+cx_base (rc_cx rc)-r) by (cbn [fst] in Depth; unfold i; lia).
       unfold word_at. cbn zeta. rewrite Ptr. split; [pose proof (get_reg_range S64 RSP s); unfold stack in *; lia|].
       exists j. rewrite Size. split; [exact J|lia]. }
  pose proof (proj1 (projected_words _ _ _ _ _ _ _ _ _ _ Chain All x cap Slot)) as Bounds.
  split; [intros i I; change (stack s + 8 <= x+i < stack base + 8); lia|].
  destruct Slot as (k & fr & pd & p & pl & rc & n & ptr & d & At & Pos & Lower & Context & Class & Need & Skip & Read & AtSlot & -> & _).
  assert (Member : nth_error (map fst cs) k = Some fr) by now rewrite nth_error_map,At.
  destruct (suspended_word w md rt c b cs entry s ls (saved_origin s) Valid Plain Reads Ready Map Chain Callers
    ltac:(fold base; lia) Links k fr n Member Class Need) as (q & Index & Root).
  rewrite Pos in Index. injection Index as <-.
  destruct Root as (pl' & rc' & o & which & i & parent & off & Fn & Plan & Ctx & Link & Kind & Symbol &
    Base & Home & Eq & Range & Access & _).
  rewrite Lower in Plan. injection Plan as <-. rewrite Context in Ctx. injection Ctx as <-.
  change (pm_lower (function_placement (Abi.module_symbols md) (lf_fn fr)) n = HSlot d) in AtSlot.
  rewrite AtSlot in Home. injection Home as <-.
  destruct (proj1 (RootScan.origins _ _ _ G) _ Fn which ltac:(simpl in Kind |- *; tauto)) as (addr & info & Entry & Counts).
  destruct (linked_origins _ _ Honest _ _ _ _ Entry) as [Addr _]. rewrite Symbol in Addr. injection Addr as <-.
  assert (Listed : listed w o info) by (eexists; exact Entry).
  destruct (proj1 (proj2 (RootScan.origins _ _ _ G)) _ _ Listed) as [Nonzero Value].
  rewrite <- Value in Listed. specialize (Counts _ Lower). rewrite <- Value in Counts.
  destruct (SelectCold.slot_counts _ _ _ _ _ (metadata_at _ _ _ _ _ _ _ _ Heap) Listed
    (loaded_index _ _ _ _ _ Counts Range)) as [Same Ordinary].
  rewrite <- Same in Listed. replace (p + cx_base (rc_cx rc) - d) with (p+16+8*i) by (unfold frame_link,at_slot in *; lia).
  split; [exact Access|]. exists p,o,i. split; [eapply nth_error_In; exact Pos|].
  exact (conj Link (conj Nonzero (conj Listed (or_introl (conj Ordinary eq_refl))))).
Qed.

(** A function can trigger garbage collection while its caller waits
    for it to return. We show that the collector can still find the
    caller's pointers after the machine enters another file. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics Machine Steps Dominance.
From Backend Require Import Amd64Word Amd64Machine Amd64Memory Amd64Flow Amd64File Located LocatedAllocation Gimso
  SelectRep SelectStack SelectRuntime SelectRetained SelectInv SelectProjection.
From Backend Require SelectSuspended SelectCold SelectFramedSafety SelectMapActive SelectMapMove SelectMapStack SelectAuxRow.
Local Open Scope Z_scope.
From Backend Require Import SelectStubRoots SelectImport SelectFramedSafety.
From Backend Require RootSaved RootScan RootCarry RootKind PacketRoot ImageOrigin SelectMapKeep SelectAuxKeep ProviderRoot.
Lemma numbered_array w md c v a o i j : let s := call_machine c in
  PacketRoot.Generic.ready w md c -> surviving s v -> metadata_kept w s v ->
  linked_frame s (saved_origin s) a o -> listed w o (word_at s o) ->
  aux_index s (word_at s o) i -> word_at s (a+16+8*i) <> 0 ->
  0 <= j < word_at s (word_at s (a+16+8*i)) ->
  listed w o (word_at v o) /\ aux_index v (word_at v o) i /\
  valid_aux v 0 a (word_at v o) (a+16+8*i) /\
  word_at v (a+16+8*i) = word_at s (a+16+8*i) /\
  0 <= j < word_at v (word_at s (a+16+8*i)).
Proof.
  intros s Ready Old Meta Link List I NZ J.
  destruct (PacketRoot.Generic.initial_call _ _ _ Ready) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & args & pl & rc & k & ro & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & Rows & _) & _).
  pose proof (proj1 (proj2 (Rows _ _ Link) i I)) as Valid. fold s in Valid.
  assert (Keep : forall q, aux_locations s (a+16+8*i) q -> same_word s v q).
  { intros q Q. apply (proj2 (proj2 (Old _ _ Link))). exists i. auto. }
  destruct (SelectMapKeep.counts_kept _ _ _ _ Meta List) as (Eq & _ & Counts).
  rewrite Eq. split; [exact List|]. split.
  - unfold aux_index. now rewrite (proj1 (Counts 16 ltac:(auto))),
      (proj1 (Counts 36 ltac:(auto))), (proj1 (Counts 40 ltac:(auto))).
  - split.
    + refine (proj1 (SelectAuxKeep.array_kept s v 0 a (word_at s o) _
        (proj1 (Counts 16 ltac:(auto))) _ Keep)).
      destruct Valid as [Read [Zero|[_ [Size Rest]]]]; [contradiction|].
      split; [exact Read|]. right. split; [left; exact (proj1 Size)|auto].
    + split; [exact (proj1 (Keep _ (or_introl eq_refl)))|].
      now rewrite (proj1 (Keep _ (or_intror (conj NZ (or_introl eq_refl))))).
Qed.
Lemma suspend_numbered md cs ls parent c D w K m ro arrays chain_tail (loan : Z -> Prop) :
  let s := call_machine parent in let v := call_machine c in
  PacketRoot.Generic.ready w md parent -> numbered_roots D w s -> holds D w parent m v K ro arrays -> metadata_kept w s v ->
  top v <> 0 -> linked_prefix v (top s) (word_at v (top v)) chain_tail ->
  registered w v ls (local_projection md cs ls (call_memory c) s v) ->
  (forall p cap, SelectRuntime.roots (local_projection md cs ls (call_memory c) s v) p cap -> forall x, p <= x < p+8 -> ~ loan x) ->
  numbered_roots (snapshot md cs ls parent c D loan K) w v.
Proof.
  intros s v Ready Old [Same _ _ Links] Meta NZ Tail New Away p cap [Older|Fresh].
  - destruct (Old _ _ Older) as (Span & Access & Find).
    split; [intros x X; left; now apply Span|]. split.
    + apply all_mapped_spec. intros i I.
      rewrite (proj2 (Same _ (Span (p+i) ltac:(change (0 <= i < 8) in I; lia)))).
      exact (proj1 (all_mapped_spec _ _ _) Access i I).
    + assert (Eq : word_at v p = word_at s p).
      { apply read_at_agree. intros i I. apply Same,Span. change (0 <= i < 8) in I. lia. }
      rewrite Eq. intro Nonzero. destruct (Find Nonzero) as
        [(a & o & i & Link & Listed & Ord & At)|(a & o & i & j & Link & Listed & I & Nonnull & J & At)].
      2: { right. destruct (numbered_array w md parent v a o i j Ready Links Meta Link Listed I Nonnull J)
             as (List & Idx & _ & SameSlot & Range).
           exists a,o,i,j. split; [exact (surviving_chain _ _ _ (saved_origin v) _ Links NZ Tail _ _ Link)|].
           split; [exact List|]. split; [exact Idx|]. cbn zeta. rewrite SameSlot. auto. }
      left.
      destruct (SelectCold.slot_counts _ _ _ _ _ Meta Listed Ord) as [Info Now].
      exists a,o,i. split; [exact (surviving_chain _ _ _ (saved_origin v) _ Links NZ Tail _ _ Link)|].
      split; [now rewrite Info|auto].
  - destruct (New _ _ Fresh) as (Span & Access & a & o & i & InList & Link & Nonzero & Listed & Index).
    split.
    + intros x X. right. split; [replace x with (p+(x-p)) by lia; apply Span; lia|exact (Away _ _ Fresh x X)].
    + split; [exact Access|]. intro. destruct Index as [Ord|[I [NZ' (j & J & At)]]].
      * left. exists a,o,i. auto.
      * right. exists a,o,i,j. auto 6.
Qed.
Lemma register_call w md c b inner l cs entry link ls K ro arrays (loan : Z -> Prop) :
  let base := call_machine c in let child := call_machine inner in
  let D := snapshot md cs (link::ls) c inner (registered_frame w) loan K in
  RootSaved.setup w md c b -> retained_on w md c l child K ro arrays ->
  chain md (call_machine b) cs entry child (link::ls) -> top_link base child = top_link entry entry ->
  Forall2 (waiting w md K (lc_mem l) ro child) cs (link::ls) ->
  call_memory inner = lc_mem l -> local_rows md cs (link::ls) (lc_mem l) K base entry ->
  registered w child (link::ls) (local_projection md cs (link::ls) (lc_mem l) base child) ->
  limit base - stack_slack <= stack child <= stack entry -> tls child = tls base ->
  (forall x, loan x -> x < stack entry + 8 \/ PacketRoot.lent c x) ->
  (forall x, stack entry + 8 <= x < stack base + 8 -> ~ loan x) ->
  (exists thread, forall x, private D x -> stack child+8 <= x < stack thread+8 /\ ~ loan x) /\ numbered_roots D w child /\
  (forall x, private D x -> forall n g flag, data_cache w n = Some (g,flag) ->
    x < address g \/ address g+16 <= x) /\
  (forall b, hidden D b -> ~ K b) /\
  forall b, hidden D b -> exists e,
    object_region b (m_regions (lc_mem l)) = Some (mkRegion b e Stack Live).
Proof.
  intros base child D Start Heap Chain Top All Mem [Rows Bounds] New Range TLS Loan Away.
  rewrite <- Mem in New,Bounds.
  pose proof (RootSaved.ready _ _ _ _ Start) as Ready. pose proof (ProviderRoot.below _ _ (RootSaved.root _ _ _ _ Start)) as Less. fold base in Less.
  destruct (RootSaved.root _ _ _ _ Start) as (_ & (_ & _ & _ & _ & Thread0 & _ & Head0 & _) & _).
  destruct (PacketRoot.Generic.initial_call _ _ _ Ready) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & args & pl & rc & k & flags & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (Old & Numbers & _)).
  destruct (PacketRoot.Generic.registered_confined _ _ _ Ready) as (thread & Upper & Bound).
  pose proof (proj1 (chain_bounds _ _ _ _ _ _ Chain)) as High. fold base in Upper.
  split.
  { exists thread. intros x [Older|[Fresh Skip]].
    - destruct (Bound _ Older) as [Span Skip]. fold base in Span. split; [fold child; lia|].
      intro Lent. destruct (Loan x Lent) as [Low|Thread]; [lia|now apply Skip].
    - change (stack child+8 <= x < stack base+8) in Fresh. split; [fold child; lia|exact Skip]. }
  split.
  - pose proof (chain_links _ _ _ _ _ _ Chain) as Prefix. rewrite <- Top in Prefix.
    replace (top_link (call_machine b) (call_machine b)) with (top base) in Prefix by (unfold top_link,base in *; rewrite Thread0; now symmetry).
    replace (top_link base child) with (top_link child child) in Prefix by (unfold top_link; now rewrite TLS).
    destruct Prefix as [Eq [NZ Tail]]. change (top child = link) in Eq. subst link.
    refine (suspend_numbered md cs _ c inner _ w K _ ro arrays ls loan Ready Numbers
      (outside_at _ _ _ _ _ _ _ _ Heap) (metadata_at _ _ _ _ _ _ _ _ Heap) NZ Tail New _).
    intros p cap [Fresh|Fresh] x X; apply Away.
    + pose proof (proj1 (projected_words _ _ _ _ _ _ _ _ _ _ Chain All p cap Fresh)) as Slot. lia.
    + specialize (Bounds _ _ Fresh). lia.
  - split.
    2: { split; intros id [B|Fresh].
         - exact (rows_held _ _ _ _ _ _ _ _ (outside_at _ _ _ _ _ _ _ _ Heap) id B).
         - exact (proj1 (Rows id Fresh)).
         - exact (hidden_at _ _ _ _ _ _ _ _ Heap id B).
         - exact (proj2 (Rows id Fresh)). }
    intros x [Older|[Fresh _]]; [exact (proj2 (Old x Older))|].
    change (stack child+8 <= x < stack base+8) in Fresh. intros n g flag Row.
    destruct (Z_lt_ge_dec x (address g)); [now left|]. destruct (Z_lt_ge_dec x (address g+16)); [|right; lia].
    exfalso. apply (proj2 (proj2 (PacketRoot.Generic.initial_data _ _ _ Ready) n g flag Row x ltac:(lia))). left. fold base. lia.
Qed.
