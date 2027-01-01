(** A caller knows which names it will use after a call. The callee
    only needs to know which stack bytes and [[root]] words to preserve.
    We pair each saved frame with its own link before discarding names,
    so recursive calls can suspend the same instruction twice. *)
From Backend Require BufferedAccess BufferedBase BufferedScan FixedSender SelectCold SelectRoots SelectSuspended
  SelectLocalInit SelectInstall SelectHomes SelectAuxSlot SelectDemand.
From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Nanofil Require Single.
From Backend Require Import Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64Step Amd64Survives Amd64StaticUsesLines Amd64AllocatedHome Located LocatedAllocation LocatedNeed
  Gimso SelectRep SelectStack SelectRuntime SelectRetained SelectTrace SelectDriver SelectCollect SelectFramed.
From Backend Require Import SelectMapOrigin SelectAuxLayout SelectAuxIndex.
Import ListNotations.
Local Open Scope Z_scope.
From Backend Require Import SelectProjection.
Theorem suspended_word w md rt c b cs s v ls origin :
  validated md -> plain_module md -> no_dropped_reads md -> BufferedAccess.setup w md c b -> FixedSender.backed c v ->
  chain md (call_machine b) cs s v ls -> Forall2 (SelectSuspended.caller md rt v) cs ls ->
  limit (call_machine c) - stack_slack + 8 <= stack s ->
  (forall q, In q ls -> linked_frame v origin q (word_at v (q+8))) ->
  forall k lf n, nth_error (map fst cs) k = Some lf -> In (n,P) (function_temps (lf_fn lf)) ->
    needed (lf_fn lf) (lf_at lf) n -> exists p, nth_error ls k = Some p /\ root_word md rt v origin lf n p.
Proof.
  intros Valid Plain Reads Ready Map Chain.
  pose proof (proj1 (BufferedAccess.private_root _ _ _ _ Ready)) as Less.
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
    split; [apply (BufferedScan.stack_word_access w md c); [exact (BufferedAccess.public _ _ _ _ Ready)|exact Map|lia|lia]|]. fold f sy. rewrite Place,Slot. unfold word_at.
    rewrite (read_at_agree S64 _ _ _ (Keep _ Word)). exact Bits.
  - cbn [map nth_error] in Member |- *. eapply IH; try eassumption; try reflexivity; [lia|].
    intros q Q. apply Links. now right.
Qed.
Theorem projected_trace_access w md rt c b l cs entry s ls K ro arrays :
  let base := call_machine c in
  validated md -> plain_module md -> no_dropped_reads md -> BufferedAccess.setup w md c b -> honest w rt -> FixedSender.backed c s ->
  chain md (call_machine b) cs entry s ls -> stack s <= stack entry -> top s = top entry ->
  Forall2 (SelectSuspended.caller md rt s) cs ls ->
  limit base - stack_slack + 8 <= stack s -> retained_on w md c l s K ro arrays ->
  aux_rows w K (lc_mem l) s (tls base) (stack base+8) (top s) (word_at s (top s+8)) ->
  Forall2 (waiting w md K (lc_mem l) ro s) cs ls -> waiting_arrays w md K (lc_mem l) ro s cs ls ->
  registered w s ls (local_projection md cs ls (lc_mem l) base s).
Proof.
  intros base Valid Plain Reads Ready Honest Map Chain Below HeadEq Callers Low Heap Rows All Aux x cap Slot.
  pose proof (proj1 (BufferedAccess.private_root _ _ _ _ Ready)) as Less. fold base in Less.
  pose proof (BufferedAccess.public _ _ _ _ Ready) as G.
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
       split; [apply (BufferedScan.stack_word_access _ _ _ _ _ G Map); fold base; lia|].
       destruct (BufferedScan.loaded_origin_access w md rt c s _ _ _ _ G (linked_origins _ _ Honest) (metadata_at _ _ _ _ _ _ _ _ Heap)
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
  destruct (proj1 (BufferedScan.origins_access _ _ _ G) _ Fn which ltac:(simpl in Kind |- *; tauto)) as (addr & info & Entry & Counts).
  destruct (linked_origins _ _ Honest _ _ _ _ Entry) as [Addr _]. rewrite Symbol in Addr. injection Addr as <-.
  assert (Listed : listed w o info) by (eexists; exact Entry).
  destruct (proj1 (proj2 (BufferedScan.origins_access _ _ _ G)) _ _ Listed) as [Nonzero Value].
  rewrite <- Value in Listed. specialize (Counts _ Lower). rewrite <- Value in Counts.
  destruct (SelectCold.slot_counts _ _ _ _ _ (metadata_at _ _ _ _ _ _ _ _ Heap) Listed
    (loaded_index _ _ _ _ _ Counts Range)) as [Same Ordinary].
  rewrite <- Same in Listed. replace (p + cx_base (rc_cx rc) - d) with (p+16+8*i) by (unfold frame_link,at_slot in *; lia).
  split; [exact Access|]. exists p,o,i. split; [eapply nth_error_In; exact Pos|].
  exact (conj Link (conj Nonzero (conj Listed (or_introl (conj Ordinary eq_refl))))).
Qed.

Definition projected_trace w md rt c b l cs entry s ls K ro arrays valid plain reads setup :=
  projected_trace_access w md rt c b l cs entry s ls K ro arrays valid plain reads (BufferedAccess.prepared _ _ _ _ setup).
