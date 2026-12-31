(** The processor can enter a helper or write the heap at an
    instruction boundary. We recover the bounds of the collector's
    whole walk from the active frame and the suspended callers. *)

From Stdlib Require Import String List ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require SelectCall SelectWire LocatedNeed SelectMapEntry SelectInstall SelectEntry.
From Backend Require SelectAuxEntry SelectAuxRow SelectAuxKeep.
From Backend Require Import Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64StaticUsesLines Amd64File Amd64AuditCompiler Located LocatedAllocation Gimso SelectRep SelectRuntime
  SelectStack SelectReturn SelectRetained SelectInv SelectMap SelectMapChain SelectMapOuter SelectMapOrigin SelectMapKeep
  SelectMapLocal SelectMapMove SelectDriver Amd64Survives.
Import ListNotations.
Local Open Scope Z_scope.

Lemma active_shape w md os rt (a : addresses rt (output_lines os)) c s l u K ro arrays :
  let base := call_machine c in let h := top_link base u in
  validated md -> ready w md c -> origin_links w rt -> backed c u ->
  In (IFunc (lf_fn (lc_frame l))) md -> active_frame w md os a c s l u ->
  retained_on w md c l u K ro arrays -> outer_mapped base u ->
  covered_shape w base u (stack u) h (word_at u (h+8)).
Proof.
  intros base h Valid Ready Origins Map Fn State Heap Outer.
  destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & Parents).
  destruct (here _ _ _ _ _ _ _ _ State) as (pl & rc & Plan & Ctx & Body).
  pose proof (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) as Area.
  pose proof (body_frame _ _ _ _ _ Body) as Frame.
  pose proof (metadata_at _ _ _ _ _ _ _ _ Heap) as Meta.
  pose proof (links_held _ _ _ _ _ _ _ _ (outside_at _ _ _ _ _ _ _ _ Heap)) as Links.
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Limit & TLS).
  pose proof (exit_limit _ _ _ Area) as Low. pose proof (exit_nonneg _ _ _ Area) as Depth.
  pose proof (proj1 (proj2 Frame)) as SP.
  eapply body_shape; [exact Valid|exact Ready|exact Origins|exact Map|exact Links|exact Outer|exact Meta|
    exact Chain|exact Parents|exact Fn|exact Plan|exact Ctx|exact Frame| |unfold stack_slack; lia|unfold at_slot in *; lia|].
  - intro Framed. destruct (current_origin _ _ _ _ _ _ _ _ State _ _ Plan Ctx Framed) as (which & Kind & Symbol).
    unfold h,top_link. rewrite <- TLS. fold (top_link s u). rewrite (frame_top _ _ _ Frame),Framed.
    split; [|eapply loaded_origin; eassumption].
    pose proof (proj1 (exit_link _ _ _ Area Framed)). pose proof (exit_low _ _ _ Area). unfold frame_link,at_slot. lia.
  - pose proof (limit_apart w md c base base [] [] Ready ltac:(constructor)). unfold base,thread_reserve,stack_slack in *. lia.
Qed.

(** The caller writes arguments below its own slots or into the
    thread's inline buffer. Neither write can reach a link, a saved
    origin or an ordinary slot in the collector's map. *)
Lemma push_map w md os rt (a : addresses rt (output_lines os)) c s l u K ro arrays v :
  let base := call_machine c in
  validated md -> ready w md c -> origin_links w rt -> backed c u ->
  In (IFunc (lf_fn (lc_frame l))) md -> active_frame w md os a c s l u ->
  retained_on w md c l u K ro arrays -> mapped_slots w base K (lc_mem l) u ->
  mapped v = mapped u -> metadata_kept w u v -> top_link s v = top_link s u ->
  (forall p, stack u <= p -> ~ cc base p -> bytes v p = bytes u p) -> mapped_slots w base K (lc_mem l) v.
Proof.
  intros base Valid Ready Origins Back Fn State Heap (Pages & Words & Arrays) Map Meta Top Same.
  destruct (active_shape _ _ _ _ a _ _ _ _ _ _ _ Valid Ready Origins Back Fn State Heap Pages) as [[End Shape] _].
  destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & _).
  assert (Head : top_link base v = top_link base u).
  { unfold top_link,base. rewrite <- (proj2 (proj2 (chain_bounds _ _ _ _ _ _ Chain))). exact Top. }
  split; [unfold outer_mapped; now rewrite Map|]. rewrite Head.
  split.
  2: { eapply private_aux; [|exact (conj End Shape)|exact Arrays|exact Meta|exact Map|intros; now apply Same].
       destruct (here _ _ _ _ _ _ _ _ State) as (pl & rc & Plan & Ctx & Body).
       pose proof (proj1 (proj2 (body_frame _ _ _ _ _ Body))).
       pose proof (exit_nonneg _ _ _ (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx)).
       pose proof (proj1 (chain_bounds _ _ _ _ _ _ Chain)). unfold at_slot,base in *. lia. }
  set (h := top_link base u) in *.
  assert (Row : forall p o, frame_chain u h (word_at u (h+8)) p o ->
    forall x, p <= x <= p+8 -> same_word u v x).
  { intros p o Link x X. destruct (Shape _ _ Link) as (Lo & _ & _ & [[_ Away] _] & _).
    split; [|unfold accessible; now rewrite Map]. apply read_at_agree. intros i I. cbn in I.
    apply Same; [lia|apply Away; lia]. }
  destruct (Z.eq_dec h 0) as [Zero|NZ].
  { subst h. rewrite Zero. intros p o Link. exfalso. induction Link; auto. }
  pose proof (current u h (word_at u (h+8)) NZ) as First.
  rewrite (proj1 (Row _ _ First (h+8) ltac:(lia))).
  refine (proj2 (helper_map w c u v K K _ (lc_mem l) _ (conj (conj End Shape) Words) Meta _ _ _ (fun _ _ h => h))).
  - intros p o Link. split; [apply (Row _ _ Link); lia|]. split; [intros; apply (Row _ _ Link); lia|].
    intros _ i I. destruct (Shape _ _ Link) as (Lo & _ & _ & [_ Slots] & _).
    destruct (Slots i I) as [_ Away]. split; [|unfold accessible; now rewrite Map].
    apply read_at_agree. intros j J. cbn in J. apply Same; [destruct I; lia|apply Away; lia].
  - intros _. change (accessible S64 (h+8) v = true). rewrite (proj2 (Row _ _ First (h+8) ltac:(lia))).
    exact (proj1 (proj2 (proj2 (Shape _ _ First)))).
  - intros x obj Keep At. split; [exact Keep|now exists obj].
Qed.

(** At entry and at return we start the scan just above the return
    address. The chain describes the same callers at both points. *)
Lemma caller_shape w md rt c cs s u ls :
  let base := call_machine c in
  validated md -> ready w md c -> origin_links w rt -> backed c u ->
  surviving base u -> outer_mapped base u -> metadata_kept w base u ->
  chain md base cs s u ls -> Forall2 (SelectSuspended.caller md rt u) cs ls ->
  limit base - stack_slack <= stack s+8 ->
  scan_shape w u (tls s) (stack s+8) (top_link s s) (word_at u (top_link s s+8)).
Proof.
  intros base Valid Ready Origins Back Links Pages Meta Chain Count Floor.
  replace (tls s) with (tls base) by (symmetry; exact (proj2 (proj2 (chain_bounds _ _ _ _ _ _ Chain)))).
  refine (proj1 (suspended_shape _ _ _ _ _ _ _ _ _ Valid Ready Origins Back Links Pages Meta Chain Count (conj Floor (Z.le_refl _)) _)).
  pose proof (limit_apart w md c base base [] [] Ready ltac:(constructor)). unfold base,thread_reserve in *. lia.
Qed.

(** A protected store can change the heap outside the stack. The
    current map tells us exactly which caller bytes above the return
    address we need to read again. *)
Lemma store_map w base u v K m m' :
  let h := top_link base u in let a := word_at u (h+8) in
  covered_shape w base u (stack u) h a -> mapped_slots w base K m u ->
  mapped v = mapped u -> metadata_kept w u v -> m_regions m' = m_regions m ->
  (forall x, reserved base x \/ outer_word base x -> bytes v x = bytes u x) ->
  mapped_slots w base K m' v.
Proof.
  intros h a [[[ls End] Shape] Cover] (Outer & Words & Arrays) Map Meta Regions Same.
  split; [unfold outer_mapped; now rewrite Map|].
  assert (Top : top_link base v = h).
  { apply read_at_agree. intros i I. cbn in I. apply Same. left. right. lia. }
  rewrite Top.
  assert (Header : forall p o, frame_chain u h a p o -> forall x, p <= x <= p+8 -> word_at v x = word_at u x).
  { intros p o Link x Range. apply read_at_agree. intros i I. cbn in I. apply Same, (Cover _ _ Link). left. lia. }
  destruct (same_chain u v h a ls End) as [_ Lift].
  { intros p o Link. split; [|intro]. all: apply (Header _ _ Link); lia. }
  split.
  2: { destruct (Z.eq_dec h 0) as [Zero|NZ].
       { rewrite Zero. split; intros p o Link; exfalso; induction Link; auto. }
       rewrite (Header _ _ (current _ _ _ NZ) (h+8) ltac:(lia)).
       refine (SelectAuxKeep.keep_rows _ _ _ _ _ _ _ _ _ _ _ (conj (ex_intro _ ls End) Shape) Arrays Meta _ _ _ (fun _ _ h => h)).
       - intros p o Link. split; [|split].
         1,2: intros; split; [apply (Header _ _ Link); lia|unfold accessible; now rewrite Map].
         intros _ i I. split; [|unfold accessible; now rewrite Map]. apply read_at_agree. intros j J. cbn in J.
         apply Same,(Cover _ _ Link). right. exists i. split; [exact I|lia].
       - intros p o Link _ _ q (i & I & _ & Q) _. split; [|unfold accessible; now rewrite Map].
         apply read_at_agree. intros j J. cbn in J. apply Same,(proj2 Arrays _ _ Link i I q Q). lia.
       - intros x obj Keep At. rewrite Regions. split; [exact Keep|now exists obj]. }
  intros p o Path i I. assert (NZ : h <> 0) by (clear I; induction Path; assumption).
  rewrite (Header _ _ (current _ _ _ NZ) (h+8) ltac:(lia)) in Path. apply Lift in Path.
  destruct (Shape _ _ Path) as (_ & _ & _ & _ & _ & _ & List & _).
  destruct (counts_kept _ _ _ _ Meta List) as (Eq & _ & Counts).
  unfold ordinary in I. rewrite Eq,(proj1 (Counts 16 ltac:(auto))),(proj1 (Counts 36 ltac:(auto))),
    (proj1 (Counts 40 ltac:(auto))) in I.
  eapply classified_more with (K:=K) (m:=m); [exact Meta| |auto|].
  - intros x obj Keep At. rewrite Regions. split; [exact Keep|now exists obj].
  - assert (Slot : word_at v (p+16+8*i) = word_at u (p+16+8*i)).
    { apply read_at_agree. intros j J. cbn in J. apply Same,(Cover _ _ Path). right. exists i. split; [exact I|lia]. }
    rewrite Slot. exact (Words _ _ Path i I).
Qed.

(** A caller can pass a pointer after freeing its object. We read the
    [[lower]] that the caller sent because the collector may have
    replaced the object's address with a marker. *)
Lemma body_values w md K ro s m f body xs st locals atp src :
  fn_params body = Abi.body_params f ->
  (if variadic_func f then body_sources f else SelectWire.direct_args md f) = src ->
  SelectCall.packet_at body xs src s ->
  Located.loaded (lo_place (layout_of md) f) (bindings body xs) st ->
  incoming_roots w md K m ro s (mkLFrame f st locals None atp) ->
  let env := Amd64AuditWorld.World s m ro (fun _ => CNone) in
  paired env (fun low cap => exists lw, incoming env low = Some lw /\ home_lower w K m ro s lw cap)
    src (bindings body xs).
Proof.
  intros Params Srcs Args Load Roots env n. specialize (Args env eq_refl n).
  unfold incoming_roots in Roots. cbn [lf_fn] in Roots.
  rewrite Srcs in Roots.
  destruct (lookup n src) as [[k loc|addr low]|], (lookup n (bindings body xs)) as [[z|p|d]|];
    try contradiction; try exact I; try solve [destruct k; exact Args].
  destruct Args as [Addr (y & a & q & Param & Src & Val & Eq)]. split; [exact Addr|].
  rewrite Params in Param.
  destruct (Roots y Param) as (a' & low' & p' & lw & Src' & Read & Word & Root).
  cbn [lf_fn lf_store] in Src',Read. rewrite Src in Src'. injection Src' as _ <-.
  assert (Temp : In (y,P) (pm_temps (lo_place (layout_of md) f))).
  { unfold layout_of. rewrite LocatedNeed.allocated_inventory. unfold function_temps.
    apply in_or_app. left. apply in_map_iff. now exists (P,y). }
  specialize (Load y P _ Temp Val).
  rewrite Load in Read. injection Read as <-. rewrite Eq. now exists lw.
Qed.

Lemma nested_values w md K ro s m f xs st locals atp : variadic_func f = false ->
  SelectCall.packet_at f xs (SelectWire.direct_args md f) s ->
  Located.loaded (lo_place (layout_of md) f) (bindings f xs) st ->
  incoming_roots w md K m ro s (mkLFrame f st locals None atp) ->
  let env := Amd64AuditWorld.World s m ro (fun _ => CNone) in
  paired env (fun low cap => exists lw, incoming env low = Some lw /\ home_lower w K m ro s lw cap)
    (SelectWire.direct_args md f) (bindings f xs).
Proof.
  intro Fixed. apply body_values; [symmetry; now apply fixed_body_params|now rewrite Fixed].
Qed.

(** When the prologue finishes, the collector can read each slot in
    the new frame. A leaf that leaves the link alone adds no slots. *)
Lemma install_map w md rt c inner cs ls f pl rc im v K ro src e :
  let base := call_machine c in let s := call_machine inner in let m := call_memory inner in
  let env := Amd64AuditWorld.World s m ro (fun _ => CNone) in
  validated md -> ready w md c -> origin_links w rt -> backed c s ->
  surviving base s -> metadata_kept w base s -> chain md base cs s s ls ->
  Forall2 (SelectSuspended.caller md rt s) cs ls -> limit base - stack_slack <= stack s+8 ->
  mapped_slots w base K m s -> metadata_kept w s v -> mapped v = mapped s -> SelectEntry.untouched s v ->
  In (IFunc f) md -> Abi.lower_function (Abi.module_symbols md) f = Some pl ->
  frame rc s v -> exit_area rc s v -> stack s mod 16 = 8 -> SelectEntry.origin_set rt f rc s v ->
  paired env (fun low cap => exists lw, incoming env low = Some lw /\ home_lower w K m ro s lw cap) src e ->
  SelectInstall.agrees rt rc inner im v -> SelectMapEntry.check_entry_slots rc pl im src = true -> mapped_slots w base K m v.
Proof.
  intros base s m env Valid Ready Origins Back Links Init Chain Count Floor (Pages & Words & Arrays) Meta Map Safe Fn Plan Frame Area Align Origin Args Image Test.
  pose proof (proj2 (proj2 (chain_bounds _ _ _ _ _ _ Chain))) as TLS.
  assert (NZ : rc_framed rc = true -> frame_link rc s <> 0).
  { intro H. pose proof (proj1 (exit_link _ _ _ Area H)). pose proof (exit_low _ _ _ Area). unfold frame_link,at_slot. lia. }
  assert (Full : metadata_kept w base v).
  { intros x X. destruct (Init x X) as [A B], (Meta x X) as [C D]. now rewrite C,D,A,B. }
  split; [unfold outer_mapped; now rewrite Map|]. split.
  2: { apply (SelectAuxRow.frame_arrays _ _ _ _ _ _ _ _ TLS Frame eq_refl NZ). split.
       - intro Framed. destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Limit & _).
         exact (SelectAuxEntry.entry_arrays _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ready
           (limit_apart w md c base base [] [] Ready ltac:(constructor)) High Limit Align Area Image Test Framed
           (loaded_origin _ _ _ _ v _ _ "c"%string _ Ready Origins Full Fn Plan (or_intror (or_introl eq_refl)) (Origin Framed))).
       - eapply private_aux with (low:=stack s+8) (u:=s); [| | |exact Meta|exact Map|].
         + pose proof (proj1 (chain_bounds _ _ _ _ _ _ Chain)). lia.
         + rewrite <- TLS. exact (caller_shape _ _ _ _ _ _ _ _ Valid Ready Origins Back Links Pages Init Chain Count Floor).
         + unfold top_link in *. now rewrite TLS.
         + intros x X Away _. apply Safe; [right; lia|now rewrite TLS]. }
  apply (frame_words _ _ _ _ _ _ _ _ TLS Frame eq_refl NZ). split.
  - intros Framed i I.
    destruct (loaded_origin _ _ _ _ v _ _ "c"%string _ Ready Origins Full Fn Plan (or_intror (or_introl eq_refl)) (Origin Framed))
      as (_ & _ & _ & _ & Total & _).
    eapply classified_more with (K:=K); [exact Meta| |auto|eapply SelectMapEntry.entry_words; [exact Args|exact Image|exact Test|exact Framed|]].
    + intros x obj Live At. split; [exact Live|now exists obj].
    + unfold ordinary,word_at in I. unfold word_at,entry_plan,share_param_lowers in Total.
      pose proof (read_at_range S32 (bytes v) (word_at v (word_at v (frame_link rc s+8))+36)) as A.
      pose proof (read_at_range S32 (bytes v) (word_at v (word_at v (frame_link rc s+8))+40)) as B.
      unfold word_at in A,B. destruct (shared_flights f); cbn [pl_frame fr_roots] in Total; lia.
  - eapply saved_map; [split|exact Meta|intros; apply Safe; [right; lia|assumption]].
    + exact (caller_shape _ _ _ _ _ _ _ _ Valid Ready Origins Back Links Pages Init Chain Count Floor).
    + unfold top_link in *. now rewrite TLS.
Qed.
