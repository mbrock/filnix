(** The processor can enter a helper or write the heap at an
    instruction boundary. We recover the bounds of the collector's
    whole walk from the active frame and the suspended callers. *)
From Backend Require BufferedAccess BufferedBase FixedSender.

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
(** The collector reads a row of words just above the frame link.
    We bound the whole row, including the slots that no temporary
    uses, by counting the bytes the allocator reserves for it. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Maps.
From Nanofil Require Validate.
From Backend Require Import Plan Layout Regs Amd64Layout Amd64Lowering Amd64Survives Amd64StaticUsesLines
  Amd64Machine Amd64Word Amd64Memory Amd64Step SelectTerms SelectRep SelectRuntime SelectMap SelectMapOrigin SelectMapOuter.
From Backend Require RegsProof SelectRoots SelectTrace.
Local Open Scope Z_scope.
From Backend Require Import Amd64Flow SelectMapStack SelectMapBounds.
From Backend Require RootSaved ProviderRoot PacketRoot PacketTransfer ProviderLoan.
From Backend Require ColdOrigin RootScan BufferBody.
Lemma origins_access w md c : BufferedAccess.ready w md c -> origin_tables w md (call_machine c).
Proof. intro R. apply entry_origins,BufferedAccess.preserve. assumption. Qed.
Lemma frozen_handles_access w md c : BufferedAccess.ready w md c ->
  forall k i, handle_pins (registered_frame w) k i -> frozen (private (registered_frame w)) (call_machine c) (addr i).
Proof.
  intro R. destruct R as (_ & _ & _ & _ & [G|[Label Body]]).
  - exact (RootScan.frozen_handles _ _ _ G).
  - destruct (BufferBody.roots _ _ _ Body) as (K & ro & _ & _ & _ & _ & _ & Handles & _).
    intros k i Pin. exact (proj1 (Handles k i Pin)).
Qed.
Lemma stack_word_access w md c u p : BufferedAccess.ready w md c -> FixedSender.backed c u ->
  limit (call_machine c) - stack_slack <= p -> p <= stack (call_machine c) -> accessible S64 p u = true.
Proof.
  intros R Back Low High. apply all_mapped_spec. intros i I. change (0 <= i < 8) in I.
  rewrite Back by (unfold BufferedOrigin.lent; rewrite (proj1 R); apply SelectRetained.lent_stack; cbn [PacketTransfer.physical call_machine]; lia).
  destruct (BufferedAccess.limits _ _ _ R) as (_ & _ & M & _). apply M. left. lia.
Qed.
Lemma loaded_origin_access w md rt c v f pl which o :
  BufferedAccess.ready w md c -> origin_links w rt -> metadata_kept w (call_machine c) v ->
  In (IFunc f) md -> Abi.lower_function (Abi.module_symbols md) f = Some pl ->
  In which ["n"%string;"c"%string] -> symbol_address rt (origin_label (name_text (fn_name f)) which) = Some o ->
  loaded w v o (entry_plan f pl).
Proof.
  intro Ready. apply SelectMapOrigin.loaded_origin_by,BufferedAccess.preserve. assumption.
Qed.
Theorem linked_row_access w md c v f pl rc s floor o :
  let base := call_machine c in let sy := Abi.module_symbols md in
  Validate.valid md = Some true -> In (IFunc f) md ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  BufferedAccess.ready w md c -> FixedSender.backed c v -> loaded w v o (entry_plan f pl) ->
  limit base - stack_slack <= floor <= at_slot s (depth rc) -> stack s <= stack base ->
  (stack base+8 <= tls base \/ tls base+thread_reserve <= floor) ->
  frame_map w v (tls base) floor (frame_link rc s) o /\ covered_row base v (frame_link rc s) o.
Proof.
  intros base sy Valid Fn Plan Ctx Ready Map Origin Range High Apart.
  destruct (row_bounds _ _ _ _ Valid Fn Plan Ctx) as [[Size Depth] _].
  destruct (SelectRoots.root_prefix _ _ _ Plan) as (pre & post & _ & Len & _). rewrite Zlength_correct in Len.
  split.
  2: { intros x At. left. left. destruct Origin as (_ & _ & _ & _ & Total & Sites & Locals).
       destruct At as [Header|(i & I & At)]; unfold frame_link,at_slot in *; [lia|].
       unfold ordinary in I. rewrite Total,Sites,Locals in I.
       change (0 <= i < SelectRoots.count (entry_plan f pl)) in I. lia. }
  pose proof (stack_word_access _ _ _ _ (frame_link rc s) Ready Map) as P.
  pose proof (stack_word_access _ _ _ _ (frame_link rc s+8) Ready Map) as Q.
  eapply loaded_frame; [exact Plan|exact Origin| |apply P|apply Q| |].
  all: unfold frame_link,at_slot,thread_reserve in *; fold base; try lia.
  - pose proof (proj2 (proj1 (proj2 (proj2 (proj2 (proj2 (BufferedAccess.limits _ _ _ Ready))))))) as Buffer.
    destruct Origin as (_ & _ & _ & _ & Total & Sites & Locals).
    split.
    + split; [lia|]. intros x X InBuffer. apply (proj2 (Buffer x InBuffer)). fold base. lia.
    + intros i I. unfold ordinary in I. rewrite Total,Sites,Locals in I.
      change (0 <= i < SelectRoots.count (entry_plan f pl)) in I.
      split; [lia|]. intros x X InBuffer. apply (proj2 (Buffer x InBuffer)). fold base. lia.
  - intros i I. apply (stack_word_access _ _ _ _ _ Ready Map); fold base; lia.
Qed.
Theorem suspended_shape_access w md rt b c cs s v ls floor :
  let base := call_machine c in let h := top_link s s in
  Validate.valid md = Some true -> BufferedAccess.setup w md c b -> origin_links w rt -> FixedSender.backed c v ->
  surviving base v -> outer_mapped base v -> metadata_kept w base v ->
  chain md (call_machine b) cs s v ls -> Forall2 (SelectSuspended.caller md rt v) cs ls ->
  limit base - stack_slack <= floor <= stack s+8 ->
  (stack base+8 <= tls base \/ tls base+thread_reserve <= floor) ->
  covered_shape w base v floor h (word_at v (h+8)).
Proof.
  intros base h Valid Ready Honest Map Links Outer Meta Chain. unfold h. clear h.
  pose proof (BufferedAccess.public _ _ _ _ Ready) as G.
  pose proof (proj1 (BufferedAccess.private_root _ _ _ _ Ready)) as LowBase. fold base in LowBase.
  destruct (BufferedAccess.private_root _ _ _ _ Ready) as (_ & _ & Thread & _ & Top0 & _).
  induction Chain as [v|lf pd cs parent before u addr v links pl rc sy f
    Chain IH Plan Ctx Body Range Order TLS Limit Top Regs Keep Args Bounds Link].
  - intros _ Low _. destruct (BufferedAccess.callers _ _ _ G) as [K Roots].
    destruct (outer_shape _ _ _ (proj1 (proj1 (proj1 (import_map _ _ _ _) Roots))) Links Outer Meta) as [Shape Cover].
    replace (top_link (call_machine b) (call_machine b)) with (top base) by (unfold top_link,base in *; rewrite Thread; now symmetry).
    split; [apply (lower_floor _ _ _ (stack base+8)); [lia|exact Shape]|exact Cover].
  - intros All Low Apart. rewrite pushed_stack in Low by lia.
    remember (if rc_framed rc then frame_link rc parent :: links else links) as nodes eqn:Eq.
    destruct nodes as [|p tail]; inversion All as [|? ? ? ? Head Rest]; subst.
    destruct Head as (Fn & _ & Framed & which & Kind & Origin).
    pose proof (Framed _ _ Plan Ctx) as Frame. rewrite Frame in Eq. injection Eq as Node Tail. subst p tail.
    destruct (Link Frame) as [NZ Away]. pose proof (body_frame _ _ _ _ _ Body) as Saved.
    assert (Head : top_link (push_address u addr) (push_address u addr) = frame_link rc parent).
    { unfold top_link at 1. rewrite pushed_tls,TLS. rewrite (frame_top _ _ _ Saved),Frame in Top. exact Top. }
    rewrite Head. apply add_row; [exact NZ| |].
    + eapply linked_row_access; [exact Valid|exact Fn|exact Plan|exact Ctx|exact G|exact Map| | | |exact Apart].
      * eapply loaded_origin_access; eassumption.
      * rewrite <- (proj1 (proj2 Saved)). fold base. lia.
      * pose proof (proj1 (chain_bounds _ _ _ _ _ _ Chain)). fold base. lia.
    + assert (Private : private_word rc parent (frame_link rc parent)).
      { right. left. exists (top_link parent parent). split; [|exact Away].
        right. right. right. right. right. rewrite Frame. left. split; reflexivity. }
      unfold prior_origin. assert (Prev : word_at v (frame_link rc parent) = top_link parent parent).
      { unfold word_at. rewrite (read_at_agree S64 _ _ _ (Keep _ Private)). now apply frame_parent. }
      rewrite Prev. apply IH; try assumption; lia.
Qed.

(** A function that cannot trigger collection may leave the thread
    link alone. In that case the collector starts with the caller and
    never sees the function's own slots. *)
Theorem body_shape_access w md rt b c cs s v ls floor f pl rc :
  let base := call_machine c in let h := top_link base v in let sy := Abi.module_symbols md in
  Validate.valid md = Some true -> BufferedAccess.setup w md c b -> origin_links w rt -> FixedSender.backed c v ->
  surviving base v -> outer_mapped base v -> metadata_kept w base v ->
  chain md (call_machine b) cs s v ls -> Forall2 (SelectSuspended.caller md rt v) cs ls ->
  In (IFunc f) md -> Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  frame rc s v -> (rc_framed rc = true -> h <> 0 /\ loaded w v (word_at v (h+8)) (Amd64Survives.entry_plan f pl)) ->
  limit base - stack_slack <= floor <= at_slot s (depth rc) -> floor <= stack s+8 ->
  (stack base+8 <= tls base \/ tls base+thread_reserve <= floor) ->
  covered_shape w base v floor h (word_at v (h+8)).
Proof.
  intros base h sy Valid Ready Honest Map Links Outer Meta Chain All Fn Plan Ctx Frame Record Range SP Apart.
  pose proof (suspended_shape_access _ _ _ _ _ _ _ _ _ _ Valid Ready Honest Map Links Outer Meta Chain All
    (conj (proj1 Range) SP) Apart) as Callers.
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & _ & TLS).
  destruct (BufferedAccess.private_root _ _ _ _ Ready) as (_ & _ & Thread & _).
  pose proof (proj1 (BufferedAccess.private_root _ _ _ _ Ready)) as LowBase.
  assert (Top : h = top_link s v) by (unfold h,top_link,base; now rewrite TLS,Thread).
  rewrite (frame_top _ _ _ Frame) in Top. destruct (rc_framed rc) eqn:Linked; [|now rewrite Top].
  destruct (Record eq_refl) as [NZ Loaded]. apply add_row; [exact NZ| |].
  - rewrite Top in Loaded |- *. exact (linked_row_access _ _ _ _ _ _ _ _ _ _ Valid Fn Plan Ctx (BufferedAccess.public _ _ _ _ Ready) Map Loaded Range ltac:(lia) Apart).
  - unfold prior_origin. rewrite Top. unfold word_at at 1 3. now rewrite (frame_parent _ _ _ Frame Linked).
Qed.
Lemma active_shape_access w md os rt (a : addresses rt (output_lines os)) b c s l u K ro arrays :
  let base := call_machine c in let h := top_link base u in
  validated md -> BufferedAccess.setup w md c b -> origin_links w rt -> FixedSender.backed c u ->
  In (IFunc (lf_fn (lc_frame l))) md -> active_frame w md os a b s l u ->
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
  destruct (BufferedAccess.private_root _ _ _ _ Ready) as (_ & _ & Thread & Lim & _).
  rewrite Thread in TLS. rewrite Lim in Limit.
  pose proof (BufferedAccess.public _ _ _ _ Ready) as G.
  pose proof (exit_limit _ _ _ Area) as Low. pose proof (exit_nonneg _ _ _ Area) as Depth.
  pose proof (proj1 (proj2 Frame)) as SP.
  eapply body_shape_access; [exact Valid|exact Ready|exact Origins|exact Map|exact Links|exact Outer|exact Meta|
    exact Chain|exact Parents|exact Fn|exact Plan|exact Ctx|exact Frame| |unfold stack_slack; lia|unfold at_slot in *; lia|].
  - intro Framed. destruct (current_origin _ _ _ _ _ _ _ _ State _ _ Plan Ctx Framed) as (which & Kind & Symbol).
    unfold h,top_link,base. rewrite <- TLS. fold (top_link s u). rewrite (frame_top _ _ _ Frame),Framed.
    split; [|eapply loaded_origin_access; eassumption].
    pose proof (proj1 (exit_link _ _ _ Area Framed)). pose proof (exit_low _ _ _ Area). unfold frame_link,at_slot. lia.
  - pose proof (proj1 (proj2 (BufferedAccess.limits _ _ _ G))). unfold base,thread_reserve,stack_slack in *. lia.
Qed.
Lemma push_map_access w md os rt (a : addresses rt (output_lines os)) b c s l u K ro arrays v :
  let base := call_machine c in
  validated md -> BufferedAccess.setup w md c b -> origin_links w rt -> FixedSender.backed c u ->
  In (IFunc (lf_fn (lc_frame l))) md -> active_frame w md os a b s l u ->
  retained_on w md c l u K ro arrays -> mapped_slots w base K (lc_mem l) u ->
  mapped v = mapped u -> metadata_kept w u v -> top_link s v = top_link s u ->
  (forall p, stack u <= p -> ~ cc base p -> bytes v p = bytes u p) -> mapped_slots w base K (lc_mem l) v.
Proof.
  intros base Valid Ready Origins Back Fn State Heap (Pages & Words & Arrays) Map Meta Top Same.
  destruct (active_shape_access _ _ _ _ a _ _ _ _ _ _ _ _ Valid Ready Origins Back Fn State Heap Pages) as [[End Shape] _].
  destruct (BufferedAccess.private_root _ _ _ _ Ready) as (_ & _ & Thread & _).
  pose proof (proj1 (BufferedAccess.private_root _ _ _ _ Ready)) as LowBase.
  destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & _).
  assert (Head : top_link base v = top_link base u).
  { unfold top_link,base. rewrite <- Thread,<- (proj2 (proj2 (chain_bounds _ _ _ _ _ _ Chain))). exact Top. }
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
  refine (proj2 (helper_map w c u v K K _ (lc_mem l) _ (conj (conj End Shape) Words) Meta _ _ _ (fun _ _ H => H))).
  - intros p o Link. split; [apply (Row _ _ Link); lia|]. split; [intros; apply (Row _ _ Link); lia|].
    intros _ i I. destruct (Shape _ _ Link) as (Lo & _ & _ & [_ Slots] & _).
    destruct (Slots i I) as [_ Away]. split; [|unfold accessible; now rewrite Map].
    apply read_at_agree. intros j J. cbn in J. apply Same; [destruct I; lia|apply Away; lia].
  - intros _. change (accessible S64 (h+8) v = true). rewrite (proj2 (Row _ _ First (h+8) ltac:(lia))).
    exact (proj1 (proj2 (proj2 (Shape _ _ First)))).
  - intros x obj Keep At. split; [exact Keep|now exists obj].
Qed.

(** The ordinary entry proof already supplies the collector's stack and root facts. *)
Definition origins w md c R := origins_access w md c (BufferedAccess.ordinary _ _ _ R).
Definition frozen_handles w md c R := frozen_handles_access w md c (BufferedAccess.ordinary _ _ _ R).
Definition stack_word w md c u p R := stack_word_access w md c u p (BufferedAccess.ordinary _ _ _ R).
Definition loaded_origin w md rt c v f pl which o R :=
  loaded_origin_access w md rt c v f pl which o (BufferedAccess.ordinary _ _ _ R).
Definition linked_row w md c v f pl rc s floor o valid fn plan ctx R :=
  linked_row_access w md c v f pl rc s floor o valid fn plan ctx (BufferedAccess.ordinary _ _ _ R).
Definition suspended_shape w md rt b c cs s v ls floor valid R :=
  suspended_shape_access w md rt b c cs s v ls floor valid (BufferedAccess.prepared _ _ _ _ R).
Definition active_shape w md os rt a b c s l u K ro arrays valid R :=
  active_shape_access w md os rt a b c s l u K ro arrays valid (BufferedAccess.prepared _ _ _ _ R).
Definition push_map w md os rt a b c s l u K ro arrays v valid R :=
  push_map_access w md os rt a b c s l u K ro arrays v valid (BufferedAccess.prepared _ _ _ _ R).
