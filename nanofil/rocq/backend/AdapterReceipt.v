(** The callee supplies one memory after releasing its local objects.
    We use that memory both to recover the saved [[root]] words and
    to advance the caller's IR. *)

From Stdlib Require Import List ZArith Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps Dominance Single ExternalMachine.
From Backend Require Import Asm Plan Layout Emit Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64File Amd64AuditCompiler Amd64AllocatedHome Amd64StaticUsesLines Located LocatedAllocation
  Gimso SelectRep SelectFile SelectFragment SelectStack SelectCall SelectDriver SelectInv SelectMoves SelectResult
  SelectRetained SelectProjection SelectInvoke OpenIR OpenLocated OpenReplay SelectImportRoots
  SelectImportFrame SelectImport SelectImportEntry SelectImportResume SelectImportResult SelectReservation SelectRelease SelectImportPacket SelectImportLane SelectThunkExit.
From Backend Require SelectRuntime SelectFramed SelectContext SelectFramedSafety SelectRebind SelectMapChain SelectMapOuter SelectMapLocal SelectStubRoots SelectAuxDelivery.
From Backend Require SelectLocalState SelectLocalPrefix SelectLibraryRoom SelectLibraryLocals InitialCaps SelectBank.
From Backend Require RootSaved ProviderRoot PacketRoot ImageOrigin RootRestore RootDelivery RootMoves ColdOrigin History.
From Backend Require AdapterLocals SplitDelivery SplitMoves.
Import ListNotations.
Local Open Scope Z_scope.

(** A library routine and a compiled function restore the same registers
    and stack links. Each must separately account for the caller's local
    objects, the rows in older frames and the space for future allocations. *)
Lemma restore_delivery {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge c root l site b xs o m u entry parent before
    pl rc ls K ro arrays dest k pc v y (loan : Z -> Prop) K' ro' arrays' :
  let private := call_machine root in
  let base := call_machine c in let lf := lc_frame l in let f := lf_fn lf in let pm := lo_place (layout_of md) f in
  let inner := SelectImport.invoke b xs (lc_mem l) u k in let child := call_machine inner in
  let links := frame_link rc parent :: ls in let F := SelectContext.Context base (ImageOrigin.lent c) k links (local_projection md (waiting_calls l site) links (lc_mem l) base child) K ro arrays (SelectRep.args_of (callee b)) in
  let pop := import_pop (site_args site) in
  let D := SelectStubRoots.snapshot md (waiting_calls l site) links c inner (SelectRuntime.registered_frame w) loan K in
  let W := SelectRuntime.rebind w D in
  program_ok md ge -> RootSaved.setup w md c root -> callers_linked w private child child -> open_reached LinkedIR.E_boundary md ge c l -> open_replay LinkedIR.E_boundary md ge c l ->
  frame_ready l -> balance w true c lf (lc_callers l) m -> SelectLocalState.live w md c l before ->
  SelectLibraryLocals.scoped (waiting_calls l site) (lc_mem l) m ->
  (local_objects f <> [] -> SelectLocalPrefix.declarations (site_rest site) <> [] -> forall low n,
    fst (SelectRuntime.local_space w) <= low -> SelectLocalSpace.room (low,snd (SelectRuntime.local_space w)) (lc_mem l) n ->
    SelectLocalSpace.room (low,snd (SelectRuntime.local_space w)) m n) ->
  external_site ge (config_of (layout_of md) l) site ->
  map_option (arg_x ge (view pm (lf_store lf))) (site_args site) = Some xs -> LinkedIR.accepted OutsideStep ge site xs (lc_mem l) o m ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> frame_link rc parent <> 0 -> home_of pm rc dest ->
  site_result site = binding_of rc dest ->
  active_frame w md os a root parent l before -> PacketRoot.backed c before ->
  suspended md private (lc_callers l) parent before ls rc entry entry ->
  stack entry + 8 + pop = get_reg S64 RBP entry - depth rc -> 0 <= pop <= stack_slack - 16 ->
  thunk_saves entry child -> tls child = tls base -> top_link base child = top_link entry entry ->
  chain md private (waiting_calls l site) entry child links ->
  (chain md private (lc_callers l) parent before ls /\ waiting_all w md K (lc_mem l) ro before (lc_callers l) ls /\ SelectRuntime.metadata_kept w base before) ->
  retained_on w md c l child K ro arrays -> SelectRuntime.origin_links w rt ->
  (forall x, stack entry - 24 <= x < stack base + 8 -> ~ loan x) ->
  SelectFramedSafety.valid_context w F inner ->
  bytes y = bytes v -> mapped y = mapped v -> get_reg S64 RBP y = get_reg S64 RBP child ->
  (forall r, In r callee_saved_hregs -> get_reg S64 (home_register r) y = get_reg S64 (home_register r) child) ->
  top_link child v = top_link child child -> callers_linked W base child v ->
  caller_registers m y K' ro' (type_of rc dest) k o ->
  (forall p, o = Ret (WPtr p) -> SelectRuntime.home_lower W K' m ro' y (get_reg S64 RCX y) (ptr_cap p)) ->
  SelectContext.retained W base m v K' ro' arrays' -> SelectRuntime.lock_state W (bytes v) (tls base) = SelectRuntime.released ->
  PacketRoot.backed c v -> SelectRuntime.word_at v (tls base) = limit base ->
  SelectFramedSafety.returned_slots W F inner v K' m -> holds D W inner m v K' ro' arrays' ->
  saved_words entry y /\ SplitDelivery.adapter_back_at (OutsideStep:=OutsideStep) (result:=result) w md os a ge c root parent rc dest pop pc l site (unwind entry y) m child.
Proof.
  intros private base lf f pm inner child links F pop D W Program Start PrivateLinks Reach Replay Control Bank Live Keep Space Site Args Safe Plan Ctx Framed NZ Home Res
    State Map Suspended SP Room Saves TLS Head Chain (PriorChain & Waiting & Images) Prior Origins Away Context BY MY BP Regs Top
    Child Words Root Heap Lock Back Limit [[Shape Slots] More] Held.
  pose proof (RootSaved.ready _ _ _ _ Start) as Ready.
  pose proof (ProviderRoot.below _ _ (RootSaved.root _ _ _ _ Start)) as Less. fold private base in Less.
  destruct (RootSaved.root _ _ _ _ Start) as (Adapter & (_ & _ & _ & _ & Tls0 & Lim0 & Top0 & _) & _). fold private base in Tls0,Lim0,Top0.
  destruct (PacketRoot.Generic.initial_call _ _ _ Ready) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & args & plan & ctx & k0 & flags & _ & _ & _ & _ & _ & _ & _ & Roots & _).
  pose proof (proj1 (proj1 (proj1 (SelectMap.import_map _ _ _ _) Roots))) as Shape0.
  pose proof (chain_links _ _ _ _ _ _ Chain) as Prefix. rewrite <- Head in Prefix.
  replace (top_link base child) with (top_link child child) in Prefix by (unfold top_link; now rewrite TLS).
  pose proof Saves as (_ & Low & _). pose proof (proj1 (chain_bounds _ _ _ _ _ _ Chain)) as Hi.
  replace (top_link private private) with (SelectRuntime.top base) in Prefix by (unfold top_link;rewrite Tls0;now symmetry).
  pose proof (RootRestore.adapter_older_holds w md c inner (waiting_calls l site) ls (frame_link rc parent) v K _ _ _ _ _ _
    loan Ready ltac:(change (stack child <= stack base); lia) (metadata_at _ _ _ _ _ _ _ _ Prior)
    (outside_at _ _ _ _ _ _ _ _ Prior) Prefix Held) as Old.
  destruct Held as [Private Typed _ Survive _ Rows]. fold child in BP,Regs,Top,Child,Private.
  assert (Scan : SelectMap.mapped_slots w base K' m v).
  { split.
    2: { split; [exact Slots|]. refine (SelectAuxDelivery.resume_arrays w base child K (lc_mem l) v K' m _ TLS _ Survive
           (metadata_at _ _ _ _ _ _ _ _ Prior) (SelectContext.metadata_intact _ _ _ _ _ _ _ Heap) (proj2 (proj2 (proj2 Context))) _ More).
         - fold base in Hi. lia.
         - unfold top_link in Top |- *. now rewrite TLS in Top. }
    refine (SelectMapOuter.returned_outer w base child v (frame_link rc parent) ls Shape0
      (links_held _ _ _ _ _ _ _ _ (outside_at _ _ _ _ _ _ _ _ Prior)) Prefix Survive _
      (SelectContext.metadata_intact _ _ _ _ _ _ _ Heap) Shape).
    unfold top_link in Top |- *. rewrite TLS in Top at 1. exact Top. }
  assert (Same : forall x, stack entry - 24 <= x < stack base + 8 -> bytes v x = bytes child x /\ mapped v x = mapped child x).
  { intros x X. apply Private. right. split; [change (stack child + 8 <= x < stack base + 8); lia|now apply Away]. }
  split; [apply (saved_after _ _ _ Saves BP); intros; rewrite BY,MY; apply Same; lia|].
  unfold SplitDelivery.adapter_back_at.
  rewrite <- (app_nil_r (release pop)).
  apply release_step; [exact Room|]. intro h. split; [reflexivity|]. split; [reflexivity|].
  set (t := released pop h (unwind entry y)).
  destruct (unwind_saved _ _ _ Saves Regs) as (Base & Kept & Stack).
  assert (Floor : 0 <= get_reg S64 RBP entry - depth rc < size_modulus S64).
  { destruct (here _ _ _ _ _ _ _ _ State) as (q & r & A & B & Body).
    change (Abi.lower_function (Abi.module_symbols md) f = Some q) in A. rewrite Plan in A. injection A as <-.
    change (allocated_context (Abi.module_symbols md) f pl = Some r) in B. rewrite Ctx in B. injection B as <-.
    pose proof Suspended as (_ & _ & _ & _ & _ & _ & _ & Base' & _).
    destruct (body_frame _ _ _ _ _ Body) as (Frame & At & _).
    rewrite Base',Frame. unfold at_slot in At. rewrite <- At. apply get_reg_range. }
  pose proof (released_floor _ h _ _ _ (proj1 Room) Stack SP Floor) as Finished. fold t in Finished.
  assert (Image : bytes t = bytes v /\ mapped t = mapped v /\ forall r, r <> RSP -> get_reg S64 r t = get_reg S64 r (unwind entry y)).
  { unfold t. rewrite released_bytes,released_map. split; [exact BY|]. split; [exact MY|]. intros. now apply released_reg. }
  destruct Image as (B & M & Read).
  assert (Frame : get_reg S64 RBP t = get_reg S64 RBP entry) by (now rewrite Read by discriminate).
  assert (Saved : forall r, In r callee_saved_hregs -> get_reg S64 (home_register r) t = get_reg S64 (home_register r) entry).
  { intros r InR. rewrite Read by (destruct r; discriminate). now apply Kept. }
  assert (Bytes : forall x, stack entry + 8 <= x < stack private + 8 -> bytes t x = bytes entry x).
  { intros x X. rewrite B,(proj1 (Same x ltac:(lia))).
    exact (suspended_stack _ _ _ _ _ _ _ _ Chain x X). }
  pose proof Suspended as (Tail & _ & LowEntry & _ & _ & Thread & Link & _).
  destruct (chain_bounds _ _ _ _ _ _ Tail) as (High & _ & Thread').
  assert (Top' : top_link entry t = top_link entry entry).
  { unfold top_link in Top,Head |- *. rewrite B. rewrite TLS in Top. rewrite Thread,Thread',Tls0 in Head |- *. exact (eq_trans Top Head). }
  assert (Change : private_change base v t) by (intros x _; now rewrite B,M).
  assert (Meta : SelectRuntime.metadata_kept w v t) by (intros x _; now rewrite B,M).
  assert (New : callers_linked w private child t).
  { eapply keep_nodes_metadata with (u:=v) (c:=root); [exact Meta| |intros;now rewrite B].
    refine (RootRestore.survive_links w root child v _ Survive PrivateLinks). intros x X.
    destruct (metadata_at _ _ _ _ _ _ _ _ Prior x X) as [P Q], (SelectContext.metadata_intact _ _ _ _ _ _ _ Heap x X) as [R S].
    exact (conj (eq_trans R (eq_sym P)) (eq_trans S (eq_sym Q))). }
  assert (Mapped : PacketRoot.backed c t) by (unfold PacketRoot.backed; now rewrite M).
  pose proof (restored_frame w md os a root l parent before ls pl rc entry child t State (RootSaved.backing _ _ _ _ Start _ Map) (RootSaved.backing _ _ _ _ Start _ Mapped) Plan Ctx Framed NZ Suspended
    ltac:(intros; apply Bytes; unfold private in *; lia) Frame Top' Saved ltac:(now rewrite Finished,Frame) New ltac:(fold private;congruence)
    ltac:(unfold top_link in Head,Link |- *; rewrite Thread,Thread',Tls0 in Head; fold private; rewrite Thread',Tls0 in Link |- *; congruence)
    ltac:(fold private;rewrite Tls0,Lim0;unfold SelectRuntime.word_at; rewrite B; exact Limit)) as Restored.
  assert (Older : chain md private (lc_callers l) parent t ls) by (eapply chain_above; [exact Tail|intros; apply Bytes; lia]).
  assert (Size : waiting_all w md K' m ro' t (lc_callers l) ls).
  { refine (SelectLibraryLocals.restore_older_scoped _ _ _ _ _ _ _ _ _ _ _ _ _ child _
      (resume_frame_at site lf (lf_store lf),mkPending (site_result site) None) (frame_link rc parent) PriorChain Waiting _ _ _ _ _).
    - intros x X. destruct (Images x X) as [A C], (SelectContext.metadata_intact _ _ _ _ _ _ _ Heap x X) as [E G].
      rewrite B,M. exact (conj (eq_trans E (eq_sym A)) (eq_trans G (eq_sym C))).
    - intros x X. rewrite Bytes by (fold base in X; lia). apply (proj1 (proj2 (proj2 (proj2 Suspended)))).
      destruct (here _ _ _ _ _ _ _ _ State) as (p & q & A & C & Body).
      change (Abi.lower_function (Abi.module_symbols md) f = Some p) in A. rewrite Plan in A. injection A as <-.
      change (allocated_context (Abi.module_symbols md) f pl = Some q) in C. rewrite Ctx in C. injection C as <-.
      destruct Suspended as (_ & _ & _ & _ & Bounds & _). pose proof (suspended_floor _ _ _ (body_frame _ _ _ _ _ Body) Bounds). fold base in X. lia.
    - intros x cap Slot. unfold SelectRuntime.word_at. rewrite B.
      eapply home_change; [exact (Typed x cap (or_intror Slot))|reflexivity|auto|auto|auto|exact Meta].
    - intros d H. exact (Rows d (or_intror H)).
    - intros i n Row. apply Keep. destruct Row as (j & g & pd & x & sz & Pos & Dcl & At). exists (S j),g,pd,x,sz. auto. }
  split; [exact Bank|].
  enough (Out : exists st, let next := resume_at l site m st in open_lstep OutsideStep ge (layout_of md) l next /\ open_reached LinkedIR.E_boundary md ge c next /\ open_replay LinkedIR.E_boundary md ge c next /\ frame_ready next /\ fragment result a root ge (layout_of md) (RootMoves.resumed w md os a c root t parent next) (rfast_result rc Registers (channels_of dest)) (pc+length (release pop))%nat next t).
  { destruct Out as (st & Step & Path & Replay2 & Control2 & Run). exists st. refine (conj Step (conj Path (conj Replay2 (conj Control2 _)))).
    rewrite app_nil_r. eapply conclude; [exact Run|]. intros dst last z Post. split; [exact Post|]. intros x X. rewrite (proj1 (proj2 (proj2 Post)) x X),B. unfold RootSaved.window in X. fold private base in X. exact (proj1 (Same x ltac:(lia))). }
  refine (SplitMoves.resume_import w md os a ge c root l site xs o m t child parent pl rc ls K' ro' arrays' dest k _ Program Start Reach Replay
    Control _ (or_introl Site) Args Safe Plan Ctx Framed Home Res Restored Mapped Older Size _ _ Origins
    (SelectMapLocal.same_words _ _ _ _ _ _ B M Scan) ltac:(rewrite B; exact Lock) _ _).
  - intro st. refine (AdapterLocals.restore_locals_scoped w md os rt a c root l site parent before t m st pl rc ls child K' ro'
      State (direct_at _ _ (proj1 (proj2 Site))) Live Plan Ctx (SelectLocalState.active_base _ _ _ _ (here _ _ _ _ _ _ _ _ Restored)) _ (fun _ => Keep) Space _ _).
    + destruct (here _ _ _ _ _ _ _ _ State) as (q & r & A & C & Body).
      change (Abi.lower_function (Abi.module_symbols md) f = Some q) in A. rewrite Plan in A. injection A as <-.
      change (allocated_context (Abi.module_symbols md) f pl = Some r) in C. rewrite Ctx in C. injection C as <-.
      destruct (body_frame _ _ _ _ _ Body) as (_ & SP' & _). destruct Suspended as (_ & _ & _ & SameEntry & _).
      intros d [Range] _ _. apply read_at_agree. intros i I. change (0 <= i < 8) in I.
      unfold at_slot in *. rewrite Bytes by lia. apply SameEntry. lia.
    + intros x cap Slot. unfold SelectRuntime.word_at. rewrite B.
      eapply home_change; [exact (Typed x cap (or_intror Slot))|reflexivity|auto|auto|auto|exact Meta].
    + intros d H. exact (Rows d (or_intror H)).
  - intros x cap Slot. unfold SelectRuntime.word_at. rewrite B.
    eapply home_change; [exact (Typed x cap (or_intror (or_introl Slot)))|reflexivity|auto|auto|auto|exact Meta].
  - set (last := mkLConfig lf (lc_callers l) m (lc_fuel l)).
    assert (World : retained_on w md c last v K' ro' arrays').
    { destruct Heap as [Hist Locks Caches Storage Data Apart Shadows Info].
      constructor; [exact Hist|exact Locks|exact Caches|exact Storage|exact Data| | |exact Info|exact Old|].
      - exact (proj2 (SelectRebind.apart_same w _ _ _ _ _ _) Apart).
      - exact (proj2 (SelectRebind.rules_same w _ _ _ _ _ _) Shadows).
      - intros d D0. destruct (hidden_at _ _ _ _ _ _ _ _ Prior d D0) as [e F0]. exists e.
        assert (Ok : regions_ok (lc_mem l)) by exact (conj (proj1 Replay) (proj1 (proj2 Replay))).
        pose proof (proj2 Safe Ok) as Boundary.
        apply (proj1 (LinkedIR.lifetimes site (lc_mem l) o m Boundary) d _ F0). left. discriminate. }
    exists last. split; [reflexivity|exact (retained_change_by _ _ _ _ _ t _ _ _ (ColdOrigin.source_preservation w md c (proj2 (ColdOrigin.source_entry _ _ _) (or_intror Ready))) World M Change)].
  - destruct Words as [Words|[Width [Clear Value]]].
    2: { right. split; [exact Width|]. split; [now rewrite Read by discriminate|].
         rewrite Value. unfold t. now rewrite released_reg by discriminate. }
    left.
    destruct dest as [channel|lane d|]; [|destruct lane; destruct o as [[x|p|]| | | | | | | |]; unfold t,released; destruct (pop >? 0); exact Words|contradiction].
    cbn [type_of] in Words |- *.
    assert (Normal : exit_registers K' ro' m (Returned k) y o).
    { destruct channel as [[d|]|d]; cbn [result_type destination_type] in Words; try destruct (temp_is_w rc d); exact Words. }
    assert (After : exit_registers K' ro' m (Returned k) t o).
    { destruct o as [[x|p|q z]| | | | | | | |]; cbn [exit_registers]; repeat rewrite Read by discriminate; try exact Normal.
      destruct Normal as (Clear & Addr & _). split; [exact Clear|]. split; [exact Addr|].
      refine (proj1 (home_evidence w K' m ro' t (get_reg S64 RCX y) (ptr_cap p) _)).
      eapply home_change; [exact (Root p eq_refl)|reflexivity|auto|auto|auto|]. intros i _. now rewrite B,M,BY,MY. }
    destruct channel as [[d|]|d]; cbn [result_type destination_type]; try destruct (temp_is_w rc d); exact After.
  - intros p Eq. rewrite Read by discriminate. eapply home_change; [exact (Root p Eq)|reflexivity|auto|auto|auto|].
    intros i _. now rewrite B,M,BY,MY.
Qed.

From Backend Require Import Amd64ProcedureLoop Amd64LoopGuard SelectLayout SelectRoutes SelectImportExit
  SelectOutsideCall SelectRouting SelectReturn.
From Backend Require SelectRun SelectImportSegment BufferEntry RootSegment RootKind RootCut RootCarry Ledger AdapterCases.
Local Open Scope nat_scope.
Section Return.
Context {E : OpenIR.effect} {result : FileCall.exit_contract} (Local : local_exit result).
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (c root : function_call).
(** The thunk restores its saved registers before the caller moves
    the result. The caller takes its IR step after releasing the stack
    space it reserved for arguments. *)
Theorem leave mode parent rc dest pop resume l call exit y initial start u m entry child :
  let last := resume + length (release pop ++ rfast_result rc Registers (channels_of dest)) in
  let rel := rep os md (RootDelivery.indexed_with w md os a ge root true E mode) in
  forall test : PacketRoot.adapter c = true, RootCut.current w md os a ge true (RootKind.support w md os a mode) [] c root initial start u ->
  open_reached E md ge c l -> Ledger.account w (call_memory c) (lc_mem l) -> History.paid w (lc_mem l) m ->
  (forall x, RootSaved.window c root x -> bytes child x = bytes u x) ->
  SelectImportSegment.straight md os resume (release pop ++ rfast_result rc Registers (channels_of dest)) ->
  ordinary_cut os md last -> (forall m st, exists y, site os md y (resume_at l call m st) last) ->
  SelectImportSegment.straight md os exit SelectThunkExit.epilogue ->
  (24 <= stack entry)%Z -> (limit (call_machine root) - stack_slack + 24 <= stack entry <= stack (call_machine root))%Z ->
  line_at a (caller_pc entry) = Some resume ->
  saved_words entry y /\ SplitDelivery.adapter_back_at (OutsideStep:=E) (result:=result) w md os a ge c root parent rc dest pop resume l call (SelectThunkExit.unwind entry y) m child ->
  run_by mode (OutsideStep:=E) BufferEntry.owned result ge (layout_of md) (cuts os md)
    (AdapterCases.either E w md os a ge mode c) c (cuts os md exit) l exit y.
Proof.
  intros last rel Adapter Inv Actual Account Paid Same Straight Cut Site [At Quiet] Low Range Addr [Saved Done].
  apply as_tree. refine (SelectRun.carry_path a E E _ _ result result ge (layout_of md) c (cuts os md) rel _ l _ l exit y
    (fun _ _ _ _ _ h => h) _ (fun _ _ _ _ _ h => h) _ (rt_refl _ _ _)).
  { intros next j v _ [Here Now]. split; [reflexivity|]. split; [exact Here|]. left. now exists root. }
  apply as_tree.
  pose proof Inv as [Ready _ _ _ _ _ _ Anchor _ _ _ _ _].
  pose proof (RootCarry.setup _ _ _ _ _ _ Adapter _ Ready Anchor) as Setup.
  destruct (RootCarry.lookup _ _ _ _ _ _ Adapter _ Anchor) as (apc & PC & Here).
  pose proof (return_to_caller (result:=result) a root ge (layout_of md) l exit resume entry y Low Range Saved Addr) as Ret.
  pose proof (RootSegment.adapter_fragment Local c root a ge (layout_of md) _ _ _ _ _ apc (RootSaved.root _ _ _ _ Setup) ltac:(now rewrite PC) Ret) as Run.
  refine (RootDelivery.before_result_by (OutsideStep:=E) a c ge (layout_of md) (cuts os md) rel result mode SelectThunkExit.epilogue exit l y _ _ _ At Quiet Run _).
  - intros line [<-|[<-|[<-|[<-|[<-|[]]]]]] v; apply ordinary_here; discriminate.
  - unfold SelectThunkExit.epilogue. repeat constructor.
  - intros dst mid r j (-> & -> & ->) To. change (j = resume) in To. subst j.
    exact (SplitDelivery.resume Local w md os a ge c root mode parent rc pop resume l call _ initial start u m child dest Adapter Inv Actual Account Paid Same Straight Cut Site Done).
Qed.
End Return.
