(** The caller has passed its arguments but has yet to look up the
    imported function. Every pointer it needs after the call must
    already have a slot that the collector can find. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps Dominance Single ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64File
  Amd64StaticUsesLines Located LocatedAllocation LocatedNeed LocatedLive Gimso SelectRep SelectStack SelectEntry
  SelectCall SelectRuntime SelectDriver SelectRetained SelectLiveness SelectInv SelectLocal OpenIR OpenLocated
  Amd64AuditCompiler OpenReplay SelectImportResult SelectImportRoots.
From Backend Require SelectSuspended SelectMapActive SelectLibraryLocals.
Import ListNotations.
Local Open Scope Z_scope.
From Backend Require RootRecovery RootSaved RootScan RootPush ProviderRoot PacketRoot ColdOrigin.

Lemma after_call_needed E md ge c l site n :
  program_ok md ge -> In (IFunc (call_function c)) md -> open_reached E md ge c l ->
  invocation_at l site ->
  needed (lf_fn (lc_frame l)) (Exec (site_label site) (site_rest site) (site_jump site)) n ->
  ~ In n (result_names (site_result site)) -> needed (lf_fn (lc_frame l)) (lf_at (lc_frame l)) n.
Proof.
  intros (V & Plain & Reads & Env) Ready Reach (i & At & Kind) Need Other.
  destruct (RootRecovery.open_reached_live _ _ _ _ _ V Plain Reads Env Ready Reach) as (state & Inv & _).
  destruct Inv as [g old st ls why pt cs ds mem fuel D M Stack R Cov A].
  cbn [fr_at c_frame config_of frame_of lc_frame lf_fn lf_at] in *. subst pt.
  eapply carry; [exact R|apply instr|exact Need|].
  destruct Kind as [->|[q ->]]; now rewrite ?call_defs,?raw_call_defs.
Qed.

Theorem adapter_stub_live E w md os {rt} (a : addresses rt (output_lines os)) ge c root l site pl rc s u ls entry K ro arrays :
  let outer := call_machine c in let sy := Abi.module_symbols md in let fr := lc_frame l in let f := lf_fn fr in
  let lf := resume_frame_at site fr (lf_store fr) in let cs := waiting_calls l site in let links := frame_link rc s :: ls in
  program_ok md ge -> RootSaved.setup w md c root -> honest w rt -> open_reached E md ge c l ->
  invocation_at l site -> active_frame w md os a root s l u ->
  In (IFunc f) md -> SelectSuspended.call_suffix lf ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc -> rc_framed rc = true ->
  chain md (call_machine root) (lc_callers l) s u ls -> Forall2 (SelectSuspended.caller md rt u) (lc_callers l) ls ->
  suspended md (call_machine root) (lc_callers l) s u ls rc entry entry -> mapped entry = mapped u ->
  (forall p, p < stack entry \/ stack u <= p -> bytes entry p = bytes u p) ->
  limit outer - stack_slack <= stack entry ->
  retained_on w md c l u K ro arrays -> active_demands w md c l u K ro -> caller_demands w md c l u K ro ->
  PacketRoot.backed c u -> SelectMap.mapped_slots w outer K (lc_mem l) u -> lock_state w (bytes u) (tls outer) = released ->
  SelectMap.mapped_slots w outer K (lc_mem l) entry /\
  retained_on w md c l entry K ro arrays /\ lock_state w (bytes entry) (tls outer) = released /\
  Forall2 (SelectSuspended.caller md rt entry) cs links /\ callers_linked w (call_machine root) entry entry /\
  (chain md (call_machine root) (lc_callers l) s u ls /\ waiting_all w md K (lc_mem l) ro u (lc_callers l) ls /\ metadata_kept w outer u) /\ Forall2 (waiting w md K (lc_mem l) ro entry) cs links.
Proof.
  intros outer sy fr f lf cs nodes Program Ready Honest Path Site State Member Suffix Plan Ctx Framed Chain Count
    Saved Map Bytes Low Heap Active Older Back Slots Free.
  destruct (here _ _ _ _ _ _ _ _ State) as (p & q & P & Q & Body).
  change (Abi.lower_function sy f = Some p) in P. rewrite Plan in P. injection P as <-.
  change (allocated_context sy f pl = Some q) in Q. rewrite Ctx in Q. injection Q as <-.
  pose proof Saved as (_ & Intact & Order & Same & Bounds & Thread & Top & _).
  pose proof (body_frame _ _ _ _ _ Body) as Frame.
  pose proof (suspended_floor _ _ _ Frame Bounds) as Floor.
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (Hi & Limit & TLS).
  pose proof (ProviderRoot.below _ _ (RootSaved.root _ _ _ _ Ready)) as Less. fold outer in Less.
  assert (Change : private_change outer u entry) by (intros x X; split; [apply Bytes; lia|now rewrite Map]).
  pose proof (RootSaved.ready _ _ _ _ Ready) as G.
  pose proof (ColdOrigin.source_preservation w md c (proj2 (ColdOrigin.source_entry _ _ _) (or_intror G))) as Pres.
  pose proof (private_metadata_by _ _ _ _ _ Pres Change) as Meta.
  split; [exact (RootScan.push_map _ _ _ _ a _ _ _ _ _ _ _ _ _ (proj1 Program) Ready (linked_origins _ _ Honest)
    Back Member State Heap Slots Map Meta Top (fun p H _ => Bytes p (or_intror H)))|].
  pose proof (retained_change_by _ _ _ _ _ _ _ _ _ Pres Heap Map Change) as New.
  destruct (RootSaved.root _ _ _ _ Ready) as (_ & (_ & _ & _ & _ & Thread0 & Lim0 & Head0 & _) & _).
  destruct (RootSaved.limits _ _ _ _ Ready) as (_ & Apart & _). fold outer in Apart.
  assert (Old : callers_linked w (call_machine root) s entry).
  { refine (keep_nodes_metadata w root s u entry Meta (SelectInv.links _ _ _ _ _ _ _ _ State) _).
    intros p o x Node X. pose proof (proj1 (SelectInv.links _ _ _ _ _ _ _ _ State _ _ Node)). apply Bytes;lia. }
  destruct (RootPush.suspend_links w md rt c root _ s u ls lf (mkPending (site_result site) None) pl rc entry entry Ready Honest
    (metadata_at _ _ _ _ _ _ _ _ New) Chain Count Old
    Member Suffix Plan Ctx
    Framed Frame (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) (current_origin _ _ _ _ _ _ _ _ State _ _ Plan Ctx Framed)
    Saved eq_refl eq_refl eq_refl ltac:(fold outer in Thread0;lia)) as [Parents Links].
  split; [exact New|]. split; [exact (eq_trans (proj2 (PacketRoot.Generic.private_stable _ _ _ G _ _ _ (history_at _ _ _ _ _ _ _ _ Heap) Change)) Free)|].
  split; [exact Parents|]. split; [exact Links|].
  destruct Site as (i & At & Kind).
  unfold active_demands in Active. unfold caller_demands in Older. rewrite At in Active,Older.
  assert (Older2 : suspended_demands w md root l u K ro).
  { change (suspended_demands w md c l u K ro) in Older. unfold suspended_demands in *. cbn zeta in *. unfold top_link in Head0,Older |- *. now rewrite Thread0,Head0. }
  pose proof (waiting_at w md root l u K ro s ls Chain (here _ _ _ _ _ _ _ _ State) Count Older2) as Prev.
  split; [exact (conj Chain (conj Prev (metadata_at _ _ _ _ _ _ _ _ Heap)))|].
  constructor.
  2: {
       apply waiting_all_temps. eapply waiting_change; [exact Chain|exact Prev|reflexivity|apply same_rows|exact Meta|intros; apply Same; lia]. }
  intros plan ctx Lower Alloc n p Class Need Skip Read off LowSlot.
  change (Abi.lower_function sy f = Some plan) in Lower. rewrite Plan in Lower. injection Lower as <-.
  change (allocated_context sy f pl = Some ctx) in Alloc. rewrite Ctx in Alloc. injection Alloc as <-.
  pose proof (after_call_needed _ _ _ _ _ site _ Program (proj1 (PacketRoot.Generic.initial_call _ _ _ G)) Path (ex_intro _ i (conj At Kind)) Need Skip) as Live.
  pose proof (Active n p Class Live ltac:(auto) Read off LowSlot) as Root.
  change (pm_lower (function_placement sy f) n = HSlot off) in LowSlot.
  unfold function_placement in LowSlot. rewrite Plan,Ctx in LowSlot.
  destruct (home_slot _ _ _ n P off (or_intror (conj eq_refl (eq_sym LowSlot)))) as [key Slot].
  replace (frame_link rc s + cx_base (rc_cx rc)) with (get_reg S64 RBP u) by
    (rewrite (proj1 Frame); unfold frame_link,at_slot; lia).
  unfold word_at. rewrite (read_at_agree S64 (bytes entry) (bytes u)).
  - eapply home_change; [exact Root|reflexivity|auto|auto|auto|exact Meta].
  - rewrite (proj1 Frame). apply Intact. left. now exists key,off.
Qed.

From Stdlib Require Import List ZArith Lia.
From Backend Require Import Amd64Machine Amd64Word SelectRep SelectStack SelectInv SelectRuntime SelectRetained.
Local Open Scope Z_scope.
Lemma widen w outer base entry : stack base < stack outer ->
  (forall p o, linked_frame outer (saved_origin outer) p o -> stack outer+8 <= p) ->
  surviving outer base -> top base = top outer -> callers_linked w base entry entry -> callers_linked w outer entry entry.
Proof.
  intros Lower Bound Start Same Links.
  assert (Prior : forall p o, linked_frame base (saved_origin base) p o -> linked_frame outer (saved_origin outer) p o).
  { intros p o Path. unfold linked_frame,saved_origin in Path |- *. rewrite Same in Path.
    assert (NZ : top outer <> 0) by (induction Path; assumption).
    rewrite (proj2 (Z.eqb_neq _ _) NZ) in Path |- *.
    assert (Words : forall q z, frame_chain outer (top outer) (word_at outer (top outer+8)) q z -> word_at base q = word_at outer q /\ word_at base (q+8) = word_at outer (q+8)).
    { intros q z Seen. unfold surviving,linked_frame,saved_origin in Start. rewrite (proj2 (Z.eqb_neq _ _) NZ) in Start. destruct (Start _ _ Seen) as (A & B & _). auto. }
    induction Path as [N|q z Rest IH N].
    - pose proof (SelectRuntime.current outer _ (word_at outer (top outer+8)) N) as First. now rewrite (proj2 (Words _ _ First)).
    - rewrite (proj1 (Words _ _ IH)) in N. pose proof (SelectRuntime.parent _ _ _ _ _ IH N) as Next.
      now rewrite (proj1 (Words _ _ IH)),(proj2 (Words _ _ Next)). }
  intros p o Path. destruct (Links p o Path) as (Lo & T & Info & Kind & Order).
  split; [assumption|]. split; [assumption|]. split; [assumption|]. split.
  - destruct Kind as [In|Out]; [left;lia|right;now apply Prior].
  - intro NZ. destruct (Order NZ) as [H|H]; [now left|].
    destruct (Links _ _ (SelectRuntime.parent _ _ _ _ _ Path NZ)) as (_ & _ & _ & [In|Out] & _); [lia|].
    right. exact (Bound _ _ (Prior _ _ Out)).
Qed.

(** The indirect call enters another file without a thunk. A fast
    call lends the callee its stack arguments. A generic call sends
    every argument through the thread buffer instead. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps Dominance ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Machine Amd64Memory Amd64Flow
  Amd64File Amd64Procedure Amd64AuditCompiler Amd64AllocatedHome Amd64StaticUsesLines Located LocatedAllocation Gimso
  SelectRep SelectStack SelectCall SelectDriver SelectRuntime SelectRetained SelectLiveness SelectEntry SelectInv
  SelectLocal SelectFramed SelectProjection SelectContext SelectFramedSafety OpenIR OpenLocated OpenReplay
  SelectImport SelectImportResult SelectImportRoots SelectImportEntry SelectStubRoots SelectStubLive SelectIndirectLink.
From Backend Require SelectSuspended SelectCrossCaller SelectCrossMap SelectMapOrigin SelectRelease SelectHomes.
Import ListNotations.
Local Open Scope Z_scope.
From Backend Require RootSaved PacketRoot ProviderRoot ImageOrigin RootTrace RootScan ColdOrigin RootPush.

Theorem protect w md os {rt} (a : addresses rt (output_lines os)) ge c root l site b pl rc s u ls K ro arrays v k symbol xs :
  let base := call_machine c in let f := lf_fn (lc_frame l) in let m := lc_mem l in
  let entry := push_address v k in let inner := mkFunctionCall symbol (callee b) xs m entry in
  let cs := waiting_calls l site in let nodes := frame_link rc s :: ls in
  let F := Context base (ImageOrigin.lent c) k nodes (local_projection md cs nodes m base entry) K ro arrays (args_of (callee b)) in
  let pop := SelectRelease.packet_bytes inner in
  let loan := lent inner in
  let D := snapshot md cs nodes c inner (registered_frame w) loan K in
  program_ok md ge -> RootSaved.setup w md c root -> surviving base (call_machine root) -> honest w rt -> open_reached LinkedIR.E_boundary md ge c l ->
  invocation_at l site -> active_frame w md os a root s l u ->
  Forall (fun p => local_objects (lf_fn (fst p)) = [] /\ lf_locals (fst p) = []) (lc_callers l) ->
  (local_objects f = []) -> lf_locals (lc_frame l) = [] -> In (IFunc f) md ->
  SelectSuspended.call_suffix (resume_frame_at site (lc_frame l) (lf_store (lc_frame l))) ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> depth rc mod 16 = 0 -> chain md (call_machine root) (lc_callers l) s u ls ->
  Forall2 (SelectSuspended.caller md rt u) (lc_callers l) ls -> retained_on w md c l u K ro arrays ->
  active_demands w md c l u K ro -> caller_demands w md c l u K ro -> PacketRoot.backed c u ->
  SelectMap.mapped_slots w base K m u -> lock_state w (bytes u) (tls base) = released ->
  0 <= pop <= stack_slack - 16 -> pop mod 16 = 0 ->
  mapped v = mapped u -> stack v + pop = stack u -> tls v = tls s ->
  (forall x, (x < stack v \/ stack u <= x) -> bytes v x = bytes u x) -> get_reg S64 RBP v = get_reg S64 RBP u ->
  (forall r, In r callee_saved_hregs -> get_reg S64 (home_register r) v = get_reg S64 (home_register r) u) ->
  suspended md (call_machine root) (lc_callers l) s u ls rc entry entry /\ chain md (call_machine root) cs entry entry nodes /\
  stack entry + 8 + pop = stack u /\ stack entry mod 16 = 8 /\ limit base - stack_slack + 8 <= stack entry /\
  PacketRoot.backed c entry /\ retained_on w md c l entry K ro arrays /\ lock_state w (bytes entry) (tls base) = released /\
  callers_linked w (call_machine root) entry entry /\ valid_context w F inner /\ (exists thread, registered_at w thread inner F D) /\
  typed (saved F) w K m ro entry /\ separated (saved F) K m arrays entry /\
  metadata_kept w u entry /\ (forall x, stack u <= x < stack base+8 -> ~ loan x) /\
  (chain md (call_machine root) (lc_callers l) s u ls /\ waiting_all w md K m ro u (lc_callers l) ls /\ metadata_kept w base u) /\
  (forall x, RootSaved.window c root x -> bytes entry x = bytes u x).
Proof.
  intros base f m entry inner cs nodes F pop loan D Program Ready Survive Honest Reach Site State NoLoc Locals Homes Member Suffix Plan Ctx Framed Depth
    Chain Count Heap Active Older Back Slots Free Room Even Map SP Thread Bytes BP Regs.
  pose proof Program as (Valid & Plain & Reads & Env).
  destruct (here _ _ _ _ _ _ _ _ State) as (p & z & P0 & A & Body).
  change (Abi.lower_function (Abi.module_symbols md) f = Some p) in P0. rewrite Plan in P0. injection P0 as <-.
  change (allocated_context (Abi.module_symbols md) f pl = Some z) in A. rewrite Ctx in A. injection A as <-.
  pose proof (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) as Area. pose proof (body_frame _ _ _ _ _ Body) as Frame.
  destruct (RootPush.call_space _ _ _ _ _ _ _ _ _ Ready Back Chain Frame Area Framed (entry_aligned _ _ _ _ _ _ _ _ State) Depth)
    as (Range & Floor & Align & _ & Apart & NZ & Sep & _).
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Limit & TLS). fold base in Apart.
  pose proof (RootSaved.ready _ _ _ _ Ready) as G. pose proof (PacketRoot.Generic.initial_cc _ _ _ G) as Space.
  destruct (RootSaved.limits _ _ _ _ Ready) as (Bottom & Apart' & _). fold base in Bottom,Apart'.
  pose proof (ProviderRoot.below _ _ (RootSaved.root _ _ _ _ Ready)) as Less. fold base in Less.
  destruct (RootSaved.root _ _ _ _ Ready) as (_ & (_ & _ & _ & _ & Thread0 & Lim0 & Head0 & _) & _). fold base in Thread0,Lim0,Head0.
  rewrite Thread0 in TLS. rewrite Lim0 in Limit.
  assert (Pos : stack entry = stack v-8) by (unfold entry; rewrite pushed_stack; lia).
  assert (Low : limit base - stack_slack + 8 <= stack entry) by lia.
  assert (Safe : forall x, stack u <= x < stack base+8 -> ~ cc base x).
  { intros x X Hit. apply (proj2 (proj2 Space x Hit)). fold base. lia. }
  assert (Kept : forall x, stack u <= x < stack base+8 \/ tls s <= x < tls s+24 -> bytes v x = bytes u x).
  { intros x X. apply Bytes. lia. }
  pose proof (private_bounds md f pl rc s u Valid Member Plan Ctx Framed Area) as Bounds.
  destruct (push_packet_frame md (call_machine root) (lc_callers l) s u ls (resume_frame_at site (lc_frame l) (lf_store (lc_frame l)))
    (mkPending (site_result site) None) pl rc v k Chain Plan Ctx Body ltac:(lia) ltac:(lia) Thread (fun p _ H => Kept p ltac:(lia))
    BP Regs ltac:(lia) (SelectInv.current_limit _ _ _ _ _ _ _ _ State) ltac:(rewrite (proj1 (proj2 Frame)); exact Bounds)
    ltac:(auto)) as [Saved Child]. rewrite Framed in Child. fold entry cs nodes in Child. fold entry in Saved.
  assert (Same : forall x, x < stack entry \/ stack u <= x -> bytes entry x = bytes u x).
  { intros x Out. unfold entry,push_address. cbn [bytes set_reg set_bytes].
    rewrite wrap_small by (pose proof (get_reg_range S64 RSP v); fold (stack v) in *; lia).
    unfold write_at. rewrite write_bytes_outside by (cbn; lia). apply Bytes. lia. }
  destruct (adapter_stub_live LinkedIR.E_boundary w md os a ge c root l site pl rc s u ls entry K ro arrays Program Ready Honest Reach Site State Member
    Suffix Plan Ctx Framed Chain Count Saved Map Same ltac:(fold base; lia) Heap Active Older Back Slots Free)
    as (Scan & New & Lock & Parents & Linked & Frames & All).
  assert (Back' : PacketRoot.backed c entry) by (intros x X; change (mapped v x = mapped base x); rewrite Map; now apply Back).
  assert (Eq : tls entry = tls base) by (unfold entry; now rewrite pushed_tls,Thread).
  assert (Top : top_link base entry = top_link entry entry) by (unfold top_link; now rewrite Eq).
  assert (Shape : context_slots w base K m entry (stack entry+8)).
  { split; [|exact (proj2 Scan)]. rewrite Top.
    pose proof (proj1 (RootScan.suspended_shape w md rt root c cs entry entry nodes (stack entry+8) Valid Ready (linked_origins _ _ Honest) Back' (links_held _ _ _ _ _ _ _ _ (outside_at _ _ _ _ _ _ _ _ New)) (proj1 Scan) (metadata_at _ _ _ _ _ _ _ _ New) Child Parents ltac:(fold base;lia) ltac:(fold base; unfold SelectMap.thread_reserve;lia))) as Sh. exact Sh. }
  assert (NoneSaved : forall i, ~ saved_row cs i) by (apply no_saved;constructor;[now split|exact NoLoc]).
  assert (Trace : registered w entry nodes (local_projection md cs nodes m base entry)).
  { refine (RootTrace.projected_trace w md rt c root l cs entry entry nodes K ro arrays Valid Plain Reads Ready Honest Back' Child ltac:(lia) eq_refl Parents Low New _ All _).
    - unfold top_link in Top; change (top_link base entry = top entry) in Top; rewrite <- Top. exact (proj1 (proj2 (proj2 Scan))).
    - intros idx fr pd link plan ctx x n i obj off j At Idx Plan0 Ctx0 Decl Get Store J.
      elim (NoneSaved i). exists idx,fr,pd,x,n. auto. }
  assert (Borrow : forall x, loan x -> x < stack u \/ tls base <= x < tls base+24 \/ cc base x).
  { intros x L. unfold loan in L. unfold pop in SP.
    - destruct L as [L|L]; [left|right; unfold cc; now rewrite <- Eq].
      unfold SelectRelease.packet_bytes,SelectHomes.stack_words,stack_bytes,sixteen in SP.
      change (call_machine inner) with entry in L. match type of SP with context [?n / 2] =>
        pose proof (Z.div_mod n 2 ltac:(discriminate)); pose proof (Z.mod_pos_bound n 2 ltac:(lia)) end. lia. }
  assert (Away : forall x, stack u <= x < stack base+8 -> ~ loan x).
  { intros x X L. destruct (Borrow x L) as [H|[H|H]]; try lia. exact (Safe x X H). }
  (* The saved roots start at the old floor. A push at that floor
     describes the same caller slots without including the packet. *)
  set (z := set_reg S64 RSP (stack u) v). set (ghost := push_address z k).
  assert (Zsp : stack z = stack u).
  { unfold z,stack. rewrite get_set_reg_same by easy. apply wrap_small,get_reg_range. }
  assert (Gsp : stack ghost = stack u - 8) by (unfold ghost; rewrite pushed_stack; lia).
  assert (Ztls : tls z = tls s) by (unfold z,tls; rewrite get_set_reg_other by easy; exact Thread).
  assert (Gbytes : forall x, stack u <= x < stack base+8 \/ tls s <= x < tls s+24 -> bytes ghost x = bytes u x).
  { intros x X. unfold ghost,push_address. rewrite wrap_small.
    - cbn [bytes set_reg set_bytes]. unfold write_at. rewrite write_bytes_outside by (cbn; lia). now apply Kept.
    - pose proof (get_reg_range S64 RSP z). fold (stack z) in *. lia. }
  assert (Gtop : top_link s ghost = top_link s u).
  { apply read_at_agree. intros i I. cbn in I. apply Gbytes. lia. }
  assert (Ghost : chain md (call_machine root) cs ghost entry nodes).
  { destruct Saved as (Tail & Intact & _ & Stack & Private & _).
    replace nodes with (if rc_framed rc then frame_link rc s :: ls else ls) by now rewrite Framed.
    eapply chain_cons with (parent:=s) (before:=u) (pl:=pl); try eassumption; try lia.
    - change (limit ghost = limit s). unfold limit at 1. unfold ghost at 2. rewrite pushed_tls,Ztls.
      rewrite <- (SelectInv.current_limit _ _ _ _ _ _ _ _ State). apply read_at_agree. intros i I. cbn in I. apply Gbytes. lia.
    - left. split; [unfold z; now rewrite get_set_reg_other by easy|].
      intros r Hr. left. unfold z. rewrite get_set_reg_other by (destruct r; discriminate). now apply Regs.
    - intros x X. rewrite Stack by lia. symmetry. apply Gbytes. lia. }
  assert (Ghead : top_link base entry = top_link ghost ghost).
  { destruct Saved as (_ & _ & _ & _ & _ & Parent & Head & _). transitivity (top_link entry entry); [exact Top|].
    unfold top_link. unfold ghost at 2. rewrite pushed_tls,Ztls,Parent. exact (eq_trans Head (eq_sym Gtop)). }
  destruct (RootTrace.register_call w md c root inner l cs ghost (frame_link rc s) ls K ro arrays loan Ready New Ghost Ghead All
    eq_refl (empty_rows _ _ _ _ _ _ _ NoneSaved) Trace ltac:(change (limit base - stack_slack <= stack entry <= stack ghost); lia) Eq
    ltac:(intros x L; destruct (Borrow x L); [left; lia|right; now right]) ltac:(intros x X; fold base in X; apply Away; lia))
    as ([thread Confined] & Number & Caches & Hide & Alive).
  assert (Current : typed (saved F) w K m ro entry)
    by (intros x cap [Slot|Slot]; [exact (proj2 (projected_words _ _ _ _ _ _ _ _ _ _ Child All x cap Slot))|
      destruct Slot as (idx & fr & pd & link & plan & ctx & name & n & i & obj & off & j & At & _ & _ & _ & Decl & Get & _);elim (NoneSaved i);exists idx,fr,pd,name,n;auto]).
  assert (Separate : separated (saved F) K m arrays entry).
  { intros x X. change (stack entry+8 <= x < stack base+8) in X.
    assert (Span : reserved base x) by (left; lia).
    split.
    { intro Word. apply (proj2 (proj2 (proj2 (proj2 (shadows_at _ _ _ _ _ _ _ _ New)))) x Word). now apply protect_reserved. }
    intros p obj Live Found.
    destruct (protected_at _ _ _ _ _ _ _ _ New x (protect_reserved _ _ _ _ _ _ _ Span) p obj Live Found) as [H Other].
    split; [lia|exact Other]. }
  split; [exact Saved|]. split; [exact Child|]. split; [lia|]. split.
  { replace (stack entry) with (stack u-pop-8) by lia. now rewrite Zminus_mod,(Zminus_mod (stack u) pop),Align,Even. }
  split; [exact Low|]. split; [exact Back'|]. split; [exact New|]. split; [exact Lock|].
  destruct (PacketRoot.Generic.initial_call _ _ _ G) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & args & plan0 & ctx0 & k0 & flags & _ & _ & _ & _ & _ & _ & _ & (_ & Rows & _) & _).
  assert (Wide : callers_linked w base entry entry).
  { refine (widen _ _ _ _ Less _ Survive _ Linked).
    - intros p o L. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (Rows _ _ L))))))).
    - change (top_link (call_machine root) (call_machine root) = top_link base base). unfold top_link. rewrite Thread0. exact Head0. }
  split; [exact Linked|]. split; [exact (conj Wide (conj Trace (conj (fun _ H => H) Shape)))|]. split.
  2: { split; [exact Current|]. split; [exact Separate|]. split.
       { apply (private_metadata_by _ _ _ _ _ (ColdOrigin.source_preservation w md c (proj2 (ColdOrigin.source_entry _ _ _) (or_intror G)))). intros x X. fold base in X.
         split; [apply Same; lia|change (mapped v x = mapped u x); now rewrite Map]. }
       split; [exact Away|]. split; [exact Frames|]. intros x X. unfold RootSaved.window in X. apply Same. lia. }
  exists thread. unfold D,loan in *. split; [|split; [intro; reflexivity|split; [intros; reflexivity|split; [intro; reflexivity|split; intros; reflexivity]]]].
  all: split; [exact Confined|split; [exact Number|split; [exact Caches|]]];
    destruct (outside_at _ _ _ _ _ _ _ _ New) as [_ Prior Old _]; split;
    [intros x cap [A|A]; [exact (Prior x cap A)|exact (Current x cap A)]|
     split; [|exact (conj Hide Alive)]; intros x [A|[A _]]; [exact (Old x A)|exact (Separate x A)]].
Qed.
