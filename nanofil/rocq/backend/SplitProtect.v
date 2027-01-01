(** A direct call from a variadic body leaves the public adapter on
    the stack. The collector must find both the body's [[root]] words
    and the links saved by the adapter. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps Dominance Single ExternalMachine.
From Backend Require Import SelectFootprint Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64File
  Amd64StaticUsesLines Located LocatedAllocation LocatedNeed LocatedLive Gimso SelectRep SelectStack SelectEntry
  SelectCall SelectRuntime SelectDriver SelectRetained SelectLiveness SelectInv SelectLocal OpenIR OpenLocated
  Amd64AuditCompiler OpenReplay SelectImportResult SelectImportRoots.
From Backend Require SelectSuspended SelectMapActive SelectLibraryLocals.
Import ListNotations.
Local Open Scope Z_scope.
From Backend Require RootRecovery RootSaved RootScan RootPush ProviderRoot PacketRoot ColdOrigin.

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

From Backend Require Import RootProtect.
From Backend Require AdapterLocals.
From Backend Require RootLibraryRows SelectCrossMap SelectCrossCaller BufferedOrigin PacketTransfer.
Lemma same_loan c : PacketRoot.adapter c = true -> ImageOrigin.lent c = BufferedOrigin.lent c.
Proof.
  intro A. unfold ImageOrigin.lent,BufferedOrigin.lent,BufferedOrigin.buffered,PacketRoot.lent,PacketRoot.stack_end.
  now rewrite A.
Qed.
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
  SelectLocalState.live w md c l u -> local_roots w md c l u K ro -> In (IFunc f) md ->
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
  (forall x, RootSaved.window c root x -> bytes entry x = bytes u x) /\
  stack entry < stack base /\ surviving base entry /\ SelectCrossMap.rows w md base entry (top entry) /\
  SelectMap.outer_mapped base entry /\ active_demands w md c l u (SelectCrossMap.live w K entry m) ro.
Proof.
  intros base f m entry inner cs nodes F pop loan D Program Ready Survive Honest Reach Site State Locals Homes Member Suffix Plan Ctx Framed Depth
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
  assert (Trace : waiting_arrays w md K m ro entry cs nodes -> registered w entry nodes (local_projection md cs nodes m base entry)).
  { intro Arrays. refine (RootTrace.projected_trace w md rt c root l cs entry entry nodes K ro arrays Valid Plain Reads Ready Honest Back' Child ltac:(lia) eq_refl Parents Low New _ All _).
    - unfold top_link in Top; change (top_link base entry = top entry) in Top; rewrite <- Top. exact (proj1 (proj2 (proj2 Scan))).
    - assumption. }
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
  destruct (AdapterLocals.save_locals w md os rt a c root l site s u ghost entry ls pl rc K ro State
    (fun _ => conj Site (conj Locals Homes)) Frames Plan Ctx Framed ltac:(lia)
    ltac:(intros x X; destruct (metadata_at _ _ _ _ _ _ _ _ New x X) as [A B], (metadata_at _ _ _ _ _ _ _ _ Heap x X) as [C E]; now rewrite A,B,C,E)
    (proj1 (proj2 (proj2 (proj2 Saved))))) as [Aux [Hidden Span]].
  specialize (Trace Aux).
  assert (LocalRows : local_rows md cs nodes m K base ghost).
  { split; [exact Hidden|]. intros x cap H. specialize (Span x cap H). lia. }
  clear Span.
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
    eq_refl LocalRows Trace ltac:(change (limit base - stack_slack <= stack entry <= stack ghost); lia) Eq
    ltac:(intros x L; destruct (Borrow x L); [left; lia|right; now right]) ltac:(intros x X; fold base in X; apply Away; lia))
    as ([thread Confined] & Number & Caches & Hide & Alive).
  assert (Current : typed (saved F) w K m ro entry)
    by (intros x cap [Slot|Slot]; [exact (proj2 (projected_words _ _ _ _ _ _ _ _ _ _ Child All x cap Slot))|
      exact (projected_aux _ _ _ _ _ _ _ _ Aux x cap Slot)]).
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
       split; [exact Away|]. split; [exact Frames|]. split; [intros x X; unfold RootSaved.window in X; apply Same; lia|].
       pose proof (linked_origins _ _ Honest) as Origins. pose proof (metadata_at _ _ _ _ _ _ _ _ New) as Images.
       split; [lia|]. split; [exact (links_held _ _ _ _ _ _ _ _ (outside_at _ _ _ _ _ _ _ _ New))|].
       split; [exact (RootLibraryRows.suspended_rows _ _ _ _ _ _ _ _ _ Ready Origins Images Child Parents ltac:(lia))|].
       split; [exact (proj1 Scan)|]. destruct Site as [i [At _]]. unfold active_demands in *. rewrite At in Active |- *.
       destruct Saved as (_ & Keep & _ & _ & _ & Parent & Head & _).
       assert (First : top entry = frame_link rc s).
       { change (top_link entry entry = frame_link rc s). unfold top_link at 1. rewrite Parent.
         fold (top_link s entry). now rewrite Head,(frame_top _ _ _ Frame),Framed. }
       assert (Nonzero : top entry <> 0) by congruence.
       inversion Parents as [|? ? ? ? Caller _]. destruct Caller as (_ & _ & _ & which & Kind & Symbol).
       eapply SelectCrossCaller.live_demands with (s:=s) (pl:=pl) (rc:=rc) (K:=K);
         [exact Valid|exact Member|exact Plan|exact Ctx|exact First|exact Nonzero| | |exact Frame|exact Keep|exact Active].
       - unfold saved_origin. rewrite (proj2 (Z.eqb_neq _ _) Nonzero),First.
         exact (RootScan.loaded_origin _ _ _ _ _ _ _ _ _ G Origins Images Member Plan Kind Symbol).
       - unfold saved_origin. rewrite (proj2 (Z.eqb_neq _ _) Nonzero),Eq.
         change (top_link base entry = top entry) in Top. rewrite <- Top. exact (proj1 Shape). }
  exists thread. unfold D,loan in *. split; [|split; [intro; reflexivity|split; [intros; reflexivity|split; [intro; reflexivity|split; intros; reflexivity]]]].
  all: split; [exact Confined|split; [exact Number|split; [exact Caches|]]];
    destruct (outside_at _ _ _ _ _ _ _ _ New) as [_ Prior Old _]; split;
    [intros x cap [A|A]; [exact (Prior x cap A)|exact (Current x cap A)]|
     split; [|exact (conj Hide Alive)]; intros x [A|[A _]]; [exact (Old x A)|exact (Separate x A)]].
Qed.
