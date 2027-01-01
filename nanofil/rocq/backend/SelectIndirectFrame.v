(** The indirect call enters another file without a thunk. A fast
    call lends the callee its stack arguments. A generic call sends
    every argument through the thread buffer instead. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps Dominance ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Machine Amd64Memory Amd64Flow
  Amd64File Amd64Procedure Amd64AuditCompiler Amd64AllocatedHome Amd64StaticUsesLines Located LocatedAllocation Gimso
  SelectRep SelectStack SelectCall SelectDriver SelectRuntime SelectRetained SelectLiveness SelectEntry SelectInv
  SelectLocal SelectFramed SelectProjection SelectContext SelectFramedSafety OpenIR OpenLocated OpenReplay
  SelectImport SelectImportResult SelectImportRoots SelectImportEntry SelectStubRoots SelectIndirectLink.
From Backend Require Import SelectStubLive.
From Backend Require SelectSuspended SelectCrossCaller SelectCrossMap SelectMapOrigin SelectRelease SelectHomes.
Import ListNotations.
Local Open Scope Z_scope.

Theorem protect_at w md os {rt} (a : addresses rt (output_lines os)) ge c l site b pl rc s u ls K ro arrays v k symbol xs (fast : bool) :
  let base := call_machine c in let f := lf_fn (lc_frame l) in let m := lc_mem l in
  let entry := push_address v k in let inner := mkFunctionCall symbol (callee b) xs m entry in
  let cs := waiting_calls l site in let nodes := frame_link rc s :: ls in
  let F := import_context md c l site b k entry nodes K ro arrays in
  let pop := if fast then SelectRelease.packet_bytes inner else 0 in
  let loan := if fast then lent inner else reserved entry in
  let D := snapshot md cs nodes c inner (registered_frame w) loan K in
  program_ok md ge -> ready w md c -> honest w rt -> (exists state, LocatedLive.invariant LocatedNeed.needed (layout_of md) md state l) ->
  invocation_at l site -> active_frame w md os a c s l u ->
  SelectLocalState.live w md c l u -> local_roots w md c l u K ro -> In (IFunc f) md ->
  SelectSuspended.call_suffix (resume_frame_at site (lc_frame l) (lf_store (lc_frame l))) ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> depth rc mod 16 = 0 -> chain md base (lc_callers l) s u ls ->
  Forall2 (SelectSuspended.caller md rt u) (lc_callers l) ls -> retained_on w md c l u K ro arrays ->
  active_demands w md c l u K ro -> caller_demands w md c l u K ro -> backed c u ->
  SelectMap.mapped_slots w base K m u -> lock_state w (bytes u) (tls base) = released ->
  0 <= pop <= stack_slack - 16 -> pop mod 16 = 0 ->
  mapped v = mapped u -> stack v + pop = stack u -> tls v = tls s ->
  (forall x, (if fast then x < stack v \/ stack u <= x else ~ cc s x) -> bytes v x = bytes u x) -> get_reg S64 RBP v = get_reg S64 RBP u ->
  (forall r, In r callee_saved_hregs -> get_reg S64 (home_register r) v = get_reg S64 (home_register r) u) ->
  suspended md base (lc_callers l) s u ls rc entry entry /\ chain md base cs entry entry nodes /\
  stack entry + 8 + pop = stack u /\ stack entry mod 16 = 8 /\ limit base - stack_slack + 8 <= stack entry /\
  backed c entry /\ retained_on w md c l entry K ro arrays /\ lock_state w (bytes entry) (tls base) = released /\
  valid_context w F inner /\ (exists thread, if fast then registered_at w thread inner F D else registered_generic w thread inner F D) /\
  typed (saved F) w K m ro entry /\ separated (saved F) K m arrays entry /\
  metadata_kept w u entry /\ (forall x, stack u <= x < stack base+8 -> ~ loan x) /\
  stack entry < stack base /\ surviving base entry /\ SelectCrossMap.rows w md base entry (top entry) /\
  SelectMap.outer_mapped base entry /\ SelectLibraryLocals.prior_frames w md c l s u ls K ro /\ Forall2 (waiting w md K m ro entry) cs nodes /\
  active_demands w md c l u (SelectCrossMap.live w K entry m) ro.
Proof.
  intros base f m entry inner cs nodes F pop loan D Program Ready Honest Reach Site State Locals Homes Member Suffix Plan Ctx Framed Depth
    Chain Count Heap Active Older Back Slots Free Room Even Map SP Thread Bytes BP Regs.
  pose proof Program as (Valid & Plain & Reads & Env).
  destruct (here _ _ _ _ _ _ _ _ State) as (p & z & P0 & A & Body).
  change (Abi.lower_function (Abi.module_symbols md) f = Some p) in P0. rewrite Plan in P0. injection P0 as <-.
  change (allocated_context (Abi.module_symbols md) f pl = Some z) in A. rewrite Ctx in A. injection A as <-.
  pose proof (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) as Area. pose proof (body_frame _ _ _ _ _ Body) as Frame.
  destruct (call_space _ _ _ _ _ _ _ _ Ready Back Chain Frame Area Framed (entry_aligned _ _ _ _ _ _ _ _ State) Depth)
    as (Range & Floor & Align & _ & Apart & NZ & Sep & _).
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Limit & TLS). fold base in Apart.
  pose proof (initial_cc _ _ _ Ready) as Space.
  assert (Bottom : 0 <= limit base - stack_slack).
  { destruct (ready_at _ _ _ Ready) as [[_ (spec & world & _ & _ & _ & Init & (_ & _ & _ & Low & _) & _)] _].
    unfold base. now rewrite Init. }
  pose proof (limit_apart _ _ _ _ _ _ _ Ready Chain) as Apart'.
  assert (Pos : stack entry = stack v-8) by (unfold entry; rewrite pushed_stack; lia).
  assert (Low : limit base - stack_slack + 8 <= stack entry) by lia.
  assert (Safe : forall x, stack u <= x < stack base+8 -> ~ cc base x).
  { intros x X Hit. apply (proj2 (proj2 Space x Hit)). fold base. lia. }
  assert (Kept : forall x, stack u <= x < stack base+8 \/ tls s <= x < tls s+24 -> bytes v x = bytes u x).
  { intros x X. apply Bytes. destruct fast; [lia|]. destruct X; [unfold cc; rewrite TLS; now apply Safe|unfold cc,cc_at; lia]. }
  pose proof (private_bounds md f pl rc s u Valid Member Plan Ctx Framed Area) as Bounds.
  destruct (push_packet_frame md base (lc_callers l) s u ls (resume_frame_at site (lc_frame l) (lf_store (lc_frame l)))
    (mkPending (site_result site) None) pl rc v k Chain Plan Ctx Body ltac:(lia) ltac:(lia) Thread (fun p _ => Kept p)
    BP Regs ltac:(lia) (SelectInv.current_limit _ _ _ _ _ _ _ _ State) ltac:(rewrite (proj1 (proj2 Frame)); exact Bounds)
    ltac:(auto)) as [Saved Child]. rewrite Framed in Child. fold entry cs nodes in Child. fold entry in Saved.
  assert (Same : forall x, x < stack entry \/ stack u <= x -> ~ cc base x -> bytes entry x = bytes u x).
  { intros x Out Away. unfold entry,push_address. cbn [bytes set_reg set_bytes].
    rewrite wrap_small by (pose proof (get_reg_range S64 RSP v); fold (stack v) in *; lia).
    unfold write_at. rewrite write_bytes_outside by (cbn; lia). apply Bytes. destruct fast; [lia|]. unfold cc. now rewrite TLS. }
  destruct (stub_at w md os a ge c l site pl rc s u ls entry K ro arrays Program Ready Honest Reach Site State Member
    Suffix Plan Ctx Framed Chain Count Saved Map Same ltac:(fold base; lia) Heap Active Older Back Slots Free)
    as (Scan & New & Lock & Parents & Linked & Frames & All).
  assert (Back' : backed c entry) by (intros x X; change (mapped v x = mapped base x); rewrite Map; now apply Back).
  assert (Eq : tls entry = tls base) by (unfold entry; now rewrite pushed_tls,Thread).
  destruct (thunk_roots w md rt c l entry entry cs nodes K ro arrays Valid Plain Reads Ready Honest Child Parents Linked
    Back' New Scan Lock All ltac:(fold base; lia) Eq eq_refl ltac:(auto)) as (_ & Top & _ & _ & _ & _ & _ & Trace & Shape).
  assert (Borrow : forall x, loan x -> x < stack u \/ tls base <= x < tls base+24 \/ cc base x).
  { intros x L. unfold loan in L. unfold pop in SP. destruct fast.
    - destruct L as [L|L]; [left|right; unfold cc; now rewrite <- Eq].
      unfold SelectRelease.packet_bytes,SelectHomes.stack_words,stack_bytes,sixteen in SP.
      change (call_machine inner) with entry in L. match type of SP with context [?n / 2] =>
        pose proof (Z.div_mod n 2 ltac:(discriminate)); pose proof (Z.mod_pos_bound n 2 ltac:(lia)) end. lia.
    - destruct L as [L|L]; [left; lia|right; unfold cc; now rewrite <- Eq]. }
  assert (Away : forall x, stack u <= x < stack base+8 -> ~ loan x).
  { intros x X L. destruct (Borrow x L) as [H|[H|H]]; try lia. exact (Safe x X H). }
  (* The saved roots start at the old floor. A push at that floor
     describes the same caller slots without including the packet. *)
  set (z := set_reg S64 RSP (stack u) v). set (ghost := push_address z k).
  assert (Zsp : stack z = stack u).
  { unfold z,stack. rewrite get_set_reg_same by easy. apply wrap_small,get_reg_range. }
  assert (Gsp : stack ghost = stack u - 8) by (unfold ghost; rewrite pushed_stack; lia).
  destruct (SelectLibraryLocals.save_locals w md os rt a c l site s u ghost entry ls pl rc K ro State
    (fun _ => conj Site (conj Locals Homes)) Frames Plan Ctx Framed ltac:(lia)
    ltac:(intros x X; destruct (metadata_at _ _ _ _ _ _ _ _ New x X) as [A B], (metadata_at _ _ _ _ _ _ _ _ Heap x X) as [C E]; now rewrite A,B,C,E)
    (proj1 (proj2 (proj2 (proj2 Saved))))) as [Aux LocalRows].
  specialize (Trace Aux).
  assert (Ztls : tls z = tls s) by (unfold z,tls; rewrite get_set_reg_other by easy; exact Thread).
  assert (Gbytes : forall x, stack u <= x < stack base+8 \/ tls s <= x < tls s+24 -> bytes ghost x = bytes u x).
  { intros x X. unfold ghost,push_address. rewrite wrap_small.
    - cbn [bytes set_reg set_bytes]. unfold write_at. rewrite write_bytes_outside by (cbn; lia). now apply Kept.
    - pose proof (get_reg_range S64 RSP z). fold (stack z) in *. lia. }
  assert (Gtop : top_link s ghost = top_link s u).
  { apply read_at_agree. intros i I. cbn in I. apply Gbytes. lia. }
  assert (Ghost : chain md base cs ghost entry nodes).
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
  destruct (register_call w md c inner l cs ghost (frame_link rc s) ls K ro arrays loan Ready New Ghost Ghead All
    eq_refl LocalRows Trace ltac:(change (limit base - stack_slack <= stack entry <= stack ghost); lia) Eq
    ltac:(intros x L; destruct (Borrow x L); [left; lia|right; now right]) ltac:(intros x X; fold base in X; apply Away; lia))
    as ([thread Confined] & Number & Caches & Hide & Alive).
  assert (Current : typed (saved F) w K m ro entry)
    by (intros x cap [Slot|Slot]; [exact (proj2 (projected_words _ _ _ _ _ _ _ _ _ _ Child All x cap Slot))|
      exact (projected_aux _ _ _ _ _ _ _ _ Aux x cap Slot)]).
  assert (Separate : separated (saved F) K m arrays entry).
  { intros x X. change (stack entry+8 <= x < stack base+8) in X.
    assert (Span : reserved base x) by (left; lia).
    split. { destruct (shadows_at _ _ _ _ _ _ _ _ New) as (_ & _ & _ & _ & AwayH). intro Word. apply (AwayH x Word). now apply protect_reserved. }
    intros p obj Live Found.
    destruct (protected_at _ _ _ _ _ _ _ _ New x (protect_reserved _ _ _ _ _ _ _ Span) p obj Live Found) as [H Other].
    split; [lia|exact Other]. }
  split; [exact Saved|]. split; [exact Child|]. split; [lia|]. split.
  { replace (stack entry) with (stack u-pop-8) by lia. now rewrite Zminus_mod,(Zminus_mod (stack u) pop),Align,Even. }
  split; [exact Low|]. split; [exact Back'|]. split; [exact New|]. split; [exact Lock|].
  split; [exact (conj Linked (conj Trace (conj (fun _ H => H) Shape)))|]. split.
  2: { split; [exact Current|]. split; [exact Separate|]. split.
       { apply (private_metadata _ _ _ _ _ Ready). intros x X. fold base in X.
         split; [apply Same; [lia|tauto]|change (mapped v x = mapped u x); now rewrite Map]. }
       pose proof (linked_origins _ _ Honest) as Origins. pose proof (metadata_at _ _ _ _ _ _ _ _ New) as Images.
       split; [exact Away|]. split; [lia|]. split; [exact (links_held _ _ _ _ _ _ _ _ (outside_at _ _ _ _ _ _ _ _ New))|].
       split; [exact (SelectCrossMap.suspended_rows _ _ _ _ _ _ _ _ Ready Origins Images Child Parents ltac:(lia))|].
       split; [exact (proj1 Scan)|]. split; [exact Frames|]. split; [exact All|]. destruct Site as [i [At _]]. unfold active_demands in *. rewrite At in Active |- *.
       destruct Saved as (_ & Keep & _ & _ & _ & Parent & Head & _).
       assert (First : top entry = frame_link rc s).
       { change (top_link entry entry = frame_link rc s). unfold top_link at 1. rewrite Parent.
         fold (top_link s entry). now rewrite Head,(frame_top _ _ _ Frame),Framed. }
       assert (Nonzero : top entry <> 0) by congruence.
       inversion Parents as [|? ? ? ? Caller _]. destruct Caller as (_ & _ & _ & which & Kind & Symbol).
       eapply SelectCrossCaller.live_demands with (s:=s) (pl:=pl) (rc:=rc) (K:=K);
         [exact Valid|exact Member|exact Plan|exact Ctx|exact First|exact Nonzero| | |exact Frame|exact Keep|exact Active].
       - unfold saved_origin. rewrite (proj2 (Z.eqb_neq _ _) Nonzero),First.
         exact (SelectMapOrigin.loaded_origin _ _ _ _ _ _ _ _ _ Ready Origins Images Member Plan Kind Symbol).
       - unfold saved_origin. rewrite (proj2 (Z.eqb_neq _ _) Nonzero),Eq.
         change (top_link base entry = top entry) in Top. rewrite <- Top. exact (proj1 Shape). }
  exists thread. unfold D,loan in *. destruct fast; split;
    try solve [split; [intros; reflexivity|split; [intros; reflexivity|split; [intros; reflexivity|split; intros; reflexivity]]]].
  all: split; [exact Confined|split; [exact Number|split; [exact Caches|]]];
    destruct (outside_at _ _ _ _ _ _ _ _ New) as [_ Prior Old _]; split;
    [intros x cap [A|A]; [exact (Prior x cap A)|exact (Current x cap A)]|
     split; [|exact (conj Hide Alive)]; intros x [A|[A _]]; [exact (Old x A)|exact (Separate x A)]].
Qed.
Theorem protect w md os {rt} (a : addresses rt (output_lines os)) ge c l site b pl rc s u ls K ro arrays v k symbol xs (fast : bool) :
  let base := call_machine c in let f := lf_fn (lc_frame l) in let m := lc_mem l in
  let entry := push_address v k in let inner := mkFunctionCall symbol (callee b) xs m entry in
  let cs := waiting_calls l site in let nodes := frame_link rc s :: ls in
  let F := import_context md c l site b k entry nodes K ro arrays in
  let pop := if fast then SelectRelease.packet_bytes inner else 0 in
  let loan := if fast then lent inner else reserved entry in
  let D := snapshot md cs nodes c inner (registered_frame w) loan K in
  program_ok md ge -> ready w md c -> honest w rt -> open_reached LinkedIR.E_boundary md ge c l ->
  invocation_at l site -> active_frame w md os a c s l u ->
  SelectLocalState.live w md c l u -> local_roots w md c l u K ro -> In (IFunc f) md ->
  SelectSuspended.call_suffix (resume_frame_at site (lc_frame l) (lf_store (lc_frame l))) ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> depth rc mod 16 = 0 -> chain md base (lc_callers l) s u ls ->
  Forall2 (SelectSuspended.caller md rt u) (lc_callers l) ls -> retained_on w md c l u K ro arrays ->
  active_demands w md c l u K ro -> caller_demands w md c l u K ro -> backed c u ->
  SelectMap.mapped_slots w base K m u -> lock_state w (bytes u) (tls base) = released ->
  0 <= pop <= stack_slack - 16 -> pop mod 16 = 0 ->
  mapped v = mapped u -> stack v + pop = stack u -> tls v = tls s ->
  (forall x, (if fast then x < stack v \/ stack u <= x else ~ cc s x) -> bytes v x = bytes u x) -> get_reg S64 RBP v = get_reg S64 RBP u ->
  (forall r, In r callee_saved_hregs -> get_reg S64 (home_register r) v = get_reg S64 (home_register r) u) ->
  suspended md base (lc_callers l) s u ls rc entry entry /\ chain md base cs entry entry nodes /\
  stack entry + 8 + pop = stack u /\ stack entry mod 16 = 8 /\ limit base - stack_slack + 8 <= stack entry /\
  backed c entry /\ retained_on w md c l entry K ro arrays /\ lock_state w (bytes entry) (tls base) = released /\
  valid_context w F inner /\ (exists thread, if fast then registered_at w thread inner F D else registered_generic w thread inner F D) /\
  typed (saved F) w K m ro entry /\ separated (saved F) K m arrays entry /\
  metadata_kept w u entry /\ (forall x, stack u <= x < stack base+8 -> ~ loan x) /\
  stack entry < stack base /\ surviving base entry /\ SelectCrossMap.rows w md base entry (top entry) /\
  SelectMap.outer_mapped base entry /\ SelectLibraryLocals.prior_frames w md c l s u ls K ro /\ Forall2 (waiting w md K m ro entry) cs nodes /\
  active_demands w md c l u (SelectCrossMap.live w K entry m) ro.
Proof.
  intros base f m entry inner cs nodes F pop loan D Program Ready Honest Reach.
  pose proof Program as (V & Plain & Reads & Env).
  destruct (open_reached_live _ _ _ _ _ _ V Plain Reads Env Ready Reach) as (state & Inv & _).
  exact (protect_at w md os a ge c l site b pl rc s u ls K ro arrays v k symbol xs fast Program Ready Honest (ex_intro _ state Inv)).
Qed.
