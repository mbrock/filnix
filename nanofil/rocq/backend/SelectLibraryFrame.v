(** A library can collect while the thunk waits for its result. The
    thunk has copied pointers into the thread buffer, but each one
    must still have a [[root]] in the caller's stack map. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps Dominance ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Machine Amd64Memory Amd64Flow
  Amd64File Amd64Procedure Amd64AuditCompiler Amd64AllocatedHome Amd64StaticUsesLines Located LocatedAllocation Gimso
  SelectRep SelectStack SelectCall SelectDriver SelectRuntime SelectRetained SelectLiveness SelectEntry SelectInv
  SelectProjection SelectContext SelectFramedSafety OpenIR OpenLocated OpenReplay SelectImport SelectImportResult
  SelectImportRoots SelectImportEntry SelectStubRoots SelectIndirectLink SelectNamedSend SelectGenericSetup.
From Backend Require SelectSuspended SelectCrossCaller SelectCrossMap SelectMapOrigin SelectMapActive SelectMapStack
  SelectPromotionStart SelectGenericSend SelectNamedRun SelectFramed SelectMap SelectLibraryLocals SelectLocalState.
Import ListNotations.
Local Open Scope Z_scope.

Theorem protect w md os {rt} (a : addresses rt (output_lines os)) ge c l site b pl rc s u ls K ro arrays
    entry child alloc k args xs R fr :
  let base := call_machine c in let f := lf_fn (lc_frame l) in let m := lc_mem l in
  let inner := mkFunctionCall (symbol_name b) (callee b) xs m child in
  let cs := waiting_calls l site in let nodes := frame_link rc s :: ls in
  let F := import_context md c l site b k child nodes K ro arrays in
  let D := snapshot md cs nodes c inner (registered_frame w) (reserved child) K in
  program_ok md ge -> ready w md c -> honest w rt -> open_reached LinkedIR.E_boundary md ge c l ->
  open_replay LinkedIR.E_boundary md ge c l -> active_frame w md os a c s l u -> backed c u -> In (IFunc f) md ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> frame_link rc s <> 0 -> suspended md base (lc_callers l) s u ls rc entry entry ->
  retained_on w md c l u K ro arrays -> SelectMap.mapped_slots w base K m u ->
  chain md base cs entry entry nodes -> Forall2 (SelectSuspended.caller md rt entry) cs nodes ->
  callers_linked w base entry entry -> retained_on w md c l entry K ro arrays ->
  lock_state w (bytes entry) (tls base) = released -> SelectLibraryLocals.prior_frames w md c l s u ls K ro -> Forall2 (waiting w md K m ro entry) cs nodes ->
  call_at l site -> SelectLocalState.live w md c l u -> local_roots w md c l u K ro ->
  (forall x, stack u <= x -> bytes entry x = bytes u x) -> mapped entry = mapped u ->
  limit base - stack_slack + 8 <= stack child <= stack entry - 32 -> stack child mod 16 = 8 ->
  (length args <= 32)%nat -> sent c entry alloc R args xs k child ->
  lf_fn fr = f ->
  (forall J, demands w md J m ro u fr (get_reg S64 RBP u) [] ->
    forall lw cap, R lw cap -> home_lower w J m ro u lw cap) ->
  demands w md K m ro u fr (get_reg S64 RBP u) [] ->
  retained_on w md c l child K ro arrays /\ top_link base child = top_link entry entry /\
  chain md base cs entry child nodes /\ (forall x, stack entry - 24 <= x < stack base+8 -> ~ reserved child x) /\
  valid_context w F inner /\ generic_provenance w md c F inner args /\ entered_generic F w inner args /\
  exists thread, registered_generic w thread inner F D.
Proof.
  intros base f m inner cs nodes F D Program Ready Honest Reach Replay Frame Back Member Plan Ctx Framed NZ Saved
    Old Slots Chain Parents Linked Heap Lock Frames All Site Locals Homes Above Map Range Align Count
    (SP & PC & Saves & Map' & Same & BX & TLS & Size & Packet) Initial From Active.
  pose proof Program as (V & Plain & Reads & Env).
  destruct (SelectPromotionStart.start w md os rt a c l s u entry child _ _ ls rc K ro arrays V Ready Honest Back Member
    Frame Framed Saved Old Slots Chain Linked Heap Lock (fun p P _ => Above p P) Map ltac:(fold base; lia) TLS Map' Same)
    as (Back' & New & Free & Head & Lim & _ & Child & Scan & Stack).
  fold base in Head,Lim,Stack,TLS,Same. fold m in Scan.
  pose proof (chain_above _ _ _ _ _ _ child Chain Stack) as NewChain.
  pose proof (SelectSuspended.keep_callers _ _ _ _ _ _ _ child Chain Parents Stack) as Counts.
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & _ & Thread).
  pose proof (limit_apart _ _ _ _ _ _ _ Ready (chain_nil md base base)) as Apart. fold base in Apart.
  pose proof (initial_cc _ _ _ Ready) as Space. unfold inline_space in Space. fold base in Space.
  assert (Away : forall x, stack entry - 24 <= x < stack base+8 -> ~ reserved child x).
  { intros x X [Loan|[Loan|Loan]]; [lia|rewrite TLS in Loan; lia|]. unfold cc in Loan. rewrite TLS in Loan.
    exact (proj2 (proj2 Space x Loan) ltac:(lia)). }
  assert (Meta : metadata_kept w entry child) by (eapply private_metadata; [exact Ready|]; intros x X;
    split; [apply Same; [tauto|fold base in X; lia]|now rewrite Map']).
  pose proof (waiting_temps_change _ _ _ _ _ _ _ _ _ _ child m Chain All eq_refl Meta ltac:(intros; apply Stack; lia)) as Wait.
  assert (Eq : top child = top entry) by (change (top_link child child = top_link entry entry);
    unfold top_link at 1; now rewrite TLS).
  pose proof (metadata_at _ _ _ _ _ _ _ _ New) as Images.
  pose proof Saved as (_ & _ & [_ Level] & _).
  destruct (SelectLibraryLocals.save_locals w md os rt a c l site s u entry child ls pl rc K ro
    Frame (fun _ => conj (SelectImportRoots.direct_at _ _ Site) (conj Locals Homes)) Frames Plan Ctx Framed Level
    ltac:(intros x X; destruct (Images x X) as [A B], (metadata_at _ _ _ _ _ _ _ _ Old x X) as [C E]; now rewrite A,B,C,E)
    ltac:(intros x X; fold base in X; rewrite Stack by lia; apply Above; lia)) as [Arrays Rows].
  pose proof (links_held _ _ _ _ _ _ _ _ (outside_at _ _ _ _ _ _ _ _ New)) as Older.
  pose proof (linked_origins _ _ Honest) as Origins.
  assert (Shape : context_slots w base K m child (stack child+8)).
  { split; [|exact (proj2 Scan)]. rewrite Head.
    pose proof (SelectMapActive.caller_shape _ _ _ _ _ _ _ _ V Ready Origins Back' Older (proj1 Scan) Images NewChain Counts
      ltac:(fold base; lia)) as Parent. rewrite Thread in Parent. eapply SelectMapStack.lower_floor; [|exact Parent]. lia. }
  assert (Trace : registered w child nodes (saved F)).
  { refine (projected_trace w md rt c l cs entry child nodes K ro arrays V Plain Reads Ready Honest Back'
      NewChain ltac:(lia) Eq Counts (proj1 Range) New _ Wait Arrays).
    change (top child) with (top_link child child). unfold top_link. rewrite TLS. exact (proj1 (proj2 (proj2 Shape))). }
  assert (Current : typed (saved F) w K m ro child)
    by (intros x cap [Slot|Slot]; [exact (proj2 (projected_words _ _ _ _ _ _ _ _ _ _ NewChain Wait x cap Slot))|
      exact (projected_aux _ _ _ _ _ _ _ _ Arrays x cap Slot)]).
  assert (Separate : separated (saved F) K m arrays child).
  { intros x X. change (stack child+8 <= x < stack base+8) in X.
    assert (Span : reserved base x) by (left; lia).
    split. { destruct (shadows_at _ _ _ _ _ _ _ _ New) as (_ & _ & _ & _ & AwayH). intro Word. apply (AwayH x Word). now apply protect_reserved. }
    intros p obj Live Found.
    destruct (protected_at _ _ _ _ _ _ _ _ New x (protect_reserved _ _ _ _ _ _ _ Span) p obj Live Found) as [H Aux].
    split; [lia|exact Aux]. }
  assert (Move : forall J, demands w md J m ro u fr (get_reg S64 RBP u) [] ->
    SelectGenericSend.packet_at inner (home_lower w J m ro child) child 0 args xs).
  { intros J Live. refine (move_packet c inner _ child child TLS ltac:(auto) args xs 0 ltac:(lia) ltac:(lia) _).
    eapply SelectNamedRun.packet_change; [exact Packet|]. intros lw cap Root.
    eapply home_change; [exact (From J Live lw cap Root)|reflexivity|auto|auto|auto|].
    intros x X. destruct (Images x X) as [A B], (metadata_at _ _ _ _ _ _ _ _ Old x X) as [C E]. now rewrite A,B,C,E. }
  split; [exact New|]. split; [exact Head|]. split; [exact NewChain|]. split; [exact Away|].
  split; [exact (conj Child (conj Trace (conj (fun _ H => H) Shape)))|]. split.
  - split; [exact V|]. split; [exact Ready|]. split; [reflexivity|]. split; [reflexivity|].
    split; [change (stack child < stack base); lia|]. split; [exact Older|]. split.
    { change (SelectCrossMap.rows w md base child (top child)). rewrite Eq.
      exact (SelectCrossMap.suspended_rows _ _ _ _ _ _ _ _ Ready Origins Images NewChain Counts ltac:(lia)). }
    split; [exact (proj1 Scan)|]. apply (Move (SelectCrossMap.live w K child m)).
    destruct (here _ _ _ _ _ _ _ _ Frame) as (p & q & P & Q & Body).
    change (Abi.lower_function (Abi.module_symbols md) f = Some p) in P. rewrite Plan in P. injection P as <-.
    change (allocated_context (Abi.module_symbols md) f pl = Some q) in Q. rewrite Ctx in Q. injection Q as <-.
    pose proof (body_frame _ _ _ _ _ Body) as BodyFrame.
    pose proof (proj1 (chain_bounds _ _ _ _ _ _ (proj1 Saved))) as HighParent.
    destruct Saved as (_ & Keep & Order & _ & Bounds & Parent & Link & _).
    assert (First : top child = frame_link rc s).
    { rewrite Eq. change (top_link entry entry = frame_link rc s). unfold top_link at 1. rewrite Parent. fold (top_link s entry).
      now rewrite Link,(frame_top _ _ _ BodyFrame),Framed. }
    assert (Nonzero : top child <> 0) by congruence.
    inversion Counts as [|? ? ? ? Caller _]. destruct Caller as (_ & _ & _ & which & Kind & Symbol).
    eapply SelectCrossCaller.live_demands with (s:=s) (pl:=pl) (rc:=rc) (K:=K);
      [exact V|now rewrite Initial|now rewrite Initial|now rewrite Initial|exact First|exact Nonzero| | |exact BodyFrame| |exact Active].
    + rewrite Initial. unfold saved_origin. rewrite (proj2 (Z.eqb_neq _ _) Nonzero),First.
      exact (SelectMapOrigin.loaded_origin _ _ _ _ _ _ _ _ _ Ready Origins Images Member Plan Kind Symbol).
    + unfold saved_origin. rewrite (proj2 (Z.eqb_neq _ _) Nonzero),TLS.
      assert (Top : top child = top_link base child) by (change (top_link child child = top_link base child); unfold top_link; now rewrite TLS).
      rewrite Top. exact (proj1 Shape).
    + intros cell Cell off In. rewrite Stack; [exact (Keep _ Cell _ In)|]. specialize (Bounds _ Cell). lia.
  - split.
    + split; [exact PC|]. split; [change (limit child - stack_slack + 8 <= stack child); lia|]. split; [exact Align|].
      split; [exact Back'|]. split; [exact Lim|]. split; [exact TLS|]. split; [change (stack child <= stack base); lia|].
      split; [exact (project_heap _ _ _ _ _ _ _ _ New)|]. split; [fold base in Free; rewrite <- TLS in Free; exact Free|]. split.
      { pose proof (chain_links _ _ _ _ _ _ NewChain) as Prefix. now rewrite <- Head in Prefix. }
      split; [exact Current|]. split; [exact Separate|]. split; [exact (open_bytes _ _ _ _ _ Program Ready Reach)|].
      split; [exact (proj1 Replay)|]. split; [exact (proj1 (proj2 Replay))|]. split.
      { unfold inline_space. change (call_machine inner) with child. rewrite TLS,Lim. split; [exact (proj1 Space)|].
        intros x Hit. unfold cc in Hit. rewrite TLS in Hit. destruct (proj2 Space x Hit) as [Mapped Out].
        split; [rewrite Back'; [exact Mapped|right; now right]|lia]. }
      exact (conj Count (conj Size (Move K Active))).
    + destruct (register_call w md c inner l cs entry (frame_link rc s) ls K ro arrays (reserved child) Ready New NewChain Head Wait
        eq_refl Rows Trace ltac:(change (limit base - stack_slack <= stack child <= stack entry); lia) TLS
        ltac:(intros x [Loan|Loan]; [left; lia|right; right; unfold cc in Loan; now rewrite TLS in Loan])
        ltac:(intros x X; fold base in X; apply Away; lia)) as ([thread Confined] & Number & Caches & Hide & Alive).
      exists thread. split; [|split; [intros; reflexivity|split; [intros; reflexivity|split; [intros; reflexivity|split; intros; reflexivity]]]].
      split; [exact Confined|]. split; [exact Number|]. split; [exact Caches|].
      destruct (outside_at _ _ _ _ _ _ _ _ New) as [_ Prior OldSpace _]. split.
      * intros x cap [A|A]; [exact (Prior x cap A)|exact (Current x cap A)].
      * split; [|exact (conj Hide Alive)]. intros x [A|[A _]]; [exact (OldSpace x A)|exact (Separate x A)].
Qed.
