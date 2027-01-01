(** The collector can run while a [[thunk]] waits for a library or
    another file to return. We register the pointers in the private
    frame and in older callers against the public adapter's stack. *)
From Backend Require BufferedBase BufferedFrame BufferedScan FixedSender BufferedOrigin BufferedRegister
  BufferedSendLinks BufferedSuspended FixedPublic SelectSuspended SelectCrossCaller SelectCrossMap
  SelectGenericSend SelectNamedRun SelectMap SelectLocalState RootProtect RootRecovery AdapterLocals.
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps Dominance ExternalMachine.
From Backend Require Import SelectFootprint Asm Plan Layout Regs Amd64Word Amd64Machine Amd64Memory Amd64Flow
  Amd64File Amd64Procedure Amd64AuditCompiler Amd64AllocatedHome Amd64StaticUsesLines Located LocatedAllocation Gimso
  SelectRep SelectStack SelectCall SelectDriver SelectRuntime SelectRetained SelectLiveness SelectEntry SelectInv
  SelectProjection SelectContext SelectFramedSafety OpenIR OpenLocated OpenReplay SelectImport SelectImportResult
  SelectImportRoots SelectImportEntry SelectStubRoots SelectIndirectLink SelectNamedSend SelectGenericSetup.
Import ListNotations.
Local Open Scope Z_scope.
Theorem sent_links w md rt c root l entry child cs ls K ro arrays alloc R args xs addr :
  let base := call_machine c in let private := call_machine root in let low := limit base - stack_slack in
  validated md -> plain_module md -> no_dropped_reads md -> BufferedBase.setup w md c root -> honest w rt ->
  chain md private cs entry entry ls -> Forall2 (SelectSuspended.caller md rt entry) cs ls ->
  callers_linked w private entry entry -> FixedSender.backed c entry -> retained_on w md c l entry K ro arrays ->
  SelectMap.mapped_slots w base K (lc_mem l) entry ->
  lock_state w (bytes entry) (tls base) = released -> Forall2 (waiting w md K (lc_mem l) ro entry) cs ls ->
  low + 8 <= stack child -> SelectNamedSend.sent root entry alloc R args xs addr child ->
  chain md private cs entry child ls /\ top_link base child = top_link entry entry /\
  callers_linked w private child child /\ FixedSender.backed c child /\ retained_on w md c l child K ro arrays /\
  lock_state w (bytes child) (tls base) = released /\ Forall2 (waiting w md K (lc_mem l) ro child) cs ls /\
  (waiting_arrays w md K (lc_mem l) ro child cs ls ->
   registered w child ls (local_projection md cs ls (lc_mem l) base child)) /\
  SelectFramedSafety.context_slots w base K (lc_mem l) child (stack child+8) /\
  (forall x, BufferedFrame.window c root x -> bytes child x = bytes entry x).
Proof.
  intros base private low Valid Plain Reads Ready Honest Chain Saved Linked Back Heap Slots Free Roots Range
    (_ & _ & (_ & Below & _) & Map & Bytes & _ & Thread & _).
  exact (BufferedSendLinks.sent_links_by w md rt c root l entry child cs ls K ro arrays Valid Plain Reads (BufferedAccess.prepared _ _ _ _ Ready) Honest Chain Saved Linked Back
    Heap Slots Free Roots Range Below Map Bytes Thread).
Qed.
Theorem protect {how : BufferedOrigin.binding} w md os {rt} (a : addresses rt (output_lines os)) ge c root l site b pl rc s u ls K ro arrays
    entry child alloc k args xs R fr :
  let base := call_machine c in let f := lf_fn (lc_frame l) in let m := lc_mem l in
  let inner := mkFunctionCall (symbol_name b) (callee b) xs m child in
  let cs := waiting_calls l site in let nodes := frame_link rc s :: ls in
  let F := Context base (BufferedOrigin.lent c) k nodes (local_projection md cs nodes m base child) K ro arrays (args_of (callee b)) in
  let D := snapshot md cs nodes c inner (registered_frame w) (reserved child) K in
  program_ok md ge -> FixedSender.ready w md c how -> BufferedBase.setup w md c root -> surviving base (call_machine root) -> honest w rt -> open_reached LinkedIR.E_boundary md ge c l ->
  open_replay LinkedIR.E_boundary md ge c l -> active_frame w md os a root s l u -> FixedSender.backed c entry -> In (IFunc f) md ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> frame_link rc s <> 0 -> suspended md (call_machine root) (lc_callers l) s u ls rc entry entry ->
  retained_on w md c l u K ro arrays -> SelectMap.mapped_slots w base K m entry ->
  chain md (call_machine root) cs entry entry nodes -> Forall2 (SelectSuspended.caller md rt entry) cs nodes ->
  callers_linked w (call_machine root) entry entry -> retained_on w md c l entry K ro arrays ->
  lock_state w (bytes entry) (tls base) = released -> Forall2 (waiting w md K m ro entry) cs nodes ->
  invocation_at l site -> SelectLocalState.live w md c l u -> local_roots w md c l u K ro ->
  (chain md (call_machine root) (lc_callers l) s u ls /\ waiting_all w md K m ro u (lc_callers l) ls /\ metadata_kept w base u) ->
  stack entry + 8 <= stack u ->
  (forall x, stack u <= x -> bytes entry x = bytes u x) -> mapped entry = mapped u ->
  limit base - stack_slack + 8 <= stack child <= stack entry - 32 -> stack child mod 16 = 8 ->
  (length args <= 32)%nat -> sent root entry alloc R args xs k child ->
  lf_fn fr = f ->
  (forall J, demands w md J m ro u fr (get_reg S64 RBP u) [] ->
    forall lw cap, R lw cap -> home_lower w J m ro u lw cap) ->
  demands w md K m ro u fr (get_reg S64 RBP u) [] ->
  retained_on w md c l child K ro arrays /\ top_link base child = top_link entry entry /\
  chain md (call_machine root) cs entry child nodes /\ (forall x, stack entry - 24 <= x < stack base+8 -> ~ reserved child x) /\
  callers_linked w (call_machine root) child child /\ valid_context w F inner /\ BufferedOrigin.generic w md c how F inner args /\ entered_generic F w inner args /\
  exists thread, registered_generic w thread inner F D.
Proof.
  intros base f m inner cs nodes F D Program Facts Ready Survive Honest Reach Replay Frame Back Member Plan Ctx Framed NZ Saved
    Old Slots Chain Parents Linked Heap Lock All Site LiveLoc Homes Frames Floor Above Map Range Align Count
    Sent Initial From Active.
  pose proof Program as (V & Plain & Reads & Env).
  pose proof (BufferedBase.public _ _ _ _ Ready) as G.
  pose proof (proj1 (BufferedBase.private_root _ _ _ _ Ready)) as Less.
  destruct (BufferedBase.private_root _ _ _ _ Ready) as (_ & _ & Thread0 & Lim0 & Head0 & _).
  fold base in Less,Thread0,Lim0,Head0.
  assert (SameTop : top_link (call_machine root) (call_machine root) = top_link base base).
  { unfold top_link. rewrite Thread0. exact Head0. }
  pose proof (proj1 Facts) as Source.
  destruct (sent_links w md rt c root l entry child cs nodes K ro arrays alloc R args xs k
    V Plain Reads Ready Honest Chain Parents Linked Back Heap Slots Lock All (proj1 Range) Sent)
    as (NewChain & Head & Links & Back' & New & Free & Wait & Register & Shape & Window).
  fold base in Head,Free,Shape. fold m in Shape,Wait.
  destruct Sent as (SP & PC & Saves & Map' & Same & BX & TLS0 & Size & Packet).
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Limit & Thread).
  assert (TLS : tls child = tls base) by congruence.
  assert (Eq : top child = top entry) by (change (top_link child child = top_link entry entry); unfold top_link at 1; rewrite TLS; exact Head).
  destruct (BufferedBase.limits _ _ _ (BufferedBase.public _ _ _ _ Ready)) as (_ & Apart & _). fold base in Apart.
  pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (BufferedBase.limits _ _ _ G)))))) as Space. unfold inline_space in Space. fold base in Space.
  unfold cc in Same. rewrite Thread0,Lim0 in Same. fold (cc base) in Same.
  assert (Lim : limit child = limit base).
  { rewrite <- Lim0,<- Limit. unfold limit. rewrite Thread,Thread0,TLS. apply read_at_agree.
    intros i I. cbn in I. apply Same; [unfold cc,cc_at|];lia. }
  assert (Stack : forall x, stack entry <= x < stack base+8 -> bytes child x = bytes entry x).
  { intros x X. apply Same; [intro Bad; apply (proj2 (proj2 Space x Bad))|];lia. }
  assert (Away : forall x, stack entry - 24 <= x < stack base+8 -> ~ reserved child x).
  { intros x X [Loan|[Loan|Loan]]; [lia|rewrite TLS in Loan; lia|]. unfold cc in Loan. rewrite TLS in Loan.
    exact (proj2 (proj2 Space x Loan) ltac:(lia)). }
  pose proof (SelectSuspended.keep_callers _ _ _ _ _ _ _ child Chain Parents ltac:(intros;apply Stack;lia)) as Counts.
  pose proof (metadata_at _ _ _ _ _ _ _ _ New) as Images.
  pose proof (linked_origins _ _ Honest) as Origins.
  pose proof (links_held _ _ _ _ _ _ _ _ (outside_at _ _ _ _ _ _ _ _ New)) as Older.
  assert (Pages : SelectMap.outer_mapped base child) by (unfold SelectMap.outer_mapped;rewrite Map';exact (proj1 Slots)).
  destruct (AdapterLocals.save_locals w md os rt a c root l site s u entry child ls pl rc K ro Frame
    (fun _ => conj Site (conj LiveLoc Homes)) Frames Plan Ctx Framed Floor
    ltac:(intros x X; destruct (Images x X) as [A B], (metadata_at _ _ _ _ _ _ _ _ Old x X) as [C E]; now rewrite A,B,C,E)
    ltac:(intros x X; rewrite Stack by lia; apply Above; lia)) as [Arrays [Hidden Span]].
  assert (Rows : local_rows md cs nodes m K base entry).
  { split; [exact Hidden|]. intros x cap H. specialize (Span x cap H). lia. }
  clear Span.
  pose proof (Register Arrays) as Trace.
  assert (Wide : callers_linked w base child child).
  { refine (RootProtect.widen _ _ _ _ Less _ Survive SameTop Links).
    destruct (BufferedBase.callers _ _ _ G) as (k0 & _ & Rs & _).
    intros p o L. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (Rs _ _ L))))))). }
  assert (Canon : LocatedMemory.canonical_memory (lc_mem l)).
  { destruct (RootRecovery.open_reached_live _ _ _ _ _ V Plain Reads Env (BufferedBase.member _ _ _ G) Reach) as (state & Inv & _ & fr0 & fuel & _ & Steps).
    assert (E : lc_mem l = c_mem state) by (now destruct Inv). rewrite E.
    pose proof (proj1 (proj2 (FixedPublic.inputs w md c how V Facts))) as Bytes. destruct Env as [_ Env].
    change (LocatedMemory.canonical_memory (c_mem (mkConfig fr0 [] (call_memory c) fuel))) in Bytes.
    clear -Steps Bytes Env. induction Steps; [|exact Bytes|auto]. destruct H.
    - eapply LocatedMemory.memory_step; eassumption.
    - exact (LinkedIR.bytes_ok _ _ _ _ H1). }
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
  { intros J Live. refine (move_packet root inner _ child child TLS0 ltac:(auto) args xs 0 ltac:(lia) ltac:(lia) _).
    eapply SelectNamedRun.packet_change; [exact Packet|]. intros lw cap Root.
    eapply home_change; [exact (From J Live lw cap Root)|reflexivity|auto|auto|auto|].
    intros x X. destruct (Images x X) as [A B], (metadata_at _ _ _ _ _ _ _ _ Old x X) as [C E]. now rewrite A,B,C,E. }
  split; [exact New|]. split; [exact Head|]. split; [exact NewChain|]. split; [exact Away|].
  split; [exact Links|]. split; [exact (conj Wide (conj Trace (conj (fun _ H => H) Shape)))|]. split.
  - split; [|apply (Move (SelectCrossMap.live w K child m))].
    split; [exact V|]. split; [exact Source|]. split; [reflexivity|]. split; [reflexivity|].
    split; [change (stack child < stack base); lia|]. split; [exact Older|]. split.
    { change (SelectCrossMap.rows w md base child (top child)). rewrite Eq.
      exact (BufferedSuspended.suspended_rows _ _ _ _ _ _ _ _ _ Ready Origins Images NewChain Counts ltac:(lia)). }
    exact Pages.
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
      exact (BufferedScan.loaded_origin _ _ _ _ _ _ _ _ _ G Origins Images Member Plan Kind Symbol).
    + unfold saved_origin. rewrite (proj2 (Z.eqb_neq _ _) Nonzero),TLS.
      assert (Top : top child = top_link base child) by (change (top_link child child = top_link base child); unfold top_link; now rewrite TLS).
      rewrite Top. exact (proj1 Shape).
    + intros cell Cell off In. rewrite Stack; [exact (Keep _ Cell _ In)|]. specialize (Bounds _ Cell). lia.
  - split.
    + split; [exact PC|]. split; [change (limit child - stack_slack + 8 <= stack child); lia|]. split; [exact Align|].
      split; [exact Back'|]. split; [exact Lim|]. split; [exact TLS|]. split; [change (stack child <= stack base); lia|].
      split; [exact (project_heap _ _ _ _ _ _ _ _ New)|]. split; [fold base in Free; rewrite <- TLS in Free; exact Free|]. split.
      { pose proof (chain_links _ _ _ _ _ _ NewChain) as Prefix. now rewrite <- Head,SameTop in Prefix. }
      split; [exact Current|]. split; [exact Separate|]. split; [exact Canon|].
      split; [exact (proj1 Replay)|]. split; [exact (proj1 (proj2 Replay))|]. split.
      { unfold inline_space. change (call_machine inner) with child. rewrite TLS,Lim. split; [exact (proj1 Space)|].
        intros x Hit. unfold cc in Hit. rewrite TLS in Hit. destruct (proj2 Space x Hit) as [Mapped Out].
        split; [rewrite Back'; [exact Mapped|unfold BufferedOrigin.lent; rewrite (proj1 G); right; now right]|lia]. }
      exact (conj Count (conj Size (Move K Active))).
    + destruct (BufferedRegister.register_call w md c root inner l cs entry (frame_link rc s) ls K ro arrays (reserved child) Ready New NewChain Head Wait
        eq_refl Rows Trace ltac:(change (limit base - stack_slack <= stack child <= stack entry); lia) TLS
        ltac:(intros x [Loan|Loan]; [left; lia|right; right; unfold cc in Loan; now rewrite TLS in Loan])
        ltac:(intros x X; fold base in X; apply Away; lia)) as ([thread Confined] & Number & Caches & Hide & Alive).
      exists thread. split; [|split; [intros; reflexivity|split; [intros; reflexivity|split; [intros; reflexivity|split; intros; reflexivity]]]].
      split; [exact Confined|]. split; [exact Number|]. split; [exact Caches|].
      destruct (outside_at _ _ _ _ _ _ _ _ New) as [_ Prior OldSpace _]. split.
      * intros x cap [A|A]; [exact (Prior x cap A)|exact (Current x cap A)].
      * split; [|exact (conj Hide Alive)]. intros x [A|[A _]]; [exact (OldSpace x A)|exact (Separate x A)].
Qed.
