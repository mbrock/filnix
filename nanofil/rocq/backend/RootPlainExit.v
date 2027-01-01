(** The callee releases its locals before the caller uses an integer
    result. The caller may still need to spill the word from RDX. *)
From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps.
From Backend Require Import Asm Plan Layout Emit Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AllocatedHome
  Amd64StaticUsesLines Amd64AuditCompiler Amd64Compiled Amd64Xmm Amd64File Located LocatedAllocation
  Gimso SelectRep SelectFile SelectFragment SelectMoves SelectReturn SelectCall SelectStack SelectResult
  SelectImportLane SelectDriver SelectInv SelectRelease SelectReservation SelectSpill SelectLanes.
From Backend Require SelectRuntime SelectRetained SelectForwardTrace LocatedReplay SelectMapLocal.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
From Backend Require Import SelectLiveness SelectTrack.
From Backend Require RootLocalReturn RootSaved RootCut RootKind RootCarry RootPush RootDelivery
  PacketRoot OpenReplay OpenLocated ColdOrigin ImageOrigin Ledger History SelectReserved SelectReleaseLocals.
From Backend Require RootResume RootLane RootTuple SelectFramed AdapterCases RootDirectWide RootSegment
  AdapterExit BufferEntry ProviderDelivery SelectLaneReturn SelectNumericReturn SelectTuple.
From Backend Require Import Amd64LoopGuard.
From Backend Require RootBothExit ScalarHistory CallNormalize.
Section Return.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv).
Let lo := layout_of md.
Context (E : OpenIR.effect) (mode : routing a) (c root inner : function_call).
Let s := call_machine inner.
Let inv := RootDelivery.indexed_with w md os a ge root true E mode c.
Let leaf := AdapterCases.either E w md os a ge mode c.
Let run := run_by mode (OutsideStep:=E) BufferEntry.owned (ProviderDelivery.result E w ge) ge lo (cuts os md) leaf c false.
Let hs : nat -> nat -> havoc := fun _ _ _ => false.
Theorem plain pc u resume f st locals b jump prefix lf cs prior m fuel caller d rc links op K ro arrays :
  let pd := mkPending (destination_result caller d) None in
  let fr := mkLFrame f st locals None (Exec b prefix jump) in
  let l := mkLConfig fr ((lf,pd)::cs) prior fuel in
  let ret := mkLConfig (mkLFrame f st locals None (Exec b [] jump)) ((lf,pd)::cs) prior fuel in
  let lines := rejump_lines rc b None (EJumpPlain op) in
  PacketRoot.adapter c = true -> inv l pc u -> stays_on mode lines ->
  local_path ge lo [] l ret -> invalidate_locals locals prior = Some m ->
  SelectReleaseLocals.released_locals K prior m ->
  (forall v, SelectMap.mapped_slots w (call_machine c) K prior v -> SelectMap.mapped_slots w (call_machine c) K m v) ->
  balance w true c lf cs m -> saved_locals md c lf cs ->
  SelectRetained.retained_on w md c (mkLConfig fr ((lf,pd)::cs) m fuel) u K ro arrays ->
  SelectRetained.waiting_all w md K m ro u ((lf,pd)::cs) links ->
  SelectMapLocal.return_map w K prior (call_machine c) s u ->
  SelectRuntime.lock_state w (bytes u) (tls (call_machine c)) = SelectRuntime.released ->
  direct_saved md os a (call_machine inner) (packet_bytes inner) lf cs m fuel caller (General (SelectResult.Plain d)) resume ->
  frame_ready (mkLConfig lf cs m fuel) ->
  (exists parent before rest, suspended md (call_machine root) cs parent before rest caller s s /\
    rc_framed caller = true /\ frame_link caller parent <> 0%Z /\ backed root before /\
    active_frame w md os a root parent (mkLConfig lf cs m fuel) before) ->
  callers_linked w (call_machine root) s u -> SelectRuntime.word_at u (tls s) = limit s ->
  chain md (call_machine root) ((lf,pd)::cs) s u links -> borrowed root inner ->
  frame rc s u -> exit_area rc s u -> (stack (call_machine root) + 8 <= tls s \/ tls s + 24 <= stack s)%Z ->
  (match d with
   | Some _ => exists (half : bool) src x, jump = JRet src /\ op = PReturnValue (RClass (if half then W else L)) src Plan.Registers /\
       fn_ret f = RClass (if half then W else L) /\ input_word half rc s u (view (lo_place lo f) st) src x
   | None => jump = JRetVoid /\ op = PReturnVoid Plan.Registers /\ fn_ret f = RVoid end) -> lines <> [] ->
  Amd64LoopGuard.placed_at (output_lines os) pc lines ->
  (forall j, (pc < j < pc + List.length lines)%nat -> cuts os md j = false) ->
  run l pc u.
Proof.
  intros pd fr l ret lines Test Now LocalLines Local Pop Gone Grow Bank SavedLF Roots Parents Slots Free
    (_ & nf & Move & _ & Suffix & Window & Site & At & Address & Room & Stack & pl & Plan & Ctx & Result)
    Control (parent & before & rest & Suspended & Framed & NZ & Back & Old) Child Limit Chain Borrow Frame Area Apart Input Nonempty Here Interior.
  pose proof (ScalarHistory.point _ _ Move At) as Point. clear At.
  rewrite (ScalarHistory.function _ _ Move) in Plan,Ctx,Result.
  pose proof Now as [[Facts Outside Label Program Path Replay Map Exit _ _ _ _ _] [Actual Account]].
  pose proof (RootCarry.setup _ _ _ _ _ _ Test _ Facts Exit) as Ready.
  pose proof (proj1 (PacketRoot.Generic.initial_call _ _ _ (RootSaved.ready _ _ _ _ Ready))) as Entry.
  pose proof (RootSaved.root _ _ _ _ Ready) as (_ & (_ & _ & _ & _ & TLS0 & _) & _).
  destruct Program as (Valid & Plain & Keep & Env).
  assert (Public : forall v, mapped v = mapped u ->
    (forall p, p < tls s + 16 \/ tls s + 24 <= p -> bytes v p = bytes u p) -> private_change (call_machine c) u v).
  { intros v Same Bytes p Away. split; [|now rewrite Same]. apply Bytes.
    rewrite (proj2 (proj2 (chain_bounds _ _ _ _ _ _ Chain))),TLS0. lia. }
  destruct (here _ _ _ _ _ _ _ _ Old) as (p & q & P & Q & Body). cbn [lc_frame lf_fn] in P,Q.
  rewrite Plan in P. injection P as <-. rewrite Ctx in Q. injection Q as <-.
  pose proof (local_run _ _ _ _ _ Local) as Skip.
  assert (Unique : forall n, In (n,Syntax.P) (pm_temps (lo_place lo (lf_fn lf))) -> ~ In n (Single.result_names (pd_res pd))).
  { destruct d as [n|]; [|intros ? ? []]. destruct Result as (_ & Only & _).
    intros t Class [Eq|[]]. subst t. specialize (Only _ Class). destruct (temp_is_w _ _); discriminate. }
  assert (Run : fragment (AdapterExit.checked E w ge) a inner ge lo (fun dst next v => dst = Some (Resume resume) /\
    (exists st', next = mkLConfig (with_store lf st') cs m fuel /\ lstep ge lo ret next) /\
    mapped v = mapped u /\ private_change (call_machine root) u v /\
    (forall p, (p < tls s + 16 \/ tls s + 24 <= p)%Z -> bytes v p = bytes u p) /\
    scalar_returned w md os a hs root parent next caller d (packet_bytes inner) v) lines pc l u).
  { destruct d as [d|].
    - destruct Input as (half & src & x & -> & -> & Ret & Word). destruct Result as (Member & Only & [(r & Dest & Home & Saved)|(e & Dest & At & Home)]).
      + eapply result_post; [exact (return_register md root a inner ge pc resume f st locals b src l lf cs prior m fuel rc u links x pl caller d r
          parent before rest half Skip Chain Frame Area Suspended Body Apart Ret Word Address (proj1 Room) Stack Plan Ctx Pop Dest Home Member Only Saved)|].
        intros dst next v (A & B & C & D & E0 & F). exact (conj A (conj B (conj C (conj D (conj E0 (or_introl F)))))).
      + refine (return_scalar a inner ge lo pc resume f st locals b src l lf pd cs prior fuel rc u x half _ Skip Frame Area Word Address _).
        intros v (Bytes & Same & Clear & Value & SP & BP & Top & Regs). fold s in Bytes.
        set (t := released (packet_bytes inner) (hs 0 0) v).
        pose proof (released_body md (call_machine root) lf cs s v parent rest pl caller before (packet_bytes inner) (hs 0 0)
          Suspended ltac:(intros p Range; rewrite Bytes by lia; exact (suspended_stack _ _ _ _ _ _ _ _ Chain p Range))
          Plan Ctx Body BP Top Regs SP (proj1 Room) Stack) as Fresh. fold t in Fresh.
        pose proof (body_frame _ _ _ _ _ Fresh) as Restored.
        assert (Private : private_change (call_machine root) u v).
        { intros p Away. split; [|now rewrite Same]. destruct (chain_bounds _ _ _ _ _ _ Chain) as (_ & _ & TLS). apply Bytes. rewrite TLS. lia. }
        pose proof (RootResume.restore w md os a c root s parent before lf cs m fuel caller pl rest u t (refresh (lf_store lf) t) pd links
          Ready Chain Child Limit Apart Suspended Plan Ctx Framed NZ Back
          ltac:(unfold ImageOrigin.backed,t; rewrite released_map,Same; exact Map)
          ltac:(unfold private_change,t; rewrite released_bytes,released_map; exact (Public v Same Bytes))
          ltac:(unfold t; rewrite released_bytes; exact Bytes) Old
          (ex_intro _ pl (ex_intro _ caller (conj Plan (conj Ctx Fresh))))) as Current.
        assert (Good : slot_ok caller parent t e).
        { assert (Eq : lo_place (layout_of md) (lf_fn lf) = allocated_placement (lf_fn lf) pl caller).
          { unfold layout_of. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
          rewrite Eq in Member,Home. exact (slots _ _ _ _ _ _ _ _ Current pl caller d _ e Plan Ctx Member (or_introl (eq_sym Home))). }
        destruct (SelectResult.bind_spilled md ge t parent pl caller f st b src lf cs m fuel d e _ locals prior Pop Plan Ctx Fresh Ret
          ltac:(unfold t; rewrite released_reg by discriminate; exact Value) Home Good Member Only) as (out & Step & Cell & Write).
        eexists. split; [apply rt_step; exact Step|]. split; [reflexivity|]. split; [exists out; auto|].
        split; [exact Same|]. split; [exact Private|]. split; [exact Bytes|]. right. split; [exact Restored|]. split.
        * exact (SelectForwardTrace.caller_cut_member _ _ _ _ _ _ _ _ _ Valid Plain Keep Env Entry Path).
        * exists d,pl,parent,e. split; [reflexivity|]. split; [exact Plan|]. split; [exact Ctx|]. split; [exact Dest|]. split; [exact At|].
          split; [eexists; exact (conj Member Home)|].
          split; [change (forall k, out (HSlot e) <> CCap k); rewrite Cell; destruct (temp_is_w _ _); discriminate|].
          split; [exact (bounds_at _ _ _ _ _ _ _ _ Current)|]. intro h0. split; [now rewrite released_reg by discriminate|].
          split; [unfold t,released in Restored |- *; destruct (packet_bytes inner >? 0)%Z; exact Restored|].
          split; [unfold t,released in Good |- *; destruct (packet_bytes inner >? 0)%Z; destruct Good; constructor; assumption|].
          intro h. eapply RootLane.keep_private; [exact Ready|exact Current| |reflexivity| |reflexivity|].
          -- destruct (Write h) as (p & q & P0 & Q0 & [Homes Frame0]). exists p,q. split; [exact P0|]. split; [exact Q0|].
             unfold t,released in Homes,Frame0 |- *. destruct (packet_bytes inner >? 0)%Z; constructor; assumption.
          -- unfold t,released. destruct (packet_bytes inner >? 0)%Z; reflexivity.
          -- pose proof (private_slot _ _ _ _ (get_reg S64 RDX t) Good Restored) as Safe. unfold t,released in Safe |- *.
             destruct (packet_bytes inner >? 0)%Z; exact Safe.
    - destruct Input as (-> & -> & Ret). eapply result_post; [exact (return_empty md root a inner ge pc resume f st locals b l lf cs prior m fuel rc u links pl caller
        parent before rest Skip Pop Chain Frame Area Suspended Body Apart Ret Address (proj1 Room) Stack Plan Ctx)|].
      intros dst next v (A & B & C & D & E0 & F). exact (conj A (conj B (conj C (conj D (conj E0 (or_introl F)))))). }
  refine (RootBothExit.place w md os a ge E mode c root inner l pc u _ _ lines resume Test Now Chain Borrow Address Suffix LocalLines Nonempty Here Interior _).
  refine (CallNormalize.advance a _ inner ge lo _ _ lines pc l u _ _ Run).
  { intros next v [Bad _]. discriminate. }
  intros dst next v (Addr & (st' & -> & Step) & Same & Private0 & Bytes & Pending).
  set (next := mkLConfig (with_store lf st') cs m fuel).
  pose proof (Public v Same Bytes) as Private.
  assert (Mapped : ImageOrigin.backed c v) by (unfold ImageOrigin.backed; rewrite Same; exact Map).
  assert (Resumed : SelectRetained.resident_with [] w md c next v /\ SelectLocalState.live w md c next v).
  2: { assert (Moves : pending_moves w md os a root next v caller (packet_bytes inner) (General (SelectResult.Plain d))).
    2: { destruct (ScalarHistory.public w md os a ge E c root fr lf nf pd cs prior m fuel ret st' v caller (SelectResult.Plain d) (packet_bytes inner) locals K
        Move (conj Valid (conj Plain (conj Keep Env))) Entry Path Replay Actual Account Local Step Pop Gone Control Bank Moves
        (proj1 Resumed) (proj2 Resumed)) as (Steps & Reached & Later & Open & Paid & Frame' & Spare & _ & Installed & Heap & Alive).
      exists (mkLConfig (with_store nf st') cs m fuel). split; [exact Steps|].
      split; [exact Addr|]. split; [reflexivity|]. split; [exact Site|]. left. exists root.
      split; [|exact (conj Open Paid)]. constructor; try assumption.
      - exact (conj Valid (conj Plain (conj Keep Env))).
      - exact (RootCarry.carry _ _ _ _ _ _ Test _ _ Ready Exit (rt_step _ _ _ _ (RootSaved.spill _ _ _ _ _ _ Private0))).
      - intros _ _. exact Frame'.
      - right. split; [exact Suffix|]. split; [exact Frame'|]. exists caller,(General (SelectResult.Plain d)),(packet_bytes inner).
        exact (conj Room (conj Window Installed)). }
    destruct Pending as [Pending|[_ Pending]]; [left|now right].
    intro h0. specialize (Pending h0). unfold released in Pending |- *.
    destruct (packet_bytes inner >? 0)%Z; destruct d as [d|].
    1,3: destruct Pending as [Clear [r [Home Write]]]; split; [exact Clear|]; exists r; split; [exact Home|].
    all: try (destruct Pending as [Clear Write]; split; [exact Clear|]).
    all: intro h; exists parent; refine (RootResume.restore w md os a c root s parent before lf cs m fuel caller pl rest u _ st' pd links
      Ready Chain Child Limit Apart Suspended Plan Ctx Framed NZ Back _ _ _ Old _); [exact Mapped|exact Private|exact Bytes|apply Write]. }
    pose proof Suspended as (Tail & _ & _ & _ & _ & TLS & Top & _).
    assert (Head : top_link s s = frame_link caller parent).
    { unfold top_link at 1. rewrite TLS. rewrite (frame_top _ _ _ (body_frame _ _ _ _ _ Body)),Framed in Top. exact Top. }
    refine (RootLocalReturn.adapter_return_roots w md ge root c s parent u v caller pl pd [] lf cs m fuel st' (mkLFrame f st locals None (Exec b [] jump)) K ro arrays links
      Valid Plain Keep Env Ready _ Step Chain Parents ltac:(destruct Roots; constructor; assumption)
      (fun Top Meta => Grow v (SelectMapLocal.unlink_map _ _ _ _ _ _ _ Slots Top Meta Same Bytes)) Free SavedLF Bank Plan Ctx Framed (fun n C _ => Unique n C) Point Head
      (eq_trans (proj2 (proj2 (chain_bounds _ _ _ _ _ _ Tail))) TLS0) Apart Same Private ltac:(intros; apply Bytes; lia) _ _).
    + destruct Path as (z & init & first & Neg & Start & Reach). exists z,init,first. split; [exact Neg|].
      split; [exact Start|eapply append_core; eassumption].
    + destruct Pending as [Pending|[Before _]].
      2: { eexists. exact (conj Before (conj (released_bytes _ _ _) (released_reg _ _ _ S64 RBP ltac:(discriminate)))). }
      assert (After : exists t, active md parent next t /\ bytes t = bytes v /\ get_reg S64 RBP t = get_reg S64 RBP v).
      { specialize (Pending (hs 0 0)). unfold released in Pending. destruct (packet_bytes inner >? 0)%Z; destruct d as [d|].
        1,3: destruct Pending as [_ [r [_ Post]]]; eexists; split; [exact (Post (hs 0 0))|]; destruct r; split; reflexivity.
        all: destruct Pending as [_ Post]; eexists; split; [exact (Post (hs 0 0))|]; split; reflexivity. }
      destruct After as (t & (p & q & A & B & Body') & Rest). unfold next in A,B. cbn [lc_frame lf_fn with_store] in A,B.
      rewrite Plan in A. injection A as <-. rewrite Ctx in B. injection B as <-. exists t. exact (conj (body_frame _ _ _ _ _ Body') Rest).
    + intros _ Active. apply SelectRetained.at_cut.
      * exact (SelectForwardTrace.caller_cut_member _ _ _ _ _ _ _ _ _ Valid Plain Keep Env Entry Path).
      * apply (in_body w md c next v K ro (fun n => Point n None)). exact Active.
Qed.
End Return.
