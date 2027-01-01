(** The callee releases its locals before the caller uses an integer
    result. The caller may still need to spill the word from RDX. *)
From Backend Require BufferedBothExit BufferedLane BufferedResume BufferedReturnRoots.
From Backend Require BufferedInvoke BufferedEntryFunction BufferedLoan BufferedPins BufferedLet BufferedScan BufferedBase BufferedSegment BufferedAdvance FixedSender FixedAnchor BufferedFrame BufferedCut BufferedSaved.
From Backend Require BufferedOrigin ScalarHistory CallNormalize.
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
Section Return.
Context {how : BufferedOrigin.binding}.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv).
Let lo := layout_of md.
Context (E : OpenIR.effect) (mode : routing a) (c root inner : function_call).
Let s := call_machine inner.
Let inv := BufferedInvoke.indexed (how:=how) w md os a ge root E mode c.
Let leaf := BufferedBase.either w md os a how E ge mode c.
Let run := run_by mode (OutsideStep:=E) BufferEntry.owned (BufferedBase.result E w ge) ge lo (cuts os md) leaf c false.
Let hs : nat -> nat -> havoc := fun _ _ _ => false.
(** The child restores the caller's roots before the caller moves the
    result. The proof uses the IR history at the return instruction,
    regardless of how the outer function received its arguments. *)
Theorem plain_access (result : FileCall.exit_contract) pc u resume f st locals b jump prefix lf cs prior m fuel caller d rc links op K ro arrays :
  let pd := mkPending (destination_result caller d) None in
  let fr := mkLFrame f st locals None (Exec b prefix jump) in
  let l := mkLConfig fr ((lf,pd)::cs) prior fuel in
  let ret := mkLConfig (mkLFrame f st locals None (Exec b [] jump)) ((lf,pd)::cs) prior fuel in
  let lines := rejump_lines rc b None (EJumpPlain op) in
  program_ok md ge -> BufferedAccess.setup w md c root -> FixedSender.backed c u -> body_history md ret ->
  local_path ge lo [] l ret -> invalidate_locals locals prior = Some m ->
  (forall v, SelectMap.mapped_slots w (call_machine c) K prior v -> SelectMap.mapped_slots w (call_machine c) K m v) ->
  balance w true c lf cs m -> saved_locals md c lf cs ->
  SelectRetained.retained_on w md c (mkLConfig fr ((lf,pd)::cs) m fuel) u K ro arrays ->
  SelectRetained.waiting_all w md K m ro u ((lf,pd)::cs) links ->
  SelectMapLocal.return_map w K prior (call_machine c) s u ->
  SelectRuntime.lock_state w (bytes u) (tls (call_machine c)) = SelectRuntime.released ->
  direct_saved md os a (call_machine inner) (packet_bytes inner) lf cs m fuel caller (General (SelectResult.Plain d)) resume ->
  (exists parent before rest, suspended md (call_machine root) cs parent before rest caller s s /\
    rc_framed caller = true /\ frame_link caller parent <> 0%Z /\ backed root before /\
    active_frame w md os a root parent (mkLConfig lf cs m fuel) before) ->
  callers_linked w (call_machine root) s u -> SelectRuntime.word_at u (tls s) = limit s ->
  chain md (call_machine root) ((lf,pd)::cs) s u links ->
  frame rc s u -> exit_area rc s u -> (stack (call_machine root) + 8 <= tls s \/ tls s + 24 <= stack s)%Z ->
  (match d with
   | Some _ => exists (half : bool) src x, jump = JRet src /\ op = PReturnValue (RClass (if half then W else L)) src Plan.Registers /\
       fn_ret f = RClass (if half then W else L) /\ input_word half rc s u (view (lo_place lo f) st) src x
   | None => jump = JRetVoid /\ op = PReturnVoid Plan.Registers /\ fn_ret f = RVoid end) ->
  fragment result a inner ge lo (fun dst next v => dst = Some (Resume resume) /\
    (exists out, next = mkLConfig (with_store lf out) cs m fuel /\ lstep ge lo ret next) /\
    mapped v = mapped u /\ private_change (call_machine root) u v /\
    (forall p, p < tls s + 16 \/ tls s + 24 <= p -> bytes v p = bytes u p) /\ FixedSender.backed c v /\
    get_reg S64 RBP v = get_reg S64 RBP s /\
    pending_moves w md os a root next v caller (packet_bytes inner) (General (SelectResult.Plain d)) /\
    SelectRetained.resident w md c next v /\ SelectLocalState.live w md c next v) lines pc l u.
Proof.
  intros pd fr l ret lines Program Ready Map Path Local Pop Grow Bank SavedLF Roots Parents Slots Free
    (_ & nf & Move & _ & _ & _ & _ & At & Address & Room & Stack & pl & Plan & Ctx & Result)
    (parent & before & rest & Suspended & Framed & NZ & Back & Old) Child Limit Chain Frame Area Apart Input.
  pose proof (ScalarHistory.point _ _ Move At) as Point. clear At.
  rewrite (ScalarHistory.function _ _ Move) in Plan,Ctx,Result.
  pose proof (BufferedAccess.private_root _ _ _ _ Ready) as (_ & _ & TLS0 & _).
  pose proof (SelectForwardTrace.caller_cut_body _ _ _ _ _ _ _ Path) as Empty.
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
  assert (Run : fragment result a inner ge lo (fun dst next v => dst = Some (Resume resume) /\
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
        pose proof (BufferedResume.restore_access w md os a c root s parent before lf cs m fuel caller pl rest u t (refresh (lf_store lf) t) pd links
          Ready Chain Child Limit Apart Suspended Plan Ctx Framed NZ Back
          ltac:(unfold FixedSender.backed,t; rewrite released_map,Same; exact Map)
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
        * exact Empty.
        * exists d,pl,parent,e. split; [reflexivity|]. split; [exact Plan|]. split; [exact Ctx|]. split; [exact Dest|]. split; [exact At|].
          split; [eexists; exact (conj Member Home)|].
          split; [change (forall k, out (HSlot e) <> CCap k); rewrite Cell; destruct (temp_is_w _ _); discriminate|].
          split; [exact (bounds_at _ _ _ _ _ _ _ _ Current)|]. intro h0. split; [now rewrite released_reg by discriminate|].
          split; [unfold t,released in Restored |- *; destruct (packet_bytes inner >? 0)%Z; exact Restored|].
          split; [unfold t,released in Good |- *; destruct (packet_bytes inner >? 0)%Z; destruct Good; constructor; assumption|].
          intro h. eapply BufferedLane.keep_access; [exact Ready|exact Current| |reflexivity| |reflexivity|].
          -- destruct (Write h) as (p & q & P0 & Q0 & [Homes Frame0]). exists p,q. split; [exact P0|]. split; [exact Q0|].
             unfold t,released in Homes,Frame0 |- *. destruct (packet_bytes inner >? 0)%Z; constructor; assumption.
          -- unfold t,released. destruct (packet_bytes inner >? 0)%Z; reflexivity.
          -- pose proof (private_slot _ _ _ _ (get_reg S64 RDX t) Good Restored) as Safe. unfold t,released in Safe |- *.
             destruct (packet_bytes inner >? 0)%Z; exact Safe.
    - destruct Input as (-> & -> & Ret). eapply result_post; [exact (return_empty md root a inner ge pc resume f st locals b l lf cs prior m fuel rc u links pl caller
        parent before rest Skip Pop Chain Frame Area Suspended Body Apart Ret Address (proj1 Room) Stack Plan Ctx)|].
      intros dst next v (A & B & C & D & E0 & F). exact (conj A (conj B (conj C (conj D (conj E0 (or_introl F)))))). }
  eapply result_post; [exact Run|].
  intros dst next v (Addr & (st' & -> & Step) & Same & Private0 & Bytes & Pending).
  set (next := mkLConfig (with_store lf st') cs m fuel).
  pose proof (Public v Same Bytes) as Private.
  assert (Mapped : FixedSender.backed c v) by (unfold FixedSender.backed; rewrite Same; exact Map).
  split; [exact Addr|]. split; [exists st'; now split|]. split; [exact Same|]. split; [exact Private0|].
  assert (Restored : exists t, frame caller parent t /\ bytes t = bytes v /\ get_reg S64 RBP t = get_reg S64 RBP v).
  { destruct Pending as [Pending|[Before _]].
    2: { eexists. exact (conj Before (conj (released_bytes _ _ _) (released_reg _ _ _ S64 RBP ltac:(discriminate)))). }
    assert (After : exists t, active md parent next t /\ bytes t = bytes v /\ get_reg S64 RBP t = get_reg S64 RBP v).
    { specialize (Pending (hs 0 0)). unfold released in Pending. destruct (packet_bytes inner >? 0)%Z; destruct d as [d|].
      1,3: destruct Pending as [_ [r [_ Post]]]; eexists; split; [exact (Post (hs 0 0))|]; destruct r; split; reflexivity.
      all: destruct Pending as [_ Post]; eexists; split; [exact (Post (hs 0 0))|]; split; reflexivity. }
    destruct After as (t & (p & q & A & B & Body') & Rest). unfold next in A,B. cbn [lc_frame lf_fn with_store] in A,B.
    rewrite Plan in A. injection A as <-. rewrite Ctx in B. injection B as <-. exists t. exact (conj (body_frame _ _ _ _ _ Body') Rest). }
  split; [exact Bytes|]. split; [exact Mapped|]. split.
  { destruct Restored as (t & [BP _] & _ & Eq). destruct Suspended as (_ & _ & _ & _ & _ & _ & _ & OldBP & _).
    rewrite <- Eq,BP,OldBP. symmetry. exact (proj1 (body_frame _ _ _ _ _ Body)). }
  split.
  { destruct Pending as [Pending|[_ Pending]]; [left|now right].
    intro h0. specialize (Pending h0). unfold released in Pending |- *.
    destruct (packet_bytes inner >? 0)%Z; destruct d as [d|].
    1,3: destruct Pending as [Clear [r [Home Write]]]; split; [exact Clear|]; exists r; split; [exact Home|].
    all: try (destruct Pending as [Clear Write]; split; [exact Clear|]).
    all: intro h; exists parent; refine (BufferedResume.restore_access w md os a c root s parent before lf cs m fuel caller pl rest u _ st' pd links
      Ready Chain Child Limit Apart Suspended Plan Ctx Framed NZ Back _ _ _ Old _); [exact Mapped|exact Private|exact Bytes|apply Write]. }
    pose proof Suspended as (Tail & _ & _ & _ & _ & TLS & Top & _).
    assert (Head : top_link s s = frame_link caller parent).
    { unfold top_link at 1. rewrite TLS. rewrite (frame_top _ _ _ (body_frame _ _ _ _ _ Body)),Framed in Top. exact Top. }
    refine (BufferedReturnRoots.return_access w md ge root c s parent u v caller pl pd [] lf cs m fuel st' (mkLFrame f st locals None (Exec b [] jump)) K ro arrays links
      Valid Plain Keep Env Ready Path Step Chain Parents ltac:(destruct Roots; constructor; assumption)
      (fun Top Meta => Grow v (SelectMapLocal.unlink_map _ _ _ _ _ _ _ Slots Top Meta Same Bytes)) Free SavedLF Bank Plan Ctx Framed (fun n C _ => Unique n C) Point Head
      (eq_trans (proj2 (proj2 (chain_bounds _ _ _ _ _ _ Tail))) TLS0) Apart Same Private ltac:(intros; apply Bytes; lia) Restored _).
    + intros _ Active. apply SelectRetained.at_cut.
      * exact Empty.
      * apply (in_body w md c next v K ro (fun n => Point n None)). exact Active.
Qed.

(** The ordinary caller also accounts for any objects the callee
    released. Its saved entry supplies the history for the common proof. *)
Theorem plain pc u resume f st locals b jump prefix lf cs prior m fuel caller d rc links op K ro arrays :
  let pd := mkPending (destination_result caller d) None in
  let fr := mkLFrame f st locals None (Exec b prefix jump) in
  let l := mkLConfig fr ((lf,pd)::cs) prior fuel in
  let ret := mkLConfig (mkLFrame f st locals None (Exec b [] jump)) ((lf,pd)::cs) prior fuel in
  let lines := rejump_lines rc b None (EJumpPlain op) in
  BufferedOrigin.buffered c = true -> inv l pc u -> stays_on mode lines ->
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
  intros pd fr l ret lines Test Now LocalLines Local Pop Gone Grow Bank SavedLF Roots Parents Slots Free Saved
    Control Parent Child Limit Chain Borrow Frame Area Apart Input Nonempty Here Interior.
  pose proof Now as [[Facts Outside Label Program Path Replay Map Exit _ _ _ _ _] [Actual Account]].
  pose proof (BufferedBase.start _ _ _ _ how _ _ _ Test Facts Exit) as Ready.
  pose proof Saved as (_ & nf & Move & _ & Suffix & Window & Site & _ & Address & Room & _).
  refine (BufferedBothExit.place w md os a ge E mode c root inner l pc u _ _ lines resume Test Now Chain Borrow Address Suffix LocalLines Nonempty Here Interior _).
  pose proof (BufferedBase.member _ _ _ (BufferedBase.public _ _ _ _ Ready)) as Member.
  assert (Past : body_history md ret).
  { destruct Program as (V & Plain & Reads & Env).
    apply (reached_body md ge c ret V Plain Reads Env (BufferedBase.member _ _ _ (BufferedBase.public _ _ _ _ Ready))).
    destruct Path as (z & init & first & Neg & Start & Reach). exists z,init,first. split; [exact Neg|].
    split; [exact Start|exact (append_core _ _ _ _ _ Reach (local_run _ _ _ _ _ Local))]. }
  refine (CallNormalize.advance a _ inner ge lo _ _ lines pc l u _ _
    (plain_access _ pc u resume f st locals b jump prefix lf cs prior m fuel caller d rc links op K ro arrays
      Program (BufferedAccess.prepared _ _ _ _ Ready) Map Past Local Pop Grow Bank SavedLF Roots Parents Slots Free Saved
      Parent Child Limit Chain Frame Area Apart Input)).
  - intros next v [Bad _]. discriminate.
  - intros dst next v (Addr & (out & -> & Step) & _ & Private & _ & Back & _ & Pending & New & Live).
    destruct (ScalarHistory.public w md os a ge E c root fr lf nf pd cs prior m fuel ret out v caller (SelectResult.Plain d) (packet_bytes inner) locals K
      Move Program Member Path Replay Actual Account Local Step Pop Gone Control Bank Pending New Live)
      as (Steps & Reached & Later & Open & Paid & Frame' & Spare & _ & Moves & Heap & Alive).
    exists (mkLConfig (with_store nf out) cs m fuel). split; [exact Steps|].
    split; [exact Addr|]. split; [reflexivity|]. split; [exact Site|]. left. exists root.
    split; [|now split]. constructor; try assumption.
    + exact (BufferedBase.carry _ _ _ _ how _ _ _ _ Test Facts Exit (rt_step _ _ _ _ (BufferedSaved.spill _ _ _ _ _ _ Private))).
    + intros _. exact Frame'.
    + right. split; [exact Suffix|]. split; [exact Frame'|]. exists caller,(General (SelectResult.Plain d)),(packet_bytes inner).
      exact (conj Room (conj Window Moves)).
Qed.
End Return.
