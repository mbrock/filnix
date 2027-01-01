(** The caller of a pointer function receives the address and its
    [[lower]] in different registers. The collector still needs the
    lower while the caller copies the address to its home. *)
From Backend Require BufferedBothExit BufferedLane BufferedResume BufferedReturnRoots.
From Backend Require BufferedInvoke BufferedEntryFunction BufferedLoan BufferedPins BufferedLet BufferedScan BufferedBase BufferedSegment BufferedAdvance FixedSender FixedAnchor BufferedFrame BufferedCut BufferedSaved.
From Backend Require BufferedOrigin ScalarHistory.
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
Theorem pair pc u resume f st b src prefix lf cs m fuel caller d rc links K ro arrays x lw cap :
  let pd := mkPending (CResult d P) None in
  let fr := mkLFrame f st [] None (Exec b prefix (JRet src)) in
  let l := mkLConfig fr ((lf,pd)::cs) m fuel in
  let ret := mkLConfig (mkLFrame f st [] None (Exec b [] (JRet src))) ((lf,pd)::cs) m fuel in
  let lines := rejump_lines rc b None (EJumpPlain (PReturnValue (RClass P) src Plan.Registers)) in
  BufferedOrigin.buffered c = true -> inv l pc u -> stays_on mode lines -> local_path ge lo [] l ret ->
  balance w true c lf cs m -> saved_locals md c lf cs ->
  SelectRetained.retained_on w md c l u K ro arrays ->
  SelectRetained.waiting_all w md K m ro u ((lf,pd)::cs) links ->
  SelectMapLocal.return_map w K m (call_machine c) s u ->
  SelectRuntime.lock_state w (bytes u) (tls (call_machine c)) = SelectRuntime.released ->
  direct_saved md os a (call_machine inner) (packet_bytes inner) lf cs m fuel caller (General (SelectResult.Pair d)) resume ->
  frame_ready (mkLConfig lf cs m fuel) ->
  (exists parent before rest, suspended md (call_machine root) cs parent before rest caller s s /\
    rc_framed caller = true /\ frame_link caller parent <> 0%Z /\ backed root before /\
    active_frame w md os a root parent (mkLConfig lf cs m fuel) before) ->
  callers_linked w (call_machine root) s u -> SelectRuntime.word_at u (tls s) = limit s ->
  chain md (call_machine root) ((lf,pd)::cs) s u links -> borrowed root inner ->
  frame rc s u -> exit_area rc s u -> (stack (call_machine root) + 8 <= tls s \/ tls s + 24 <= stack s)%Z ->
  fn_ret f = RClass P -> pair_input rc s u src x lw ->
  value_x ge (view (lo_place lo f) st) P src = Some (WPtr (mkPtr (wrap S64 x) cap)) ->
  SelectRuntime.home_lower w K m ro u lw cap -> lines <> [] ->
  placed_at (output_lines os) pc lines ->
  (forall j, (pc < j < pc + List.length lines)%nat -> cuts os md j = false) -> run l pc u.
Proof.
  intros pd fr l ret lines Test Now LocalLines Local Bank SavedLF Roots Parents Slots Free
    (_ & nf & Move & _ & Suffix & Window & Site & At & Address & Room & Stack & pl & Plan & Ctx & off & Wide & Low & Lower & Member & Only & Place)
    Control (parent & before & rest & Suspended & Framed & NZ & Back & Old) Child Limit Chain Borrow Frame Area Apart Ret Input Value Root Nonempty Here Interior.
  pose proof (ScalarHistory.point _ _ Move At) as Point. clear At.
  pose proof (ScalarHistory.function _ _ Move) as Fn.
  rewrite Fn in Plan,Ctx,Lower,Member,Only,Place.
  pose proof (local_run _ _ _ _ _ Local) as Skip.
  pose proof Now as [[Facts Outside Label Program Path Replay Map Exit _ _ _ _ _] [Actual Account]].
  pose proof (BufferedBase.start _ _ _ _ how _ _ _ Test Facts Exit) as Ready.
  pose proof (BufferedBase.member _ _ _ (BufferedBase.public _ _ _ _ Ready)) as Entry.
  pose proof (BufferedBase.private_root _ _ _ _ Ready) as (_ & _ & TLS0 & _).
  destruct (here _ _ _ _ _ _ _ _ Old) as (p & q & A & B & Body). cbn [lc_frame lf_fn] in A,B.
  rewrite Plan in A. injection A as <-. rewrite Ctx in B. injection B as <-.
  refine (BufferedBothExit.place w md os a ge E mode c root inner l pc u _ _ lines resume Test Now Chain Borrow Address Suffix LocalLines Nonempty Here Interior _).
  refine (SelectResult.numeric_pair a inner ge lo pc resume rc b src u x lw l ret _ Skip Frame Area Input Address _).
    intros v Same Bytes Clear D C SP BP Top Regs. fold s in Bytes.
    set (t0 := released (packet_bytes inner) (fun _ => false) v).
    pose proof (released_body md (call_machine root) lf cs s v parent rest pl caller before (packet_bytes inner) (fun _ => false)
      Suspended ltac:(intros p Range; rewrite Bytes by lia; exact (suspended_stack _ _ _ _ _ _ _ _ Chain p Range))
      Plan Ctx Body BP Top Regs SP (proj1 Room) Stack) as Fresh.
    fold t0 in Fresh. pose proof (body_frame _ _ _ _ _ Fresh) as Restored.
    assert (Private : private_change (call_machine c) u v).
    { intros p Away. split; [|now rewrite Same]. destruct (chain_bounds _ _ _ _ _ _ Chain) as (_ & _ & TLS). apply Bytes. rewrite TLS,TLS0. lia. }
    assert (Mapped : FixedSender.backed c v) by (unfold FixedSender.backed; rewrite Same; exact Map).
    set (pm := lo_place lo (lf_fn lf)) in *.
    pose proof (BufferedResume.restore w md os a c root s parent before lf cs m fuel caller pl rest u t0 (refresh (lf_store lf) t0) pd links
      Ready Chain Child Limit Apart Suspended Plan Ctx Framed NZ Back
      ltac:(unfold FixedSender.backed,t0; rewrite released_map; exact Mapped)
      ltac:(unfold private_change,t0; rewrite released_bytes,released_map; exact Private)
      ltac:(unfold t0; rewrite released_bytes; exact Bytes) Old
      (ex_intro _ pl (ex_intro _ caller (conj Plan (conj Ctx Fresh))))) as Current.
    assert (Slot : slot_ok caller parent t0 off).
    { assert (Eq : pm = allocated_placement (lf_fn lf) pl caller).
      { change (function_placement (Abi.module_symbols md) (lf_fn lf) = allocated_placement (lf_fn lf) pl caller).
        unfold function_placement. now rewrite Plan,Ctx. }
      unfold pm,lo in Eq; rewrite Eq in Member,Lower. exact (slots _ _ _ _ _ _ _ _ Current pl caller d P off Plan Ctx Member (or_intror (conj eq_refl (eq_sym Lower)))). }
    rewrite <- D in Value.
    assert (Bind : exists out, let next := mkLConfig (with_store lf out) cs m fuel in
      lstep ge lo ret next /\ read_temp pm out d P = Some (WPtr (mkPtr (get_reg S64 RDX t0) cap)) /\
      pair_pending w md os a root next caller d (packet_bytes inner) v).
    { destruct Place as [(r & Dest & Home & Saved)|(e & Dest & At & Home & Distinct)].
      2: { assert (Eq : pm = allocated_placement (lf_fn lf) pl caller).
           { unfold pm,lo,layout_of. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
           assert (Good : slot_ok caller parent t0 e).
           { unfold pm,lo in Eq; rewrite Eq in Member,Home. exact (slots _ _ _ _ _ _ _ _ Current pl caller d P e Plan Ctx Member (or_introl (eq_sym Home))). }
           destruct (SelectResult.bind_spilled_pointer md ge t0 parent pl caller f st b src lf cs m fuel d e off cap
             Plan Ctx Fresh Ret ltac:(unfold t0; rewrite released_reg by discriminate; exact Value)
             Home Lower Distinct Good Slot Member Only) as (out & Step & Read & Write).
           exists out. split; [exact Step|]. split; [exact Read|]. split; [exact Member|]. right. exists parent,e,off.
           split; [exact Dest|]. split; [exact At|]. split; [exact Low|]. split; [exact Lower|]. split; [exact Home|]. split.
           { change (forall k, out (HSlot e) <> CCap k).
             change (read_temp pm out d P = Some (WPtr (mkPtr (get_reg S64 RDX t0) cap))) in Read.
             unfold read_temp,pm,lo in Read. rewrite Home in Read.
             intros k EqK. now rewrite EqK in Read. }
           split; [exact (bounds_at _ _ _ _ _ _ _ _ Current)|]. intro h0. split; [now rewrite released_reg by discriminate|].
           split; [unfold t0,released in Restored |- *; destruct (packet_bytes inner >? 0)%Z; exact Restored|].
           split; [unfold t0,released in Good |- *; destruct (packet_bytes inner >? 0)%Z; destruct Good; constructor; assumption|].
           split; [unfold t0,released in Slot |- *; destruct (packet_bytes inner >? 0)%Z; destruct Slot; constructor; assumption|].
           intro h. eapply BufferedLane.keep_private; [exact Ready|exact Current| |reflexivity| |reflexivity|].
           - destruct (Write h) as (p & q & P0 & Q0 & [Homes Frame0]). exists p,q. split; [exact P0|]. split; [exact Q0|].
             unfold t0,released in Homes,Frame0 |- *. destruct (packet_bytes inner >? 0)%Z; constructor; assumption.
           - unfold t0,released. destruct (packet_bytes inner >? 0)%Z; reflexivity.
           - pose proof (pair_local _ _ _ _ _ h Restored Good Slot) as Safe. unfold t0,released in Safe |- *.
             destruct (packet_bytes inner >? 0)%Z; exact Safe. }
      destruct (SelectResult.bind_pointer md ge t0 parent pl caller f st b src lf cs m fuel d r off cap
      Plan Ctx Fresh Ret ltac:(unfold t0; rewrite released_reg by discriminate; exact Value)
      Home Lower Slot Member Only Saved) as (out & Step & Read & Write).
      exists out. split; [exact Step|]. split; [exact Read|]. split; [exact Member|]. left.
      intro h0. split; [now rewrite released_reg by discriminate|]. exists parent,r,off.
      split; [exact (bounds_at _ _ _ _ _ _ _ _ Current)|]. split; [exact Dest|]. split; [exact Wide|]. split; [exact Low|].
      split; [unfold t0,released in Slot; unfold released; destruct (packet_bytes inner >? 0)%Z; destruct Slot; constructor; assumption|].
      split; [unfold t0,released in Restored; unfold released; destruct (packet_bytes inner >? 0)%Z; exact Restored|].
      intro h. split; [|exact Lower]. eapply BufferedLane.keep_private; [exact Ready|exact Current| |reflexivity| |reflexivity|].
      + destruct (Write h) as (p & q & P0 & Q0 & [Homes Frame0]). exists p,q. split; [exact P0|]. split; [exact Q0|].
        unfold t0,released in Homes,Frame0. unfold released. destruct (packet_bytes inner >? 0)%Z; constructor; assumption.
      + unfold t0,released. destruct (packet_bytes inner >? 0)%Z; reflexivity.
      + pose proof (private_slot _ _ _ _ (get_reg S64 RCX t0) Slot Restored) as Safe.
        unfold t0,released in Safe |- *. destruct (packet_bytes inner >? 0)%Z; exact Safe. }
    destruct Bind as (out & Step & Read & Pending).
    set (next := mkLConfig (with_store lf out) cs m fuel).
    assert (Reach : reached md ge c ret).
    { destruct Path as (t & init & first & Neg & Start & Reach). exists t,init,first. split; [exact Neg|]. split; [exact Start|eapply append_core; eassumption]. }
    assert (Resumed : SelectRetained.resident_with [d] w md c next v /\ SelectLocalState.live w md c next v).
    2: { destruct (ScalarHistory.public w md os a ge E c root fr lf nf pd cs m m fuel ret out v caller (Pair d) (packet_bytes inner) [] K
        Move Program Entry Path Replay Actual Account Local Step eq_refl ltac:(constructor; auto) Control Bank Pending
        (proj1 Resumed) (proj2 Resumed)) as (Steps & Reached & Later & Open & Paid & Frame' & Spare & Vac & Moves & Heap & Alive).
      assert (Change : private_change (call_machine root) u v).
      { intros z Away. split; [|now rewrite Same]. apply Bytes. rewrite (proj2 (proj2 (chain_bounds _ _ _ _ _ _ Chain))). lia. }
      exists (mkLConfig (with_store nf out) cs m fuel). split; [eapply rt_trans; [exact (rt_step _ _ _ _ Step)|exact Steps]|].
      split; [reflexivity|]. split; [reflexivity|]. split; [exact Site|]. right. exists d,root.
      split; [|exact (conj Open Paid)]. constructor; try assumption.
      - exact (BufferedBase.carry _ _ _ _ how _ _ _ _ Test Facts Exit (rt_step _ _ _ _ (BufferedSaved.spill _ _ _ _ _ _ Change))).
      - intros _. exact Frame'.
      - refine (resuming_pointer w md os a root _ resume v d caller _ Suffix Frame' Room Vac Window _ Moves).
        exists pl. cbn [lc_frame with_store lf_fn]. rewrite Fn. now split. }
    destruct Program as (Valid & Plain & Keep & Env). pose proof Suspended as (Tail & _ & _ & _ & _ & TLS & Link & _).
      assert (Head : top_link s s = frame_link caller parent).
      { unfold top_link at 1. rewrite TLS. rewrite (frame_top _ _ _ (body_frame _ _ _ _ _ Body)),Framed in Link. exact Link. }
      refine (BufferedReturnRoots.adapter_return_roots w md ge root c s parent u v caller pl pd [d] lf cs m fuel out (mkLFrame f st [] None (Exec b [] (JRet src))) K ro arrays links
        Valid Plain Keep Env Ready Reach Step Chain Parents ltac:(destruct Roots; constructor; assumption)
        (fun Top Meta => SelectMapLocal.unlink_map _ _ _ _ _ _ _ Slots Top Meta Same Bytes) Free SavedLF Bank Plan Ctx Framed
        (fun _ _ notin => notin) Point Head (eq_trans (proj2 (proj2 (chain_bounds _ _ _ _ _ _ Tail))) TLS0) Apart Same Private ltac:(intros; apply Bytes; lia)
        (ex_intro _ t0 (conj Restored (conj (released_bytes _ _ _) (released_reg _ _ _ S64 RBP ltac:(discriminate))))) _).
      intros Meta Active. split; [exact Active|]. eexists. split; [exact Read|]. rewrite C.
      eapply SelectRetained.home_change; [exact Root|reflexivity|auto|auto|auto|exact Meta].
Qed.
End Return.
