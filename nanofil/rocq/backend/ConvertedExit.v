(** A converted call returns to the site that supplied its packet.
    The private body loads a pointer and its [[lower]] before the
    adapter restores the caller's registers. *)
From Stdlib Require Import String List ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64AllocatedHome Amd64Procedure Amd64File
  Amd64StaticUsesLines Located LocatedAllocation Gimso OpenLocated SelectRep SelectTerms SelectStack SelectHeap SelectFootprint
  SelectRuntime SelectRetained SelectContext SelectMap SelectReturn SelectFramed SelectAdmission SelectDriver SelectFramedSafety
  SelectFile SelectRouting PacketBodyCut SelectMapLocal SelectMapOuter SelectMapStack SelectFragment SelectCopy SelectMoves Amd64Flow.
From Backend Require SelectSnapshotLines BufferEntry RootEntry RootEnd RootOuter RootLeave RootPosition
  ConvertedLive ConvertedDelivery ConvertedCut RemoteEnd RemoteReplay MissEntry.
From Backend Require Import SelectFamilies SelectLayout Amd64Compiled Amd64LoopGuard Fuse.
From Backend Require Import SelectInv SelectWindows LocatedTyped LocatedBindings OpenIR Amd64AuditCompiler SelectLiveness SelectTrack RootReturn.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Theorem bottom E w md os rt (a : addresses rt (output_lines os)) (mode : routing a) ge rep c x l pc u before flags call ys words ctx :
  force_pieces (module_code_allocated md) = Some os -> program_ok md ge -> returns_outside a c ->
  MissEntry.entry w md c before flags call ys words ctx -> site os md x l pc ->
  fam_return x = true -> stays_on mode (emitted x) -> ConvertedCut.first E w md os a ge c ys c l pc u ->
  run_by mode (OutsideStep:=E) BufferEntry.owned (ConvertedDelivery.returned E w ge call) ge (layout_of md) (cuts os md) rep c false l pc u.
Proof.
  intros Pieces Program Out Ready (X & Fn & List & Match) Ok Stay
    (_ & _ & _ & Bottom & Name0 & Control & Actual & Types & Account & _ & Back & Roots & _ & inner & Anchor & A).
  pose proof Ready as ((Member & _ & _ & _ & Preserve & _) & _ & _ & _ & Allowed & No & _).
  assert (Entry : fn x = call_function c) by congruence.
  rewrite <- Entry in No,Allowed. destruct Control as (Doom & Locals & _).
  destruct (exit_spec x Ok) as (n & eb & q & Act & Jump & Form).
  unfold matches in Match. rewrite Act in Match.
  destruct l as [[f st locals doom pt] cs m fuel]. cbn [lc_frame lc_callers lf_doomed lf_locals lf_fn lf_at] in Fn,Match,Doom,Locals,Bottom.
  subst f doom cs. specialize (Locals No). subst locals. destruct pt as [|name [pred|]|]; try contradiction.
  destruct Match as (-> & b & pre & post & B & E0 & Aligned & Prefix & Empty & Point).
  injection Point as -> -> ->.
  pose proof Aligned as (Name & _ & _ & Body & _ & End & Groups).
  unfold ending in End. rewrite Jump in End. destruct End as [J Tail].
  apply Forall_app in Groups as [_ Groups]. apply intervals_cover in Groups. rewrite Empty in Groups.
  assert (Erased : prepared_insts (flat_map source post ++ residual b (pre ++ post)) = []).
  { unfold prepared_insts in *. rewrite flat_map_app,Tail,app_nil_r. inversion Groups. reflexivity. }
  pose proof (executing os (index x) (fn x) (lowered x) (context x) n b eb (pre ++ post) [] B E0) as Pos.
  rewrite app_nil_r in Pos. specialize (Pos Aligned). cbn [flat_map app] in Pos.
  unfold group_lines,jump_lines in Pos. rewrite <- Body,Jump,length_app in Pos.
  cbn [List.length] in Pos. rewrite Nat.add_succ_r in Pos.
  assert (Here : placed_at (output_lines os) (start os x) (emitted x)).
  { unfold start,emitted. rewrite Act,Jump, <- Name. exact (position_lines _ _ _ _ _ List _ _ _ Pos). }
  set (xs := flat_map source post ++ residual b (pre ++ post)) in *.
  pose proof (local_locations ge (layout_of md) [] (fn x) st [] [] (b_label b) xs [] (b_jump b) m fuel Erased) as Skip.
  rewrite app_nil_r in Skip.
  destruct (RootOuter.narrow x _ _ _ _ (eb_label eb) (SelectEdges.following (lowered x) n) Allowed J Form) as [Input Code].
  assert (Lines : emitted x = loads (context x) (fn_ret (fn x)) (b_jump b) ++ rframe_pop (context x) ++ rsuccess (context x) Registers)
    by (unfold emitted;now rewrite Act,Jump).
  destruct (RootLeave.uninterrupted md os x _ Input Lines) as [Clear Nonempty].
  set (first := at_inst (fn x) st [] [] (b_label b) xs (b_jump b) m fuel).
  set (last := at_inst (fn x) st [] [] (b_label b) [] (b_jump b) m fuel).
  destruct (ConvertedLive.typed _ _ _ _ _ _ _ _ _ _ first Program Ready Types) as [_ [D Start]].
  pose proof (RemoteReplay.local _ _ _ _ _ _ _ last Program Member Types Skip) as End.
  pose proof (proj1 (ConvertedLive.typed _ _ _ _ _ _ _ _ _ _ last Program Ready End)) as Typed.
  destruct Anchor as (pl & base & resume & _ & _ & _ & _ & Return & Addr & Tail0 & Loan & _ & _ & _ & _ & Keep).
  destruct Roots as (K & ro & arr & Heap & _ & [Demand _] & _ & Slots & Lock).
  pose proof A as [_ _ _ _ _ _ _ _ Limit _].
  assert (LastHeap : retained_on w md c last u K ro arr) by (destruct Heap;constructor;assumption).
  unfold last in LastHeap. rewrite Entry in LastHeap.
  pose proof (fun pc0 v0 o => RemoteEnd.leave_from E w md a mode ge (cuts os md) rep c inner pc0 resume u (context x) st
    (b_label b) (b_jump b) m fuel K ro arr v0 o first before flags call ys words ctx Ready Out Program Actual Account
    Return Loan Addr Tail0 Keep LastHeap Lock Back Slots Limit) as Run.
  rewrite <- Entry in Run.
  assert (Uncut : cuts os md resume = false).
  { pose proof Return as (_ & _ & _ & _ & res & Kind & _). apply (Tail0 res Kind).
    unfold SelectSnapshotLines.finish. rewrite length_app. cbn [List.length]. lia. }
  refine (RootPosition.segment E md os a mode ge c _ rep (fun dst next v => dst = Some (Resume resume) /\ next = last /\
    run_by mode (OutsideStep:=E) BufferEntry.owned (ConvertedDelivery.returned E w ge call) ge (layout_of md) (cuts os md) rep c false last resume v)
    _ _ first u Nonempty Here Stay (straight md os Pieces x _ X eq_refl Clear) _ _).
  - rewrite Lines. refine (RootEntry.transport a c inner ge _ _ _ _ _ _ _ _
      (conj (proj1 Return) (conj (proj1 (proj2 Return)) Loan)) _ (fun _ _ _ H => H)).
    refine (RootEnd.loads_by w md os rt a ge c inner x st [] (b_label b) (b_jump b) m fuel u xs K ro _ _ m eq_refl X Input Preserve Typed A _
      (fun p v o F G H M Bytes L S P W => Run p v o F G H M Bytes L S P W Skip)).
    intros key ptr Class Need Free Read d Slot. refine (Demand key ptr Class _ Free Read d Slot).
    rewrite <- Entry in Member. exact (ConvertedLive.erased _ _ _ _ _ _ (proj1 Program) Member Start Erased key Need).
  - intros dst next v k (-> & -> & Finish) Target. change (k = resume) in Target. now rewrite Target,Uncut.
Qed.
