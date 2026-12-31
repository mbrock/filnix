(** The fast address can name a short sequence of argument moves.
    We execute these moves before starting the private prologue. *)
From Backend Require BufferedBase BufferedSegment FixedSender FixedAnchor BufferedCut BufferedSetup
  OpenReplay BufferedOrigin BufferedInitial SelectLocalStart SelectRuntime SelectRetained RootSegment
  OpenIR OpenLocated BufferEntry.
From Stdlib Require Import List Bool String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import Asm Plan Layout Emit Regs Fuse Amd64Word Amd64Memory Amd64Machine Amd64AllocatedHome
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64Labels
  Amd64AuditInterface Amd64AuditOperand Amd64AuditWorld Amd64AuditCompiler Amd64Survives Amd64StaticUsesLines
  Amd64Compiled Amd64File Amd64EmitSetup Amd64FlightAdd Amd64AuditDecode Located LocatedAllocation LocatedTyped Gimso SelectRep SelectFile
  SelectLayout SelectEdges SelectFragment SelectCopy SelectMoves SelectJump SelectReturn SelectEntry SelectDriver SelectInv SelectWindows.
From Backend Require Import SelectInstall SelectHomes SelectWire Amd64NativeHeap.
From Backend Require Import SelectIdentity.
From Backend Require Import SelectEndLocals SelectTrack SelectRouting.
From Backend Require Import SelectInvoke SelectCallee SelectDirect SelectReservation SelectImportLane.
From Backend Require Import Amd64Checks Text.
From Backend Require Import SelectFamilies.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Section Setup.
Context {how : BufferedOrigin.binding}.
Context {OutsideStep : OpenIR.effect}.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (route : routing a).
Let result := BufferedBase.checked OutsideStep w ge.
Variable c : function_call.
Let lo := layout_of md.
Let rep := BufferedBase.either w md os a how OutsideStep ge route c.
Let run := run_by route (OutsideStep:=OutsideStep) BufferEntry.owned result ge lo (cuts os md).
Definition early d l p u := rep d l p u \/ run rep d false l p u.
Lemma lift l p u : run rep c false l p u -> run early c false l p u.
Proof.
  intro R. apply as_tree in R. apply as_tree.
  exact (SelectRun.carry_path a OutsideStep OutsideStep _ _ result result ge lo c _ rep early l false l p u
    (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => or_introl h) (fun _ _ _ _ _ h => h) R (rt_refl _ _ _)).
Qed.
Lemma fast inner K ro pc :
  force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  SelectScope.all_on (family_with true false) md (fun _ => true) = true -> program_ok md ge ->
  SelectRuntime.honest w rt -> SelectRuntime.ready w md inner -> FixedSender.ready w md c how ->
  BufferedOrigin.fixed_buffer c = true -> FixedAnchor.anchor w md os a how c inner (call_machine inner) ->
  BufferedInitial.packet w c inner K ro -> returns_outside a c /\ BufferedBase.support w md os a route c ->
  (exists p, label_pc (output_lines os) (call_label c) = Some p) ->
  label_pc (output_lines os) (call_label inner) = Some pc ->
  exists fr st, BufferedOrigin.entry_frame how (call_function c) (call_arguments c) = Some fr /\
    loaded (lo_place lo (call_function c)) (fr_env fr) st /\
    run early c false (mkLConfig (placed fr st) [] (call_memory c) (-1)) pc (call_machine inner).
Proof.
  intros Built Unique Checks Program Honest Private Facts Fixed Anchor Packet Outside Origin At.
  pose proof Anchor as ((Public & (tag & need & ws & res & apc & Obj & Eq & Addr & Line & _) & _) & _).
  assert (Fn : call_function c = call_function inner) by (rewrite Eq;reflexivity).
  assert (Mem : call_memory c = call_memory inner) by (rewrite Eq;reflexivity).
  assert (Args : call_arguments c = call_arguments inner) by (rewrite Eq;reflexivity).
  assert (Adapter : BufferedOrigin.buffered c = true).
  { unfold BufferedOrigin.fixed_buffer in Fixed. apply andb_true_iff in Fixed as [B _]. unfold BufferedOrigin.buffered. now rewrite B,orb_true_r. }
  rewrite <- (BufferedCut.fixed _ _ _ _ _ _ _ _ _ Fixed) in Anchor.
  destruct (initial_item_on md os true false Built Unique _ inner pc Checks eq_refl (SelectRuntime.ready_at _ _ _ Private) At)
    as (i & pl & rc & world & Machine & (_ & (J & _ & _ & Stack & _) & _) & X & List & Ok & Start).
  set (f := call_function inner) in *.
  destruct (entry_spec _ _ _ Ok) as (b & bs & im & Blocks & Phis & Locals & Ret & [rs Shim] & Var & Pos & Fits & Words & Free & Image & Saves & Origins & Test & Params).
  pose proof (call_start _ _ _ _ _ (SelectRuntime.ready_at _ _ _ Private) eq_refl Blocks Var) as Frame.
  set (fr := Semantics.mkFrame f (bindings f (call_arguments inner)) (SelectLocalStart.pending f) None (Enter (b_label b) None)).
  set (st := seed rt inner im (allocated_placement f pl rc) (args_of f) (fr_env fr)).
  assert (Load : loaded (lo_place lo f) (fr_env fr) st).
  { destruct (item_facts _ _ X) as (_ & _ & P & R & _). cbn [fn lowered context] in P,R.
    change (loaded (function_placement (Abi.module_symbols md) f) (fr_env fr) st).
    unfold function_placement. rewrite P,R. exact (seed_loaded rt inner im _ _ _ _ (bounds (from_plan pl (rc_cx rc))) (eq_sym Machine) _
      (SelectRetained.public_pair _ _ _ _ _ (eq_sym Machine) (proj1 (proj2 (proj2 Packet)))) Params). }
  exists fr,st. rewrite Fn,Args,Mem. split.
  { destruct how as [|ys raw]; [exact Frame|]. destruct Public as (_ & site & xs & _ & -> & _).
    change (packet_frame f (call_arguments c,raw) = Some fr). rewrite Args.
    change (call_frame f (call_arguments inner) = Some fr) in Frame.
    unfold packet_frame,call_frame in *. rewrite Blocks,Var in Frame |- *. exact Frame. }
  split; [exact Load|].
  set (l := entry_state f st b [] (call_memory inner) (-1)).
  set (init := mkConfig fr [] (call_memory inner) (-1)).
  assert (Begin : starts lo f (call_arguments inner) (call_memory inner) (-1) init l) by (exists fr,st;auto).
  assert (Path : SelectLiveness.reached md ge c l).
  { exists (-1),init,l. rewrite Fn,Args,Mem. split; [lia|]. split; [exact Begin|apply rt_refl]. }
  assert (Open : OpenLocated.open_reached OutsideStep md ge c l).
  { exists (-1),init,l. rewrite Fn,Args,Mem. split; [lia|]. split; [exact Begin|apply rt_refl]. }
  assert (Replay : LocatedReplay.replay md ge c l).
  { destruct Program as (V & Plain & Reads & _). unfold LocatedReplay.replay,OpenReplay.open_replay. rewrite Fn,Args,Mem.
    exact (proj1 (LocatedReplay.replay_start w md ge inner (-1) init l V Plain Reads Private Begin)). }
  unfold final_image in Image. rewrite Shim in Image.
  set (act := if has_private_entry (entry_plan f pl) then PrivateEntry else Entry).
  set (y := Item i f pl rc act).
  assert (Y : In y (items md)).
  { unfold y,act. destruct (has_private_entry _) eqn:H; [|exact X].
    destruct (item_facts _ _ X) as (Index & Plain & P & R & _). apply item_origin. exists i,f,pl,rc.
    repeat split; try assumption. right. apply in_or_app. left. rewrite H. now left. }
  assert (NextRun : forall v, before_setup rt inner rs v -> run rep c false l (start os y) v).
  { intros v Before. exact (BufferedSetup.setup w md os a ge route c inner K ro i f pl rc act b bs st v rs im
      Built Program Honest Private Facts Adapter Public Anchor Packet eq_refl Fn Mem Outside Origin Y List eq_refl
      Blocks Phis Locals Ret Pos Fits Words Free Before Image Saves Origins Test Params eq_refl Path Replay Open). }
  subst pc. unfold y,act in *. destruct (has_private_entry (entry_plan f pl)) eqn:H.
  2: { apply lift,NextRun. unfold shim in Shim. rewrite H in Shim. injection Shim as <-. repeat split;reflexivity. }
  set (x := Item i f pl rc Entry) in *.
  set (z := Item i f pl rc PrivateEntry) in *.
  assert (Code : emitted x = shim f pl rc) by (cbn [x emitted action fn lowered context]; now rewrite H).
  assert (Next : (start os x + List.length (shim f pl rc))%nat = start os z).
  { cbn [x z start index fn lowered context action]. rewrite !length_app. lia. }
  assert (Here : placed_at (output_lines os) (start os x) (shim f pl rc)).
  { destruct List as [tail File]. unfold head in File. change (allocated_head f pl rc) with
      (symbol_lines (entry_plan f pl) (rc_cx rc) ++ shim f pl rc ++ rentry_lines rc (entry_plan f pl)) in File.
    rewrite File, <- !app_assoc,app_assoc. apply placed_in_piece. }
  assert (No : resumes os md x = []) by (unfold resumes; rewrite Code; exact (shim_no_calls _ _ _ _ Shim _ _ _)).
  pose proof (shim_correct (result:=result) rt inner a ge lo l _ Original rs (start os x) (call_machine inner)
    ltac:(rewrite Machine; exact (admitted_inputs _ _ _ Stack)) ltac:(repeat split; reflexivity) Shim) as Steps.
  pose proof (BufferedBase.start _ _ _ _ how _ _ _ Adapter Facts Anchor) as Ready.
  pose proof (BufferedSegment.adapter_fragment (BufferedBase.local OutsideStep w ge) c inner a ge lo _ _ _ _ _ apc
    (BufferedBase.private_root _ _ _ _ Ready) ltac:(now rewrite Addr) Steps) as Trace.
  assert (Exit : forall dst last v j, OpenLocated.open_lreachable OutsideStep ge lo l last ->
    dst = None /\ last = l /\ before_setup rt inner rs v -> destination (output_lines os) (start os z) dst j ->
    run early c (cuts os md j) last j v).
  { intros dst last v j _ [-> [-> Before]] Dst. change (j = start os z) in Dst. subst j.
    rewrite (cut_member os md z _ Y (or_introl eq_refl)). apply RootSegment.local_leaf. right. now apply NextRun. }
  pose proof (placed_by route BufferEntry.owned result ge lo (cuts os md) early c
    (fun dst last v => dst = None /\ last = l /\ before_setup rt inner rs v) (start os z) l Exit _ _ _ _
    (rt_refl _ _ _) Here Next ltac:(rewrite <- Next;exact (straight md os Built _ _ X Code No))
    ltac:(apply SelectRun.instruction_fragment_lift; [|exact Trace]; eapply Forall_impl; [|exact (local_shim _ _ _ _ Shim)];
      intros [| |op suf args|] HereLine; try exact I; intro state; now apply (ordinary_here route))) as Tree.
  pose proof (entry_nonempty x (or_introl eq_refl)) as NE. rewrite Code in NE.
  destruct (shim f pl rc); [inversion NE|exact Tree].
Qed.
End Setup.
