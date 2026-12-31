(** A jump reads all its [[phi]] inputs before it writes any result.
    The processor then checks the thread flags if the jump requests
    a [[poll]]. We track the new pointer slots across the moves so
    that the collector sees the results rather than the inputs. *)

From Stdlib Require Import List Bool ZArith Relations Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics Dominance Walk.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Machine Amd64StaticUsesLines Amd64File Amd64AuditCompiler
  Located LocatedAllocation LocatedCuts Gimso SelectRep SelectCopy SelectJump SelectFragment SelectDriver
  SelectInv SelectRetained SelectRuntime SelectFlow SelectLiveness SelectPhiBindings SelectRuntimePoll
  SelectSpill SelectPhiMoves SelectMemoryALU SelectFlightInputs SelectWindows.
From Backend Require Import SelectEdgeState SelectPollStep SelectPollPath.
From Backend Require RootPhiInput RootPhiMoves RootPhi RootPaths RootAdvance PacketRoot PacketTransfer RootSaved RootCarry ImageOrigin RootKind.
Import ListNotations.
Local Open Scope Z_scope.
Lemma follow w md ge c l next K m ro u :
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  In (IFunc (call_function c)) md -> reached md ge c l -> local_path ge (layout_of md) [] l next ->
  demands w md K m ro u (lc_frame l) (get_reg S64 RBP u) [] ->
  lreachable ge (layout_of md) l next /\ reached md ge c next /\
  demands w md K m ro u (lc_frame next) (get_reg S64 RBP u) [].
Proof.
  intros Valid Plain Reads Env Ready Reach Path Old.
  destruct (carry_path_member _ _ _ _ _ _ Valid Plain Reads Env Ready Reach Path) as (Later & Fn & Keep).
  split.
  - clear -Path. induction Path as [x y [Step _]|x|x y z _ A _ B]; [now apply rt_step|apply rt_refl|eapply rt_trans; eassumption].
  - split; [exact Later|]. intros n ptr Class Need Free Read d Slot.
    destruct (Keep n Need Class Free d Slot) as [Prev Same]. rewrite Same in Read. rewrite Fn in Class,Slot.
    exact (Old n ptr Class Prev Free Read d Slot).
Qed.
Lemma edge_trace w md os rt (a : addresses rt (output_lines os)) ge c inner s x st locals cs p dst m fuel target u point lines :
  let lo := layout_of md in let f := fn x in let pm := allocated_placement f (lowered x) (context x) in
  let curr := mkLConfig (mkLFrame f st locals None point) cs m fuel in
  let entry := enter_at f st locals cs p (To dst) m fuel in
  let exec := fun t => at_inst f t locals cs dst (b_insts target) (b_jump target) m (fuel-1) in
  SelectRuntime.origin_links w rt -> program_ok md ge -> ImageOrigin.facts w md c -> PacketRoot.adapter c = true -> RootKind.anchor w md os a c inner u -> In x (items md) -> find_block dst (fn_blocks f) = Some target ->
  fuel < 0 -> (forall b, point <> Enter b None) -> reached md ge c curr -> local_path ge lo [] curr entry ->
  active_frame w md os a inner s curr u -> resident w md c curr u -> ImageOrigin.backed c u ->
  SelectLocalState.live w md c curr u -> edge_ok pm (context x) p (b_phis target) lines = true ->
  exists post, trace a (PacketTransfer.physical c) lo curr lines u post /\ forall v, post v -> exists last,
    ImageOrigin.backed c v /\ RootKind.anchor w md os a c inner v /\
    active_frame w md os a inner s (exec last) v /\ resident w md c (exec last) v /\
    untouched_words (lo_place lo f) s u v /\
    forall out, loses (if polls_into f p dst then lo_poll lo f else nothing) last out -> lstep ge lo entry (exec out).
Proof.
  intros lo f pm curr entry exec Origins Program Ready Test Anchor X Found Neg Point Path Jump State Roots Map Locals Check.
  destruct (item_facts _ _ X) as (At & _ & Plan & Ctx & _). apply nth_error_In in At. fold f in Plan,Ctx,At.
  assert (Place : lo_place lo f = pm).
  { unfold lo,layout_of. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
  pose proof (RootCarry.setup w md os a c inner Test u Ready Anchor) as Setup.
  destruct (RootPaths.frame _ _ _ _ _ _ _ _ Test Anchor (bounds_at _ _ _ _ _ _ _ _ State)) as (_ & Bounds & Saved).
  destruct (RootPhiMoves.edge_moves w md os rt a ge c inner s x st locals cs p dst m fuel target u point lines
    Program (RootSaved.ready _ _ _ _ Setup) X Found Path Jump State Bounds Check) as (post & Trace & End).
  exists post. split; [exact Trace|]. intros v Done.
  destruct (End v Done) as (last & e & Frame & Mapped & Private & Keep & Flow & Phis & Writes & Words).
  exists last. split; [unfold ImageOrigin.backed; now rewrite Mapped|]. split; [exact (Saved v Private)|].
  fold f pm in Phis,Writes,Frame. rewrite <- Place in Phis,Writes,Frame.
  pose proof (enter_written md ge f st locals cs p dst m fuel target last last e Neg Found Phis Writes (loses_same _ _)) as Step.
  assert (New : SelectRep.active md s (exec last) v) by (exists (lowered x),(context x); exact (conj Plan (conj Ctx Frame))).
  assert (Eff : private_effect s curr u (exec last) v).
  { split; [reflexivity|]. split; [reflexivity|]. exact (conj Keep (conj Mapped (conj eq_refl Private))). }
  fold f pm in Words. rewrite <- Place in Words.
  assert (Steps : local_path ge lo (pointers (b_phis target)) curr (exec last)).
  { eapply rt_trans; [exact (local_prefix _ _ _ _ _ Jump)|].
    exact (RootPhi.written md ge _ _ _ _ _ _ _ _ _ _ (proj1 Program) At Found Step). }
  destruct (RootAdvance.edge_roots_from w md os a ge c inner Test s curr u (exec last) v (exec last)
    Origins Ready Program Path Anchor Roots Locals State At Point New (conj Eff (ex_intro _ _ (conj Steps Flow)))
    New Eff ltac:(discriminate) eq_refl Words (fun _ _ h => h)) as [After Live].
  split; [exact After|]. split; [exact Live|]. split; [exact Words|]. intros out Lost. eapply enter_written; eassumption.
Qed.
