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
From Backend Require BufferedBase BufferedFrame FixedSender FixedPublic BufferedOrigin BufferedPhiMoves BufferedAdvance
  FixedAnchor RootPhi PacketTransfer.
Import ListNotations.
Local Open Scope Z_scope.

(** The edge must preserve the stack map until the thread tests its flags. *)
Lemma edge_trace {how : BufferedOrigin.binding} w md os rt (a : addresses rt (output_lines os)) ge c inner s x st locals cs p dst m fuel target u point lines :
  let lo := layout_of md in let f := fn x in let pm := allocated_placement f (lowered x) (context x) in
  let curr := mkLConfig (mkLFrame f st locals None point) cs m fuel in
  let entry := enter_at f st locals cs p (To dst) m fuel in
  let exec := fun t => at_inst f t locals cs dst (b_insts target) (b_jump target) m (fuel-1) in
  SelectRuntime.origin_links w rt -> program_ok md ge -> FixedSender.ready w md c how -> BufferedOrigin.buffered c = true -> BufferedBase.anchor w md os a how c inner u -> In x (items md) -> find_block dst (fn_blocks f) = Some target ->
  fuel < 0 -> (forall b, point <> Enter b None) -> reached md ge c curr -> local_path ge lo [] curr entry ->
  active_frame w md os a inner s curr u -> resident w md c curr u -> FixedSender.backed c u ->
  SelectLocalState.live w md c curr u -> edge_ok pm (context x) p (b_phis target) lines = true ->
  exists post, trace a (PacketTransfer.physical c) lo curr lines u post /\ forall v, post v -> exists last,
    FixedSender.backed c v /\ BufferedBase.anchor w md os a how c inner v /\
    active_frame w md os a inner s (exec last) v /\ resident w md c (exec last) v /\
    untouched_words (lo_place lo f) s u v /\
    forall out, loses (if polls_into f p dst then lo_poll lo f else nothing) last out -> lstep ge lo entry (exec out).
Proof.
  intros lo f pm curr entry exec Origins Program Ready Test Anchor X Found Neg Point Path Jump State Roots Map Locals Check.
  destruct (item_facts _ _ X) as (At & _ & Plan & Ctx & _). apply nth_error_In in At. fold f in Plan,Ctx,At.
  assert (Place : lo_place lo f = pm).
  { unfold lo,layout_of. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
  destruct (BufferedFrame.frame _ _ _ _ _ _ _ _ _ Anchor (bounds_at _ _ _ _ _ _ _ _ State)) as [Bounds Saved].
  destruct (BufferedPhiMoves.edge_moves w md os rt a ge c inner s x st locals cs p dst m fuel target u point lines
    Program (FixedPublic.inputs _ _ _ _ (proj1 Program) Ready) X Found Path Jump State Bounds Check) as (post & Trace & End).
  exists post. split; [exact Trace|]. intros v Done.
  destruct (End v Done) as (last & e & Frame & Mapped & Private & Keep & Flow & Phis & Writes & Words).
  exists last. split; [unfold FixedSender.backed; now rewrite Mapped|]. split; [exact (Saved v Private)|].
  fold f pm in Phis,Writes,Frame. rewrite <- Place in Phis,Writes,Frame.
  pose proof (enter_written md ge f st locals cs p dst m fuel target last last e Neg Found Phis Writes (loses_same _ _)) as Step.
  assert (New : SelectRep.active md s (exec last) v) by (exists (lowered x),(context x); exact (conj Plan (conj Ctx Frame))).
  assert (Eff : private_effect s curr u (exec last) v).
  { split; [reflexivity|]. split; [reflexivity|]. exact (conj Keep (conj Mapped (conj eq_refl Private))). }
  fold f pm in Words. rewrite <- Place in Words.
  assert (Steps : local_path ge lo (pointers (b_phis target)) curr (exec last)).
  { eapply rt_trans; [exact (local_prefix _ _ _ _ _ Jump)|].
    exact (RootPhi.written md ge _ _ _ _ _ _ _ _ _ _ (proj1 Program) At Found Step). }
  destruct (BufferedAdvance.edge_roots_from w md os a ge (FixedAnchor.tail w md os a how) how c inner Test s curr u (exec last) v (exec last)
    Origins Ready Program Path Anchor Roots Locals State At Point New (conj Eff (ex_intro _ _ (conj Steps Flow)))
    New Eff ltac:(discriminate) eq_refl Words (fun _ _ h => h)) as [After Live].
  split; [exact After|]. split; [exact Live|]. split; [exact Words|]. intros out Lost. eapply enter_written; eassumption.
Qed.
