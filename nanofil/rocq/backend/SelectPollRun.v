(** A loop can reach the next iteration directly or after a call to
    the collector. We follow both paths from the same [[poll]] and
    recover the pointers that the next iteration and its callers need. *)

From Stdlib Require Import List Bool String ZArith Relations Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Emit Regs Fuse Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64Labels Amd64Poll Amd64LoopGuard
  Amd64AuditCompiler Amd64Survives Amd64StaticUsesLines Amd64Compiled Amd64File Located LocatedAllocation
  Gimso SelectRep SelectStack SelectFile SelectLayout SelectEdges SelectCopy SelectJump SelectReturn SelectDriver SelectInv SelectWindows
  SelectRetained SelectRuntime SelectRuntimePoll SelectPoll SelectPollWindow SelectPollStep SelectPollDemand
  SelectPollRoots SelectPollPath SelectLiveness.
From Backend Require SelectPhi SelectSuspended SelectPollFrame.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section Loop.
Context (w : world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (hs : nat -> nat -> havoc).
Let lo := layout_of md.
Let run := segment FileCall.owned FileCall.result a hs ge lo (cuts os md) (rep os md (inv w md os a ge)).

(** A goto still has to take its located jump. A conditional branch
    has already taken it when the processor starts the [[poll]]. Both
    paths reach the same block entry before the collector runs. *)
Theorem poll_run x c s u pc p tag dst st locals cs point m fuel :
  let f := fn x in let rc := context x in let pl := lowered x in
  let curr := mkLConfig (mkLFrame f st locals None point) cs m fuel in
  let lines := rpollcheck (rc_cx rc) p tag in let stop := (pc + List.length lines)%nat in
  program_ok md ge -> honest w rt ->
  force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  In x (items md) -> listing os (index x) f pl rc -> accepts_edge x p dst tag = true ->
  (forall j d, redge_moves rc p (To dst) tag = [] -> slot (rc_cx rc) KThread = Some d ->
    label_pc (output_lines os) (block_label (rc_cx rc) dst) = Some j ->
    placed_at (output_lines os) pc lines /\ (forall k, (pc < k < stop)%nat -> cuts os md k = false) /\
    label_pc (output_lines os) (local_label (rc_cx rc) p tag "poll") = Some stop /\
    forall l next v, lreachable ge lo l next -> run c (cuts os md j) next j v -> run c (cuts os md stop) l stop v) ->
  (forall which, In which ["c";"n"] -> exists addr,
    symbol_address rt (origin_label (cx_name (rc_cx rc)) which) = Some addr /\ 0 <= addr < size_modulus S64) ->
  fuel < 0 -> (local_objects f = [] -> locals = []) -> (forall b, point <> Enter b None) ->
  local_path ge lo [] curr (enter_at f st locals cs p (Poll dst) m fuel) ->
  ready w md c -> returns_outside a c -> (exists entry, label_pc (output_lines os) (call_label c) = Some entry) ->
  reached md ge c curr -> amd64_reaches a c pc u -> backed c u -> active_frame w md os a c s curr u ->
  resident w md c curr u -> run c false curr pc u.
Proof.
  intros f rc pl curr lines stop Program Honest Built Unique X Listed Check Window Origins Neg Locals Point Jump Ready Outside Origin Path Machine Map State Roots.
  pose proof Program as (Valid & Plain & Reads & Env).
  destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & Parents).
  destruct Roots as (K & ro & arrays & Kept & Active & OlderRoots & Free).
  destruct (in_body w md c curr u K ro Point) as [A B]. apply A in Active. apply B in OlderRoots.
  pose proof (waiting_at _ _ _ _ _ _ _ _ _ Chain (here _ _ _ _ _ _ _ _ State) Parents OlderRoots) as Wait.
  unfold accepts_edge in Check. fold f rc pl in Check.
  destruct (find_block dst (fn_blocks f)) as [target|] eqn:Found; [|discriminate].
  destruct (redge_moves rc p (To dst) tag) eqn:Moves; [|discriminate].
  rewrite !andb_true_iff in Check. destruct Check as [[Polls Silent] Test].
  destruct (item_facts _ _ X) as (Member & _ & Plan & Ctx & _). apply nth_error_In in Member.
  set (sy := Abi.module_symbols md). fold sy f pl rc in Plan,Ctx. fold f in Member.
  set (pm := function_placement sy f).
  assert (Place : pm = allocated_placement f pl rc) by (unfold pm,function_placement; now rewrite Plan,Ctx).
  rewrite <- Place in Test,Silent.
  destruct (here _ _ _ _ _ _ _ _ State) as (pl' & rc' & Plan' & Ctx' & Body).
  change (Abi.lower_function sy f = Some pl') in Plan'. change (allocated_context sy f pl' = Some rc') in Ctx'.
  rewrite Plan in Plan'. injection Plan' as <-. rewrite Ctx in Ctx'. injection Ctx' as <-.
  change (body pm rc s st u) in Body. pose proof (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) as Area.
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Limit & TLS).
  destruct (SelectPollFrame.flags w md c pm rc s st u m Ready Map Test Area Body High Limit TLS)
    as (d & Slot & Fit & Disp & Safe & Access & Word & Range & Byte).
  destruct (SelectPhi.target_site os md Unique x dst target X Listed Found)
    as (j & locs & rest & Label & [Boundary StartItem] & Insts & Skip & Next).
  destruct (Window j d eq_refl Slot Label) as (Code & Inside & Local & Tail).
  set (entry := enter_at f st locals cs p (Poll dst) m fuel).
  destruct (follow w md ge c curr entry K m ro u Valid Plain Reads Env Ready Path
    Jump Active) as (Goto & At & Demand).
  destruct (Origins "n" ltac:(simpl; tauto)) as (loc & Normal & Size).
  destruct (Origins "c" ltac:(simpl; tauto)) as (origin & Catch & Bound).
  pose proof (context_name _ _ _ _ Plan Ctx) as Name.
  assert (Keep : retained_on w md c entry u K ro arrays) by (destruct Kept; now constructor).
  destruct (prepare_poll w md rt c entry s u ls loc "n" pl rc K ro arrays Valid Plain Reads Ready Honest Map
    Chain Parents Member Plan Ctx Test Area Body (entry_aligned _ _ _ _ _ _ _ _ State)
    ltac:(now left) ltac:(rewrite Name in Normal; exact Normal) Size Keep Demand Wait)
    as (small & Retained & Current & Older & Slow).
  refine (poll_edge a hs ge lo (cuts os md) (rep os md (inv w md os a ge)) FileCall.result c curr entry w md
    pc pm rc p tag d u loc origin s ls st small ro arrays eq_refl Ready Honest
    (ex_intro _ os (conj Built (conj eq_refl Unique))) Outside Machine Code Inside Local Slot Fit Disp Safe Access Word Range Byte
    Chain (body_homes _ _ _ _ _ Body) (body_frame _ _ _ _ _ Body) Retained Map (fun _ => conj Normal (conj Catch Slow)) _).
  intros v st' Arrive After Back Later Homes Frame Way.
  assert (End : st' = st \/ st' = after_poll st v) by tauto.
  set (first := at_inst f st' locals cs dst (b_insts target) (b_jump target) m (fuel-1)).
  set (out := at_inst f st' locals cs dst rest (b_jump target) m (fuel-1)).
  pose proof (enter_poll w md ge c f st locals cs p dst m fuel target v st' Valid Plain Reads Env Ready Member At Neg Found Polls Silent End) as Step.
  assert (Reach : reached md ge c first).
  { destruct At as (z & init & start & Zneg & Start & Steps). exists z,init,start. split; [exact Zneg|]. split; [exact Start|].
    eapply rt_trans; [exact Steps|now apply rt_step]. }
  rewrite Name in Catch.
  destruct (resume_poll w md os rt a c s curr u v out pl rc ls loc origin Ready Honest State Map Back eq_refl eq_refl
    Plan Ctx Test Body ltac:(now constructor) Chain Parents Later Catch Bound (history_at _ _ _ _ _ _ _ _ After) ltac:(tauto))
    as (Resume & Lock & Same & Words).
  assert (Meta : metadata_kept w u v).
  { intros y Y. destruct (metadata_at _ _ _ _ _ _ _ _ Retained y Y), (metadata_at _ _ _ _ _ _ _ _ After y Y). split; congruence. }
  destruct (reached_ready _ _ _ _ _ Valid Plain Reads Env Ready At) as [_ [D R]].
  pose proof (phi_demands w md small m ro u f st locals dst p target D Valid Member R Found Silent Current) as Phis.
  pose proof (active_after w md small m ro u v f st st' locals dst p target D (needed_layout _ Valid Plain Reads)
    Member R Found Polls End Meta Words Phis) as New.
  assert (Strip : local_path ge lo [] first out) by (unfold first; rewrite Insts; now apply locations).
  destruct (follow w md ge c first out small m ro v Valid Plain Reads Env Ready Reach Strip New) as (Steps & Final & Last).
  exists first. split; [eapply rt_trans; [exact Goto|now apply rt_step]|].
  assert (Control : frame_ready out).
  { split; [reflexivity|]. split; [exact Locals|]. split; [change (fuel-1 < 0); lia|intros; discriminate]. }
  eapply Tail; [exact Steps|]. rewrite Boundary. apply leaf. split; [now apply Next|]. constructor; try assumption.
  - apply running; [exact Control|now exists s|exact StartItem].
  - exists small,ro,arrays. split; [destruct After; now constructor|]. split; [exact Last|]. split; [|now rewrite Lock].
    eapply waiting_intro; [exact Later|exact (here _ _ _ _ _ _ _ _ Resume)|].
    exact (waiting_change _ _ _ _ _ _ _ _ _ _ _ m Chain Older eq_refl Meta Same).
Qed.
End Loop.
