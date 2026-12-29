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

Theorem poll_run x c s u n eb b gs dst st locals cs xs m fuel ls K ro arrays :
  let f := fn x in let rc := context x in let pl := lowered x in let p := eb_label eb in
  let curr := at_inst f st locals cs p xs (JGoto (Poll dst)) m fuel in
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge -> honest w rt ->
  force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  In x (items md) -> listing os (index x) f pl rc -> action x = Terminator n eb ->
  eb_jump eb = EJumpPlain (PJump (JGoto (Poll dst))) -> nth_error (allocated_blocks pl) n = Some eb ->
  aligned pl b eb gs -> placed_at (output_lines os) (start os x) (emitted x) -> accepts x = true ->
  (forall which, In which ["c";"n"] -> exists addr,
    symbol_address rt (origin_label (cx_name (rc_cx rc)) which) = Some addr /\ 0 <= addr < size_modulus S64) ->
  fuel < 0 -> (local_objects f = [] -> locals = []) -> prepared_insts xs = [] -> ready w md c -> returns_outside a c -> reached md ge c curr ->
  amd64_reaches a c (start os x) u -> backed c u -> active_frame w md os a c s curr u ->
  chain md (call_machine c) cs s u ls -> Forall2 (SelectSuspended.caller md rt u) cs ls ->
  retained_on w md c curr u K ro arrays -> demands w md K m ro u (lc_frame curr) (get_reg S64 RBP u) [] ->
  Forall2 (waiting w md K m ro u) cs ls ->
  (forall next j v small, (exists y, SelectDriver.site os md y next j) -> reached md ge c next -> backed c v ->
    frame_ready next -> item_start os md j -> active_frame w md os a c s next v -> chain md (call_machine c) (lc_callers next) s v ls ->
    retained_on w md c next v small ro arrays -> demands w md small (lc_mem next) ro v (lc_frame next) (get_reg S64 RBP v) [] ->
    Forall2 (waiting w md small (lc_mem next) ro v) (lc_callers next) ls ->
    lock_state w (bytes v) (tls (call_machine c)) = lock_state w (bytes u) (tls (call_machine c)) ->
    run c true next j v) -> run c false curr (start os x) u.
Proof.
  intros f rc pl p curr Valid Plain Reads Env Honest Built Unique X Listed Act Jump E Aligned Here Check Origins Neg Locals Empty Ready Outside Path Machine Map State Chain Parents Kept Active Wait Done.
  unfold accepts in Check. rewrite Act,Jump in Check. fold f rc pl p in Check.
  destruct (find_block dst (fn_blocks f)) as [target|] eqn:Found; [|discriminate].
  destruct (redge_moves rc p (To dst) "j") eqn:Moves; [|discriminate].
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
  destruct (poll_window os md a ge hs Unique Built x n eb b gs dst j d c (rep os md (inv w md os a ge))
    X Listed Act Jump E Aligned Here Moves Slot Label) as (Code & Inside & Local & Tail).
  set (entry := enter_at f st locals cs p (Poll dst) m fuel).
  destruct (follow w md ge c curr entry K m ro u Valid Plain Reads Env Ready Path
    (jump_path ge lo f st locals cs p xs dst m fuel Empty) Active) as (Goto & At & Demand).
  destruct (Origins "n" ltac:(simpl; tauto)) as (loc & Normal & Size).
  destruct (Origins "c" ltac:(simpl; tauto)) as (origin & Catch & Bound).
  pose proof (context_name _ _ _ _ Plan Ctx) as Name.
  assert (Keep : retained_on w md c entry u K ro arrays) by (destruct Kept; now constructor).
  destruct (prepare_poll w md rt c entry s u ls loc pl rc K ro arrays Valid Plain Reads Ready Honest Map
    Chain Parents Member Plan Ctx Test Area Body (entry_aligned _ _ _ _ _ _ _ _ State)
    ltac:(rewrite Name in Normal; exact Normal) Size ltac:(do 2 eexists; reflexivity) Keep Demand Wait)
    as (small & Retained & Current & Older & Slow).
  refine (poll_edge a hs ge lo (cuts os md) (rep os md (inv w md os a ge)) FileCall.result c curr entry w md
    (start os x) pm rc p "j" d u loc origin s ls st small ro arrays eq_refl Ready Honest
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
  eapply Tail; [exact Steps|]. rewrite Boundary. apply (Done out j v small (Next _ _ _ _ _) Final Back Control StartItem Resume Later); [|exact Last| |exact Lock].
  - destruct After; now constructor.
  - exact (waiting_change _ _ _ _ _ _ _ _ _ _ _ m Chain Older eq_refl Meta Same).
Qed.
End Loop.
