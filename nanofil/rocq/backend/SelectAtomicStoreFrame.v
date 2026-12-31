(** The atomic store may need a new box. We trace the caller's [[root]]
    slots before the call and use the stack guarantee to recover them. *)
From Stdlib Require Import List Bool String ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import SelectFootprint Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64Barrier Amd64Ensure Amd64File Amd64AuditCompiler Amd64StaticUsesLines
  Located LocatedAllocation Gimso SelectTerms SelectRep SelectStack SelectInv SelectDriver SelectReturn
  SelectRuntime SelectRetained SelectRuntimePoll SelectPoll SelectGetter SelectHelper SelectCold SelectCopy
  SelectGetterFrame SelectFile SelectCollect SelectMap SelectMapHelper.
From Backend Require SelectPollFrame SelectTrace SelectSuspended.
From Backend Require Import SelectRouting SelectAtomicInvoke SelectAtomicUpdate.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma atomic_intact w c v t : let name := update_name false in
  (forall y, stack v <= y < stack (call_machine c) + 8 ->
    ~ (tls (call_machine c) <= y < tls (call_machine c)+24) -> bytes t y = bytes v y) ->
  tls v = tls (call_machine c) -> stack v <= top v -> top v <> 0 ->
  borrowed_storage w c name v t -> thread_call 0 None v t ->
  intact w c v t /\ word_at t (top v+8) = word_at v (top v+8).
Proof.
  intros name Bytes Thread Low NZ (Map & Stack & _ & _ & Meta & Frames & Limit & _) (Conv & Head).
  pose proof (SelectAuxGetter.helper_arrays _ _ _ _ _ Frames Thread) as Aux.
  apply proj1 in Frames. rewrite <- Thread in Frames. fold (top v) in Frames.
  assert (Saved : hole_at w name v = None) by reflexivity.
  split.
  - constructor.
    + exact (registers_kept _ _ _ _ Conv).
    + unfold top_link. rewrite <- Thread. exact Head.
    + exact Limit.
    + intros origin Bounds p o Link. destruct (Frames _ _ _ Link (proj1 (Bounds _ _ Link))) as [[Next _] [Origin _]].
      split; [exact Next|]. intro Other. exact (proj1 (Origin (or_introl Other))).
    + exact Map.
    + intros x [_ High] Away Above _. now apply Bytes.
    + exact Meta.
    + intros origin Bounds p o Link. destruct (Frames _ _ _ Link (proj1 (Bounds _ _ Link))) as [Next [Origin Row]].
      split; [exact Next|]. split; [intros Ne; apply Origin; now left|exact Row].
    + exact Aux.
  - destruct (Frames _ _ _ (current v (top v) 0 NZ) Low) as [_ [Origin _]].
    apply Origin. right. rewrite Saved. discriminate.
Qed.

Theorem atomic_frame_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt os}
    (a : addresses rt (output_lines os)) c ge (mode : routing a) rep pc u
    w md K ro arrays s f original st locals cs b ins j m fuel pl rc :
  let name := update_name false in
  let outer := call_machine c in let sy := Abi.module_symbols md in let pm := function_placement sy f in
  let l := at_inst f original locals cs b ins j m fuel in let curr := at_inst f st locals cs b ins j m fuel in
  let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge (layout_of md) (cuts os md) rep c in
  validated md -> plain_module md -> no_dropped_reads md -> compiles_to_amd64 md (output_lines os) ->
  honest w rt -> SelectRuntime.ready w md c -> returns_outside a c /\ services mode w md c ->
  In (IFunc f) md -> Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  SelectPollFrame.check pm rc = true -> active_frame w md os a c s curr u -> backed c u -> retained_on w md c l u K ro arrays ->
  demands w md K m ro u (lc_frame l) (get_reg S64 RBP u) [] -> suspended_demands w md c l u K ro ->
  mapped_slots w outer K m u -> tls u = tls s ->
  reaches mode c pc u -> nth_error (output_lines os) pc = Some (ins0 "call" [plt name]) ->
  (forall (K' : tracked), checked_input w name u -> borrows w c name u -> helper_prefix c u ->
    (forall d, K' d -> K d) -> retained_on w md c l u K' ro arrays -> rooted w K' u (word_at u (top u+8)) m ->
    demands w md K' m ro u (lc_frame l) (get_reg S64 RBP u) [] ->
    (SelectLocalState.live w md c l u -> local_roots w md c l u K ro -> local_roots w md c l u K' ro) ->
    (forall t, let next := at_inst f (after_poll st t) locals cs b ins j m fuel in
      borrowed_storage w c name u t -> thread_call 0 None u t ->
      (forall y, stack u <= y < stack outer + 8 -> ~ (tls outer <= y < tls outer+24) -> bytes t y = bytes u y) ->
      backed c t /\ active_frame w md os a c s next t /\
      suspended_demands w md c next t K' ro /\ demands w md K' m ro t (lc_frame l) (get_reg S64 RBP t) [] /\
      mapped_slots w outer K' m t) ->
    match call_helper rt name u with
    | None => helper_stop rt name u = Some Exhausted
    | Some t => borrowed_storage w c name u t -> reaches mode c (S pc) t ->
        exists next, lreachable ge (layout_of md) l next /\ run (cuts os md (S pc)) next (S pc) t
    end) -> run false l pc u.
Proof.
  intros name outer sy pm l curr run Valid Plain Reads Built H Ready Out Fn Plan Ctx Check State Map Heap Live Wait Scanned TLS Reach Line Done.
  destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & Parents).
  pose proof (waiting_at _ _ _ _ _ _ _ _ _ Chain (here _ _ _ _ _ _ _ _ State) Parents Wait) as All.
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Limit & Thread).
  destruct (here _ _ _ _ _ _ _ _ State) as (pl' & rc' & P & C & Body).
  change (Abi.lower_function sy f = Some pl') in P. change (allocated_context sy f pl' = Some rc') in C.
  rewrite Plan in P. injection P as <-. rewrite Ctx in C. injection C as <-.
  pose proof (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) as Area.
  destruct (SelectPollFrame.slow_frame w md c pm rc s st u Ready Check Area Body High Limit Thread
    (entry_aligned _ _ _ _ _ _ _ _ State) TLS) as (Range & Align & Protect & NZ & _ & _ & End & Sep & _).
  assert (Framed : rc_framed rc = true) by (unfold SelectPollFrame.check in Check; rewrite !andb_true_iff in Check; tauto).
  pose proof (body_frame _ _ _ _ _ Body) as Frame.
  assert (Low : stack u <= top u).
  { rewrite (proj1 (previous _ _ _ Frame Framed TLS)), (proj1 (proj2 Frame)).
    pose proof (proj1 (exit_link _ _ _ Area Framed)). unfold frame_link,at_slot. lia. }
  destruct (current_origin _ _ _ _ _ _ _ _ State _ _ Plan Ctx Framed) as (which & Either & Symbol).
  rewrite <- (proj1 (previous _ _ _ Frame Framed TLS)) in Symbol.
  set (small := plain (fun x => K x /\ traced w K u (word_at u (top u+8)) m x)).
  assert (Current : retained_on w md c curr u K ro arrays) by (destruct Heap; constructor; assumption).
  destruct (collect_frame w md rt c curr s u ls _ which pl rc K ro arrays original Valid Plain Reads Ready H Map Chain Parents
    ltac:(lia) TLS NZ Fn Plan Ctx Framed Body Either Symbol Current Live (proj2 (proj2 Scanned)) All) as (Kept & Roots & Now & Older).
  assert (Before : retained_on w md c l u small ro arrays) by (destruct Kept; constructor; assumption).
  eapply (invoke_update_by w md a mode ge _ _ rep c l pc u false); [exact Ready|exact H|exact Built|exact Out|
    exact (history_at _ _ _ _ _ _ _ _ Heap)|exact (locks_at _ _ _ _ _ _ _ _ Heap)|change (limit (call_machine c) - 0 <= stack u <= stack (call_machine c)); lia|
    exact Align|exact (eq_trans TLS Thread)|exact Reach|exact Line|].
    intros ValidCall Loan.
    assert (Prefix : helper_prefix c u).
    { eapply active_prefix; [exact Chain|exact Frame|exact Framed|exact (eq_trans TLS Thread)| |exact NZ|]; lia. }
    pose proof (SelectRuntime.linked_origins _ _ H) as Origins.
    pose proof (collect_map w md os rt a c s curr u u K ro arrays pl rc which _ Valid Ready Origins Map Fn Plan Ctx Framed State Current Scanned
      ltac:(unfold top_link; rewrite <- Thread,<- TLS; reflexivity) eq_refl eq_refl Either Symbol) as [Small Trace].
    apply (Done small ValidCall Loan Prefix (fun _ P => proj1 P) Before Roots Now
      (Trace ltac:(discriminate))). intros t next Storage Conv Bytes.
    destruct (atomic_intact _ _ _ _ Bytes (eq_trans TLS Thread) Low NZ Storage Conv) as [Keep Origin].
    exact (returned w md os rt a c s f st locals cs b ins j m fuel u t pl rc ls small ro small ro original arrays Valid Ready Origins Fn Kept Small State Map Chain Parents
      Plan Ctx Framed Body Protect NZ Low ltac:(lia) (proj1 Range) Sep Keep (or_introl Origin)
      (proj1 (proj2 (proj2 (proj2 (proj2 Storage))))) ltac:(split; auto) Now Older).
Qed.
