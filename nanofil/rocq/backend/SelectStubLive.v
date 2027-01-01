(** The caller has passed its arguments but has yet to look up the
    imported function. Every pointer it needs after the call must
    already have a slot that the collector can find. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps Dominance Single ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64File
  Amd64StaticUsesLines Located LocatedAllocation LocatedNeed LocatedLive Gimso SelectRep SelectStack SelectEntry
  SelectCall SelectRuntime SelectDriver SelectRetained SelectLiveness SelectInv SelectLocal OpenIR OpenLocated
  Amd64AuditCompiler OpenReplay SelectImportResult SelectImportRoots.
From Backend Require SelectSuspended SelectMapActive SelectLibraryLocals.
Import ListNotations.
Local Open Scope Z_scope.

Lemma needed_at md l site n :
  (exists state, invariant needed (layout_of md) md state l) ->
  invocation_at l site ->
  needed (lf_fn (lc_frame l)) (Exec (site_label site) (site_rest site) (site_jump site)) n ->
  ~ In n (result_names (site_result site)) -> needed (lf_fn (lc_frame l)) (lf_at (lc_frame l)) n.
Proof.
  intros [state Inv] (i & At & Kind) Need Other.
  destruct Inv as [g old st ls why pt cs ds mem fuel D M Stack R Cov A].
  cbn [fr_at c_frame config_of frame_of lc_frame lf_fn lf_at] in *. subst pt.
  eapply carry; [exact R|apply instr|exact Need|].
  destruct Kind as [->|[q ->]]; now rewrite ?call_defs,?raw_call_defs.
Qed.

Theorem stub_at w md os {rt} (a : addresses rt (output_lines os)) ge c l site pl rc s u ls entry K ro arrays :
  let outer := call_machine c in let sy := Abi.module_symbols md in let fr := lc_frame l in let f := lf_fn fr in
  let lf := resume_frame_at site fr (lf_store fr) in let cs := waiting_calls l site in let links := frame_link rc s :: ls in
  program_ok md ge -> ready w md c -> honest w rt -> (exists state, invariant needed (layout_of md) md state l) ->
  invocation_at l site -> active_frame w md os a c s l u ->
  In (IFunc f) md -> SelectSuspended.call_suffix lf ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc -> rc_framed rc = true ->
  chain md outer (lc_callers l) s u ls -> Forall2 (SelectSuspended.caller md rt u) (lc_callers l) ls ->
  suspended md outer (lc_callers l) s u ls rc entry entry -> mapped entry = mapped u ->
  (forall p, p < stack entry \/ stack u <= p -> ~ cc outer p -> bytes entry p = bytes u p) ->
  limit outer - stack_slack <= stack entry ->
  retained_on w md c l u K ro arrays -> active_demands w md c l u K ro -> caller_demands w md c l u K ro ->
  backed c u -> SelectMap.mapped_slots w outer K (lc_mem l) u -> lock_state w (bytes u) (tls outer) = released ->
  SelectMap.mapped_slots w outer K (lc_mem l) entry /\
  retained_on w md c l entry K ro arrays /\ lock_state w (bytes entry) (tls outer) = released /\
  Forall2 (SelectSuspended.caller md rt entry) cs links /\ callers_linked w outer entry entry /\
  SelectLibraryLocals.prior_frames w md c l s u ls K ro /\ Forall2 (waiting w md K (lc_mem l) ro entry) cs links.
Proof.
  intros outer sy fr f lf cs nodes Program Ready Honest Path Site State Member Suffix Plan Ctx Framed Chain Count
    Saved Map Bytes Low Heap Active Older Back Slots Free.
  destruct (here _ _ _ _ _ _ _ _ State) as (p & q & P & Q & Body).
  change (Abi.lower_function sy f = Some p) in P. rewrite Plan in P. injection P as <-.
  change (allocated_context sy f pl = Some q) in Q. rewrite Ctx in Q. injection Q as <-.
  pose proof Saved as (_ & Intact & Order & Same & Bounds & Thread & Top & _).
  pose proof (body_frame _ _ _ _ _ Body) as Frame.
  pose proof (suspended_floor _ _ _ Frame Bounds) as Floor.
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (Hi & Limit & TLS).
  assert (Change : private_change outer u entry) by (intros x X; split; [apply Bytes; [lia|tauto]|now rewrite Map]).
  pose proof (private_metadata _ _ _ _ _ Ready Change) as Meta.
  split; [exact (SelectMapActive.push_map _ _ _ _ a _ _ _ _ _ _ _ _ (proj1 Program) Ready (linked_origins _ _ Honest)
    Back Member State Heap Slots Map Meta Top (fun p H => Bytes p (or_intror H)))|].
  pose proof (retained_change _ _ _ _ _ _ _ _ _ Ready Heap Map Change) as New.
  pose proof (limit_apart _ _ _ _ _ _ _ Ready (chain_nil md outer outer)) as Apart.
  assert (Old : callers_linked w outer s entry).
  { apply (keep_nodes _ _ _ _ _ _ Ready (SelectInv.links _ _ _ _ _ _ _ _ State) Change).
    intros p o x Node X. destruct (SelectInv.links _ _ _ _ _ _ _ _ State _ _ Node) as (Above & _ & _ & Where & _).
    apply Bytes; [lia|]. destruct Where as [Inside|Outside].
    - intro Hit. apply (proj2 (proj2 (initial_cc _ _ _ Ready) x Hit)). fold outer in Inside |- *. lia.
    - destruct (initial_call _ _ _ Ready) as
        [[_ (spec & world & _ & _ & _ & _ & (_ & (K' & _ & _ & _ & (_ & Links & _) & _) & _) & _)] _].
      destruct (Links p o Outside) as (_ & _ & _ & _ & _ & _ & [[_ Away] _] & _). exact (Away x X). }
  destruct (suspend_links w md rt c _ s u ls lf (mkPending (site_result site) None) pl rc entry entry Ready Honest
    (metadata_at _ _ _ _ _ _ _ _ New) Chain Count Old
    Member Suffix Plan Ctx
    Framed Frame (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) (current_origin _ _ _ _ _ _ _ _ State _ _ Plan Ctx Framed)
    Saved eq_refl eq_refl eq_refl ltac:(fold outer; fold outer in Apart; lia)) as [Parents Links].
  split; [exact New|]. split; [exact (eq_trans (proj2 (private_stable _ _ _ Ready _ _ _ (history_at _ _ _ _ _ _ _ _ Heap) Change)) Free)|].
  split; [exact Parents|]. split; [exact Links|].
  destruct Site as (i & At & Kind).
  unfold active_demands in Active. unfold caller_demands in Older. rewrite At in Active,Older.
  pose proof (waiting_at w md c l u K ro s ls Chain (here _ _ _ _ _ _ _ _ State) Count Older) as Prev.
  split; [exact (conj Chain (conj Prev (metadata_at _ _ _ _ _ _ _ _ Heap)))|].
  constructor.
  2: {
       apply waiting_all_temps. eapply waiting_change; [exact Chain|exact Prev|reflexivity|apply same_rows|exact Meta|intros; apply Same; lia]. }
  intros plan ctx Lower Alloc n p Class Need Skip Read off LowSlot.
  change (Abi.lower_function sy f = Some plan) in Lower. rewrite Plan in Lower. injection Lower as <-.
  change (allocated_context sy f pl = Some ctx) in Alloc. rewrite Ctx in Alloc. injection Alloc as <-.
  pose proof (needed_at _ _ site _ Path (ex_intro _ i (conj At Kind)) Need Skip) as Live.
  pose proof (Active n p Class Live ltac:(auto) Read off LowSlot) as Root.
  change (pm_lower (function_placement sy f) n = HSlot off) in LowSlot.
  unfold function_placement in LowSlot. rewrite Plan,Ctx in LowSlot.
  destruct (home_slot _ _ _ n P off (or_intror (conj eq_refl (eq_sym LowSlot)))) as [key Slot].
  replace (frame_link rc s + cx_base (rc_cx rc)) with (get_reg S64 RBP u) by
    (rewrite (proj1 Frame); unfold frame_link,at_slot; lia).
  unfold word_at. rewrite (read_at_agree S64 (bytes entry) (bytes u)).
  - eapply home_change; [exact Root|reflexivity|auto|auto|auto|exact Meta].
  - rewrite (proj1 Frame). apply Intact. left. now exists key,off.
Qed.
Lemma after_call_needed E w md ge c l site n :
  program_ok md ge -> ready w md c -> open_reached E md ge c l ->
  invocation_at l site ->
  needed (lf_fn (lc_frame l)) (Exec (site_label site) (site_rest site) (site_jump site)) n ->
  ~ In n (result_names (site_result site)) -> needed (lf_fn (lc_frame l)) (lf_at (lc_frame l)) n.
Proof.
  intros (V & Plain & Reads & Env) Ready Reach.
  destruct (open_reached_live _ _ _ _ _ _ V Plain Reads Env Ready Reach) as (state & Inv & _).
  exact (needed_at md l site n (ex_intro _ state Inv)).
Qed.

Theorem stub_live E w md os {rt} (a : addresses rt (output_lines os)) ge c l site pl rc s u ls entry K ro arrays :
  let outer := call_machine c in let sy := Abi.module_symbols md in let fr := lc_frame l in let f := lf_fn fr in
  let lf := resume_frame_at site fr (lf_store fr) in let cs := waiting_calls l site in let links := frame_link rc s :: ls in
  program_ok md ge -> ready w md c -> honest w rt -> open_reached E md ge c l ->
  invocation_at l site -> active_frame w md os a c s l u ->
  In (IFunc f) md -> SelectSuspended.call_suffix lf ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc -> rc_framed rc = true ->
  chain md outer (lc_callers l) s u ls -> Forall2 (SelectSuspended.caller md rt u) (lc_callers l) ls ->
  suspended md outer (lc_callers l) s u ls rc entry entry -> mapped entry = mapped u ->
  (forall p, p < stack entry \/ stack u <= p -> ~ cc outer p -> bytes entry p = bytes u p) ->
  limit outer - stack_slack <= stack entry ->
  retained_on w md c l u K ro arrays -> active_demands w md c l u K ro -> caller_demands w md c l u K ro ->
  backed c u -> SelectMap.mapped_slots w outer K (lc_mem l) u -> lock_state w (bytes u) (tls outer) = released ->
  SelectMap.mapped_slots w outer K (lc_mem l) entry /\
  retained_on w md c l entry K ro arrays /\ lock_state w (bytes entry) (tls outer) = released /\
  Forall2 (SelectSuspended.caller md rt entry) cs links /\ callers_linked w outer entry entry /\
  SelectLibraryLocals.prior_frames w md c l s u ls K ro /\ Forall2 (waiting w md K (lc_mem l) ro entry) cs links.
Proof.
  intros outer sy fr f lf cs nodes Program Ready Honest Reach.
  pose proof Program as (V & Plain & Reads & Env).
  destruct (open_reached_live _ _ _ _ _ _ V Plain Reads Env Ready Reach) as (state & Inv & _).
  exact (stub_at w md os a ge c l site pl rc s u ls entry K ro arrays Program Ready Honest (ex_intro _ state Inv)).
Qed.
