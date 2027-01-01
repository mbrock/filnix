(** The caller has passed its arguments but has yet to look up the
    imported function. Every pointer it needs after the call must
    already have a slot that the collector can find. *)
From Backend Require BufferedBase BufferedScan FixedSender BufferedPush RootProtect SelectSuspended BufferedLinks.
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps Dominance Single ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64File
  Amd64StaticUsesLines Located LocatedAllocation LocatedNeed LocatedLive Gimso SelectRep SelectStack SelectEntry
  SelectCall SelectRuntime SelectDriver SelectRetained SelectLiveness SelectInv SelectLocal OpenIR OpenLocated
  Amd64AuditCompiler OpenReplay SelectImportResult SelectImportRoots.
Import ListNotations.
Local Open Scope Z_scope.

Theorem adapter_stub_live E w md os {rt} (a : addresses rt (output_lines os)) ge c root l site pl rc s u ls entry K ro arrays :
  let outer := call_machine c in let sy := Abi.module_symbols md in let fr := lc_frame l in let f := lf_fn fr in
  let lf := resume_frame_at site fr (lf_store fr) in let cs := waiting_calls l site in let links := frame_link rc s :: ls in
  program_ok md ge -> BufferedBase.setup w md c root -> honest w rt -> open_reached E md ge c l ->
  invocation_at l site -> active_frame w md os a root s l u ->
  In (IFunc f) md -> SelectSuspended.call_suffix lf ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc -> rc_framed rc = true ->
  chain md (call_machine root) (lc_callers l) s u ls -> Forall2 (SelectSuspended.caller md rt u) (lc_callers l) ls ->
  suspended md (call_machine root) (lc_callers l) s u ls rc entry entry -> mapped entry = mapped u ->
  (forall p, p < stack entry \/ stack u <= p -> ~ cc outer p -> bytes entry p = bytes u p) ->
  limit outer - stack_slack <= stack entry ->
  retained_on w md c l u K ro arrays -> active_demands w md c l u K ro -> caller_demands w md c l u K ro ->
  FixedSender.backed c u -> SelectMap.mapped_slots w outer K (lc_mem l) u -> lock_state w (bytes u) (tls outer) = released ->
  SelectMap.mapped_slots w outer K (lc_mem l) entry /\
  retained_on w md c l entry K ro arrays /\ lock_state w (bytes entry) (tls outer) = released /\
  Forall2 (SelectSuspended.caller md rt entry) cs links /\ callers_linked w (call_machine root) entry entry /\
  (chain md (call_machine root) (lc_callers l) s u ls /\ waiting_all w md K (lc_mem l) ro u (lc_callers l) ls /\ metadata_kept w outer u) /\ Forall2 (waiting w md K (lc_mem l) ro entry) cs links.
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
  pose proof (proj1 (BufferedBase.private_root _ _ _ _ Ready)) as Less. fold outer in Less.
  assert (Change : private_change outer u entry) by (intros x X; split; [apply Bytes; [lia|tauto]|now rewrite Map]).
  pose proof (BufferedBase.public _ _ _ _ Ready) as G.
  pose proof (BufferedBase.preserve _ _ _ G) as Pres.
  pose proof (private_metadata_by _ _ _ _ _ Pres Change) as Meta.
  split; [exact (BufferedScan.push_map _ _ _ _ a _ _ _ _ _ _ _ _ _ (proj1 Program) Ready (linked_origins _ _ Honest)
    Back Member State Heap Slots Map Meta Top (fun p H => Bytes p (or_intror H)))|].
  pose proof (retained_change_by _ _ _ _ _ _ _ _ _ Pres Heap Map Change) as New.
  destruct (BufferedBase.private_root _ _ _ _ Ready) as (_ & _ & Thread0 & Lim0 & Head0 & _).
  destruct (BufferedBase.limits _ _ _ (BufferedBase.public _ _ _ _ Ready)) as (_ & Apart & _). fold outer in Apart.
  assert (Old : callers_linked w (call_machine root) s entry).
  { refine (keep_nodes_metadata w root s u entry Meta (SelectInv.links _ _ _ _ _ _ _ _ State) _).
    intros p o x Node X. destruct (SelectInv.links _ _ _ _ _ _ _ _ State _ _ Node) as (Above & _ & _ & Where & _).
    apply Bytes; [lia|]. destruct Where as [Inside|Outside].
    - pose proof (BufferedBase.limits _ _ _ G) as (_ & _ & _ & _ & Space & _).
      intro Hit. apply (proj2 (proj2 Space x Hit)). fold outer. lia.
    - destruct (BufferedBase.callers _ _ _ G) as (K0 & _ & Rows & _).
      assert (Head : top (call_machine root) = top outer).
      { change (top_link (call_machine root) (call_machine root) = top_link (call_machine c) (call_machine c)).
        unfold top_link. now rewrite Thread0. }
      unfold linked_frame,saved_origin in Outside. rewrite Head in Outside.
      assert (NZ : top outer <> 0) by (clear -Outside; induction Outside; assumption).
      rewrite (proj2 (Z.eqb_neq _ _) NZ) in Outside.
      pose proof (BufferedLinks.reverse _ _ (BufferedBase.prior _ _ _ _ Ready) p o Outside) as Prior.
      destruct (Rows p o Prior) as (_ & _ & _ & _ & _ & _ & [[_ Away] _] & _). exact (Away x X). }
  destruct (BufferedPush.suspend_links w md rt c root _ s u ls lf (mkPending (site_result site) None) pl rc entry entry Ready Honest
    (metadata_at _ _ _ _ _ _ _ _ New) Chain Count Old
    Member Suffix Plan Ctx
    Framed Frame (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) (current_origin _ _ _ _ _ _ _ _ State _ _ Plan Ctx Framed)
    Saved eq_refl eq_refl eq_refl ltac:(fold outer in Thread0;lia)) as [Parents Links].
  split; [exact New|]. split; [exact (eq_trans (proj2 (entry_stable _ _ _ Pres _ _ _ (history_at _ _ _ _ _ _ _ _ Heap) Change)) Free)|].
  split; [exact Parents|]. split; [exact Links|].
  destruct Site as (i & At & Kind).
  unfold active_demands in Active. unfold caller_demands in Older. rewrite At in Active,Older.
  assert (Older2 : suspended_demands w md root l u K ro).
  { change (suspended_demands w md c l u K ro) in Older. unfold suspended_demands in *. cbn zeta in *. unfold top_link in Head0,Older |- *. now rewrite Thread0,Head0. }
  pose proof (waiting_at w md root l u K ro s ls Chain (here _ _ _ _ _ _ _ _ State) Count Older2) as Prev.
  split; [exact (conj Chain (conj Prev (metadata_at _ _ _ _ _ _ _ _ Heap)))|].
  constructor.
  2: {
       apply waiting_all_temps. eapply waiting_change; [exact Chain|exact Prev|reflexivity|apply same_rows|exact Meta|intros; apply Same; lia]. }
  intros plan ctx Lower Alloc n p Class Need Skip Read off LowSlot.
  change (Abi.lower_function sy f = Some plan) in Lower. rewrite Plan in Lower. injection Lower as <-.
  change (allocated_context sy f pl = Some ctx) in Alloc. rewrite Ctx in Alloc. injection Alloc as <-.
  pose proof (RootProtect.after_call_needed _ _ _ _ _ site _ Program (BufferedBase.member _ _ _ G) Path (ex_intro _ i (conj At Kind)) Need Skip) as Live.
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
