(** A loop can call the runtime before it starts another iteration.
    The call may overwrite two registers. We show that the loop
    computes its [[phi]] nodes before it gives up those registers. *)

From Stdlib Require Import String List Bool ZArith Relations Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Poll Amd64StaticUsesLines Amd64File Amd64AuditCompiler Located LocatedAllocation Gimso SelectTerms SelectRep
  SelectStack SelectInv SelectDriver SelectWindows SelectCopy SelectJump SelectMoves SelectReturn
  SelectRuntime SelectRuntimePoll SelectPoll SelectPollLinks Fuse.
From Backend Require SelectPhi SelectSuspended SelectPollFrame Amd64WordCompiler Amd64WordFile Amd64WordContract.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition accepts x := match action x with
  | Terminator _ eb => match eb_jump eb with
    | EJumpPlain (PJump (JGoto (Poll l))) =>
      let p := eb_label eb in let rc := context x in
      let pm := allocated_placement (fn x) (lowered x) rc in
      match find_block l (fn_blocks (fn x)), redge_moves rc p (To l) "j" with
      | Some b, [] => polls_into (fn x) p l && forallb (SelectPhi.coalesced pm p) (b_phis b) &&
          SelectPollFrame.check pm rc
      | _,_ => false end
    | _ => false end
  | _ => false end.

Lemma context_name sy f pl rc : Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  cx_name (rc_cx rc) = name_text (fn_name f).
Proof.
  intros Plan Ctx. assert (Chosen : Amd64Survives.context_selection sy f pl rc).
  { unfold allocated_context in Ctx. unfold Amd64Survives.context_selection.
    destruct (number_func_blocks _ _) as [[[tm cm] names] count].
    destruct (allocate_regs _ _ _ _) as [rm|] eqn:Chosen; [|discriminate].
    injection Ctx as <-. now exists rm. }
  destruct (Amd64WordCompiler.chosen_registers _ _ _ _ Chosen) as (tm & cm & ns & count & rm & _ & _ & _ & Eq).
  rewrite Eq, <- (proj1 (Amd64WordFile.lowered_public _ _ _ Plan)). apply Amd64WordContract.assigned_labels.
Qed.

Lemma enter_poll w md ge c f st locals cs p l m fuel b v st' :
  let lo := layout_of md in let entry := enter_at f st locals cs p (Poll l) m fuel in
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  ready w md c -> In (IFunc f) md -> reached md ge c entry -> fuel < 0 ->
  find_block l (fn_blocks f) = Some b -> polls_into f p l = true ->
  forallb (SelectPhi.coalesced (lo_place lo f) p) (b_phis b) = true ->
  (st' = st \/ st' = after_poll st v) ->
  lstep ge lo entry (at_inst f st' locals cs l (b_insts b) (b_jump b) m (fuel-1)).
Proof.
  intros lo entry Valid Plain Reads Env Ready Fn Reach Neg Found Polls Silent End.
  destruct (SelectPhi.silent_phis w md ge c f st locals cs l p m fuel b
    Valid Plain Reads Env Ready Fn Reach Found Silent) as (e & Phis & Writes).
  eapply lstep_local with (s0:=st) (s1:=st) (s2:=st)
    (c':=mkConfig (Semantics.mkFrame f e locals None (Exec l (b_insts b) (b_jump b))) (callers_of lo cs) m (fuel-1));
    try apply loses_same; try reflexivity.
  - apply step_next. cbn -[find_block view phis_env lo_place]. rewrite (proj2 (Z.eqb_neq fuel 0) ltac:(lia)),Found.
    cbn -[view phis_env lo_place]. unfold lo. now rewrite Phis.
  - cbn -[find_block view]. rewrite Found. exact Writes.
  - destruct End as [-> | ->]; [apply loses_same|].
    change (loses (if polls_into f p l then lo_poll lo f else nothing) st (after_poll st v)).
    rewrite Polls. apply poll_loses.
Qed.

(** A collection can change the heap mapping. To recover the frame
    we compare the mappings only on the stack and thread record,
    which the caller lent to the helper. *)
Lemma poll_mapping c s u v rc : backed c u -> backed c v -> stack s <= stack (call_machine c) ->
  limit s = limit (call_machine c) -> tls s = tls (call_machine c) -> exit_area rc s u ->
  exit_area rc s v /\ forall d, slot_ok rc s u d -> slot_ok rc s v d.
Proof.
  intros Before After Hi Low TLS Area. destruct Area as [A B C D E F Read H I].
  assert (Mapped : forall p, at_slot s (depth rc) <= p <= stack s \/ p = tls s + 16 -> accessible S64 p v = true).
  { intros p Range. specialize (Read p Range). unfold accessible in Read |- *. rewrite all_mapped_spec in Read |- *.
    intros i R. change (0 <= i < 8) in R. assert (L : lent c (p+i)).
    { destruct Range; [apply lent_stack; lia|right; lia]. }
    rewrite After, <- Before by exact L. now apply Read. }
  split; [now constructor|]. intros d [Range Align Disp Pos Bound Map Clear].
  constructor; try assumption. apply Mapped. left. unfold at_slot. lia.
Qed.

Lemma same_links w outer s u v : bytes v = bytes u -> callers_linked w outer s u -> callers_linked w outer s v.
Proof.
  intros Same Old p o Path. unfold word_at in *. rewrite Same in Path |- *. apply Old.
  induction Path as [NZ|p o Path IH NZ]; [now apply current|].
  unfold word_at in NZ |- *. rewrite Same in NZ |- *. exact (parent _ _ _ _ _ IH NZ).
Qed.

(** The fast path keeps the previous origin. The slow path writes
    the catching origin and restores the stack limit. Neither path
    can start a new generation of data getters. *)
Lemma resume_poll w md os rt (a : addresses rt (output_lines os)) c s l u v next pl rc ls loc origin :
  let outer := call_machine c in let f := lf_fn (lc_frame l) in let sy := Abi.module_symbols md in
  let pm := function_placement sy f in let st := lf_store (lc_frame l) in
  ready w md c -> honest w rt -> active_frame w md os a c s l u -> backed c u -> backed c v ->
  lf_fn (lc_frame next) = f -> lc_callers next = lc_callers l ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  SelectPollFrame.check pm rc = true -> body pm rc s st u -> body pm rc s (lf_store (lc_frame next)) v ->
  chain md outer (lc_callers l) s u ls -> Forall2 (SelectSuspended.caller md rt u) (lc_callers l) ls ->
  chain md outer (lc_callers l) s v ls ->
  symbol_address rt (origin_label (name_text (fn_name f)) "c") = Some origin -> 0 <= origin < size_modulus S64 ->
  represents_memory w v (lc_mem next) ->
  (bytes v = bytes u \/ exists h t, let arg := set_reg S64 RSI loc (tested u (tls outer) h) in
    valid_call w poll_helper arg /\ borrows w c poll_helper arg /\ call_helper rt poll_helper arg = Some t /\
    v = restore (rc_cx rc) t origin) ->
  active_frame w md os a c s next v /\ lock_state w (bytes v) (tls outer) = lock_state w (bytes u) (tls outer) /\
  (forall x, stack s + 8 <= x < stack outer + 8 -> bytes v x = bytes u x) /\
  (forall n d, In (n,P) (function_temps f) -> pm_lower pm n = HSlot d ->
    word_at v (get_reg S64 RBP v-d) = word_at u (get_reg S64 RBP u-d)).
Proof.
  intros outer f sy pm st Ready H State Map Maps Fn CS Plan Ctx Test Old New Chain Parents Later Catch Range Hist Way.
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Limit & TLS).
  pose proof (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) as Area.
  destruct (poll_mapping c s u v rc Map Maps High Limit TLS Area) as [Exit Slots].
  assert (Framed : rc_framed rc = true) by (unfold SelectPollFrame.check in Test; rewrite !andb_true_iff in Test; tauto).
  assert (Resume : Forall2 (SelectSuspended.caller md rt v) (lc_callers l) ls /\ callers_linked w outer s v /\
    word_at v (tls s) = limit s /\ (exists which, In which ["n";"c"] /\
      symbol_address rt (origin_label (name_text (fn_name f)) which) = Some (word_at v (frame_link rc s + 8))) /\
    lock_state w (bytes v) (tls outer) = lock_state w (bytes u) (tls outer) /\
    (forall x, stack s + 8 <= x < stack outer + 8 -> bytes v x = bytes u x) /\
    (forall n d, In (n,P) (function_temps f) -> pm_lower pm n = HSlot d ->
      word_at v (get_reg S64 RBP v-d) = word_at u (get_reg S64 RBP u-d))).
  { destruct Way as [Same|(h & t & Valid & Loan & Call & Eq)].
    - split; [eapply SelectSuspended.keep_callers; [exact Chain|exact Parents|intros; now rewrite Same]|].
      split; [exact (same_links _ _ _ _ _ Same (links _ _ _ _ _ _ _ _ State))|].
      unfold word_at. rewrite Same. split; [exact (current_limit _ _ _ _ _ _ _ _ State)|].
      split; [exact (current_origin _ _ _ _ _ _ _ _ State _ _ Plan Ctx Framed)|].
      rewrite (proj1 (body_frame _ _ _ _ _ Old)),(proj1 (body_frame _ _ _ _ _ New)). auto.
    - set (arg := set_reg S64 RSI loc (tested u (tls outer) h)) in *.
      destruct Old as [Before Saved].
      destruct (setup_frame pm rc s st u h (tls outer) loc Before Saved) as (_ & _ & Homes & Frame).
      assert (Tested : exit_area rc s arg) by (destruct Area; now constructor).
      assert (Thread : tls arg = tls s).
      { rewrite TLS. change (get_reg S64 RDI (set_reg S64 RDI (tls outer) u) = tls outer).
        rewrite get_set_reg_same by easy. apply wrap_small,get_reg_range. }
      destruct (SelectPollFrame.slow_frame w md c pm rc s st arg Ready Test Tested ltac:(now constructor) High Limit TLS
        (entry_aligned _ _ _ _ _ _ _ _ State) Thread) as (Bounds & _ & Protect & NZ & Addr & Low & Hi & Sep & _).
      fold arg in Frame. assert (Top : top arg = frame_link rc s).
      { change (top_link arg arg = frame_link rc s). unfold top_link. rewrite Thread. fold (top_link s arg).
        now rewrite (frame_top _ _ _ Frame),Framed. }
      assert (Bottom : stack arg <= top arg).
      { rewrite Top,(proj1 (proj2 Frame)). pose proof (proj1 (exit_link _ _ _ Area Framed)). unfold frame_link,at_slot. lia. }
      assert (Parents' : Forall2 (SelectSuspended.caller md rt arg) (lc_callers l) ls).
      { eapply SelectSuspended.keep_callers; [exact Chain|exact Parents|intros; reflexivity]. }
      destruct (poll_callers w md rt c s rc _ ls arg t origin Ready H Valid Loan Call
        (chain_bytes _ _ _ _ _ _ arg Chain eq_refl) Parents'
        (same_links _ _ _ u arg eq_refl (links _ _ _ _ _ _ _ _ State)) Frame Framed Thread NZ (proj1 Bounds) Bottom ltac:(lia) Sep Addr)
        as [All Linked].
      subst v. split; [exact All|]. split; [exact Linked|].
      destruct (borrowed_ok _ _ H _ _ _ _ Valid Loan Call) as (_ & Older & _ & Lock & _ & _ & Keep & _).
      destruct (poll_ok _ _ H (fun _ => False) _ _ Valid Call) as [Conv _].
      fold outer in Sep,Bounds. fold arg in Conv.
      destruct (restore_call (rc_cx rc) _ _ origin Conv Addr ltac:(change (top arg + 16 <= tls arg + 16 \/ tls arg + 24 <= top arg + 8); lia)) as [Store [Convention _]].
      split.
      + unfold restore,word_at. rewrite Store. cbn [bytes set_reg set_bytes]. rewrite read_write_at_apart.
        * rewrite TLS. unfold word_at in Keep. fold outer in Keep. rewrite Keep.
          rewrite <- TLS. exact (current_limit _ _ _ _ _ _ _ _ State).
        * change (tls s + 8 <= top arg + 8 \/ top arg + 8 + 8 <= tls s). lia.
      + split.
        * exists "c". split; [right; now left|]. unfold restore,word_at. rewrite Store,Top.
          cbn [bytes set_reg set_bytes]. rewrite read_write_at_same,wrap_wrap,wrap_small by assumption. exact Catch.
        * specialize (Lock ltac:(simpl; intuition discriminate)).
          assert (Private : private_change outer (restore (rc_cx rc) t origin) t).
          { intros x Away. split; [|reflexivity]. unfold restore. rewrite Store. symmetry.
            apply write_bytes_outside. change (x < top arg + 8 \/ top arg + 8 + 8 <= x). lia. }
          split; [exact (eq_trans (eq_sym (proj2 (private_stable _ _ _ Ready _ t _ Hist Private))) Lock)|].
          split.
          -- intros x X. unfold restore. rewrite Store. cbn [set_bytes bytes]. unfold write_at. rewrite write_bytes_outside.
             ++ apply Older; [apply lent_stack; fold outer; lia|fold outer; lia|].
                change (stack arg + 0 <= x /\ (x < top arg + 8 \/ top arg + 8 + 8 <= x) /\ True). intuition lia.
             ++ change (x < top arg + 8 \/ top arg + 8 + 8 <= x). lia.
          -- intros n d Class Slot. rewrite (proj1 Saved),(proj1 (body_frame _ _ _ _ _ New)).
             assert (Member : In (n,P) (pm_temps pm)).
             { change (In (n,P) (pm_temps (lo_place (layout_of md) f))). unfold layout_of. now rewrite LocatedNeed.allocated_inventory. }
             exact (proj1 (stack_kept _ _ _ _ Convention _ (proj2 (proj2 Protect) n P d Member (or_intror (conj eq_refl (eq_sym Slot)))))). }
  destruct Resume as (All & Linked & Live & Origin & Free). split; [|exact Free].
  unfold sy in Plan,Ctx.
  constructor.
  - unfold SelectRep.active. rewrite Fn. now exists pl,rc.
  - rewrite Fn. intros pl' rc' P R. replace pl' with pl in R by congruence. now replace rc' with rc by congruence.
  - rewrite Fn. intros pl' rc' n k d f' pm' P R M O. subst f'.
    assert (pl' = pl) by congruence. subst pl'. assert (rc' = rc) by congruence. subst rc'.
    apply Slots. exact (slots _ _ _ _ _ _ _ _ State _ _ _ _ _ Plan Ctx M O).
  - rewrite CS. now exists ls.
  - exact Linked.
  - rewrite Fn,CS. exact (continuation _ _ _ _ _ _ _ _ State).
  - exact (entry_aligned _ _ _ _ _ _ _ _ State).
  - exact Live.
  - rewrite Fn. intros pl' rc' f' P R _. subst f'. replace pl' with pl in R by congruence.
    now replace rc' with rc by congruence.
Qed.
