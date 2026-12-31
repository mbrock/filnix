(** A loop can call the runtime before it starts another iteration.
    The call may overwrite two registers. We show that the loop
    computes its [[phi]] nodes before it gives up those registers. *)

From Stdlib Require Import String List Bool ZArith Relations Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import SelectFootprint Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Poll Amd64StaticUsesLines Amd64File Amd64AuditCompiler Located LocatedAllocation Gimso SelectTerms SelectRep
  SelectStack SelectInv SelectDriver SelectWindows SelectCopy SelectJump SelectMoves SelectReturn
  SelectRuntime SelectRuntimePoll SelectPoll SelectPollLinks Fuse.
From Backend Require SelectPhi SelectSuspended SelectPollFrame SelectFused SelectPhiMoves Amd64WordCompiler Amd64WordFile Amd64WordContract.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
From Backend Require Import SelectPollStep SelectRetained.
From Backend Require RootSaved PacketRoot PacketTransfer RootScan ProviderRoot ColdOrigin.
Lemma resume_poll w md os rt (a : addresses rt (output_lines os)) c inner s l u v next pl rc ls loc origin :
  let outer := call_machine c in let f := lf_fn (lc_frame l) in let sy := Abi.module_symbols md in
  let pm := function_placement sy f in let st := lf_store (lc_frame l) in
  RootSaved.setup w md c inner -> honest w rt -> active_frame w md os a inner s l u -> PacketRoot.backed c u -> PacketRoot.backed c v ->
  lf_fn (lc_frame next) = f -> lc_callers next = lc_callers l ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  SelectPollFrame.check pm rc = true -> body pm rc s st u -> body pm rc s (lf_store (lc_frame next)) v ->
  chain md (call_machine inner) (lc_callers l) s u ls -> Forall2 (SelectSuspended.caller md rt u) (lc_callers l) ls ->
  chain md (call_machine inner) (lc_callers l) s v ls ->
  symbol_address rt (origin_label (name_text (fn_name f)) "c") = Some origin -> 0 <= origin < size_modulus S64 ->
  represents_memory w v (lc_mem next) -> metadata_kept w u v ->
  (bytes v = bytes u \/ exists h t, let arg := set_reg S64 RSI loc (tested u (tls outer) h) in
    valid_call w poll_helper arg /\ borrows w (PacketTransfer.physical c) poll_helper arg /\ call_helper rt poll_helper arg = Some t /\
    v = restore (rc_cx rc) t origin) ->
  active_frame w md os a inner s next v /\ lock_state w (bytes v) (tls outer) = lock_state w (bytes u) (tls outer) /\
  (forall x, stack s <= x < stack outer + 8 -> bytes v x = bytes u x) /\
  forall d, slot_ok rc s u d -> contents s v d = contents s u d.
Proof.
  intros outer f sy pm st Setup H State Map Maps Fn CS Plan Ctx Test Old New Chain Parents Later Catch Range Hist Meta Way.
  pose proof (RootSaved.ready _ _ _ _ Setup) as Ready.
  pose proof (ColdOrigin.source_preservation w md c (proj2 (ColdOrigin.source_entry _ _ _) (or_intror Ready))) as Preserve.
  pose proof (ProviderRoot.below _ _ (RootSaved.root _ _ _ _ Setup)) as Below.
  destruct (RootSaved.root _ _ _ _ Setup) as (_ & (_ & _ & _ & _ & T & Lim & _ ) & _).
  destruct (RootSaved.limits _ _ _ _ Setup) as (_ & Apart & _).
  fold outer in Below,T,Lim,Apart.
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Limit & TLS).
  pose proof (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) as Area.
  destruct (frame_mapping inner s u v rc (RootSaved.backing _ _ _ _ Setup _ Map)
    (RootSaved.backing _ _ _ _ Setup _ Maps) High Limit TLS Area) as [Exit Slots].
  assert (Framed : rc_framed rc = true) by (unfold SelectPollFrame.check in Test; rewrite !andb_true_iff in Test; tauto).
  assert (Resume : Forall2 (SelectSuspended.caller md rt v) (lc_callers l) ls /\ callers_linked w (call_machine inner) s v /\
    word_at v (tls s) = limit s /\ (exists which, In which ["n";"c"] /\
      symbol_address rt (origin_label (name_text (fn_name f)) which) = Some (word_at v (frame_link rc s + 8))) /\
    lock_state w (bytes v) (tls outer) = lock_state w (bytes u) (tls outer) /\
    (forall x, stack s <= x < stack outer + 8 -> bytes v x = bytes u x) /\
    (forall d, slot_ok rc s u d -> contents s v d = contents s u d)).
  { destruct Way as [Same|(h & t & Valid & Loan & Call & Eq)].
    - split; [eapply SelectSuspended.keep_callers; [exact Chain|exact Parents|intros; now rewrite Same]|].
      split; [exact (same_links _ _ _ _ _ Same (links _ _ _ _ _ _ _ _ State))|].
      unfold contents,word_at. rewrite Same. split; [exact (current_limit _ _ _ _ _ _ _ _ State)|].
      split; [exact (current_origin _ _ _ _ _ _ _ _ State _ _ Plan Ctx Framed)|].
      auto.
    - set (arg := set_reg S64 RSI loc (tested u (tls outer) h)) in *.
      destruct Old as [Before Saved].
      destruct (setup_frame pm rc s st u h (tls outer) loc Before Saved) as (_ & _ & Homes & Frame).
      assert (Tested : exit_area rc s arg) by (destruct Area; now constructor).
      assert (Thread : tls arg = tls s).
      { rewrite TLS,T. change (get_reg S64 RDI (set_reg S64 RDI (tls outer) u) = tls outer).
        rewrite get_set_reg_same by easy. apply wrap_small,get_reg_range. }
      destruct (SelectPollFrame.slow_frame_by outer pm rc s st arg Apart
        (fun p => RootScan.stack_word _ _ _ outer p Ready ltac:(intros x X; reflexivity))
        Test Tested ltac:(now constructor) ltac:(lia) ltac:(lia) ltac:(lia)
        (entry_aligned _ _ _ _ _ _ _ _ State) Thread) as (Bounds & _ & Protect & NZ & Addr & Low & Hi & Sep & _).
      fold arg in Frame. assert (Top : top arg = frame_link rc s).
      { change (top_link arg arg = frame_link rc s). unfold top_link. rewrite Thread. fold (top_link s arg).
        now rewrite (frame_top _ _ _ Frame),Framed. }
      assert (Bottom : stack arg <= top arg).
      { rewrite Top,(proj1 (proj2 Frame)). pose proof (proj1 (exit_link _ _ _ Area Framed)). unfold frame_link,at_slot. lia. }
      subst v.
      destruct (borrowed_ok _ _ H _ poll_helper _ _ Valid Loan Call) as (_ & Older & _ & Lock & _ & Storage & Keep & _).
      destruct (poll_ok _ _ H (plain (fun _ => False)) _ _ Valid Call) as [Conv _].
      fold outer in Sep,Bounds. fold arg in Conv.
      destruct (restore_call (rc_cx rc) _ _ origin Conv Addr ltac:(change (top arg + 16 <= tls arg + 16 \/ tls arg + 24 <= top arg + 8); lia)) as [Store [Convention _]].
      assert (Same : forall x, stack s <= x -> bytes (restore (rc_cx rc) t origin) x = bytes t x).
      { intros x X. unfold restore. rewrite Store. apply write_bytes_outside.
        change (x < top arg + 8 \/ top arg + 8 + 8 <= x). lia. }
      assert (Kept : forall x, stack s <= x < stack outer + 8 -> bytes (restore (rc_cx rc) t origin) x = bytes u x).
      { intros x X. rewrite Same by lia. apply Older.
        - apply lent_stack. change (call_machine (PacketTransfer.physical c)) with outer. unfold stack_slack. lia.
        - change (call_machine (PacketTransfer.physical c)) with outer. lia.
        - change (stack arg + 0 <= x /\ (x < top arg + 8 \/ top arg + 8 + 8 <= x) /\ True). intuition lia. }
      split; [eapply SelectSuspended.keep_callers; [exact Chain|exact Parents|intros; apply Kept; lia]|].
      split.
      { eapply (poll_links w inner s rc arg t); [exact (same_links _ _ _ u arg eq_refl (links _ _ _ _ _ _ _ _ State))|
          exact Frame|exact Framed|exact TLS|exact Thread|exact NZ|exact Bottom|lia| |exact Meta|intros; apply Same; lia].
        unfold frame_storage in *. rewrite T. exact Storage. }
      split.
      + unfold restore,word_at. rewrite Store. cbn [bytes set_reg set_bytes]. rewrite read_write_at_apart.
        * rewrite TLS,T. unfold word_at in Keep. change (call_machine (PacketTransfer.physical c)) with outer in Keep. rewrite Keep.
          rewrite <- T,<- TLS. exact (current_limit _ _ _ _ _ _ _ _ State).
        * change (tls s + 8 <= top arg + 8 \/ top arg + 8 + 8 <= tls s). lia.
      + split.
        * exists "c". split; [right; now left|]. unfold restore,word_at. rewrite Store,Top.
          cbn [bytes set_reg set_bytes]. rewrite read_write_at_same,wrap_wrap,wrap_small by assumption. exact Catch.
        * specialize (Lock ltac:(simpl; intuition discriminate)).
          assert (Private : private_change outer (restore (rc_cx rc) t origin) t).
          { intros x Away. unfold stack_slack in Away. split; [|reflexivity]. unfold restore. rewrite Store. symmetry.
            apply write_bytes_outside. change (x < top arg + 8 \/ top arg + 8 + 8 <= x). lia. }
          split; [exact (eq_trans (eq_sym (proj2 (entry_stable _ _ _ Preserve _ t _ Hist Private))) Lock)|].
          split; [exact Kept|].
             intros d Good. refine (proj1 (stack_kept _ _ _ _ Convention (at_slot s d) _)).
             unfold stack_word. rewrite Top. change (reg64_at arg RSP) with (stack arg). change (reg64_at arg RBP) with (get_reg S64 RBP arg).
             rewrite (proj1 Frame),(proj1 (proj2 Frame)). pose proof (slot_origin _ _ _ _ Good Framed).
             pose proof (SelectMoves.slot_range _ _ _ _ Good). unfold at_slot in *. lia. }
  destruct Resume as (All & Linked & Live & Origin & Free). split; [|exact Free].
  unfold sy in Plan,Ctx.
  constructor.
  - unfold SelectRep.active. rewrite Fn. now exists pl,rc.
  - rewrite Fn,CS. exact (paid _ _ _ _ _ _ _ _ State).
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
