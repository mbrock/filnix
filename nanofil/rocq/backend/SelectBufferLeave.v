(** A function may have saved registers even when it has no setjmp
    sites. We run every reload before the return and track the memory
    map as well as the bytes. A pointer needs both to keep its [[lower]]. *)
From Stdlib Require Import String List ZArith Bool Lia.
From Nanofil Require Import Term Syntax.
From Backend Require Import Asm Plan Abi Layout Emit Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Checks Amd64Flow Amd64Procedure Amd64ProcedureFlow
  Amd64AllocatedHome Amd64Frame Amd64Layout SelectRep SelectReturn SelectBufferPop.
From Backend Require ResultArea.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition restores s v := forall r, In r callee_saved_hregs ->
  get_reg S64 (home_register r) v = get_reg S64 (home_register r) s.

(** At each reload the remaining cells still hold their saved words.
    A register no longer on the list must already have its original
    value. This includes registers that were never on the list. *)
Definition pending s v (saves : list (hreg * Z)) :=
  (forall r d, In (r,d) saves -> read_at S64 (bytes v) (at_slot s d) = get_reg S64 (home_register r) s) /\
  (forall r, In r callee_saved_hregs -> (forall d, ~ In (r,d) saves) ->
     get_reg S64 (home_register r) v = get_reg S64 (home_register r) s).

Lemma reload rt rc s u saves : exit_area rc s u -> incl saves (rc_saves rc) ->
  Forall shared_line (callee_save_restores saves) /\
  forall hs v, get_reg S64 RBP v = stack s - 8 -> mapped v = mapped u ->
  exists t, forward rt hs (callee_save_restores saves) None v = Some (None,t,[]) /\
    get_reg S64 RBP t = stack s - 8 /\ mapped t = mapped u /\ bytes t = bytes v /\
    (pending s v saves -> restores s t).
Proof.
  intro Area. induction saves as [|[r d] tail IH]; intro Sub.
  - split; [constructor|]. intros hs v BP M. exists v. repeat split; try assumption.
    intros [_ Regs] r Hit. apply Regs; [exact Hit|intros d I; contradiction].
  - destruct (IH (fun a A => Sub a (or_intror A))) as [Shared Rest]. split.
    + constructor; [intros ? ? ?; reflexivity|exact Shared].
    + intros hs v BP M. pose proof (exit_saves _ _ _ Area r d (Sub _ (or_introl eq_refl))) as Range.
      pose proof (exit_disp _ _ _ Area) as Fit. apply fits_signed_iff in Fit.
      assert (Disp : fits_signed S32 (-d) = true) by (apply fits_signed_iff; lia).
      assert (Decode : decode_line (save_restore_line (r,d)) = Some (ILoad S64 (mkAddress RBP (-d)) (home_register r)))
        by (destruct r; lazy -[fits_signed Z.opp]; now rewrite Disp).
      assert (Addr : effective_address (mkAddress RBP (-d)) v = at_slot s d).
      { pose proof (get_reg_range S64 RBP v). pose proof (exit_low _ _ _ Area).
        unfold effective_address,at_slot. cbn [address_base address_displacement]. rewrite BP,wrap_small; lia. }
      assert (Open : accessible S64 (at_slot s d) v = true).
      { unfold accessible. rewrite M. apply (exit_map _ _ _ Area). left. unfold at_slot. lia. }
      set (y := set_reg S64 (home_register r) (read_at S64 (bytes v) (at_slot s d)) v).
      assert (Step : flow_step rt (hs O) (save_restore_line (r,d)) v = Some (None,y,[])).
      { unfold flow_step. cbn [check_step save_restore_line ins].
        rewrite Decode. cbn [step]. now rewrite Addr,Open. }
      assert (B : get_reg S64 RBP y = stack s - 8) by (unfold y; destruct r; exact BP).
      destruct (Rest (fun i => hs (S i)) y B M) as (t & Run & Bt & Mt & Bytes & Finish).
      exists t. split; [cbn [callee_save_restores map forward]; now rewrite Step,record_empty|].
      split; [exact Bt|]. split; [exact Mt|]. split; [exact Bytes|].
      intros [Cells Regs]. apply Finish. split.
      * intros q k I. exact (Cells q k (or_intror I)).
      * intros q Q Miss. unfold y. destruct (hreg_eqb q r) eqn:Eq.
        -- assert (q = r) by (destruct q,r; discriminate || reflexivity). subst q.
           rewrite get_set_reg_same by reflexivity. rewrite (Cells r d (or_introl eq_refl)).
           unfold get_reg. apply wrap_wrap.
        -- rewrite get_set_reg_other by (destruct q,r; discriminate). apply Regs; [exact Q|].
           intros k [E|I]; [injection E as <-; destruct r; discriminate|exact (Miss k I)].
Qed.

(** The two stack reads use the original caller's words. Neither leave
    nor ret changes the mapping that justified reading the result. *)
Lemma leave rt hs pre rc s u v : Forall shared_line pre ->
  forward rt hs pre None u = Some (None,v,[]) -> get_reg S64 RBP v = stack s - 8 ->
  mapped v = mapped u -> exit_area rc s u ->
  (forall x, stack s - 8 <= x < stack s + 8 -> bytes v x = bytes u x) ->
  read_at S64 (bytes u) (stack s - 8) = get_reg S64 RBP s ->
  read_at S64 (bytes u) (stack s) = caller_pc s ->
  exists t events, run_from rt hs (pre ++ leave_ret) 0 None u = Some (Returned (caller_pc s),t,events) /\
    stack t = wrap S64 (stack s + 8) /\ get_reg S64 RBP t = get_reg S64 RBP s /\
    mapped t = mapped u /\ bytes t = bytes v /\
    (forall r, get_reg S64 (home_register r) t = get_reg S64 (home_register r) v).
Proof.
  intros Shared Run BP Map Area Keep Old Back. pose proof (exit_low _ _ _ Area).
  pose proof (exit_nonneg _ _ _ Area). pose proof (get_reg_range S64 RSP s) as Rsp.
  fold (stack s) in Rsp. destruct (forward_procedure rt hs _ None u None v 0 Shared Run) as (events & [_ Go] & _).
  assert (Rs : wrap S64 (stack s - 8 + 8) = stack s) by (rewrite wrap_small; lia).
  assert (Ac : forall q, q = stack s - 8 \/ q = stack s -> accessible S64 q v = true).
  { intros q Q. unfold accessible. rewrite Map. apply (exit_map _ _ _ Area). left. unfold at_slot. lia. }
  assert (Wd : forall q, q = stack s - 8 \/ q = stack s -> read_at S64 (bytes v) q = read_at S64 (bytes u) q).
  { intros q Q. apply read_at_agree. intros i I. change (0 <= i < 8) in I. apply Keep. lia. }
  unfold leave_ret. rewrite Go,(leave_and_return rt _ [] _ v),BP,Rs,(Ac _ (or_introl eq_refl)),(Ac _ (or_intror eq_refl)).
  cbn [andb prepend_trace]. rewrite (Wd _ (or_intror eq_refl)),Back.
  eexists _,_. split; [reflexivity|]. split.
  - unfold stack at 1. now rewrite get_set_reg_same by reflexivity.
  - split; [|split; [exact Map|split; [reflexivity|intros []; reflexivity]]]. rewrite !get_set_reg_other by discriminate.
    rewrite get_set_reg_same by reflexivity. rewrite (Wd _ (or_introl eq_refl)),Old. unfold get_reg. apply wrap_wrap.
Qed.

(** The only possible write after the status byte is the unlink.
    A frameless return preserves even the thread's top word. *)
Theorem finish rt hs rc from next ws s u t (W : Z -> Prop) :
  let code := SelectBufferStore.prefix rc ws in
  Forall shared_line code -> forward rt hs code None u = Some (None,t,[]) ->
  exit_area rc s u -> get_reg S64 RBP u = stack s - 8 ->
  read_at S64 (bytes u) (stack s - 8) = get_reg S64 RBP s ->
  read_at S64 (bytes u) (stack s) = caller_pc s ->
  apart rc s u W -> (forall x, W x -> stack s + 8 <= x) ->
  (forall x, ~ W x -> bytes t x = bytes u x) -> mapped t = mapped u ->
  get_reg S64 RBP t = get_reg S64 RBP u ->
  (forall r, get_reg S64 (home_register r) t = get_reg S64 (home_register r) u) ->
  exists y events, run_from rt hs (rpjump_lines rc from next (PReturnBuffer ws)) 0 None u =
    Some (Returned (caller_pc s),y,events) /\ stack y = wrap S64 (stack s + 8) /\
    get_reg S64 RBP y = get_reg S64 RBP s /\ mapped y = mapped u /\
    (forall x, (rc_framed rc = true -> off_top s x) -> bytes y x = bytes t x) /\
    (ResultArea.held_saves rc s u -> restores s y) /\
    top_link s y = (if rc_framed rc then top_link s s else top_link s t).
Proof.
  intros code Shared Run Area BP Old Back Apart Above Same Map Bp Homes.
  destruct (pop rt (advance hs code) rc s u t W Area BP Apart Above Same Map Bp)
    as (v & Pop & B & M & Mem & PopRegs & Top).
  destruct (reload rt rc s u _ Area (incl_refl _)) as [Lines Rest].
  destruct (Rest (advance (advance hs code) (rframe_pop rc)) v B M) as (z & Loads & Bz & Mz & Bytes & Restore).
  set (pre := code ++ rframe_pop rc ++ callee_save_restores (rc_saves rc)).
  assert (All : Forall shared_line pre).
  { unfold pre. apply Forall_app. split; [exact Shared|]. apply Forall_app. split; [|exact Lines].
    unfold rframe_pop,frame_pop,slot_load,with_slot. destruct (rc_framed rc), (slot (rc_cx rc) KThread);
      cbn [app todo]; repeat constructor; intros ? ? ?; reflexivity. }
  assert (Full : forward rt hs pre None u = Some (None,z,[])).
  { unfold pre. now rewrite forward_app,Run,record_empty,forward_app,Pop,record_empty. }
  assert (Keep : forall x, at_slot s (depth rc) <= x < stack s + 8 -> bytes v x = bytes u x).
  { intros x X. rewrite Mem.
    - apply Same. intro H. apply Above in H. lia.
    - intro. pose proof (exit_nonneg _ _ _ Area). pose proof (exit_apart _ _ _ Area).
      unfold off_top,at_slot in *. lia. }
  assert (Link : forall x, stack s - 8 <= x < stack s + 8 -> bytes z x = bytes u x).
  { intros x X. rewrite Bytes. apply Keep. pose proof (exit_nonneg _ _ _ Area). unfold at_slot. lia. }
  destruct (leave _ _ _ _ _ _ _ All Full Bz Mz Area Link Old Back) as (y & ev & Go & Sp & By & My & Y & Last).
  exists y,ev. split.
  - rewrite <- Go. f_equal. unfold pre,code,SelectBufferStore.prefix,SelectBufferStore.stores,SelectBufferStore.clear.
    cbn [rpjump_lines]. unfold rleave_ret. now rewrite <- !app_assoc.
  - split; [exact Sp|]. split; [exact By|]. split; [exact My|]. split; [now rewrite Y,Bytes|].
    split; [|unfold top_link at 1; rewrite Y,Bytes; exact Top].
    intros [Cells Regs] r R. rewrite Last. apply Restore; [|exact R]. split.
    + intros q d Hit. rewrite <- (Cells q d Hit). apply read_at_agree.
      intros i I. change (0 <= i < 8) in I. apply Keep. pose proof (exit_saves _ _ _ Area q d Hit). unfold at_slot. lia.
    + intros q Q Miss. rewrite PopRegs,Homes. now apply Regs.
Qed.
