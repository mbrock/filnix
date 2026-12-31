(** The caller needs its registers back after the call. The adapter
    uses RBX for the thread pointer, so it saves the caller's value
    on the stack and restores it when the body returns. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64AllocatedHome Amd64Flow Amd64ProcedureLoop Amd64File Located LocatedAllocation
  Amd64StaticUsesLines Gimso SelectRep SelectStack SelectCall SelectReturn SelectFragment
  SelectThunkExit SelectInline SelectAdapterFrame SelectAdapterExit SelectRelease.
From Backend Require SelectRuntime SelectTrace.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

From Backend Require Import SelectAdapterResume.
Section Resume.
Context (md : Syntax.module) (c : function_call).
Let outer := call_machine c.
Context (lf : lframe) (pd : pending) (cs : list (lframe * pending)) (entry u : machine)
  (links : list Z) (parent before : machine) (ls : list Z) (caller : rctx)
  (Chain : chain md outer ((lf,pd)::cs) entry u links)
  (drop : Z) (extra : bool) (Link : saved_link md outer cs parent before ls caller entry drop extra)
  (Frame : frame caller parent before)
  (Apart : stack outer + 8 <= tls entry \/ tls entry + 24 <= stack entry)
  (v : machine) (SP : stack v = wrap S64 (stack entry + 8))
  (Bytes : forall x, x < tls entry + 16 \/ tls entry + 24 <= x -> bytes v x = bytes u x).

Context (Floor : limit outer - stack_slack <= stack v)
  (Regs : forall r, In r callee_saved_hregs -> get_reg S64 (home_register r) v = get_reg S64 (home_register r) entry).

(** The stack loan covers the saved words even when the caller
    entered the private body through a packet. *)
Lemma adapter_saved_with : (forall p, backed c v -> limit outer - stack_slack <= p -> p <= stack outer -> accessible S64 p v = true) -> backed c v ->
  get_reg S64 RBX v = tls outer /\ (forall x, stack v+drop <= x <= stack v+drop+save_size extra+8 -> accessible S64 x v = true) /\
  extra_words extra before v (stack v+drop) /\
  read_at S64 (bytes v) (stack v+drop+save_size extra) = get_reg S64 RBX before /\
  read_at S64 (bytes v) (stack v+drop+save_size extra+8) = read_at S64 (bytes entry) (stack entry+drop+save_size extra+16).
Proof.
  intros Access Back. destruct (adapter_stack md c lf pd cs entry u links parent before ls caller Chain drop extra Link Frame Apart v SP Bytes) as (Start & Gap & High & Same). fold outer in High,Same.
  destruct Link as ((Tail & _) & RangeDrop & _ & BX & Saved & Extra).
  assert (0 <= save_size extra) by (destruct extra; cbn; lia).
  destruct (chain_bounds _ _ _ _ _ _ Tail) as (_ & _ & TLS).
  split; [exact (eq_trans (Regs HRbx ltac:(cbn; auto)) (eq_trans BX TLS))|].
  split; [intros; apply (Access _ Back); fold outer; lia|]. split.
  - destruct extra; [|exact I]. destruct Extra as [R13 R12].
    replace (stack v+drop) with (stack entry+drop+8) by lia.
    split; [rewrite <- R13|rewrite <- R12]; apply read_at_agree; intros i I; cbn in I; apply Same; cbn [save_size] in Gap; lia.
  - split.
    + rewrite <- Saved. replace (stack entry+drop+save_size extra+8) with (stack v+drop+save_size extra) by lia.
      apply read_at_agree. intros i I. cbn in I. apply Same. lia.
    + replace (stack entry+drop+save_size extra+16) with (stack v+drop+save_size extra+8) by lia.
      apply read_at_agree. intros i I. cbn in I. apply Same. lia.
Qed.

(** Restoring the saved registers recovers the caller’s homes. The
    result buffer cannot overlap any of its stack slots. *)
Lemma adapter_body_with pl r g h : inline_space c ->
  let sy := Abi.module_symbols md in let f := lf_fn lf in let pm := function_placement sy f in
  let t := restored c r (released drop g v) before extra h in
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some caller ->
  body pm caller parent (lf_store lf) before -> get_reg S64 RBP v = get_reg S64 RBP entry ->
  top_link entry v = top_link entry entry ->
  body pm caller parent (refresh (lf_store lf) t) t.
Proof.
  intros Space sy f pm t Plan Ctx Old BP Top. destruct (adapter_stack md c lf pd cs entry u links parent before ls caller Chain drop extra Link Frame Apart v SP Bytes) as (Start & Gap & High & Same). fold outer in High,Same.
  pose proof (proj1 Link) as Suspended.
  assert (Positive : 0 <= save_size extra) by (destruct extra; cbn; lia).
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (_ & _ & TLS).
  enough (chain md outer cs parent t ls /\ homes pm caller parent (refresh (lf_store lf) t) t /\ frame caller parent t)
    by (destruct H as (_ & Homes & State); constructor; assumption).
  refine (pop_frame md outer lf cs _ t parent ls pl caller before entry Suspended _ Plan Ctx Old _ _ _ _).
  - change (forall p, stack before <= p < stack outer + 8 -> bytes t p = bytes entry p).
    pose proof (proj1 (proj2 Link)) as RangeDrop.
    intros p Range. unfold t. rewrite restored_bytes; [rewrite released_bytes; apply Same; lia|].
    intro In. exact (proj2 (proj2 (Space) p In) ltac:(fold outer; lia)).
  - unfold t,restored,staged. destruct extra,(double_result r); change (get_reg S64 RBP (released drop g v) = get_reg S64 RBP entry); now rewrite released_reg by easy.
  - enough (top_link entry t = top_link entry entry) by (destruct extra; exact H).
    rewrite <- Top. apply read_at_agree.
    intros i I. cbn in I. unfold t. rewrite restored_bytes; [now rewrite released_bytes|]. unfold cc,cc_at. fold outer. lia.
  - intros reg CS. specialize (Regs reg CS).
    rewrite <- (released_reg drop g v S64 (home_register reg) ltac:(destruct reg; discriminate)) in Regs.
    unfold t,restored,staged. destruct extra,reg,(double_result r); try exact Regs; reflexivity.
  - replace (get_reg S64 RBP t) with (get_reg S64 RBP (released drop g v)) by (unfold t,restored,staged; destruct extra,(double_result r); reflexivity).
    rewrite released_reg by easy. rewrite BP.
    destruct Frame as (Base & Stack & _). destruct Suspended as (_ & _ & _ & _ & _ & _ & _ & Saved & _).
    assert (SameBP : get_reg S64 RBP entry = get_reg S64 RBP before) by (destruct extra; exact Saved).
    rewrite SameBP,Base. change (stack t = at_slot parent (depth caller)). rewrite <- Stack.
    pose proof (proj1 (proj2 Link)) as RangeDrop. pose proof (get_reg_range S64 RSP before) as Max.
    pose proof (get_reg_range S64 RSP v) as Min. fold (stack before) in Max. fold (stack v) in Min.
    unfold t,restored,stack at 1. rewrite get_set_reg_same by easy.
    rewrite released_stack,(wrap_small S64 (stack v + drop)),Gap by lia. apply wrap_small. exact Max.
Qed.
End Resume.
