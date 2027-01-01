(** A [[poll]] can overwrite the word just above the frame link.
    We check that the function keeps its saved registers and its
    temporaries away from that word. The collector can then use it
    to record where the function stopped. *)

From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64AuditWorld Located LocatedAllocation Gimso SelectRep SelectStack SelectRuntime SelectRuntimePoll SelectReturn.
From Backend Require SelectTrace.
Import ListNotations.
Local Open Scope Z_scope.

Definition clear rc d := (d + 16 <=? cx_base (rc_cx rc)) || (cx_base (rc_cx rc) <=? d).
Definition clear_home rc h := match h with HSlot d => clear rc d | _ => true end.

Definition clear_saves rc :=
  forallb (fun rd => clear rc (snd rd)) (rc_saves rc) &&
  match slot (rc_cx rc) KRetbuf with Some d => clear rc d | None => true end.

Definition check pm rc :=
  let base := cx_base (rc_cx rc) in
  rc_framed rc && (16 <=? base) && (depth rc mod 16 =? 0) && fits_signed S32 (eight - base) &&
  match slot (rc_cx rc) KThread with
  | Some d => fits_signed S32 (-d) && clear rc d
  | None => false end &&
  clear_saves rc &&
  forallb (fun nk => let '(n,k) := nk in clear_home rc (pm_home pm n) &&
    match k with P => clear_home rc (pm_lower pm n) | _ => true end) (pm_temps pm).

Lemma clear_slots pm rc n k d : check pm rc = true -> In (n,k) (pm_temps pm) ->
  occupies pm n k (HSlot d) -> clear rc d = true.
Proof.
  unfold check. intros Test Member Occ. apply andb_true_iff in Test as [_ Test].
  apply forallb_forall with (x:=(n,k)) in Test; [|assumption].
  apply andb_true_iff in Test as [Primary Lower]. destruct Occ as [Eq|[-> Eq]];
    rewrite <- Eq in *; assumption.
Qed.

Theorem protects pm rc s st v : check pm rc = true -> exit_area rc s v ->
  body pm rc s st v -> tls v = tls s -> protected pm rc s v.
Proof.
  intros Test Area [Homes Frame] Thread. pose proof Test as Check. unfold check in Test.
  rewrite !andb_true_iff,Z.leb_le in Test. destruct Test as [[[[[[Framed Base] Align] Fits] Slot] Saves] _].
  destruct (exit_link _ _ _ Area Framed) as [Range [d [At Bounds]]]. rewrite At in Slot.
  apply andb_true_iff in Slot as [_ Spare].
  unfold clear_saves in Saves. apply andb_true_iff in Saves as [Saves BufferSlot].
  assert (Top : top v = frame_link rc s).
  { change (top_link v v = frame_link rc s). unfold top_link. rewrite Thread. fold (top_link s v).
    now rewrite (frame_top _ _ _ Frame),Framed. }
  destruct Frame as (BP & SP & _). change (reg64_at v RBP = stack s - 8) in BP.
  change (reg64_at v RSP = at_slot s (depth rc)) in SP.
  split; [exact Thread|]. rewrite Top.
  assert (Safe : forall off, -8 <= off <= depth rc -> clear rc off = true ->
    stack_word v 0 (Some (frame_link rc s + 8)) (at_slot s off)).
  { intros off Offset Sep. unfold clear in Sep. rewrite orb_true_iff,!Z.leb_le in Sep.
    unfold stack_word. rewrite BP,SP. unfold frame_link,at_slot. lia. }
  split.
  - intros a x Saved. unfold saved in Saved. rewrite At,Framed in Saved.
    destruct Saved as [[-> _]|[[-> _]|[(q & Eq & -> & _)|[(r & q & Member & -> & _)|[(q & Eq & Bound & -> & _)|[[-> _]|[-> _]]]]]]].
    + right. replace (stack s) with (at_slot s (-8)) by (unfold at_slot; lia).
      apply Safe; [lia|unfold clear; rewrite orb_true_iff,!Z.leb_le; lia].
    + right. replace (stack s - 8) with (at_slot s 0) by (unfold at_slot; lia).
      apply Safe; [lia|unfold clear; rewrite orb_true_iff,!Z.leb_le; lia].
    + injection Eq as <-. right. apply Safe; auto; lia.
    + right. apply Safe; [pose proof (exit_saves _ _ _ Area _ _ Member); lia|].
      now apply forallb_forall with (x:=(r,q)) in Saves.
    + right. apply Safe; [lia|now rewrite Eq in BufferSlot].
    + right. apply Safe; [lia|unfold clear; rewrite orb_true_iff,!Z.leb_le; lia].
    + now left.
  - intros n k off Member Occ. apply Safe.
    + destruct (Homes _ _ _ Member Occ) as (_ & Bound & _). lia.
    + eapply clear_slots; eassumption.
Qed.

(** The thread pointer may no longer be in a register. Before it
    tests the flags, the processor reloads the pointer that the
    function saved when it started. *)
Lemma flags w md c pm rc s st u m :
  let outer := call_machine c in let thread := tls outer in
  ready w md c -> backed c u -> check pm rc = true -> exit_area rc s u ->
  body pm rc s st u -> stack s <= stack outer -> limit s = limit outer -> tls s = thread ->
  exists d, let a := effective_address (mkAddress RBP (-d)) u in
    slot (rc_cx rc) KThread = Some d /\ fits_signed S32 (-d) = true /\
    fits_signed S32 (eight - cx_base (rc_cx rc)) = true /\
    FileCall.owned c m u a 8 Read /\ accessible S64 a u = true /\ word_at u a = thread /\
    thread + thread_state < size_modulus S64 /\ accessible S8 (thread + thread_state) u = true.
Proof.
  intros outer thread Ready Map Test Area [_ [BP [_ [_ [_ Saved]]]]] High Limit Thread.
  unfold check in Test. rewrite !andb_true_iff in Test. destruct Test as [[[[[[Framed _] _] Fits] Slot] _] _].
  destruct (exit_link _ _ _ Area Framed) as [_ [d [At Bound]]]. rewrite At in Slot.
  apply andb_true_iff in Slot as [Disp _]. exists d. cbn zeta.
  assert (Addr : effective_address (mkAddress RBP (-d)) u = at_slot s d).
  { unfold effective_address. cbn [address_base address_displacement]. pose proof (get_reg_range S64 RBP u).
    pose proof (exit_low _ _ _ Area). rewrite BP,wrap_small; unfold at_slot in *; lia. }
  rewrite Addr. split; [exact At|]. split; [exact Disp|]. split; [exact Fits|].
  pose proof (exit_limit _ _ _ Area) as Low. rewrite Limit in Low. fold outer in Low.
  split; [left; fold outer; unfold stack_slack; unfold at_slot in *; intuition lia|].
  split; [apply (exit_map _ _ _ Area); left; unfold at_slot; lia|].
  split; [apply Saved; right; right; left; exists d; auto|].
  split; [pose proof (exit_thread _ _ _ Area); unfold thread_state; lia|].
  apply all_mapped_spec. intros i I. change (0 <= i < 1) in I. unfold thread_state.
  rewrite Map by (right; fold outer thread; lia).
  destruct (initial_call _ _ _ Ready) as [[_ (spec & env & _ & _ & _ & Init & (_ & _ & _ & _ & _ & Pages) & _)] _].
  unfold thread,outer. rewrite Init. apply Pages. right. change (tls (initial env) <= tls (initial env)+8+i < tls (initial env)+24). lia.
Qed.

(** Both entry conventions keep the thread header outside the stack.
    The collector reads its [[origin]] within the common stack loan. *)
Theorem slow_frame_by outer pm rc s st v :
  let p := top v + 8 in
  (tls outer + 24 <= limit outer - stack_slack \/ stack outer + 8 <= tls outer) ->
  (forall q, limit outer - stack_slack <= q -> q <= stack outer -> accessible S64 q outer = true) ->
  check pm rc = true -> exit_area rc s v -> body pm rc s st v ->
  stack s <= stack outer -> limit s = limit outer -> tls s = tls outer -> stack s mod 16 = 8 -> tls v = tls s ->
  limit outer <= stack v <= stack s /\ stack v mod 16 = 0 /\ protected pm rc s v /\
  top v <> 0 /\ effective_address (mkAddress RBP (eight - cx_base (rc_cx rc))) v = p /\
  stack v <= p /\ p + 8 <= stack s /\ (stack outer + 8 <= tls outer \/ tls outer + 24 <= stack v) /\
  accessible S64 p outer = true.
Proof.
  intros p Apart Read Test Area Body High Limit TLS Align Thread.
  pose proof (protects _ _ _ _ _ Test Area Body Thread) as Protect.
  unfold check in Test. rewrite !andb_true_iff,Z.leb_le,Z.eqb_eq in Test.
  destruct Test as [[[[[[Framed Base] Depth] _] _] _] _].
  destruct (exit_link _ _ _ Area Framed) as [Range _]. pose proof (exit_limit _ _ _ Area) as Low.
  pose proof (exit_low _ _ _ Area) as Room. destruct Body as [_ Frame].
  assert (Top : top v = frame_link rc s).
  { change (top_link v v = frame_link rc s). unfold top_link. rewrite Thread. fold (top_link s v).
    now rewrite (frame_top _ _ _ Frame),Framed. }
  destruct Frame as [BP [SP _]]. unfold p. rewrite Top. unfold frame_link.
  unfold at_slot in *. split; [lia|]. split.
  - rewrite SP,Zminus_mod,(Zminus_mod (stack s) 8 16),Align,Depth. reflexivity.
  - split; [exact Protect|]. split; [lia|]. split.
    + unfold effective_address. cbn [address_base address_displacement]. pose proof (get_reg_range S64 RBP v).
      unfold eight. rewrite BP,wrap_small; lia.
    + split; [lia|]. split; [lia|]. split.
      * unfold stack_slack in Apart. lia.
      * apply Read; unfold stack_slack; lia.
Qed.

Theorem slow_frame w md c pm rc s st v :
  let outer := call_machine c in let p := top v + 8 in
  ready w md c -> check pm rc = true -> exit_area rc s v -> body pm rc s st v ->
  stack s <= stack outer -> limit s = limit outer -> tls s = tls outer -> stack s mod 16 = 8 -> tls v = tls s ->
  limit outer <= stack v <= stack s /\ stack v mod 16 = 0 /\ protected pm rc s v /\
  top v <> 0 /\ effective_address (mkAddress RBP (eight - cx_base (rc_cx rc))) v = p /\
  stack v <= p /\ p + 8 <= stack s /\ (stack outer + 8 <= tls outer \/ tls outer + 24 <= stack v) /\
  accessible S64 p outer = true.
Proof.
  intros outer p Ready. apply slow_frame_by.
  - destruct (initial_call _ _ _ Ready) as [[_ (spec & env & _ & _ & _ & Init & (_ & _ & _ & _ & [Apart _]) & _)] _].
    unfold outer. rewrite Init. exact Apart.
  - intros q. apply (SelectTrace.stack_word w md c); [exact Ready|intros x _; reflexivity].
Qed.
