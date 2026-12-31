(** A held lock alone cannot justify a release. The runtime must write
    the pending [[getter]] cache and preserve each word in the caller's
    frame. A cache inside that frame makes the two promises conflict. *)
From Stdlib Require Import List String ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Machine Amd64Flow Amd64File Amd64GetterCold
  SelectTerms SelectRep SelectRuntime SelectCrossEdge FunctionImage ImageViews DirectGrants End.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Theorem pending_in_frame w rt v c :
  honest w rt -> valid_call w end_name v ->
  active (lock_state w (bytes v) (reg64_at v RDI)) = [c] ->
  reg64_at v RSP <= address c -> address c + 8 <= reg64_at v RBP + 16 -> False.
Proof.
  intros H Valid Act Lo Hi.
  destruct (end_returns _ _ H v Valid) as [t Call].
  destruct (end_ok _ _ H v t Valid Call) as [[Conv _] [Trans _]].
  unfold transition, ended in Trans.
  destruct Trans as ((_ & Sub & _ & All) & _ & c0 & rest & Eq & Fin).
  rewrite Act in Eq. injection Eq as <- <-. destruct Fin as [_ Pub].
  assert (Mem : In c (pending (lock_state w (bytes v) (reg64_at v RDI)))) by (apply Sub; rewrite Act; now left).
  rewrite Forall_forall in All, Pub.
  destruct (All c Mem) as [(_ & _ & Zero & _) NZ].
  destruct (Pub c Mem) as (_ & _ & Full & _).
  destruct (stack_kept _ _ _ _ Conv (address c)) as [Same _].
  { split; [lia|]. split; [lia|exact I]. }
  congruence.
Qed.
Section Guard.
Context {count : nat}.
Variable files : Fin.t count -> file.
Variable V : @views count.
Variable first : function_call.
Variable locate : Z -> option (Fin.t count * nat).
Variable relocate : Fin.t count -> string -> option Z.

(** This weaker input test ignores the stack bounds and cache addresses. *)
Definition lock_only := forall i c n v m, let w := at_file V i in let s := call_machine c in
  local_call (code (files i)) (ins0 "call" [plt n]) = None ->
  foreign files locate relocate i (ins0 "call" [plt n]) v = None ->
  In n (names (files i) w) -> frame first s -> In (IFunc (call_function c)) (program (files i)) ->
  represents_memory w v m -> (site s n v \/ data_getter_site w c n v) ->
  coherent v (lock_state w (bytes v) (tls s)) ->
  (n = end_name -> active (lock_state w (bytes v) (reg64_at v RDI)) <> []) ->
  valid_call w n v /\ borrows w c n v.

(** The scan can choose a frame pointer as high as the cache itself.
    Selection instead bounds the frame by the caller's entry stack. *)
Theorem high_cache i u m g :
  let A := files i in let w := at_file V i in let s := call_machine first in
  In finish (code A) -> local_call (code A) finish = None ->
  (forall v, foreign files locate relocate i finish v = None) ->
  limit s <= stack s + 24 -> ready w (program A) first -> honest w (rt A) ->
  represents_memory w u m -> coherent u (lock_state w (bytes u) (tls s)) ->
  active (lock_state w (bytes u) (tls s)) = [g] ->
  stack s - 8 <= address g < size_modulus S64 ->
  ~ lock_only.
Proof.
  intros A w s Hit Local Stay Room Ready Honest Hist Coh Act High Law.
  destruct (initial_call _ _ _ Ready) as [[Member (spec & a & _ & _ & _ & Eq & (Check & _) & _)] _].
  assert (Align : stack s mod 16 = 8) by (unfold s; rewrite Eq; exact (FileCall.entry_aligned Check)).
  pose proof (get_reg_range S64 RSP s) as Range. change (0 <= stack s < size_modulus S64) in Range.
  pose proof (get_reg_range S64 RDI s) as Thread. change (0 <= tls s < size_modulus S64) in Thread.
  pose proof (Z.div_mod (stack s) 16 ltac:(lia)) as Div.
  set (v := set_reg S64 RBP (address g) (set_reg S64 RDI (tls s) (set_reg S64 RSP (stack s - 8) u))).
  assert (Sp : stack v = stack s - 8).
  { unfold v,stack. rewrite !get_set_reg_other by discriminate. rewrite get_set_reg_same by easy. apply wrap_small. fold (stack s). lia. }
  assert (Id : reg64_at v RDI = tls s).
  { unfold reg64_at,v. rewrite get_set_reg_other by discriminate. rewrite get_set_reg_same by easy. apply wrap_small. lia. }
  assert (Bp : reg64_at v RBP = address g).
  { unfold reg64_at,v. rewrite get_set_reg_same by easy. apply wrap_small. lia. }
  assert (Input : site s end_name v).
  { split; [change (limit s - 32 <= stack v <= stack s); lia|].
    split; [rewrite Sp; symmetry; apply Z.mod_unique with (q:=stack s / 16); [left|]; lia|]. split; [now left|]. right. right. right. now left. }
  assert (Private : private_change s u v) by (intros x _; split; reflexivity).
  destruct (private_stable _ _ _ Ready u v _ Hist Private) as [Hist' Lock].
  fold s in Lock.
  assert (Coh' : coherent v (lock_state w (bytes v) (tls s))).
  { rewrite Lock. destruct Coh as (N & Sub & Empty & All). split; [exact N|]. split; [exact Sub|]. split; [exact Empty|].
    eapply Forall_impl; [|exact All]. intros c [Pair NZ]. split; [exact Pair|exact NZ]. }
  assert (Guard : end_name = end_name -> active (lock_state w (bytes v) (reg64_at v RDI)) <> []).
  { intros _. rewrite Id,Lock,Act. discriminate. }
  destruct (Law i first end_name v _ Local (Stay v) (scanned A w Hit) (or_introl eq_refl) Member Hist' (or_introl Input) Coh' Guard) as [Valid _].
  apply (pending_in_frame w (rt A) v g Honest Valid).
  - rewrite Id,Lock. exact Act.
  - change (stack v <= address g). lia.
  - rewrite Bp. lia.
Qed.
End Guard.
