(** The private frame holds the saved arguments, but the public adapter
    supplies the writable thread buffer. We follow the copies up to
    the call and describe the packet that the callee will see. *)
From Backend Require BufferedBase BufferedPins BufferedScan FixedSender BufferedOrigin SelectRetained.
From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics Machine Steps Dominance.
From Backend Require Import LocatedAllocation.
From Backend Require Import Asm Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditRegisters Amd64File Located Gimso
  SelectRep SelectFile SelectFragment SelectStack SelectRuntime SelectImport SelectPacket SelectSpill
  SelectStubReload SelectStubPrefix SelectImportFrame SelectGenericSend SelectGenericSetup
  SelectSpanGuard SelectAdapterCall SelectThunkPacket SelectNamedGetter SelectReturn.
From Backend Require Import SelectNamedSend.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section Send.
Context (public : function_call).
Context (w : world) (md : Syntax.module) {rt code} (a : addresses rt code) (c : function_call) (lo : layout) (l : lconfig).
Let s := call_machine c.
Theorem packet_trace pc entry alloc rc parent before e R args xs zs n base v (accept : machine -> Prop) :
  let sp := stack entry in let bottom := sp-24-alloc in
  let last := (pc + List.length (SelectNamedSend.lines args))%nat in
  BufferedBase.setup w md public c -> function_lower w n = Some base -> (last < List.length code)%nat ->
  guarded w s entry bottom (lc_mem l) n zs v -> FixedSender.backed public entry ->
  8 + 8*Z.of_nat (List.length zs) <= alloc <= stack_slack ->
  8 <= bottom -> limit s - stack_slack <= bottom-8 -> sp+8 <= stack s ->
  packed rc parent before e R args xs zs -> (List.length args <= 32)%nat ->
  (forall u, let mid := push_address u (address_of a last) in
    stack u = bottom -> represents_memory w u (lc_mem l) -> get_reg S64 RSI u = base ->
    get_reg S64 RDX u = 8 * Z.of_nat (List.length args) -> tls u = tls s ->
    sent c entry alloc R args xs (address_of a last) mid -> accept u) ->
  trace a c lo l (SelectThunkPacket.setup args) v accept.
Proof.
  intros sp bottom last Ready Row Resume Guard PublicMap Fit Low Floor Top Pack Count Reply.
  pose proof Guard as (Saved & SP & M & Bytes & BX & Reg & Hist & (b & Pin & Obj) & Words).
  pose proof (proj1 Saved) as BP. fold sp in BP.
  pose proof (BufferedBase.public _ _ _ _ Ready) as G0.
  pose proof (BufferedBase.preserve _ _ _ G0) as Pres.
  pose proof (BufferedBase.private_root _ _ _ _ Ready) as Pair.
  pose proof (proj1 Pair) as Below.
  destruct Pair as (_ & _ & T & Lim & _).
  assert (Space : inline_space c).
  { destruct (proj1 (proj2 (proj2 (proj2 (proj2 (BufferedBase.limits _ _ _ G0)))))) as [Limit Pages].
    unfold inline_space,cc. rewrite T,Lim. split; [exact Limit|]. intros i X.
    destruct (Pages i X) as [Page Apart]. split; [|lia].
    rewrite (BufferedBase.loan _ _ _ _ Ready i ltac:(unfold BufferedOrigin.lent; rewrite (proj1 (BufferedBase.public _ _ _ _ Ready)); right; now right)). exact Page. }
  assert (Pub : FixedSender.backed public v) by (unfold FixedSender.backed; now rewrite M).
  pose proof (BufferedPins.backing _ _ _ _ Ready _ Pub) as Map.
  assert (AccessStack : forall p, limit s - stack_slack <= p -> p <= stack s -> accessible S64 p v = true).
  { intros p P Q. apply (BufferedScan.stack_word _ _ _ _ _ G0 Pub); unfold s in *;lia. }
  assert (All : saved c v 0 0 zs).
  { intros i z N. specialize (Words i z N). assert (I : (i < List.length zs)%nat) by (apply nth_error_Some; congruence).
    unfold cell. rewrite Z.add_0_l. cbn zeta. repeat split; fold s; try lia. apply (AccessStack _); fold s; lia. }
  assert (Object : cell c v 0 (-1) b).
  { unfold cell. replace (get_reg S64 RBP v - 32 - 8 * -1) with (get_reg S64 RBP v - 24) by lia.
    cbn zeta. repeat split; fold s; try lia. apply (AccessStack _); fold s; lia. }
  rewrite <- (app_nil_r (setup args)) at 1. eapply trace_app.
  { exact (setup_run a c lo l Space _ _ _ _ _ _ _ _ v b Pack Count Map BX All Object). }
  intros u [Prep Packet]. pose proof Prep as (Mu & TLS & Base & Size & Same & G).
  assert (SU : stack u = bottom) by (unfold stack; rewrite G by (simpl; auto); exact SP).
  assert (History : represents_memory w u (lc_mem l)).
  { refine (proj1 (SelectRetained.entry_stable _ _ _ Pres v u _ Hist _)). intros p Away. split; [apply Same; unfold cc,s;rewrite T;tauto|now rewrite Mu]. }
  assert (Sent : sent c entry alloc R args xs (address_of a last) (push_address u (address_of a last))).
  { eapply SelectNamedSend.pushed; try eassumption; try lia. apply wrap_small. now apply address_word. }
  rewrite Row in Pin. injection Pin as <-. exact (Reply u SU History Base Size TLS Sent).
Qed. End Send.
