(** A function object holds two entry addresses. A variadic call uses
    the second one. We check that pushing the return address leaves
    the saved arguments intact. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditRegisters Amd64File Located Gimso
  SelectRep SelectFile SelectFragment SelectStack SelectRuntime SelectImport SelectPacket SelectSpill
  SelectStubReload SelectStubPrefix SelectImportFrame SelectGenericSend SelectGenericSetup
  SelectSpanGuard SelectAdapterCall SelectThunkPacket SelectNamedGetter SelectReturn.
From Backend Require SelectTrace.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition sent c entry alloc R args xs addr mid := let s := call_machine c in
  stack mid + 32 + alloc = stack entry /\ caller_pc mid = addr /\ thunk_saves entry mid /\
  mapped mid = mapped entry /\ (forall p, ~ cc s p -> p < limit s - stack_slack \/ stack entry <= p -> bytes mid p = bytes entry p) /\
  get_reg S64 RBX mid = tls s /\ tls mid = tls s /\ get_reg S64 RDX mid = 8 * Z.of_nat (List.length args) /\
  packet_at c R mid 0 args xs.

Section Send.
Context (w : world) (md : Syntax.module) {rt code} (a : addresses rt code) (c : function_call) (lo : layout) (l : lconfig).
Let s := call_machine c.

Lemma pushed entry alloc R args xs addr v u n zs b :
  let sp := stack entry in let bottom := sp-24-alloc in let mid := push_address u addr in
  ready w md c -> 8 <= alloc -> 8 <= bottom -> limit s - stack_slack <= bottom-8 -> sp+8 <= stack s ->
  (List.length args <= 32)%nat -> wrap S64 addr = addr ->
  guarded w s entry bottom (lc_mem l) n zs v -> SelectGenericSetup.prepared s v u b args ->
  packet_at c R u 0 args xs -> sent c entry alloc R args xs addr mid.
Proof.
  intros sp bottom mid Ready Fit Low Floor Top Count Small (Saved & SP & Map & Bytes & BX & Reg & _) (Mu & TLS & _ & Size & Same & G) Packet.
  fold sp in Bytes. pose proof (initial_cc _ _ _ Ready) as Space.
  assert (SU : stack u = bottom) by (unfold stack; rewrite G by (simpl; auto); exact SP).
  assert (SM : stack mid = bottom-8) by (unfold mid; rewrite pushed_stack by lia; lia).
  assert (BP : get_reg S64 RBP mid = get_reg S64 RBP v) by (change (get_reg S64 RBP u = get_reg S64 RBP v); apply G; simpl; auto).
  assert (M : mapped mid = mapped entry) by exact (eq_trans Mu Map).
  assert (Addr : wrap S64 (stack u-8) = stack u-8) by (apply wrap_small; pose proof (get_reg_range S64 RSP u); fold (stack u) in *; lia).
  assert (Keep : forall p, p < bottom-8 \/ bottom <= p -> bytes mid p = bytes u p).
  { intros p Away. unfold mid,push_address. rewrite Addr. apply write_bytes_outside; cbn; lia. }
  assert (High : forall r, In r [R13;R14;R15] -> get_reg S64 r v = get_reg S64 r entry).
  { intros r Hr. apply Reg. destruct Hr as [<-|[<-|[<-|[]]]]; simpl; intuition discriminate. }
  split; [lia|]. split.
  - unfold caller_pc. rewrite SM. unfold mid,push_address. rewrite Addr,SU. cbn [bytes set_reg set_bytes]. now rewrite read_write_at_same.
  - split.
    + split.
      * eapply (saved_after entry v mid); [split; [exact Saved|split; [lia|exact High]]|exact BP|].
        intros p P. fold sp in P. split; [rewrite Keep,Same by (try lia; intro Hit; apply (proj2 (proj2 Space p Hit)); fold s; lia); reflexivity|now rewrite M,Map].
      * split; [lia|]. intros r Hr. rewrite <- High by assumption. rewrite <- G by (simpl in *; tauto).
        destruct Hr as [<-|[<-|[<-|[]]]]; reflexivity.
    + split; [exact M|]. split.
      * intros p Out Away. fold s in Away. rewrite Keep by lia. rewrite Same by exact Out. now apply Bytes.
      * split; [change (get_reg S64 RBX u = tls s); rewrite G by (simpl; auto); exact BX|].
        split; [exact TLS|]. split; [exact Size|]. eapply move_packet with (c:=c) (u:=u); [reflexivity| |lia|lia|exact Packet].
        intros p Hit. apply Keep. pose proof (proj2 (proj2 Space p Hit)) as Away. fold s in Away. lia.
Qed.

Definition lines args := setup args ++ [generic_line].

Theorem send_run {result : FileCall.exit_contract} ge pc entry alloc rc parent before e R args xs zs n g dst v :
  let name := impl_symbol 0 (name_text n) in let sp := stack entry in let bottom := sp-24-alloc in
  let last := (pc + List.length (lines args))%nat in
  honest w rt -> ready w md c -> variadic_link w md a n g -> variadic_site md n g ->
  label_pc code name = Some dst -> entry_label code name = true ->
  (dst < List.length code)%nat -> (last < List.length code)%nat ->
  guarded w s entry bottom (lc_mem l) n zs v -> backed c entry ->
  8 + 8*Z.of_nat (List.length zs) <= alloc <= stack_slack ->
  8 <= bottom -> limit s - stack_slack <= bottom-8 -> sp+8 <= stack s ->
  packed rc parent before e R args xs zs -> (List.length args <= 32)%nat ->
  trace a c lo l (setup args) v (fun u =>
    line_at a (word_at u (effective_address (mkAddress RSI 8) u)) = Some dst /\
    fragment result a c ge lo (fun d next mid => d = Some (Named name) /\ next = l /\ sent c entry alloc R args xs (address_of a last) mid)
      [generic_line] (pc + List.length (setup args))%nat l u).
Proof.
  intros name sp bottom last H Ready Links Site Label Used Bound Resume Guard Back Fit Low Floor Top Pack Count.
  pose proof Guard as (Saved & SP & M & Bytes & BX & Reg & Hist & (b & Pin & Obj) & Words).
  pose proof (proj1 Saved) as BP. fold sp in BP. assert (Map : backed c v) by (unfold backed; now rewrite M).
  assert (All : saved c v 0 0 zs).
  { intros i z N. specialize (Words i z N). assert (I : (i < List.length zs)%nat) by (apply nth_error_Some; congruence).
    unfold cell. rewrite Z.add_0_l. cbn zeta. repeat split; fold s; try lia. apply (SelectTrace.stack_word _ _ _ _ _ Ready Map); fold s; lia. }
  assert (Object : cell c v 0 (-1) b).
  { unfold cell. replace (get_reg S64 RBP v - 32 - 8 * -1) with (get_reg S64 RBP v - 24) by lia.
    cbn zeta. repeat split; fold s; try lia. apply (SelectTrace.stack_word _ _ _ _ _ Ready Map); fold s; lia. }
  rewrite <- (app_nil_r (setup args)) at 1. eapply trace_app.
  { exact (setup_run a c lo l (initial_cc _ _ _ Ready) _ _ _ _ _ _ _ _ v b Pack Count Map BX All Object). }
  intros u [Prep Packet]. pose proof Prep as (Mu & TLS & Base & Size & Same & G).
  assert (SU : stack u = bottom) by (unfold stack; rewrite G by (simpl; auto); exact SP).
  assert (History : represents_memory w u (lc_mem l)).
  { refine (proj1 (private_stable _ _ _ Ready v u _ Hist _)). intros p Away. split; [apply Same; tauto|now rewrite Mu]. }
  destruct Links as (b' & body & adapter & Pin' & [Max Read] & Address & _). rewrite Pin in Pin'. injection Pin' as <-.
  destruct (Read _ _ History) as (_ & _ & Access & Word).
  assert (End : S (pc + List.length (setup args)) = last) by (unfold last,lines; rewrite length_app; cbn [List.length]; lia).
  assert (Target : line_at a (word_at u (b+8)) = Some dst).
  { rewrite Word,(Address _ Label). exact (enters_at _ _ _ _ _ Label Bound Used). }
  split.
  { unfold effective_address. cbn [address_base address_displacement]. pose proof (get_reg_range S64 RSI u).
    rewrite Base,wrap_small by lia. exact Target. }
  eapply (enter_generic w a c ge lo result _ _ n name b dst u l H Pin Max Access Target Base Label);
    [lia|fold s; lia|fold s; lia|unfold accessible; rewrite Mu; apply (SelectTrace.stack_word _ _ _ _ _ Ready Map); fold s; lia|].
  rewrite End. split; [reflexivity|]. split; [reflexivity|]. eapply pushed; try eassumption; try lia.
  apply wrap_small. now apply address_word.
Qed.
End Send.
