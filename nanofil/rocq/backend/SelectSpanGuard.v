(** The first three branches of a [[span_test]] reject a null lower,
    an address below the object or an empty interval. Only the last
    comparison reads the header. It uses the same permission as a
    [[check]] on the object. *)

From Stdlib Require Import List String Bool ZArith Lia Relations.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout EmitInst Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AuditDecodeProof
  Amd64AuditEffect Amd64File Amd64Checks Located Gimso SelectRep SelectFile SelectFragment
  SelectALU SelectSpill SelectSpanBounds SelectSpanEnd SelectFootprint SelectRetained SelectScalar.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition span_tests zero low high :=
  [ins "test" "q" [reg "rcx";reg "rcx"];ins0 "jz" [sym zero]] ++
  span_end low "rdx" ++ [ins "cmp" "q" [reg "rcx";reg "rdx"];ins0 "jb" [sym zero]] ++
  span_end high "rax" ++ [ins "cmp" "q" [reg "rdx";reg "rax"];ins0 "jbe" [sym zero];
    ins "cmp" "q" [mem (-16) "rcx";reg "rax"];ins0 "ja" [sym zero]].

Section Tests.
Context {rt code} (a : addresses rt code) (c : function_call) (ge : genv) (lo : layout) (l : lconfig)
  (zero : string) (dst : nat) (Label : label_pc code zero = Some dst).

Lemma prefix_trace {result : FileCall.exit_contract} post lines tail pc u mid : trace a c lo l lines u mid ->
  (forall v, mid v -> fragment result a c ge lo post tail (pc + List.length lines)%nat l v) ->
  fragment result a c ge lo post (lines ++ tail) pc l u.
Proof.
  revert pc u. induction lines as [|[| |op suf args|] rest IH]; intros pc u Run Next; try contradiction.
  - rewrite Nat.add_0_r in Next. now apply Next.
  - destruct Run as [Safe Step]. split; [exact Safe|]. intro h.
    destruct (Step h pc) as (v & Eq & More). rewrite Eq. exists l. split; [apply rt_refl|].
    left. split; [reflexivity|]. apply IH; [exact More|]. rewrite Nat.add_succ_l, <- Nat.add_succ_r. exact Next.
Qed.

Lemma branch_test {result : FileCall.exit_contract} post tail pc u op args jump cc effect :
  permitted FileCall.owned a lo c l u (ins op "q" args) ->
  (forall h, file_step a h pc (ins op "q" args) u = Some (Go (S pc),set_flags h effect u)) ->
  file_decode code (ins0 jump [sym zero]) = Some (Basic (Jump (Some cc) zero)) ->
  (forall h v, file_step a h (S pc) (ins0 jump [sym zero]) v =
    option_map (fun j => (Go j,v)) (resume_pc code (S (S pc))
      (if condition_holds cc (flags v) then Some zero else None))) ->
  (forall h, let v := set_flags h effect u in
    if condition_holds cc (flags v) then post (Some (Named zero)) l v
    else fragment result a c ge lo post tail (S (S pc)) l v) ->
  fragment result a c ge lo post (ins op "q" args :: ins0 jump [sym zero] :: tail) pc l u.
Proof.
  intros Safe Step Decode Branch End. split; [exact Safe|]. intro h. rewrite Step.
  exists l. split; [apply rt_refl|]. left. split; [reflexivity|]. split.
  - eexists. split; [exact Decode|]. intros p n r E. rewrite file_attempted_basic in E. discriminate.
  - intro h'. rewrite Branch. specialize (End h). cbn zeta in End.
    destruct (condition_holds _ _) eqn:E.
    + unfold resume_pc. rewrite Label. exists l. split; [apply rt_refl|]. right. exists (Named zero). split; assumption.
    + exists l. split; [apply rt_refl|]. left. auto.
Qed.

Definition decision u bit target next v := next = l /\ unchanged u v RAX /\
  ((target = Some (Named zero) /\ bit = 0) \/ (target = None /\ bit = 1)).

Lemma span_guard {result : FileCall.exit_contract} w md K ro arrays pc u s x lw cap low high :
  retained_on w md c l u K ro arrays -> lower_on K (lc_mem l) ro u lw cap ->
  linked_lower rt ro lw cap -> guard_operand lo l lw cap ->
  unchanged u s RAX -> get_reg S64 RAX s = x -> get_reg S64 RCX s = lw ->
  fragment result a c ge lo (decision u (probe u lw x low high)) (span_tests zero low high) pc l s.
Proof.
  intros Heap Root Link Current Keep A C. pose proof (retained_heap _ _ _ _ _ _ _ _ Heap) as H.
  unfold span_tests,probe,span_bit. cbn [app].
  eapply branch_test with (cc:=CondE) (effect:=binary_flags BTest S64 (get_reg S64 RCX s) (get_reg S64 RCX s));
    [|reflexivity|reflexivity|reflexivity|].
  { exists (Basic (Ordinary (IBinary BTest S64 (SReg RCX) RCX))). split; [reflexivity|].
    intros p n r E. rewrite file_attempted_basic in E. discriminate. }
  intro h. cbn zeta. set (s1 := set_flags h _ s).
  assert (Z : condition_holds CondE (flags s1) = (lw =? 0)).
  { change ((Z.land (get_reg S64 RCX s) (get_reg S64 RCX s) =? 0) = (lw =? 0)). now rewrite Z.land_diag,C. }
  rewrite Z. destruct (lw =? 0) eqn:NZ.
  { split; [reflexivity|]. split; [exact Keep|now left]. }
  apply Z.eqb_neq in NZ.
  eapply prefix_trace; [exact (endpoint a c lo l s1 low false)|].
  intros t [[B [M R]] [C1 [A1 D]]]. cbn zeta in D,A1. change (get_reg S64 RAX s1 = x) in A. rewrite A in D,A1.
  assert (Kt : unchanged u t RAX).
  { destruct Keep as [B0 [M0 R0]]. split; [exact (eq_trans B B0)|]. split; [exact (eq_trans M M0)|].
    intros r Obs Ne. exact (eq_trans (R r Obs Ne) (R0 r Obs Ne)). }
  eapply branch_test with (cc:=CondB) (effect:=binary_flags BCmp S64 (get_reg S64 RDX t) (get_reg S64 RCX t));
    [|reflexivity|reflexivity|reflexivity|].
  { exists (Basic (Ordinary (IBinary BCmp S64 (SReg RCX) RDX))). split; [reflexivity|].
    intros p n r E. rewrite file_attempted_basic in E. discriminate. }
  intro h1. cbn zeta. set (t1 := set_flags h1 _ t).
  assert (Below : condition_holds CondB (flags t1) = negb (lw <=? raw_address x low)).
  { change ((get_reg S64 RDX t <? get_reg S64 RCX t) = negb (lw <=? raw_address x low)). rewrite D,C1. change (get_reg S64 RCX s1) with (get_reg S64 RCX s).
    now rewrite C,Z.leb_antisym,negb_involutive. }
  rewrite Below. destruct (lw <=? _) eqn:Lo; [|split; [reflexivity|split; [exact Kt|now left]]].
  eapply prefix_trace; [exact (endpoint a c lo l t1 high true)|].
  intros v [[B' [M' R']] [C2 [D2 A2]]]. cbn zeta in A2,D2.
  change (get_reg S64 RAX t1) with (get_reg S64 RAX t) in A2. rewrite A1 in A2.
  change (get_reg S64 RDX t1) with (get_reg S64 RDX t) in D2. rewrite D in D2.
  assert (Kv : unchanged u v RAX).
  { destruct Kt as [B0 [M0 R0]]. split; [exact (eq_trans B' B0)|]. split; [exact (eq_trans M' M0)|].
    intros r Obs Ne. exact (eq_trans (R' r Obs Ne) (R0 r Obs Ne)). }
  eapply branch_test with (cc:=CondBE) (effect:=binary_flags BCmp S64 (get_reg S64 RAX v) (get_reg S64 RDX v));
    [|reflexivity|reflexivity|reflexivity|].
  { exists (Basic (Ordinary (IBinary BCmp S64 (SReg RDX) RAX))). split; [reflexivity|].
    intros p n r E. rewrite file_attempted_basic in E. discriminate. }
  intro h2. cbn zeta. set (v1 := set_flags h2 _ v).
  assert (Order : condition_holds CondBE (flags v1) = negb (raw_address x low <? raw_address x high)).
  { rewrite <- Z.leb_antisym, <- D2, <- A2.
    pose proof (f_equal negb (unsigned_above _ _ (get_reg_range S64 RAX v) (get_reg_range S64 RDX v))) as E.
    now rewrite !negb_involutive in E. }
  rewrite Order. destruct (raw_address x low <? _) eqn:Hi; [|split; [reflexivity|split; [exact Kv|now left]]].
  pose proof (proj1 (probe_agrees _ _ _ _ _ _ _ x low high H Root) NZ) as Map.
  assert (Addr : effective_address (mkAddress RCX (-16)) v1 = lw-16).
  { unfold effective_address. cbn [address_base address_displacement].
    change (get_reg S64 RCX v1) with (get_reg S64 RCX v). rewrite C2.
    change (get_reg S64 RCX t1) with (get_reg S64 RCX t). rewrite C1.
    change (get_reg S64 RCX s1) with (get_reg S64 RCX s). rewrite C.
    destruct (lower_range_on _ _ _ _ _ _ _ H Root) as [[Bad _]|[Range _]]; [contradiction|].
    rewrite wrap_small; [ring|change (0 <= lw + -16 < 2^64); lia]. }
  set (last := read_at S64 (bytes u) (lw-16)).
  eapply branch_test with (cc:=CondA) (effect:=binary_flags BCmp S64 (get_reg S64 RAX v1) last);
    [| |reflexivity|reflexivity|].
  - exists (Basic (CompareMemory (RegisterLeft S64 RAX) (mkAddress RCX (-16)))). split; [reflexivity|].
    intros p n r E. rewrite file_attempted_basic in E. cbn [attempted touches] in E. rewrite Addr in E.
    injection E as <- <- <-. destruct (lower_kind _ _ _ _ _ _ Root) as [Data|[(f & Eq & _)|[(Eq & _)|(k & i & Eq & Lower & _)]]].
    + destruct (header_owned _ _ _ _ _ _ _ _ _ _ _ v1 (lw-16) 8 Heap Root Link Data NZ
        (proj1 Kv) (proj1 (proj2 Kv)) ltac:(lia) ltac:(lia) ltac:(lia)); [now left|right; left; right; now left].
    + right. left. right. right. right. split; [reflexivity|]. split; [reflexivity|].
      exists f,(lw-16)%Z. split; [exact (proj2 Link f Eq)|now left].
    + subst cap. destruct (opaque_read rt lo l lw (lw-16) 8 Current ltac:(auto)) as [Named|Operand].
      * right. left. right. right. now right.
      * right. right. split; [reflexivity|]. split; [reflexivity|]. right. right. now right.
    + destruct (checked_read rt lo l lw cap (lw-16) 8 Current ltac:(now exists k,i) ltac:(auto)) as [Named|Operand].
      * right. left. right. right. now right.
      * right. right. split; [reflexivity|]. split; [reflexivity|]. right. right. now right.
  - intro h3. unfold file_step. cbn [local_call extra_decode helper_form is_ret].
    assert (Decode : audit_decode (ins "cmp" "q" [mem (-16) "rcx";reg "rax"]) =
      Some (CompareMemory (RegisterLeft S64 RAX) (mkAddress RCX (-16)))) by reflexivity.
    rewrite (audit_decode_sound rt h3 _ _ _ Decode). cbn [audit_step compare_size compare_flags]. rewrite Addr.
    assert (Bytes : bytes v1 = bytes u) by exact (proj1 Kv).
    assert (Maps : mapped v1 = mapped u) by exact (proj1 (proj2 Kv)).
    assert (Mapped : accessible S64 (lw-16) v1 = true) by (unfold accessible; rewrite Maps; exact Map).
    rewrite Mapped,Bytes. reflexivity.
  - intro h3. cbn zeta. set (v2 := set_flags h3 _ v1).
    assert (Above : condition_holds CondA (flags v2) = negb (raw_address x high <=? last)).
    { rewrite <- A2. apply unsigned_above; [apply get_reg_range|apply read_at_range]. }
    rewrite Above. destruct (raw_address x high <=? last); split; [reflexivity|split; [exact Kv|now right]|reflexivity|split; [exact Kv|now left]].
Qed.
End Tests.
