(** A pointer store may have to tell the collector about a new
    reference. The processor tests the pointer's [[lower]] first.
    Only a nonzero lower makes it read the collector's marking flag. *)

From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Asm
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AuditDecodeProof Amd64File
  Amd64Barrier Amd64LoopGuard Located Gimso SelectTerms SelectRep SelectFile SelectDriver SelectRuntime SelectPoll.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Barrier.
Context {OutsideStep : OpenIR.effect}.
Context {rt code} (a : addresses rt code) (mode : routing a) (ge : genv) (lo : layout)
  (cut : nat -> bool) (rep : function_call -> lconfig -> nat -> machine -> Prop)
  (c : function_call) (l : lconfig).
Context {result : FileCall.exit_contract}.
Let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut rep c.

(** The linker supplies the address in RAX. The comparison needs
    no assumption about the value the collector left there. *)
Lemma compare_marking_by pc u p :
  reaches mode c pc u -> nth_error code pc = Some (ins "cmp" "l" [imm 0; mem 0 "rax"]) ->
  symbol_address rt marking_symbol = Some p -> get_reg S64 RAX u = p -> accessible S32 p u = true ->
  (forall h, let t := set_flags h (binary_flags BCmp S32 (read_at S32 (bytes u) p) 0) u in
    reaches mode c (S pc) t -> run (cut (S pc)) l (S pc) t) -> run false l pc u.
Proof.
  intros Reach Here Link Reg Map Next.
  assert (Addr : effective_address (mkAddress RAX 0) u = p).
  { unfold effective_address. rewrite Z.add_0_r. unfold get_reg. rewrite wrap_wrap. exact Reg. }
  eapply routed_line; [exact Here|apply ordinary_here; discriminate| |].
  - exists (Basic (CompareZero (mkAddress RAX 0))). split; [reflexivity|].
    intros x n r Touch. rewrite file_attempted_basic in Touch. injection Touch as <- <- <-.
    right. left. right. right. left. split; [reflexivity|]. split; [reflexivity|]. now rewrite Addr.
  - intro h. set (t := set_flags h (binary_flags BCmp S32 (read_at S32 (bytes u) p) 0) u).
    assert (Step : procedure_step rt h (helper_form (ins "cmp" "l" [imm 0; mem 0 "rax"])) u = Some (Continue None,t)).
    { rewrite (audit_decode_sound rt h (helper_form (ins "cmp" "l" [imm 0; mem 0 "rax"]))
        (CompareZero (mkAddress RAX 0)) u eq_refl).
      cbn [audit_step]. now rewrite Addr,Map. }
    assert (Go : file_step a h pc (ins "cmp" "l" [imm 0; mem 0 "rax"]) u = Some (Go (S pc),t)).
    { rewrite ordinary_step; [now rewrite Step|reflexivity|reflexivity|reflexivity|rewrite Step; discriminate]. }
    unfold ins in Go. rewrite Go. exists l. split; [apply rt_refl|]. apply Next. eapply reach_step; [eassumption|eassumption|apply ordinary_here; discriminate|eassumption].
Qed.

Definition tests done :=
  [ins "test" "q" [reg "rsi"; reg "rsi"]; ins0 "jz" [sym done];
   ins "mov" "q" [gotpcrel marking_symbol; reg "rax"];
   ins "cmp" "l" [imm 0; mem 0 "rax"]; ins0 "je" [sym done]].

Local Ltac row k := let E := fresh in let P := match goal with P : placed_at _ _ _ |- _ => P end in
  pose proof (P k _ eq_refl) as E; rewrite ?Nat.add_succ_r, ?Nat.add_0_r in E; exact E.

(** Both branches skip the call. If neither branch fires, the helper
    receives the original lower in RSI. Only RAX and the flags can
    change on the way to either continuation. *)
Theorem barrier_tests_by w pc u done finish :
  reaches mode c pc u -> placed_at code pc (tests done) -> label_pc code done = Some finish ->
  (forall j, (pc < j < pc+5)%nat -> cut j = false) ->
  honest w rt -> represents_memory w u (lc_mem l) ->
  (forall j t, (j = finish \/ j = (pc+5)%nat) -> reaches mode c j t ->
    bytes t = bytes u -> mapped t = mapped u -> (forall r, r <> RAX -> regs t r = regs u r) ->
    run (cut j) l j t) -> run false l pc u.
Proof.
  intros Reach Here Target Inside Honest Hist Next.
  destruct (linked_marking _ _ Honest _ _ Hist) as (p & Link & Range & Map). fold marking_symbol in Link.
  eapply advance_by with (i:=Ordinary (IBinary BTest S64 (SReg RSI) RSI));
    [exact Reach|row 0%nat|apply ordinary_here; discriminate|reflexivity|reflexivity|discriminate|].
  intro h. do 3 eexists. split; [reflexivity|]. split; [reflexivity|]. intro R1.
  exists l. split; [apply rt_refl|rewrite Inside by lia].
  eapply advance_by with (i:=Jump (Some CondE) done); [exact R1|row 1%nat|apply ordinary_here; discriminate|reflexivity|reflexivity|discriminate|].
  intro h1. cbn [audit_step]. destruct (condition_holds _ _).
  - do 3 eexists. split; [reflexivity|]. split; [exact Target|]. intro At. exists l. split; [apply rt_refl|].
    apply Next; [now left|exact At|reflexivity|reflexivity|intros; reflexivity].
  - do 3 eexists. split; [reflexivity|]. split; [reflexivity|]. intro R2.
    exists l. split; [apply rt_refl|rewrite Inside by lia].
    eapply advance_by with (i:=Rip marking_symbol RAX); [exact R2|row 2%nat|apply ordinary_here; discriminate|reflexivity|reflexivity|discriminate|].
    intro h2. cbn [audit_step]. rewrite Link. do 3 eexists. split; [reflexivity|]. split; [reflexivity|].
    intro R3. exists l. split; [apply rt_refl|rewrite Inside by lia].
    eapply compare_marking_by; [exact R3|row 3%nat|exact Link| |exact Map|].
    { rewrite get_set_reg_same by reflexivity. now apply wrap_small. }
    intros h' t R4. rewrite Inside by lia.
    eapply advance_by with (i:=Jump (Some CondE) done); [exact R4|row 4%nat|apply ordinary_here; discriminate|reflexivity|reflexivity|discriminate|].
    assert (Keep : forall r, r <> RAX -> regs t r = regs u r).
    { intros r Other. unfold t. cbn [set_flags regs]. now rewrite regs_set_reg_other. }
    intro h4. cbn [audit_step]. destruct (condition_holds _ _).
    + do 3 eexists. split; [reflexivity|]. split; [exact Target|]. intro At. exists l. split; [apply rt_refl|].
      apply Next; [now left|exact At|reflexivity|reflexivity|exact Keep].
    + do 3 eexists. split; [reflexivity|]. split; [reflexivity|]. intro At. exists l. split; [apply rt_refl|].
      apply Next; [right; lia|exact At|reflexivity|reflexivity|exact Keep].
Qed.
End Barrier.

(** In a single file every instruction follows the file machine.
    We use its schedule and its original reachability test. *)
Definition compare_marking {OutsideStep : OpenIR.effect} {rt code} (a : addresses rt code) hs ge lo cut rep c l {result : FileCall.exit_contract} :=
  @compare_marking_by OutsideStep rt code a (FileRun a hs) ge lo cut rep c l result.
Definition barrier_tests {OutsideStep : OpenIR.effect} {rt code} (a : addresses rt code) hs ge lo cut rep c l {result : FileCall.exit_contract} :=
  @barrier_tests_by OutsideStep rt code a (FileRun a hs) ge lo cut rep c l result.
