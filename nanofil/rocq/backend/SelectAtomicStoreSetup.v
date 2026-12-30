(** The atomic store passes the checked address and its [[lower]] in
    RSI and RDX. The next two moves prepare the pointer to store
    without disturbing the slots that the collector will scan. *)
From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs EmitInst Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Amd64AuditCompiler Amd64StaticUsesLines Amd64LoopGuard
  Amd64AuditDecode Amd64AuditRegisters Amd64AuditTransfer Amd64Checks Amd64NativeReuseSetup
  Located LocatedAllocation Gimso SelectTerms SelectRep SelectStack SelectInv SelectDriver SelectReturn
  SelectRuntime SelectRetained SelectRuntimePoll SelectPoll SelectCopy SelectFile SelectFragment SelectMoves
  SelectStoreState SelectStoreSlow SelectStoreMoves SelectRoutes SelectRouting SelectRootedReload SelectAtomicArgs.
From Backend Require SelectAccessSetup.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma same_source rc s u val lw addr lw' addr' : source_at rc s u val lw addr ->
  source_at rc s u val lw' addr' -> lw = lw' /\ addr = addr'.
Proof.
  destruct val as [n|n|]; [|intros [-> ->] [-> ->]; auto|contradiction].
  intros (d & Slot & _ & <- & V) (e & E & _ & <- & W). rewrite Slot in E. injection E as <-.
  split; [reflexivity|]. destruct (nm_find _ _); [intuition congruence|].
  destruct V as (i & A & _ & <-), W as (k & B & _ & <-). congruence.
Qed.

Theorem setup_store_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt os}
    (a : addresses rt (output_lines os)) (mode : routing a) ge md rep c l pc u
    w s base ro K arrays pl rc block index val dst :
  let f := lf_fn (lc_frame l) in let cut := cuts os md in let code := output_lines os in
  let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge (layout_of md) cut rep c in
  let first := set_reg S64 RSI (get_reg S64 RAX u) u in
  let second := set_reg S64 RDX (get_reg S64 RCX first) first in
  let args := set_reg S64 RDI (tls s) second in
  store_site_by a mode w md c f pl rc base (lc_mem l) -> pending_store a w md c s l base ro K arrays u ->
  reaches mode c pc u -> placed_at code pc (rpointer_store_effect rc block index val dst AtomicWrite) ->
  (forall i, (pc < i < pc+6)%nat -> cut i = false) ->
  (pending_store a w md c s l base ro K arrays args -> exists lw addr, source_at rc s args val lw addr) ->
  (forall v lw addr, source_at rc s v val lw addr -> pending_store a w md c s l base ro K arrays v ->
    bytes v = bytes u -> tls v = tls s -> get_reg S64 RSI v = get_reg S64 RAX u ->
    get_reg S64 RDX v = get_reg S64 RCX u -> get_reg S64 RCX v = addr -> get_reg S64 R8 v = lw ->
    reaches mode c (pc+5)%nat v -> nth_error code (pc+5)%nat = Some (ins0 "call" [plt "filc_store_ptr_atomic_outline"]) ->
    run false l (pc+5)%nat v) -> run false l pc u.
Proof.
  intros f cut code run first second args Site Pending Reach Here Inside Source Done.
  pose proof (site_ready_by _ _ _ _ _ _ _ _ _ _ Site) as Ready.
  cbn [rpointer_store_effect app] in Here. destruct (placed_cons _ _ _ _ Here) as [I T].
  destruct (placed_cons _ _ _ _ T) as [J Tail].
  eapply (move_next_by a mode ge md rep c l pc u first [ins "mov" "q" [reg "rax"; reg "rsi"]]);
    [intros line [<-|[]] y; apply ordinary_here; discriminate| |exact Reach| |].
  - eapply decoded_move with (i:=IMov S64 (SReg RAX) RSI); [auto|reflexivity|intros; discriminate|reflexivity].
  - intros [|i] line H; [injection H as <-; now rewrite Nat.add_0_r|destruct i; discriminate].
  - intro At. rewrite Inside by lia.
    eapply (move_next_by a mode ge md rep c l (S pc) first second [ins "mov" "q" [reg "rcx"; reg "rdx"]]);
      [intros line [<-|[]] y; apply ordinary_here; discriminate| |exact At| |].
    + eapply decoded_move with (i:=IMov S64 (SReg RCX) RDX); [auto|reflexivity|intros; discriminate|reflexivity].
    + intros [|i] line H; [injection H as <-; now rewrite Nat.add_0_r|destruct i; discriminate].
    + intro At2. rewrite Inside by lia.
      assert (P : pending_store a w md c s l base ro K arrays second).
      { eapply scratch_store; [exact Ready|exact Pending|reflexivity|reflexivity|].
        intros. unfold second,first. now rewrite !regs_set_reg_other by assumption. }
      eapply load_thread_by; [exact Site|exact P|exact At2|exact Tail|].
      intros At3 Lines State Thread. fold args in At3,State,Thread. rewrite Inside by lia.
      destruct (Source State) as (lw & addr & Src).
      pose proof (pending_body _ _ _ _ _ _ _ _ _ _ _ _ _ State (site_plan_by _ _ _ _ _ _ _ _ _ _ Site) (site_context_by _ _ _ _ _ _ _ _ _ _ Site)) as Body.
      destruct (argument_moves a c (layout_of md) l rc s args val lw addr StoreValue
        (bounds_at _ _ _ _ _ _ _ _ (running _ _ _ _ _ _ _ _ _ _ _ State)) (proj1 (body_frame _ _ _ _ _ Body)) Src) as (A & B & Low & Val).
      destruct (placed_split _ _ _ _ Lines) as [One Rest].
      destruct (placed_split _ _ _ _ Rest) as [Two Last].
      assert (Len : List.length (rload rc val L "c") = 1%nat) by (destruct A as (? & ? & ? & -> & _); reflexivity).
      assert (Len' : List.length (rlower_load rc val "r8") = 1%nat) by (destruct B as (? & ? & ? & -> & _); reflexivity).
      rewrite Len,Nat.add_1_r in Two,Last. rewrite Len',Nat.add_1_r in Last.
      eapply move_next_by; [apply SelectAccessSetup.word_load_stays|exact A|exact At3|exact One|].
      intro At4. rewrite Inside by lia. eapply move_next_by; [apply SelectAccessSetup.lower_stays|exact B|exact At4|exact Two|].
      intro At5. rewrite Inside by lia. replace (S (S (S (S (S pc))))) with (pc+5)%nat in * by lia.
      eapply Done with (lw:=lw) (addr:=addr); [| |reflexivity|exact Thread| | | | |exact At5|exact (proj1 (placed_cons _ _ _ _ Last))].
      * destruct val as [n|n|]; [|exact Src|contradiction].
        destruct Src as (d & Slot & Safe & Word & Val'). exists d. split; [exact Slot|]. split; [destruct Safe; now constructor|]. split; [exact Word|].
        destruct (nm_find _ _) as [r|].
        2: { destruct Val' as (e & Found & Ok & Value). exists e. split; [exact Found|]. split; [destruct Ok; now constructor|exact Value]. }
        destruct Val' as [Saved Value].
        split; [exact Saved|]. destruct r; try discriminate; now rewrite !get_set_reg_other by discriminate.
      * eapply scratch_store; [exact Ready|exact State|reflexivity|reflexivity|]. intros. now rewrite !regs_set_reg_other by assumption.
      * unfold args,second,first. repeat rewrite get_set_reg_other by discriminate. rewrite get_set_reg_same by easy. apply wrap_small,get_reg_range.
      * unfold args,second,first. repeat rewrite get_set_reg_other by discriminate. rewrite get_set_reg_same by easy. rewrite get_set_reg_other by discriminate. apply wrap_small,get_reg_range.
      * rewrite get_set_reg_other by discriminate. now rewrite get_set_reg_same by easy.
      * now rewrite get_set_reg_same by easy.
Qed.
