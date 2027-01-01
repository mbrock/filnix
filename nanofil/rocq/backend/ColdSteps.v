(** The [[getter]] saves a register on the caller's stack before it
    calls the runtime. We follow the save, the helper calls and the
    instructions that restore the register and form the result. *)
From Stdlib Require Import List String Bool ZArith Lia Relations.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics Dominance.
From Backend Require Plan Regs.
From Backend Require Import Asm Layout EmitData Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Asm
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64AuditDecode Amd64File Amd64Checks
  Amd64NativeHeap Amd64GetterLayout Amd64GetterCache Amd64GetterCold Located Gimso SelectTerms SelectRep SelectFile
  SelectDriver SelectRuntime SelectRetained SelectPoll SelectGetter SelectHelper SelectStack
  Amd64AuditTransfer Amd64AuditRegisters SelectReturn SelectMapKeep SelectAuxGetter.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
From Stdlib Require Fin.
From Backend Require Import SelectCold SelectCrossEdge ImageViews FunctionImage FileCuts ImageCold.
From Backend Require Import ColdPath ColdViews.
From Backend Require SelectExternal ImageOrigin.
Section Cold.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable D : footprint.
Variable i : id.
Variable c : function_call.
Let A := files i.
Let w := active_world V i D.
Let s := call_machine c.
Variable j : id.
Let B := files j.
Let W := active_world V j D.
Variable p : nat.
Variable u : machine.
Variable receive : machine -> Prop.
Variable names : list string.
Variable q : nat.
Local Open Scope Z_scope.
Local Abbreviation run := (path files locate relocate V D i c j p u receive names).
Local Abbreviation at_pc := (here files locate relocate i c j p u q).
Local Abbreviation go := (forward files locate relocate V D i c j p u receive names q).
Local Ltac row k := let E := fresh in let P := match goal with P : placed_at _ _ _ |- _ => P end in
  pose proof (P k _ eq_refl) as E; rewrite ?Nat.add_succ_r, ?Nat.add_0_r in E; exact E.

Lemma save d pc g v : at_pc pc v -> placed_at (code B) pc (firstn 4 (skipn 1 (slow_lines d))) ->
  8 <= stack v <= stack s -> limit s - 32 <= stack v - 8 -> accessible S64 (stack v - 8) v = true ->
  symbol_address (rt B) (local_cache d) = Some (address g) ->
  symbol_address (rt B) (local_object d) = Some (payload_base g - 16) ->
  (at_pc (pc+4)%nat (begin_args g v) -> run (pc+4)%nat (begin_args g v)) -> run pc v.
Proof.
  intros Reach Here Range Low Map Cache Object Next.
  assert (SP : wrap S64 (stack v - 8) = stack v - 8).
  { apply wrap_small. pose proof (get_reg_range S64 RSP v). unfold stack in *. lia. }
  eapply go; [exact Reach|row 0%nat|reflexivity|discriminate|reflexivity| |].
  - intros ir access Touch.
    change (Some (wrap S64 (stack v-8),8,Write) = Some (access_address access,access_size access,access_rights access)) in Touch.
    rewrite SP in Touch. injection Touch as Addr Size Rights. left. left. rewrite <- Addr,<- Size,<- Rights. fold s. unfold stack_slack. intuition lia.
  - intro h. set (t := push_address v (reg64_at v RBX)). exists (S pc),t. split.
    { change (extra_step (addr B) h pc (PushReg RBX) v = Some (Go (S pc),t)). cbn [extra_step]. fold (stack v). rewrite SP, Map.
      unfold t, push_address. rewrite SP. reflexivity. }
    intro R1. eapply go; [exact R1|row 1%nat|reflexivity|discriminate|reflexivity|discriminate|].
    intro h1. set (v1 := set_reg S64 RBX (reg64_at v RDI) t). exists (S (S pc)),v1. split; [reflexivity|].
    intro R2. eapply go; [exact R2|row 2%nat|reflexivity|discriminate|reflexivity|discriminate|].
    intro h2. set (v2 := set_reg S64 RDX (address g) v1). exists (S (S (S pc))),v2. split.
    { cbv beta iota zeta delta [file_step local_call helper_form is_ret extra_decode procedure_step flow_step symbolic_address rip reg]. fold B.
      cbv beta iota zeta delta [Amd64Flow.extra_step symbolic_address]. now rewrite Cache. }
    intro R3. eapply go; [exact R3|row 3%nat|reflexivity|discriminate|reflexivity|discriminate|].
    intro h3. exists (S (S (S (S pc)))),(begin_args g v). split.
    { cbv beta iota zeta delta [file_step local_call helper_form is_ret extra_decode procedure_step flow_step symbolic_address rip reg]. fold B.
      cbv beta iota zeta delta [Amd64Flow.extra_step symbolic_address]. now rewrite Object. }
    rewrite !Nat.add_succ_r, Nat.add_0_r in Next. exact Next.
Qed.

Import SelectCold.
Lemma result d pc t b : at_pc pc t -> placed_at (code B) pc (skipn 11 (slow_lines d)) ->
  limit s - 32 <= stack t <= stack s -> accessible S64 (stack t) t = true ->
  symbol_address (rt B) (local_object d) = Some (b-16) -> 0 <= b < size_modulus S64 ->
  (at_pc (pc+3)%nat (answer t b) -> nth_error (code B) (pc+3)%nat = Some (ins0 "ret" []) ->
    run (pc+3)%nat (answer t b)) -> run pc t.
Proof.
  intros Reach Here Range Map Object Bound Next.
  eapply go; [exact Reach|row 0%nat|reflexivity|discriminate|reflexivity| |].
  - intros ir access Touch. change (Some (stack t,8,Read) = Some (access_address access,access_size access,access_rights access)) in Touch.
    injection Touch as Addr Size Rights. left. left. rewrite <- Addr,<- Size,<- Rights. fold s. unfold stack_slack.
    split; [lia|]. split; [lia|discriminate].
  - intro h. exists (S pc),(popped t). split.
    { change (extra_step (addr B) h pc (PopReg RBX) t = Some (Go (S pc),popped t)). cbn [extra_step]. fold (stack t). now rewrite Map. }
    intro R1. eapply go; [exact R1|row 1%nat|reflexivity|discriminate|reflexivity|discriminate|].
    intro h1. set (v := set_reg S64 RAX b (popped t)). exists (S (S pc)),v. split.
    { change (extra_step (addr B) h1 (S pc) (Payload (local_object d) RAX) (popped t) = Some (Go (S (S pc)),v)).
      cbn [extra_step]. rewrite Object. cbn [option_map]. now rewrite Z.sub_add. }
    intro R2. eapply go; [exact R2|row 2%nat|reflexivity|discriminate|reflexivity|discriminate|].
    intro h2. exists (S (S (S pc))),(answer t b). split.
    + change (Some (Go (S (S (S pc))),set_reg S64 RDX (get_reg S64 RAX v) v) = Some (Go (S (S (S pc))),answer t b)).
      unfold v. rewrite get_set_reg_same by reflexivity. now rewrite wrap_small by exact Bound.
    + rewrite !Nat.add_succ_r, Nat.add_0_r in Next. intro R3. apply Next; [exact R3|row 3%nat].
Qed.

(** The relocation helper takes the object header, the table address
    and the number of entries. The listing supplies all three arguments. *)
Lemma arguments d pc t base table r rs :
  let size0 := Zlength (r::rs) in let x := batch_args t base table size0 in
  at_pc pc t -> placed_at (code B) pc (relocations_call (r::rs) (local_object d) (table_name d)) ->
  symbol_address (rt B) (local_object d) = Some (base-16) ->
  symbol_address (rt B) (table_name d) = Some table -> immediate_fits S32 size0 = true ->
  (at_pc (pc+4)%nat x -> nth_error (code B) (pc+4)%nat = Some (ins0 "call" [plt relocator]) ->
    run (pc+4)%nat x) -> run pc t.
Proof.
  intros size0 x Reach Here Object Table Fits Next.
  eapply go; [exact Reach|row 0%nat|reflexivity|discriminate|reflexivity|discriminate|].
  intro h. exists (S pc),(pass_thread t). split; [reflexivity|]. intro R1.
  eapply go; [exact R1|row 1%nat|reflexivity|discriminate|reflexivity|discriminate|].
  intro h1. exists (S (S pc)),(set_reg S64 RSI (base-16) (pass_thread t)). split.
  { cbv beta iota zeta delta [file_step local_call helper_form is_ret extra_decode procedure_step flow_step symbolic_address rip reg]. fold B.
    cbv beta iota zeta delta [Amd64Flow.extra_step symbolic_address]. now rewrite Object. }
  intro R2. eapply go; [exact R2|row 2%nat|reflexivity|discriminate|reflexivity|discriminate|].
  intro h2. exists (S (S (S pc))),(set_reg S64 RDX table (set_reg S64 RSI (base-16) (pass_thread t))). split.
  { cbv beta iota zeta delta [file_step local_call helper_form is_ret extra_decode procedure_step flow_step symbolic_address rip reg]. fold B.
    cbv beta iota zeta delta [Amd64Flow.extra_step symbolic_address]. now rewrite Table. }
  intro R3. eapply go with (effect:=Basic (Ordinary (IMov S32 (SImm size0) RCX)));
    [exact R3|row 3%nat| |discriminate| |discriminate|].
  { fold size0. lazy -[immediate_fits size0]. now rewrite Fits. }
  { unfold foreign,destination.
    assert (Dec : file_decode (code (files j)) (ins "mov" "l" [imm size0;reg "ecx"]) =
      Some (Basic (Ordinary (IMov S32 (SImm size0) RCX)))) by (lazy -[immediate_fits size0]; now rewrite Fits).
    unfold ins in Dec. fold size0. now rewrite Dec. }
  intro h3. exists (S (S (S (S pc)))),x. split.
  { fold size0. assert (Decode : decode_line (ins "mov" "l" [imm size0; reg "ecx"]) = Some (IMov S32 (SImm size0) RCX))
      by (lazy -[immediate_fits size0]; now rewrite Fits).
    cbv beta iota zeta delta [file_step local_call helper_form is_ret extra_decode procedure_step flow_step check_step reg imm ins].
    unfold reg,imm,ins in Decode. now rewrite Decode. }
  intro R4. rewrite !Nat.add_succ_r,Nat.add_0_r in Next. apply Next; [exact R4|row 4%nat].
Qed.

Lemma invoke_helper pc v name m : 8 <= stack v -> honest W (rt B) ->
  compiles_to_amd64 (program B) (code B) -> permissions files locate relocate V D i c names j q p u -> at_pc pc v ->
  nth_error (code B) pc = Some (ins0 "call" [plt name]) -> In name names -> In name [begin_name;end_name;relocator] ->
  limit s-32 <= stack v <= stack s -> stack v mod 16 = 0 -> reg64_at v RDI = tls s ->
  (name = begin_name -> reg64_at v RSI = reg64_at u RSI) -> represents_memory w v m ->
  coherent v (lock_state w (bytes v) (tls s)) -> helper_input W s name v ->
  (forall t, valid_call W name v -> borrows W c name v -> borrows W (ImageOrigin.lender c) name v ->
    call_helper (rt B) name v = Some t ->
    borrowed_storage W c name v t -> at_pc (S pc) t -> run (S pc) t) -> run pc v.
Proof.
  intros Low H Comp Sites (log & Depth & Reach) At Member Names Range Align Thread Origin Hist Lock Guard Next.
  assert (Site : site s name v).
  { destruct Names as [<-|[<-|[<-|[]]]]; (split; [exact Range|split; [exact Align|split; [now left|right; right; simpl; auto 6]]]). }
  destruct (Sites _ _ _ _ _ Depth Reach At Member Hist Site Lock Guard) as (Foreign & Valid & Loan & Physical).
  assert (Local : label_pc (code B) name = None).
  { eapply SelectExternal.compiled_external; [exact Comp|]. destruct Names as [<-|[<-|[<-|[]]]]; reflexivity. }
  assert (Input : checked_input W name v) by (destruct Names as [<-|[<-|[<-|[]]]]; exact Valid).
  eapply line_path with (effect:=Basic (Invoke name)); [exact At| | | |].
  - unfold file_decode. change (local_call _ _) with (label_pc (code (files j)) name). fold B. rewrite Local.
    destruct Names as [<-|[<-|[<-|[]]]]; reflexivity.
  - intros ir access Touch. injection Touch as Addr Size Rights. left. rewrite <- Addr,<- Size,<- Rights.
    left. change (limit s - stack_slack <= wrap S64 (stack v-8) /\ wrap S64 (stack v-8)+8 <= stack s+8 /\
      (Write = Write -> wrap S64 (stack v-8)+8 <= stack s)).
    pose proof (get_reg_range S64 RSP v) as Bound. fold (stack v) in Bound.
    rewrite wrap_small by lia. unfold stack_slack. lia.
  - intros n E. injection E as <-. split; [exact Local|]. split; [exact Foreign|]. unfold helper_for. fold W s. tauto.
  - intro h. pose proof (external_plt (addr B) h pc name v Local ltac:(destruct Names as [<-|[<-|[<-|[]]]]; discriminate) ltac:(destruct Names as [<-|[<-|[<-|[]]]]; discriminate)) as Step.
    assert (No : reporter_reason name = None) by (destruct Names as [<-|[<-|[<-|[]]]]; reflexivity).
    assert (Silent : routed_line files locate relocate j (ins0 "call" [plt name]) = ins0 "call" [plt name]).
    { unfold routed_line,outside_call. cbn [helper_form ins0 plt]. fold B. now rewrite Local. }
    rewrite No in Step. unfold helper_result in Step. destruct (call_helper (rt B) name v) as [t|] eqn:Call.
    + assert (Run : step files locate relocate j pc h (ins0 "call" [plt name]) v = Some (next j (S pc) None,t)).
      { unfold step. fold B. rewrite Foreign,Silent,Step. reflexivity. }
      do 2 eexists. split; [exact Run|]. left. exists (S pc). split; [reflexivity|].
      apply (Next t Valid Loan Physical eq_refl (borrowed_ok _ _ H _ _ _ _ Input Loan Call)).
      exists log. split; [exact Depth|]. exact (FunctionImage.execute _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reach At Run).
    + assert (Ordinary : ~ reporter name) by (destruct Names as [<-|[<-|[<-|[]]]]; unfold reporter; simpl; intuition discriminate).
      destruct (total _ _ H name v Input Ordinary Call) as [why Halt]. unfold without_return,runtime_stop in Step. rewrite Halt in Step.
      exists (done (RuntimeStop name why)),v. split.
      * unfold step. fold B. unfold ins0 in *. rewrite Foreign,Silent,Step. reflexivity.
      * right; right. exists name,why. split; [reflexivity|]. split; [reflexivity|]. split; [exact Call|].
        split; [exact Halt|exact (stop_ok _ _ H _ _ _ Input Call Halt)].
Qed.
End Cold.
