(** A [[getter]] needs to know which thread called it and where that
    thread keeps its pointers. The caller passes the thread pointer
    and an [[origin]] without overwriting any live registers. *)

From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs EmitData Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard
  Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditEffect Amd64EmitStack Amd64File
  Amd64Poll Amd64Checks Amd64AuditRegisters Amd64AuditTransfer Amd64AuditCompiler Amd64StaticUsesLines
  Located LocatedAllocation Gimso SelectTerms SelectRep SelectFile SelectDriver SelectRuntime SelectRuntimePoll
  SelectRetained SelectStack SelectInv SelectRoutes SelectPoll SelectPollRoots SelectPollStep SelectFragment.
From Backend Require SelectPollFrame.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

From Backend Require RootPollLines RootSaved RootPollPrepare RootLane PacketRoot BufferEntry ColdOrigin ProviderRoot.
Theorem getter_setup_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt os} (a : addresses rt (output_lines os)) ge (mode : routing a) rep c inner pc u
    w md K ro arrays s l pl rc loc target d :
  let sy := Abi.module_symbols md in let f := lf_fn (lc_frame l) in let pm := function_placement sy f in
  let thread := tls (call_machine c) in let v := set_reg S64 RSI loc (set_reg S64 RDI thread u) in
  let cut := cuts os md in let run := run_by mode (OutsideStep:=OutsideStep) BufferEntry.owned result ge (layout_of md) cut rep c in
  RootSaved.setup w md c inner -> Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  SelectPollFrame.check pm rc = true -> active_frame w md os a inner s l u -> PacketRoot.backed c u ->
  demands w md K (lc_mem l) ro u (lc_frame l) (get_reg S64 RBP u) [] -> suspended_demands w md c l u K ro ->
  retained_on w md c l u K ro arrays -> symbol_address rt (origin_label (cx_name (rc_cx rc)) "c") = Some loc ->
  0 <= loc < size_modulus S64 -> reaches mode c pc u -> placed_at (output_lines os) pc (rgetter_call rc target d) ->
  cut (S pc) = false -> cut (S (S pc)) = false ->
  (active_frame w md os a inner s l v -> PacketRoot.backed c v ->
    demands w md K (lc_mem l) ro v (lc_frame l) (get_reg S64 RBP v) [] -> suspended_demands w md c l v K ro ->
    retained_on w md c l v K ro arrays -> tls v = tls s ->
    symbol_address rt (origin_label (name_text (fn_name f)) "c") = Some (reg64_at v RSI) ->
    reaches mode c (S (S pc)) v ->
    placed_at (output_lines os) (S (S pc)) (ins0 "call" [target] :: ins "mov" "q" [reg "rdx";reg "rcx"] :: rflight_store rc d) ->
    run false l (S (S pc)) v) -> run false l pc u.
Proof.
  intros sy f pm thread v cut run Ready Plan Ctx Test State Map Live Wait Heap Symbol Size Reach Here Open More Done.
  destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & Parents).
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Limit & TLS).
  destruct (here _ _ _ _ _ _ _ _ State) as (pl' & rc' & P & C & Body).
  fold sy f in P,C. rewrite Plan in P. injection P as <-. rewrite Ctx in C. injection C as <-.
  pose proof (ColdOrigin.source_preservation w md c (proj2 (ColdOrigin.source_entry _ _ _) (or_intror (RootSaved.ready _ _ _ _ Ready)))) as Preserve.
  pose proof (ProviderRoot.below _ _ (RootSaved.root _ _ _ _ Ready)) as Below.
  destruct (RootSaved.root _ _ _ _ Ready) as (_ & (_ & _ & _ & _ & T & Lim & Top & _) & _).
  assert (Swap : forall z, suspended_demands w md c l z K ro <-> suspended_demands w md inner l z K ro).
  { intros. unfold suspended_demands. cbv zeta. unfold top_link in Top |- *. now rewrite T,Top. }
  apply Swap in Wait. rewrite T in TLS. rewrite Lim in Limit.
  pose proof (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) as Area.
  destruct (RootPollPrepare.flags w md c inner pm rc s _ u (lc_mem l) Ready Map Test Area Body ltac:(lia) Limit TLS)
    as (off & Slot & Fit & _ & Safe & Access & Word & _).
  unfold rgetter_call,slot_load,with_slot in Here. rewrite Slot in Here. cbn [app] in Here.
  destruct (placed_cons _ _ _ _ Here) as [Load Rest]. destruct (placed_cons _ _ _ _ Rest) as [Lea Tail].
  eapply RootPollLines.advance_by with (i:=Ordinary (ILoad S64 (mkAddress RBP (-off)) RDI));
    [exact Reach|exact Load|apply ordinary_here; discriminate|exact (f_equal (option_map Basic) (decode_stack_load off "rdi" RDI Fit eq_refl))|reflexivity| |].
  - intros p n r E. injection E as <- <- <-. exact Safe.
  - intro h. exists None,(S pc),(set_reg S64 RDI thread u). split.
    { cbn [audit_step Amd64Step.step]. rewrite Access. unfold word_at in Word. now rewrite Word. }
    split; [reflexivity|]. intro R. exists l. split; [apply rt_refl|rewrite Open].
    eapply RootPollLines.advance_by with (i:=Rip (origin_label (cx_name (rc_cx rc)) "c") RSI);
      [exact R|exact Lea|apply ordinary_here; discriminate|reflexivity|reflexivity|discriminate|].
    intro h'. cbn [audit_step]. rewrite Symbol. do 3 eexists. split; [reflexivity|]. split; [reflexivity|].
    intro At. exists l. split; [apply rt_refl|rewrite More].
    assert (After : SelectRep.active md s l v).
    { exists pl,rc. split; [exact Plan|]. split; [exact Ctx|].
      destruct (setup_frame _ _ _ _ _ h thread loc (body_homes _ _ _ _ _ Body) (body_frame _ _ _ _ _ Body))
        as (_ & _ & Homes & Frame). constructor; [exact Homes|exact Frame]. }
    apply Done; [|exact Map| | | | | |exact At|exact Tail].
    + eapply RootLane.keep_private; [exact Ready|exact State|exact After|reflexivity|reflexivity|reflexivity|unfold local_bytes; intros; reflexivity].
    + exact (same_demands _ _ _ _ _ u v _ eq_refl eq_refl eq_refl Live).
    + apply Swap. eapply waiting_intro; [exact (chain_bytes _ _ _ _ _ _ v Chain eq_refl)|exact After|].
      eapply waiting_change; [exact Chain|exact (waiting_at _ _ _ _ _ _ _ _ _ Chain (here _ _ _ _ _ _ _ _ State) Parents Wait)|
        reflexivity|apply same_rows|intros; split; reflexivity|intros; reflexivity].
    + eapply retained_change_by; [exact Preserve|exact Heap|reflexivity|intros; split; reflexivity].
    + rewrite TLS. change (get_reg S64 RDI (set_reg S64 RDI thread u) = thread).
      rewrite get_set_reg_same by easy. apply wrap_small,get_reg_range.
    + rewrite (context_name _ _ _ _ Plan Ctx) in Symbol. unfold reg64_at,v. rewrite get_set_reg_same by easy.
      now rewrite wrap_small by assumption.
Qed.
