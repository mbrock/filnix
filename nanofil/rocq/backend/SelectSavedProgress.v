(** A caller that expects a result buffer reserves two regions below
    its frame. It fills the lower one with arguments and passes the
    address of the upper one in RDI. We follow every instruction up
    to the callee, including the push of the return address. *)
From Stdlib Require Import List String ZArith Bool Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Abi Layout EmitInst EmitObject Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AuditDecodeProof
  Amd64AuditEffect Amd64AuditTransfer Amd64File Amd64Xmm Amd64AllocatedHome Amd64StaticUsesLines Located Gimso SelectRep
  Amd64EmitStack Amd64AuditWorld SelectFile SelectFragment SelectMoves SelectPacket SelectStack SelectReturn SelectSpill SelectStubReload
  SelectMixed SelectMixedWire SelectMixedLoad SelectMixedSend SelectMixedCaller SelectCall ResultArea ResultExit.
From Backend Require SelectSavedSend SelectSpanGuard SelectTrace SelectRuntime.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition lanes_for n ws := fst (fst (typed_locations ws (Buffer n))).
Definition supplied n ws zs v := Forall2 (carried v (stack v)) (combine ws (lanes_for n ws)) zs.

(** RDX carries the closure word. Removing it from the integer bank
    leaves the floating-point bank and the stack numbering intact. *)
Lemma buffered_lanes n ws : NoDup (lanes_for n ws) /\
  Forall2 permitted_lane (map word_class ws) (lanes_for n ws) /\ ~ In (LocReg "d") (lanes_for n ws).
Proof.
  pose proof (distinct_lanes (map word_class ws) (tl bank) 0 0 ltac:(intros x X; now right)
    ltac:(repeat constructor; cbn; intuition discriminate) ltac:(lia)) as Shape.
  change (map fst (tl bank)) with (form_short_regs (Buffer n)) in Shape.
  unfold lanes_for,typed_locations. destruct (bank_locations _ _ _ _) as [[ls top] nx].
  destruct Shape as (_ & ND & OK & Inside). split; [exact ND|]. split; [exact OK|].
  intro Bad. specialize (Inside _ Bad). cbn in Inside. intuition discriminate.
Qed.

Section Progress.
Context {rt code} (a : addresses rt code) (c : function_call) (lo : layout) (l : lconfig).
Let s := call_machine c.

(** The trace proves progress for every choice of flags. We keep
    the actual steps so the caller can use the same run to show
    that the collector still sees all its saved words. *)
Lemma remember_steps lines u post : trace a c lo l lines u post ->
  trace a c lo l lines u (fun v => passes a lines u v /\ post v).
Proof.
  revert u post. induction lines as [|[| |op suf args|] rest IH]; intros u post Run; try contradiction.
  - split; [constructor|exact Run].
  - destruct Run as [Safe Run]. split; [exact Safe|]. intros h pc.
    destruct (Run h pc) as (t & Step & More). exists t. split; [exact Step|].
    rewrite <- (app_nil_r rest) at 1. eapply trace_app; [exact (IH t post More)|].
    intros v [Tail Done]. split; [|exact Done]. destruct Safe as (o & D & _). econstructor; eassumption.
Qed.

(** The caller and callee number the same stack slots even though
    one names argument expressions and the other names parameters. *)
Lemma same_packet rc n u e R args xs zs ps : mixed rc s u e R args xs zs ->
  map (@fst class name) ps = map arg_class args ->
  packet n (fast_args args) = packet n (fast_params ps) /\
  lanes_for n (fast_args args) = lanes_for n (fast_params ps).
Proof.
  intros Given Classes. unfold packet,lanes_for,typed_locations.
  now rewrite (mixed_classes _ _ _ _ _ _ _ _ _ Given Classes).
Qed.

Lemma fill_packet rc n u e R args xs zs : let ws := fast_args args in
  let pop := packet n ws in let size := buffer_bytes n in
  frame rc s u -> exit_area rc s u -> mixed rc s u e R args xs zs ->
  0 <= n -> size + pop + 8 <= stack_slack -> size + pop + 8 <= stack u ->
  (forall p, stack u - size - pop <= p -> p+8 <= stack u -> accessible S64 p u = true) ->
  trace a c lo l ([ins "sub" "q" [imm size;reg "rsp"]] ++ reserve_stack pop ++
    rtyped_stack_args_acc rc ws (lanes_for n ws) [] ++ rtyped_register_args_acc rc ws (lanes_for n ws) []) u
    (fun v => sources_intact rc s u v /\ supplied n ws zs v).
Proof.
  intros ws pop size [BP [SP _]] Area Given N Room Enough Map.
  pose proof (argument_loads a c lo l rc u _ _ _ _ _ Area BP Given) as Loads.
  pose proof (mixed_fit _ _ _ _ _ _ _ _ Given) as Fits. fold ws in Loads,Fits.
  pose proof (buffer_holds n N) as Hold. fold size in Hold.
  destruct (packet_range n ws) as [Pos Range]. fold pop in Pos,Range.
  pose proof (exit_limit _ _ _ Area) as Floor. rewrite <- SP in Floor.
  assert (High : stack u <= stack s) by (pose proof (exit_nonneg _ _ _ Area); unfold at_slot in SP; lia).
  pose proof (reserve_packet a c lo l u size ltac:(lia) ltac:(lia)) as First.
  unfold reserve_stack in First. rewrite (proj2 (Z.gtb_lt size 0) ltac:(lia)) in First.
  eapply trace_app; [exact First|]. intros b (Sb & Bb & Mb & _ & Gb).
  eapply trace_app; [exact (reserve_packet a c lo l b pop ltac:(lia) ltac:(lia))|].
  intros t (St & Bt & Mt & _ & Gt). rewrite Bb in Bt. rewrite Mb in Mt.
  assert (G : kept_regs u t [RSP]) by (intros r H; now rewrite Gt,Gb by assumption).
  set (ls := lanes_for n ws). destruct (buffered_lanes n ws) as (ND & Shape & _).
  destruct (caller_lines rc ws ls 0 []) as [A B]. rewrite A,B. cbn [rev app].
  pose proof (home_supply a c lo l rc u t ws zs ltac:(rewrite SP; apply Z.le_refl) Bt Mt G Loads Fits 0) as All.
  eapply trace_app.
  { apply (stack_all a c lo l t (stack u) (Caller rc) _ _ ltac:(fold s; lia) High ltac:(lia)
      ltac:(unfold accessible; rewrite Mt; intros; apply Map; lia) Fits 0 ls t ND Shape
      ltac:(intros i I; specialize (Range i I); lia) All). repeat split; intros; reflexivity. }
  intros v [_ [Keep Stack]]. rewrite <- (app_nil_r (emit_args _ _ _ _ _)).
  eapply trace_app; [exact (registers a c lo l t (stack u) (Caller rc) (stack t) _ _ Fits 0 ls v ND Shape All Keep Stack)|].
  intros out [(Bytes & Mapping & Reg & _) Packet]. destruct Keep as (M & Same & Q).
  split.
  - apply (intact_homes c rc u out); [fold s; lia|congruence| |].
    + intros p P. rewrite Bytes,Same,Bt by auto. reflexivity.
    + intros r Away. rewrite Reg,Q,G; cbn [In] in *; tauto.
  - assert (Ptr : stack out = stack t) by (unfold stack; now rewrite Reg,Q by (cbn; intuition discriminate)).
    unfold supplied. now rewrite Ptr.
Qed.

(** Neither the last three moves nor the push overwrites an argument.
    In particular, a fourth integer word lives above the saved PC. *)
Lemma carry n ws zs v t base : supplied n ws zs v ->
  (forall r, In r [RCX;R8;R9] -> get_reg S64 r t = get_reg S64 r v) ->
  xmm_bits t = xmm_bits v -> base = stack v ->
  (forall p, stack v <= p -> bytes t p = bytes v p) ->
  Forall2 (carried t base) (combine ws (lanes_for n ws)) zs.
Proof.
  intros Given Reg Xmm -> Bytes. destruct (buffered_lanes n ws) as (_ & _ & NoD).
  pose proof (proj2 (packet_range n ws)) as Range. fold (lanes_for n ws) in Range.
  assert (Pos : forall i, In (LocStack i) (lanes_for n ws) -> 0 <= i) by (intros; now apply Range).
  clear Range. unfold supplied in Given. remember (lanes_for n ws) as ls. clear Heqls.
  revert ls zs Given NoD Pos. induction ws as [|w ws IH]; intros ls zs Given NoD Pos;
    destruct ls as [|loc ls]; inversion Given as [|? z ? tail Word Rest]; subst; constructor.
  - destruct loc as [r|x|i]; cbn [carried fst snd] in *.
    + destruct Word as (q & Lane & Value). exists q. split; [exact Lane|]. rewrite Reg; [exact Value|].
      destruct Lane as [Eq|[Eq|[Eq|[Eq|[]]]]]; inversion Eq; subst; cbn in *; tauto.
    + now rewrite Xmm.
    + rewrite <- Word. apply read_at_agree. intros j J. apply Bytes. specialize (Pos i (or_introl eq_refl)). lia.
  - apply IH; [exact Rest|intro Bad; apply NoD; now right|intros; apply Pos; now right].
Qed.

Lemma run_setup rc n u e R args xs zs : let ws := fast_args args in
  let pop := packet n ws in let size := buffer_bytes n in
  frame rc s u -> exit_area rc s u -> rc_framed rc = true -> mixed rc s u e R args xs zs ->
  0 <= n -> size + pop + 8 <= stack_slack -> size + pop + 8 <= stack u ->
  (forall p, stack u - size - pop <= p -> p+8 <= stack u -> accessible S64 p u = true) ->
  trace a c lo l (SelectSavedSend.setup rc n ws) u
    (fun v => passes a (SelectSavedSend.setup rc n ws) u v /\ supplied n ws zs v).
Proof.
  intros ws pop size Frame Area Framed Given N Small Enough Map. apply remember_steps.
  pose proof (fill_packet rc n u e R args xs zs Frame Area Given N Small Enough Map) as Args.
  fold ws pop size in Args. unfold SelectSavedSend.setup,area_setup. cbv zeta. fold pop size (lanes_for n ws).
  rewrite !app_assoc, <- app_assoc.
  change (trace a c lo l ((ins "sub" "q" [imm size;reg "rsp"] ::
    (reserve_stack pop ++ rtyped_stack_args_acc rc ws (lanes_for n ws) []) ++
    rtyped_register_args_acc rc ws (lanes_for n ws) []) ++
    (slot_load (rc_cx rc) KThread "rsi" ++ [ins "lea" "q" [Layout.mem pop "rsp";reg "rdi"];
      ins "xor" "l" [reg "edx";reg "edx"]])) u (supplied n ws zs)).
  rewrite !app_assoc in Args. eapply trace_app; [exact Args|]. intros v [(_ & M & BP & _) Packet].
  destruct (exit_link _ _ _ Area Framed) as (_ & d & Slot & Bounds).
  pose proof (exit_disp _ _ _ Area) as Disp. apply fits_signed_iff in Disp.
  assert (Fits : fits_signed S32 (-d) = true) by (apply fits_signed_iff; lia).
  pose proof (exit_low _ _ _ Area). pose proof (exit_limit _ _ _ Area).
  rewrite (proj1 Frame) in BP. unfold slot_load,with_slot. rewrite Slot.
  assert (Addr : effective_address (mkAddress RBP (-d)) v = at_slot s d).
  { unfold effective_address. cbn [address_base address_displacement].
    pose proof (get_reg_range S64 RBP v). rewrite BP,wrap_small; unfold at_slot in *; lia. }
  set (t := set_reg S64 RSI (read_at S64 (bytes v) (at_slot s d)) v).
  assert (Load : moves a c lo l v [ins "mov" "q" [Layout.mem (-d) "rbp";reg "rsi"]] t).
  { eapply decoded_move; [auto|exact (decode_stack_load _ "rsi" RSI Fits eq_refl)| |].
    - intros p m r Touch. cbn [attempted touches ordinary_footprint] in Touch.
      rewrite Addr in Touch. injection Touch as <- <- <-. left. change (operand_size S64) with 8.
      fold s. unfold at_slot,stack_slack in *. intuition lia.
    - intro h. cbn [Amd64Step.step]. rewrite Addr.
      assert (Read : accessible S64 (at_slot s d) v = true).
      { unfold accessible. rewrite M. apply (exit_map _ _ _ Area). left. unfold at_slot. lia. }
      now rewrite Read. }
  destruct Load as (? & ? & ? & Eq & Safe & Run). injection Eq as <- <- <-.
  split; [exact Safe|]. intros h pc. exists t. split; [apply Run|].
  assert (Fit : fits_signed S32 pop = true).
  { apply fits_signed_iff. change (-2147483648 <= pop < 2147483648).
    pose proof (buffer_holds n N). pose proof (proj1 (packet_range n ws)).
    unfold stack_slack,pop,size in *. lia. }
  assert (D : audit_decode (ins "lea" "q" [Layout.mem pop "rsp";reg "rdi"]) = Some (Lea (mkAddress RSP pop) RDI)).
  { clearbody pop. lazy -[fits_signed]. now rewrite Fit. }
  split.
  - exists (Basic (Lea (mkAddress RSP pop) RDI)). split; [exact (f_equal (option_map Basic) D)|].
    intros p m r E. rewrite file_attempted_basic in E. discriminate.
  - intros h' pc'. exists (set_reg S64 RDI (effective_address (mkAddress RSP pop) t) t). split.
    + unfold file_step. cbn [local_call extra_decode helper_form is_ret].
      rewrite (audit_decode_sound rt h' _ _ _ D). reflexivity.
    + split.
      * exists (Basic (Ordinary (IBinary BXor S32 (SReg RDX) RDX))). split; [reflexivity|].
        intros p m r Touch. rewrite file_attempted_basic in Touch. discriminate.
      * intros h'' pc''. eexists. split; [reflexivity|]. apply (carry n ws zs v); try reflexivity; [exact Packet|].
        intros r [<-|[<-|[<-|[]]]]; reflexivity.
Qed.

(** The continuation chooses when to suspend the located caller.
    It receives the actual push and the argument words as the callee
    reads them after moving the thread and result pointers. *)
Theorem progress {result : FileCall.exit_contract} ge post w md outer cs u links rc n e R args xs zs pc g sig dst :
  let ws := fast_args args in let lines := SelectSavedSend.setup rc n ws in
  let call := (pc + List.length lines)%nat in let name := impl_symbol sig (name_text g) in
  SelectRuntime.ready w md outer -> backed outer u -> chain md (call_machine outer) cs s u links ->
  frame rc s u -> exit_area rc s u -> rc_framed rc = true -> mixed rc s u e R args xs zs ->
  0 <= n -> buffer_bytes n + packet n ws + 8 <= stack_slack ->
  label_pc code name = Some dst -> (S call < List.length code)%nat ->
  (forall v child, passes a lines u v -> file_decode code (area_call g sig) = Some (Direct dst) ->
    (forall h, file_step a h call (area_call g sig) v = Some (Go dst,child)) ->
    caller_pc child = address_of a (S call) ->
    (forall env, initial env = taken child ->
      Forall2 (fun wl z => arrived env (word_class (fst wl)) (snd wl) z) (combine ws (lanes_for n ws)) zs) ->
    exists next, lreachable ge lo l next /\ post (Some (Named name)) next child) ->
  fragment result a c ge lo post (lines ++ [area_call g sig]) pc l u.
Proof.
  intros ws lines call name Ready Back Chain Frame Area Framed Given N Small Label Bound Done.
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Lim & _).
  destruct (area_room w md outer rc n ws s u Ready Frame Area Lim Small) as [Low Room].
  pose proof (buffer_holds n N) as Hold. pose proof (proj1 (packet_range n ws)) as Pos.
  assert (Top : stack u <= stack s).
  { pose proof (exit_nonneg _ _ _ Area). rewrite (proj1 (proj2 Frame)). unfold at_slot. lia. }
  assert (Map : forall p, stack u - buffer_bytes n - packet n ws - 8 <= p -> p <= stack u -> accessible S64 p u = true).
  { intros p P Q. apply (SelectTrace.stack_word w md outer u p Ready Back); lia. }
  eapply SelectSpanGuard.prefix_trace.
  - exact (run_setup rc n u e R args xs zs Frame Area Framed Given N Small Room ltac:(fold ws; intros; apply Map; lia)).
  - intros v [Run Packet]. fold call. pose proof (area_sent a rc n ws u v N ltac:(fold (stack u); lia) Run) as Sent.
    pose proof (passed_stack _ _ _ _ _ Sent) as SP. fold (stack v) (stack u) in SP.
    assert (Access : accessible S64 (stack v - 8) v = true).
    { unfold accessible. rewrite (passed_map _ _ _ _ _ Sent). apply Map; lia. }
    set (child := push_address v (address_of a (S call))).
    assert (Local : local_call code (area_call g sig) = Some dst) by exact Label.
    assert (Decode : file_decode code (area_call g sig) = Some (Direct dst)) by (unfold file_decode; now rewrite Local).
    assert (Exact : wrap S64 (stack v - 8) = stack v - 8).
    { apply wrap_small. pose proof (get_reg_range S64 RSP v). fold (stack v) in H. lia. }
    assert (Step : forall h, file_step a h call (area_call g sig) v = Some (Go dst,child)).
    { intro h. unfold file_step. rewrite Local. fold (stack v). unfold child,push_address.
      now rewrite (proj2 (Nat.ltb_lt _ _) Bound),Exact,Access. }
    destruct (Done v child Run Decode Step (saved_address a v _ Bound)) as (next & Reach & End).
    + intros env Init. apply received; [exact (mixed_fit _ _ _ _ _ _ _ _ Given)|exact (proj1 (proj2 (buffered_lanes n ws)))|].
      apply (carry n ws zs v); [exact Packet| |now rewrite Init| |].
      * intros r [<-|[<-|[<-|[]]]]; rewrite Init; reflexivity.
      * unfold sp. rewrite Init. fold (stack (taken child)). rewrite (proj1 (taken_facts child)). unfold child. rewrite pushed_stack; lia.
      * intros p P. rewrite Init. unfold taken,child,push_address. cbn [bytes set_reg set_bytes].
        unfold write_at. rewrite write_bytes_outside; [reflexivity|]. change (Z.of_nat (size_bytes S64)) with 8. rewrite Exact. lia.
    + exact (invoke a c ge lo post call name dst v l next [] Label Bound ltac:(fold s; lia) ltac:(fold s; lia) Access Reach End).
Qed.
End Progress.
