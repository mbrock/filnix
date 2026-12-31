(** A body that returns to an adapter follows its own signature.
    The caller may expect a different type. We defer the IR return
    until the caller has read the converted value. *)
From Backend Require BufferedBuffer BufferedConvert BufferedResume BufferedThunkFinish BufferedTransport.
From Backend Require BufferedInvoke BufferedEntryFunction BufferedLoan BufferedPins BufferedLet BufferedScan BufferedBase BufferedSegment BufferedAdvance FixedSender FixedAnchor BufferedFrame BufferedCut BufferedSaved.
From Backend Require BufferedOrigin.

From Stdlib Require Import List ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Steps.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64AllocatedHome Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64Labels Amd64LoopGuard
  Amd64StaticUsesLines Amd64File Amd64AuditCompiler Located LocatedAllocation Gimso SelectRep
  SelectStack SelectCall SelectReturn SelectDriver SelectInv SelectFile SelectFragment SelectMoves
  SelectAdapterStep SelectAdapterExit SelectAdapterResume SelectAdapterFinish SelectThunkBack SelectThunkBind SelectThunkFinish.
From Backend Require SelectResult SelectRetained SelectRuntime LocatedReplay SelectReleaseLocals SelectLaneReturn Amd64Xmm.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope Z_scope.

From Backend Require RootTransport RootConvert RootBack RootThunkFinish RootSaved RootCarry RootDelivery RootResume RootSegment RootBuffer PacketRoot AdapterExit AdapterCases ImageOrigin BufferEntry ProviderDelivery.

Section Return.
Context {how : BufferedOrigin.binding}.
Context (E : OpenIR.effect).
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (route : routing a).
Let lo := layout_of md.
Let code := output_lines os.
Let cut := cuts os md.
Context (c root : function_call).
Let result := BufferedBase.checked E w ge.
Let leaf := BufferedBase.either w md os a how E ge route c.
Let run := run_by (BufferedTransport.local route) (OutsideStep:=E) FileCall.owned (fun _ => result c) ge lo cut (fun _ => leaf c) root.

Theorem nested s pc u f st locals after b j prefix lf pd cs m fuel rc links q K ro arrays :
  let l := mkLConfig (mkLFrame f st locals None (Exec b prefix j)) ((lf,pd)::cs) m fuel in
  let ret := mkLConfig (mkLFrame f st locals None (Exec b [] j)) ((lf,pd)::cs) m fuel in
  let lines := rejump_lines rc b None (EJumpPlain q) in
  stays_on route lines -> unique_labels code = true -> BufferedOrigin.buffered c = true -> BufferedInvoke.indexed (how:=how) w md os a ge root E route c l pc u -> local_path ge lo [] l ret ->
  invalidate_locals locals m = Some after -> SelectReleaseLocals.released_locals K m after -> SelectEndLocals.returned_rows w ((lf,pd)::cs) m after -> SelectRuntime.represents_memory w u after ->
  balance w true c lf cs after ->
  SelectRetained.retained_on w md c l u K ro arrays ->
  SelectRetained.waiting_all w md K m ro u ((lf,pd)::cs) links ->
  SelectRuntime.origin_links w rt -> SelectMapLocal.return_map w K m (call_machine c) s u ->
  SelectRuntime.lock_state w (bytes u) (tls (call_machine c)) = SelectRuntime.released ->
  chain md (call_machine root) ((lf,pd)::cs) s u links -> callers_linked w (call_machine root) s u ->
  SelectRuntime.word_at u (tls s) = limit s -> fuel < 0 -> frame rc s u -> exit_area rc s u ->
  adapter_case w md os a root s f lf pd cs (fun parent => returns_to w md os a root parent (lf_fn lf) cs) \/
  thunk_case w md os a root s f lf pd cs (fun parent => returns_to w md os a root parent (lf_fn lf) cs) \/
  promoted_case w md os a root s f lf pd cs (fun parent => returns_to w md os a root parent (lf_fn lf) cs) ->
  ((q = PReturnVoid Registers /\ j = JRetVoid /\ fn_ret f = RVoid) \/
   (exists src x lw cap, q = PReturnValue (RClass P) src Registers /\ j = JRet src /\ fn_ret f = RClass P /\
     pair_input rc s u src x lw /\ value_x ge (view (lo_place lo f) st) P src = Some (WPtr (mkPtr (wrap S64 x) cap)) /\
     SelectRuntime.home_lower w K m ro u lw cap) \/
   (exists src x, q = PReturnValue (RClass Double) src Registers /\ j = JRet src /\ fn_ret f = RClass Double /\
     input_word false rc s u (view (lo_place lo f) st) src x) \/
   exists (half : bool) src x, let k := if half then W else L in
     q = PReturnValue (RClass k) src Registers /\ j = JRet src /\ fn_ret f = RClass k /\
     input_word half rc s u (view (lo_place lo f) st) src x) ->
  lines <> [] -> placed_at code pc lines -> (forall i, (pc < i < pc + List.length lines)%nat -> cut i = false) ->
  run_by route (OutsideStep:=E) BufferEntry.owned (BufferedBase.result E w ge) ge lo cut leaf c false l pc u.
Proof.
  intros l ret lines Stay Unique Test Now Local Pop Gone Rows History Bank Roots Waiting Origins Slots Free Chain Child Limit Negative Frame Area
    Cases Input Nonempty Here Interior.
  pose proof (local_run _ _ _ _ _ Local) as Skip.
  pose proof (proj1 Now) as [Facts _ _ _ _ _ Map Exit _ _ _ _ _].
  pose proof (BufferedBase.start _ _ _ _ how _ _ _ Test Facts Exit) as Ready.
  assert (BackU : backed root u).
  { apply (BufferedPins.backing _ _ _ _ Ready). exact Map. }
  assert (Low : limit (call_machine root) - stack_slack <= stack s + 8).
  { pose proof (exit_limit _ _ _ Area) as Low. pose proof (exit_nonneg _ _ _ Area).
    destruct (chain_bounds _ _ _ _ _ _ Chain) as (_ & Lim & _). unfold at_slot in Low. unfold stack_slack. lia. }
  assert (Continue : exists inner resume, s = call_machine inner /\ borrowed root inner /\
    line_at a (caller_pc s) = Some resume /\
    forall v x cap lw, body_value ge (view (lo_place lo f) st) f j x cap -> SelectRuntime.home_lower w K m ro u lw cap ->
    (forall p, p < tls s + 16 \/ tls s + 24 <= p -> bytes v p = bytes u p) ->
    mapped v = mapped u -> get_reg S64 RAX v = 0 ->
    result_half false (clear_half (fn_ret f) false) (staged (fn_ret f) v) = x ->
    result_half true (clear_half (fn_ret f) true) (staged (fn_ret f) v) = lw ->
    stack v = wrap S64 (stack s + 8) -> get_reg S64 RBP v = get_reg S64 RBP s -> top_link s v = top_link s s ->
    (forall r, In r callee_saved_hregs -> get_reg S64 (home_register r) v = get_reg S64 (home_register r) s) ->
    run (cut resume) ret resume v).
  { destruct Cases as [Adapter|[Thunk|Promoted]].
    - destruct Adapter as (inner & caller & d & resume & parent & before & ls & Eq & Borrow & Apart & Pending & (pl & Plan & Ctx) & Home & Window & Link &
        Framed & NZ & Back & Normal & Objects & Point & Old). subst pd.
      unfold adapter_window in Window. destruct (Abi.generic_result _) as [need cells] eqn:Pair in Window.
      destruct Window as (_ & _ & res & done & retok & exc & finish & last & Res & _ & Kind & Address & Tail).
      exists inner,resume. refine (conj Eq (conj Borrow (conj Address _))).
      intros v x cap lw. refine (BufferedConvert.finish_adapter E w md os a ge route c root l pc s parent before u caller pl lf cs m after locals fuel f st b j d links ls K ro arrays resume v x cap lw
      (stack_bytes (SelectHomes.stack_words f)) false Pop Gone Rows History Bank
      Unique Test Now Local _ Waiting Origins Slots Free Chain Child Limit Apart Plan Ctx
      (BufferedResume.public_saved _ _ _ a _ _ _ _ _ Ready Exit Objects) Home _ _ Framed NZ Back (conj Normal (conj (proj1 (proj1 Objects)) (conj Negative Point))) (Old after fuel) Low).
      + destruct Roots; constructor; assumption.
      + rewrite Pair. exists res,done,retok,exc,finish,last. cbn [save_size]. rewrite Z.add_0_r. exact (conj Res (conj Kind Tail)).
      + destruct Link as (Susp & Drop & _ & Gap & BX & Save). unfold saved_link. cbn [save_size]. rewrite Z.add_0_r.
        refine (conj Susp (conj _ (conj Gap (conj BX (conj Save I))))). lia.
    - destruct Thunk as (inner & caller & d & last & parent & before & ls & entry & mid & outgoing & alloc & drop & Eq & Borrow & Apart & Pending & TypeF & _ & Saved & Link & Window & Framed & NZ & Back & Normal & Objects & Old).
      subst pd. specialize (Saved after fuel). pose proof Saved as (_ & _ & _ & _ & Point & PC & _).
      pose proof Window as (res & srcs & done & out & retok & exc & resume & retpc & exit & _ & _ & _ & _ & Address & _).
      exists inner,resume. refine (conj Eq (conj Borrow (conj Address _))).
      intros v x cap lw Value Root Bytes Same Clear Data Shadow SP BP Top Regs.
        assert (NoLane : double_result (fn_ret f) = false) by
          (rewrite TypeF; destruct d as [[n|]|n]; cbn [SelectResult.result_type destination_type]; try destruct (temp_is_w caller n); reflexivity).
        unfold staged in Data,Shadow. rewrite NoLane in Data,Shadow.
        refine (RootBack.thunk_back_with md os a (BufferedTransport.local route) root ge (fun _ => leaf c) ret lf _ cs s u links parent before ls caller entry mid outgoing alloc drop d f v last x lw
          Unique (BufferedBuffer.space _ _ _ _ Ready) (BufferedBuffer.word _ _ _ _ Ready) Chain Link Window TypeF PC Apart Low ltac:(unfold backed; rewrite Same; exact BackU) Bytes Clear Data Shadow SP BP Regs _ resume Address).
        intros y Agree Pages FrameBP Stack Registers Zero Words.
        assert (Size : forall sh, wrap S64 (result_half sh (clear_half (fn_ret f) sh) v) = result_half sh (clear_half (fn_ret f) sh) v).
        { intro sh. unfold result_half. destruct (clear_half (fn_ret f) sh); [reflexivity|apply wrap_small,get_reg_range]. }
        destruct (chain_bounds _ _ _ _ _ _ Chain) as (_ & _ & Thread).
        refine (BufferedThunkFinish.finish_thunk E w md os a ge route c root l pc s parent before u entry mid caller lf cs m after locals fuel f st b j d outgoing alloc drop links ls K ro arrays last y x cap lw
          Pop Gone Rows History Bank Test Now Local _ Waiting Slots Free Chain Child Limit Apart Low (BufferedResume.public_saved _ _ _ a _ _ _ _ _ Ready Exit Objects) Saved Link Framed NZ Back
          (conj Normal (conj (proj1 (proj1 Objects)) (conj Negative Point))) (Old after fuel) TypeF Value Root _ (eq_trans Pages Same) _ FrameBP Stack Registers Zero _ _).
        * destruct Roots; constructor; assumption.
        * intros p Away N. rewrite Agree by exact N. now apply Bytes.
        * rewrite <- Top. apply read_at_agree. intros i I. cbn in I. apply Agree. unfold cc,cc_at. lia.
        * intro Nonvoid. rewrite <- Data, <- (Size false),Data. destruct d as [[n|]|n]; tauto.
        * intros n ->. rewrite <- Shadow, <- (Size true),Shadow. exact (proj2 Words).
    - destruct Promoted as (inner & caller & d & resume & parent & before & ls & Eq & Borrow & Apart & Variadic & Pending &
        (pl & Plan & Ctx) & Home & Window & Susp & Drop & Align & Gap & BX & Save13 & Save12 & SaveBX &
        Framed & NZ & Back & Normal & Objects & Point & Old). subst pd.
      set (pop := stack_bytes (Z.of_nat (List.length (Abi.fast_params (fn_params f)) - 2))) in *.
      unfold promoted_window in Window. destruct (Abi.generic_result _) as [need cells] eqn:Pair in Window.
      destruct Window as (res & done & retok & exc & finish & last & Res & _ & Kind & Address & Tail).
      exists inner,resume. refine (conj Eq (conj Borrow (conj Address _))).
      intros v x cap lw. refine (BufferedConvert.finish_adapter E w md os a ge route c root l pc s parent before u caller pl lf cs m after locals fuel f st b j d links ls K ro arrays resume v x cap lw pop true
        Pop Gone Rows History Bank Unique Test Now Local _ Waiting Origins Slots Free Chain Child Limit Apart Plan Ctx
        (BufferedResume.public_saved _ _ _ a _ _ _ _ _ Ready Exit Objects) Home _ _ Framed NZ Back (conj Normal (conj (proj1 (proj1 Objects)) (conj Negative Point))) (Old after fuel) Low).
      + destruct Roots; constructor; assumption.
      + rewrite Pair. exists res,done,retok,exc,finish,last. cbn [save_size].
        replace (stack s+pop+16+16) with (stack s+pop+32) by lia. refine (conj Res (conj _ Tail)). cbn in Kind |- *. tauto.
      + refine (conj Susp (conj Drop (conj _ (conj BX (conj _ (conj Save13 _)))))); cbn [save_size].
        * lia.
        * replace (stack s+pop+16+8) with (stack s+pop+24) by lia. exact SaveBX.
        * replace (stack s+pop+8+8) with (stack s+pop+16) by lia. exact Save12. }
  destruct Continue as (inner & resume & -> & Borrow & Address & Done).
  assert (Null : SelectRuntime.home_lower w K m ro u 0 CNone) by (apply null_home; reflexivity).
  assert (Run : fragment result a inner ge lo
      (fun dst next v => dst = Some (Resume resume) /\ run (cut resume) next resume v) lines pc l u).
  { unfold lines. destruct Input as [(-> & -> & TypeF)|[(src & x & lw & cap & -> & -> & TypeF & Pair & Value & Root)|
      [(src & x & -> & -> & TypeF & Word)|(half & src & x & -> & -> & TypeF & Word)]]].
    - eapply numeric_exit; [exact Frame|exact Area|exact Address|].
      intros v Same Bytes Clear D C _ SP BP Top Regs. exists ret. split; [exact Skip|]. split; [reflexivity|].
      refine (Done v 0 CNone 0 _ Null Bytes Same Clear _ _ SP BP Top Regs); unfold body_value; rewrite TypeF; auto.
    - refine (SelectResult.numeric_pair a inner ge lo pc resume rc b src u x lw l ret _ Skip Frame Area Pair Address _).
      intros v Same Bytes Clear D C SP BP Top Regs. exists ret. split; [apply rt_refl|]. split; [reflexivity|].
      refine (Done v (wrap S64 x) cap lw _ Root Bytes Same Clear _ _ SP BP Top Regs); unfold body_value; rewrite TypeF; eassumption.
    - refine (SelectLaneReturn.return_lane a inner ge lo pc resume f st locals b src l lf _ cs m fuel rc u x Amd64Xmm.DoubleLane _ Skip Frame Area Word Address _).
      intros v Bytes Same Clear Value SP BP Top Regs. exists ret. split; [apply rt_refl|]. split; [reflexivity|].
      refine (Done v (wrap S64 (xmm_bits v XMM0)) CNone 0 _ Null Bytes Same Clear _ _ SP BP Top Regs);
        unfold body_value; rewrite TypeF; try reflexivity; try exact (conj Value eq_refl).
      change (get_reg S64 RDX (set_reg S64 RDX (wrap S64 (xmm_bits v XMM0)) v) = wrap S64 (xmm_bits v XMM0)).
      rewrite get_set_reg_same by easy. apply wrap_wrap.
    - refine (return_scalar a inner ge lo pc resume f st locals b src l lf _ cs m fuel rc u x half _ Skip Frame Area Word Address _).
      intros v (Bytes & Same & Clear & Value & SP & BP & Top & Regs). exists ret. split; [apply rt_refl|]. split; [reflexivity|].
      refine (Done v (get_reg S64 RDX v) CNone 0 _ Null Bytes Same Clear _ _ SP BP Top Regs);
        unfold body_value; rewrite TypeF; destruct half; auto. }
  pose proof (nested_fragment (BufferedBase.local E w ge) md root inner _ _ _ a ge lo _ lines pc l u resume Chain Borrow Address Run) as Whole.
  destruct (BufferedBase.lookup _ _ _ _ how _ _ _ Exit) as (apc & Addr & Lookup).
  pose proof (BufferedSegment.adapter_fragment (BufferedBase.local E w ge) c root a ge lo _ lines pc l u apc
    (BufferedBase.private_root _ _ _ _ Ready) (eq_trans (f_equal (line_at a) Addr) Lookup) Whole) as Both.
  apply BufferedSegment.provider. destruct lines; [contradiction|].
  refine (RootSegment.placed_local route c ge lo cut leaf _ _ l _ _ _ _ _ Stay (rt_refl _ _ _) Here eq_refl Interior Both).
  intros dst next v i _ [-> End] Dst. change (i = resume) in Dst. subst i.
  exact (BufferedTransport.lift route E result ge lo cut leaf c root _ _ _ _ (BufferedBase.private_root _ _ _ _ Ready) End).
Qed.
End Return.
