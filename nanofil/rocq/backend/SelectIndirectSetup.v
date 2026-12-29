(** The caller loads the argument registers before it reads the fast
    entry address. An imported function uses the same registers as a
    local function, but the call ends the local instruction sequence. *)

From Stdlib Require Import String List ZArith Relations Lia.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditCompiler Amd64File
  Amd64StaticUsesLines Amd64LoopGuard Located LocatedAllocation Gimso SelectRep SelectStack SelectCall
  SelectReturn SelectDriver SelectInv SelectLocal SelectFragment SelectFile SelectInvoke SelectPacket
  SelectFastCall SelectRoutes SelectReservation SelectSpill SelectMixedWire SelectMixedLoad SelectMixedSend SelectMixedCaller.
From Backend Require SelectMixed SelectTrace EmitInst.
From Backend Require SelectRuntime SelectRetained.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition fast_send rc ws := setup rc ws ++ EmitInst.entry_call (rc_cx rc) Plan.Registers None (reservation ws).

Lemma split_send rc ws : rfast_call rc Plan.Registers ws None = fast_send rc ws ++ release (reservation ws).
Proof.
  destruct (caller_lines rc ws (locations ws) 0 []) as [Stack Reg].
  unfold fast_send,setup,rfast_call,reservation. unfold locations in *.
  destruct (typed_locations ws Plan.Registers) as [[ls ns] nx]. cbn [fst snd rev app] in *.
  rewrite Stack,Reg. unfold reserve,release. now rewrite <- !app_assoc.
Qed.

(** A call of free sends just one pointer. Its helper contract uses
    equality of the whole byte map, so for an empty stack packet we
    show that the caller runs only the register moves. *)
Lemma argument_trace {rt code} (a : addresses rt code) c lo l rc u e R args xs zs :
  let s := call_machine c in let ws := Abi.fast_args args in let pop := reservation ws in
  exit_area rc s u -> frame rc s u -> packed rc s u e R args xs zs ->
  0 <= pop <= stack_slack - 16 -> pop <= stack u -> limit s <= stack u -> stack u <= stack s ->
  (forall p, stack u - pop <= p -> p+8 <= stack u -> accessible S64 p u = true) ->
  trace a c lo l (setup rc ws) u (fun v => sources_intact rc s u v /\ stack v = stack u - pop /\
    (forall p, p < stack v \/ stack u <= p -> bytes v p = bytes u p) /\
    (pop = 0 -> bytes v = bytes u) /\ packet ws zs v (stack v)).
Proof.
  intros s ws pop Area Frame Given Room Enough Low High Access.
  assert (Values : SelectMixed.mixed rc s u e R args xs zs).
  { clear -Given. induction Given; [constructor|destruct half; eapply SelectMixed.scalar; eauto; reflexivity|now apply SelectMixed.pointer]. }
  pose proof (argument_loads a c lo l rc u _ _ _ _ _ Area (proj1 Frame) Values) as Loads.
  pose proof (SelectMixed.mixed_fit _ _ _ _ _ _ _ _ Values) as Fits. fold ws in Loads,Fits.
  pose proof (proj1 (proj2 Frame)) as Floor. rewrite <- (app_nil_r (setup _ _)).
  destruct (Z.eq_dec pop 0) as [Zero|Wide].
  2: { eapply trace_app; [apply (build_packet a c lo l rc u ws zs Loads Fits); fold s pop; auto; lia|].
       intros v (Intact & SP & Bytes & Packet). split; [exact Intact|]. split; [exact SP|].
       split; [exact Bytes|]. split; [contradiction|exact Packet]. }
  destruct (wire_layout ws) as (ND & Shape & _ & _ & Range).
  assert (NoStack : forall i, ~ In (LocStack i) (locations ws)) by (intros i InL; specialize (Range i InL); unfold pop in Zero; lia).
  assert (Empty : emit_args stack_lines (Caller rc) 0 ws (locations ws) = [] /\
    Forall2 (stacked u (stack u)) (combine ws (locations ws)) zs).
  { clear -Fits Shape NoStack. revert Shape NoStack. generalize (locations ws),0.
    induction Fits; intros ls j Shape NoStack; inversion Shape as [|? loc ? rest Lane Tail]; subst; [split; constructor|].
    destruct loc as [r|xmm|i]; [| |exfalso; apply (NoStack i); now left].
    all: destruct (IHFits rest (j+1) Tail ltac:(intros i Hx; apply (NoStack i); now right)) as [A B];
      split; [exact A|constructor; [exact I|exact B]]. }
  unfold setup. fold pop. rewrite Zero,(proj1 Empty). cbn [reserve app].
  eapply trace_app; [refine (registers a c lo l u (stack u) (Caller rc) (stack u) ws zs Fits 0 _ u ND Shape _ _ (proj2 Empty))|].
  - exact (home_supply a c lo l rc u u ws zs ltac:(fold s; lia) eq_refl eq_refl (fun _ _ => eq_refl) Loads Fits 0).
  - repeat split; intros; reflexivity.
  - intros v [(B & M & G & _) Packet]. assert (SP : stack v = stack u) by (apply G; cbn; intuition discriminate).
    cbn [trace]. split.
    + apply (intact_homes c rc u v); [fold s; lia|exact M|now rewrite B|intros r H; apply G; cbn [In] in *; tauto].
    + rewrite SP,Z.sub_0_r,B. auto.
Qed.

Lemma fast_segment {result : FileCall.exit_contract} (LocalExit : SelectCall.local_exit result) {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge hs c s u l pc pl rc off base e R args xs zs
    (after : function_call -> lconfig -> nat -> machine -> Prop) :
  let lo := layout_of md in let f := lf_fn (lc_frame l) in let sy := Abi.module_symbols md in
  let ws := Abi.fast_args args in let pop := reservation ws in let lines := fast_send rc ws in let last := (pc + length lines)%nat in
  SelectRuntime.ready w md c -> backed c u -> SelectRetained.resident w md c l u -> active_frame w md os a c s l u ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc -> rc_framed rc = true ->
  slot (rc_cx rc) KAux = Some off -> 8 <= off <= depth rc -> contents s u off = base ->
  packed rc s u e R args xs zs -> 0 <= pop <= stack_slack - 16 -> placed_at (output_lines os) pc lines ->
  (forall i, (pc < i < last)%nat -> cuts os md i = false) ->
  (forall j v, let t := prepare_fast (tls s) base v in S j = last -> SelectRuntime.represents_memory w t (lc_mem l) ->
    sources_intact rc s u v -> stack v + pop = stack u ->
    (forall p, p < stack v \/ stack u <= p -> bytes v p = bytes u p) -> (pop = 0 -> bytes v = bytes u) ->
    (forall k, packet ws zs (push_address t k) (stack (push_address t k)+8)) ->
    nth_error (output_lines os) j = Some indirect_line -> cuts os md j = false ->
    segment FileCall.owned result a hs ge lo (cuts os md) after c false l j t) ->
  segment FileCall.owned result a hs ge lo (cuts os md) after c false l pc u.
Proof.
  intros lo f sy ws pop lines last Ready Back Roots State Plan Ctx Framed Aux Range Word Given Room Here Inside Next.
  pose proof State as [(p & z & P0 & A & Body) Area _ [ls [Chain Count]] _ Cont Align Limit _].
  change (Abi.lower_function sy f = Some p) in P0. rewrite Plan in P0. injection P0 as <-.
  change (allocated_context sy f pl = Some z) in A. rewrite Ctx in A. injection A as <-.
  specialize (Area _ _ Plan Ctx). pose proof (body_frame _ _ _ _ _ Body) as Frame.
  destruct (exit_link _ _ _ Area Framed) as (_ & d & Slot & Bound).
  destruct (current_call w md os a c s f (lc_callers l) Cont) as (parent & Eq & Borrow).
  set (prefix := setup rc ws ++
    [ins "mov" "q" [Layout.mem (-d) "rbp";reg "rdi"];ins "mov" "q" [Layout.mem (-off) "rbp";reg "rsi"]]).
  assert (Lines : lines = prefix ++ [indirect_line]).
  { unfold lines,fast_send,prefix,EmitInst.entry_call,slot_load,with_slot.
    rewrite Slot,Aux,<- app_assoc. reflexivity. }
  rewrite Lines in Here. destruct (placed_split _ _ _ _ Here) as [Start Call].
  destruct (placed_cons _ _ _ _ Call) as [At _].
  assert (Length : (2 <= length prefix)%nat) by (unfold prefix; rewrite length_app; cbn [length]; lia).
  assert (End : S (pc + length prefix) = last) by (unfold last; rewrite Lines,length_app; cbn [length]; lia).
  pose proof (proj1 (chain_bounds _ _ _ _ _ _ Chain)) as High.
  pose proof (proj1 (proj2 (chain_bounds _ _ _ _ _ _ Chain))) as SameLimit.
  assert (Bottom : 0 <= limit (call_machine c) - stack_slack).
  { destruct (SelectRuntime.ready_at _ _ _ Ready) as [[_ (spec & world & _ & _ & _ & Init & (_ & _ & _ & Low & _) & _)] _]. now rewrite Init. }
  pose proof (exit_limit _ _ _ Area) as Low. rewrite <- (proj1 (proj2 Frame)) in Low.
  assert (Ceiling : stack u <= stack s) by (rewrite (proj1 (proj2 Frame)); unfold at_slot; pose proof (exit_nonneg _ _ _ Area); lia).
  set (post := fun (dst : option target) cfg t => dst = None /\ cfg = l /\ exists v,
    t = prepare_fast (tls s) base v /\ sources_intact rc s u v /\ stack v = stack u - pop /\
    (forall p, p < stack v \/ stack u <= p -> bytes v p = bytes u p) /\
    (pop = 0 -> bytes v = bytes u) /\ packet ws zs v (stack v)).
  assert (Run : fragment result a parent ge lo post prefix pc l u).
  { pose proof (argument_trace a parent lo l rc u e R args xs zs) as Send.
    cbn zeta in Send. rewrite <- Eq in Send. fold ws pop in Send.
    specialize (Send Area Frame Given Room ltac:(lia) Low Ceiling ltac:(intros; apply (SelectTrace.stack_word _ _ _ _ _ Ready Back); lia)).
    apply (trace_fragment a parent lo l ge pc prefix u (fun t => post None l t));
      [intro E; rewrite E in Length; cbn in Length; lia| |intros; exists l; split; [apply rt_refl|assumption]].
    unfold prefix. eapply trace_app; [exact Send|]. intros v (Intact & SP & Bytes & Same & Packet).
    pose proof Intact as (Cells & M & BP & _). rewrite (proj1 Frame) in BP.
    assert (Thread : contents s v d = tls s).
    { rewrite Cells by exact Bound. apply (proj2 (proj2 (proj2 (proj2 Frame)))). right. right. left. now exists d. }
    rewrite Eq in Area,BP,Thread.
    destruct (read_saved a parent lo l rc u Area v d "rdi" RDI _ Bound eq_refl BP M Thread)
      as (op & suf & operands & Line & Safe & Step). injection Line as <- <- <-.
    split; [exact Safe|]. intros h i. eexists. split; [apply Step|].
    eapply trace_move; [apply (read_saved a parent lo l rc u Area (set_reg S64 RDI (tls (call_machine parent)) v) off "rsi" RSI base Range eq_refl BP M)|].
    - rewrite <- Eq. change (contents s v off = base). now rewrite Cells.
    - split; [reflexivity|]. split; [reflexivity|]. exists v. rewrite <- Eq. split; [reflexivity|]. auto 8. }
  assert (Outer : fragment result a c ge lo post prefix pc l u).
  { destruct Borrow as [->|[Borrow [at' Local]]]; [exact Run|]. rewrite Eq in Chain,Local.
    eapply (nested_fragment LocalExit); [exact Chain|exact Borrow|exact Local|exact Run]. }
  assert (Open : cuts os md (pc + length prefix) = false) by (apply Inside; lia).
  destruct prefix; [cbn in Length; lia|].
  refine (placed_continuation FileCall.owned result a hs c ge lo (cuts os md) after post _ l _ _ _ _ _
    (rt_refl _ _ _) Start eq_refl ltac:(intros; apply Inside; lia) Outer).
  intros dst cfg t i _ (-> & -> & v & -> & Intact & SP & Bytes & Same & Packet) To.
  cbn [destination] in To. subst i. rewrite Open. apply Next; try assumption; try lia.
  - destruct Roots as (K & ro & arrays & Heap & _).
    refine (proj1 (SelectRuntime.private_stable _ _ _ Ready _ (prepare_fast (tls s) base v) _ (SelectRetained.history_at _ _ _ _ _ _ _ _ Heap) _)).
    intros x X. split; [apply Bytes; lia|exact (f_equal (fun b => b x) (proj1 (proj2 Intact)))].
  - intro k. rewrite pushed_stack by (change (8 <= stack v); lia).
    replace (stack (prepare_fast (tls s) base v)-8+8) with (stack v) by (change (stack v = stack v-8+8); lia).
    eapply packet_change; [exact Packet| |reflexivity|].
    + intros r [<-|[<-|[<-|[<-|[]]]]]; reflexivity.
    + intros x X Y. unfold push_address. cbn [bytes set_reg set_bytes]. unfold write_at. rewrite write_bytes_outside; [reflexivity|].
      change (size_bytes S64) with 8%nat. change (stack (prepare_fast (tls s) base v)) with (stack v).
      rewrite wrap_small; [lia|]. pose proof (get_reg_range S64 RSP v). fold (stack v) in *. lia.
Qed.
