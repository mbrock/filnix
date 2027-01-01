(** A buffered caller must resume after a library adapter returns. The adapter can also stop the call before
    it produces a reply. *)

From Stdlib Require Import String List ZArith Lia Relations.
From Stdlib Require Fin.
From Nanofil Require Import Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import SelectTerms Regs Amd64Word Amd64Memory Amd64Machine Amd64ProcedureLoop
  Amd64File Amd64Labels Amd64LoopGuard Amd64AuditCompiler Amd64AllocatedHome Amd64StaticUsesLines Located
  Gimso SelectRep SelectStack SelectCall SelectDriver SelectRuntime SelectInv SelectRetained
  SelectProjection SelectResult SelectAdapterFrame SelectAdapterCopy OpenIR OpenLocated OpenReplay
  SelectImport SelectImportResult SelectImportRoots SelectIndirectLink SelectIndirectFrame
  SelectIndirectEntry SelectImportLane SelectRouting SelectCrossEdge.
From Backend Require SelectGenericSend SelectSuspended SelectFreeLocated SelectMixed ColdOutsideInvoke
  ColdPacketOutsideBack BufferedOrigin BufferedBase BufferedPush PacketProtect PacketAdmit FixedSender Ledger BufferEntry SelectVariadicDepth SelectRun ImagePolicy
  OutsideRow Provider ColdLinked.
Import ListNotations.
Local Open Scope Z_scope.
Section Run.
Context {extra : list Values.ptr}.
Context {count:nat} (files : Fin.t count -> file) (locate : Z -> option (Fin.t count * nat))
  (i : Fin.t count) (w : world) (abort : string -> machine -> Provider.refusal -> Prop)
  (relocate:Fin.t count -> string -> option Z) (L:LinkedIR.links).
Let A := files i.
Let ge := env A.
Let md := program A.
Let lo := layout_of md.
Let E := ColdLinked.framed extra L.
Theorem run {how:BufferedOrigin.binding} os (a : addresses (rt A) (output_lines os)) (route:routing a) c root l call g generic key base sig pc v
    parent u pl rc dest xs zs exc retok finish :
  let outer := call_machine c in let lf := lc_frame l in let f := lf_fn lf in
  let pm := lo_place lo f in let args := site_args call in let n := site_name call in
  let code := output_lines os in let k := address_of a (S pc) in let entry := push_address v k in
  let b := Binding key g ge in let lines := copy_lines rc dest exc retok finish in
  let last := (S pc + length lines)%nat in let resume := resume_frame_at call lf (lf_store lf) in
  let R := fun lw cap => forall K ro, active_demands w md c l u K ro -> home_lower w K (lc_mem l) ro u lw cap in
  A = File md code (rt A) a ge (table A) ->
  (forall x t, SelectRun.leaves (policy_of route) x t = ImagePolicy.leaves files locate relocate i x t) ->
  balance w true c lf (lc_callers l) (lc_mem l) -> open_reached E md ge c l -> Ledger.account w (call_memory c) (lc_mem l) ->
  (local_objects f <> [] -> 2^47 <= fst (local_space w) /\ stable w) ->
  (is_free_name n = false -> forall d, saved_row (waiting_calls l call) d -> InitialCaps.sources_ok ge (map Values.WPtr extra ++ xs)%list (lc_mem l)) ->
  program_ok md ge -> BufferedBase.setup w md c root -> FixedSender.ready w md c how -> BufferedBase.anchor w md os a how c root u -> honest w (rt A) -> open_reached LinkedIR.E_boundary md ge c l -> open_replay LinkedIR.E_boundary md ge c l ->
  returns_outside a c /\ BufferedBase.support w md os a route c -> (exists start, label_pc code (call_label c) = Some start) ->
  active_frame w md os a root parent l u -> FixedSender.backed c u -> resident w md c l u -> frame_ready l ->
  SelectLocalState.live w md c l u -> In (IFunc f) md -> SelectSuspended.call_suffix resume ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> depth rc mod 16 = 0 -> dynamic_home pm rc dest -> site_result call = binding_of rc dest ->
  indirect_site ge (config_of lo l) call -> ge_free ge = free_res -> L ge n = None ->
  OutsideRow.row (E_roots extra) files locate i w abort n base g generic key OutsideRow.Adapter sig (site_result call) args ->
  ColdOutsideInvoke.success (extra:=extra) files i w n base g generic key (site_result call) args ->
  SelectMixed.mixed rc parent u (view pm (lf_store lf)) R args xs zs ->
  get_reg S64 RSI v = base -> represents_memory w v (lc_mem l) ->
  mapped v = mapped u -> stack v = stack u -> tls v = tls parent ->
  (forall x, ~ cc parent x -> bytes v x = bytes u x) -> get_reg S64 RBP v = get_reg S64 RBP u ->
  (forall r, In r callee_saved_hregs -> get_reg S64 (home_register r) v = get_reg S64 (home_register r) u) ->
  (S pc < length code)%nat -> nth_error code pc = Some generic_line -> unique_labels code = true ->
  (length args <= 32)%nat -> get_reg S64 RDX v = 8 * Z.of_nat (length args) ->
  SelectGenericSend.packet_at c R v 0 (buffer_args args) xs -> placed_at code (S pc) lines ->
  (forall j, (S pc <= j < last)%nat -> cuts os md j = false) -> channel_exit md os resume (lc_callers l) last ->
  run_by route (OutsideStep:=E) BufferEntry.owned (BufferedBase.checked E w ge) ge lo (cuts os md)
    (BufferedBase.either w md os a how E ge route c) c false l pc v.
Proof.
  intros outer lf f pm args n code k entry b lines last resume R Listing Policy Reserve Actual Trace Laws Sources Program Ready Facts Anchor Honest Reach Replay Outside Origin
    State Back (K & ro & arrays & Heap & Homes & [Active _] & Older & Slots & Lock) Control LocalState Member Suffix Plan Ctx
    Framed Depth Home Res Site Free Link Row Grant Given Base Hist Map SP Thread Bytes BP Regs Bound Line Unique Len Size Send Here Inside Exit.
  destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & Count).
  destruct (PacketProtect.protect w md os a ge c root l call b pl rc parent u ls K ro arrays v k key xs false Program Ready (BufferedBase.prior _ _ _ _ Ready) Honest Reach
    (SelectFreeLocated.invocation _ _ _ _ Site) State LocalState Homes Member Suffix Plan Ctx Framed Depth Chain Count Heap Active Older Back Slots Lock
    ltac:(unfold stack_slack; cbn; lia) eq_refl Map ltac:(now rewrite Z.add_0_r) Thread Bytes BP Regs)
    as (Saved & Child & Pos & Align & Low & Back' & Prior & Clear & Links & Context & [thread Reg]
      & Typed & Apart & Meta & Away & Frames & Window & Strict & Past & Rows & Pages & Live).
  fold entry in Saved,Child,Pos,Align,Low,Back',Prior,Clear,Context,Reg,Typed,Meta,Away,Live.
  pose proof (SelectMixed.mixed_values _ _ _ _ _ _ _ _ ge Given) as Args.
  set (J := SelectCrossMap.live w K entry (lc_mem l)) in Live.
  assert (Packet : SelectMixed.mixed rc parent u (view pm (lf_store lf)) (home_lower w J (lc_mem l) ro u) args xs zs).
  { clear -Given Live. induction Given; [constructor|now apply SelectMixed.scalar|]. apply SelectMixed.pointer; auto. }
  pose proof (SelectIndirectEntry.relocate _ _ _ _ _ _ _ R (fun lw cap H => H J ro Live) _ _ _ Send) as Sent.
  destruct (PacketAdmit.admit_indirect w md ge a c root l call b pc (frame_link rc parent::ls) K ro arrays v key xs thread _
    rc parent u _ zs false Program Facts Ready Reach Replay Bound Line (ex_intro _ xs Packet) (conj Len (conj Size Sent)) Child Low Align Back' Prior Clear Context Reg Typed Apart Meta Strict Past Rows Pages)
    as [(Cont & _ & Valid & Source & _ & Enter) Registered].
  assert (Nonnegative : 0 <= stack entry) by (apply (proj1 (get_reg_range S64 RSP entry))).
  pose proof (proj1 (chain_bounds _ _ _ _ _ _ Chain)) as High.
  pose proof (proj1 (BufferedBase.private_root _ _ _ _ Ready)) as Below. fold outer in Below,Low.
  change (stack entry + 8 + 0 = stack u) in Pos.
  assert (Space : limit v <= stack entry - 24 + SelectVariadicDepth.promotion_depth args).
  { assert (Same : limit v = limit parent).
    { unfold limit at 1. rewrite Thread, <- (SelectInv.current_limit _ _ _ _ _ _ _ _ State).
      apply read_at_agree. intros j J0. apply Bytes. unfold cc,cc_at. change (0 <= j < 8) in J0. lia. }
    destruct (here _ _ _ _ _ _ _ _ State) as (p & z & P0 & A0 & Body).
    change (Abi.lower_function (Abi.module_symbols md) f = Some p) in P0. rewrite Plan in P0. injection P0 as <-.
    change (allocated_context (Abi.module_symbols md) f pl = Some z) in A0. rewrite Ctx in A0. injection A0 as <-.
    destruct (BufferedPush.call_space _ _ _ _ _ _ _ _ _ Ready Back Chain (body_frame _ _ _ _ _ Body)
      (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) Framed (entry_aligned _ _ _ _ _ _ _ _ State) Depth) as (_ & Floor & _).
    destruct (SelectVariadicDepth.mixed_depth args Len) as (Out & Alloc & _). unfold SelectVariadicDepth.promotion_depth. lia. }
  refine (ColdOutsideInvoke.invoke_at files locate i w abort relocate BufferEntry.owned (BufferedBase.checked E w ge) L (cuts os md) _ c l base g generic key sig call xs pc v
    c how _ thread _ Row Grant Link _ Site Args Free Base Hist ltac:(lia) _ os a route Listing Policy Line _ Space Cont Valid Source Enter Registered _).
  - rewrite Res. destruct dest as [[[d|]|d]|[|] d|]; try exact I; try contradiction.
    cbn [binding_of result_binding destination_result]. destruct (temp_is_w rc d); exact I.
  - pose proof Saved as (_ & _ & [Above _] & _). left. fold outer. intuition lia.
  - replace (S pc) with (S pc + 0)%nat by lia. apply Here. unfold lines,copy_lines. destruct (Abi.generic_result _). reflexivity.
  - intros t o m Delivery Safe.
    exact (ColdPacketOutsideBack.back L w md os a ge route c root l call b xs o m parent u pl rc ls K ro arrays k entry key t dest (S pc) exc retok finish
      Program Ready Facts Anchor Links Honest Reach Replay Outside Origin Control Reserve Actual Trace Laws Plan Ctx Framed Home Res State Back Saved Pos Child Prior Away Frames Window
      Site LocalState Args Link Sources Context Delivery Safe Unique Here Inside Exit).
Qed.
End Run.
