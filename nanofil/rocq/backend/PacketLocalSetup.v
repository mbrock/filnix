(** When the tag misses, a private body rewrites the thread's argument
    buffer. The public entry owns those bytes and supplies their mapping. *)

From Stdlib Require Import List ZArith Relations Lia.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditCompiler Amd64File
  Amd64StaticUsesLines Amd64LoopGuard Located LocatedAllocation Gimso SelectRep SelectStack SelectCall
  SelectReturn SelectDriver SelectInv SelectLocal SelectFragment SelectFile SelectInvoke SelectPacket
  SelectSpill SelectGenericSend SelectGenericSetup SelectAdapterCall SelectRoutes.
From Backend Require SelectRuntime SelectRetained SelectGenericCaller ImageLibraryLines
  BufferedBase FixedSender BufferEntry BufferedSegment RootSegment PacketTransfer.
From Backend Require Import SelectRouting EmitInst.
From Backend Require Import SelectImport.
From Backend Require LocalNamedPath BufferedPush.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma setup_segment_by {OutsideStep : OpenIR.effect} {how : BufferedOrigin.binding} w md os {rt} (a : addresses rt (output_lines os)) ge (mode : routing a) c inner s u l pc pl rc off base e R args xs zs
    (after : function_call -> lconfig -> nat -> machine -> Prop) :
  let outer := call_machine c in let lo := layout_of md in let f := lf_fn (lc_frame l) in
  let sy := Abi.module_symbols md in let lines := setup rc args in let last := (pc + length lines)%nat in
  BufferedBase.setup w md c inner -> BufferedBase.anchor w md os a how c inner u ->
  FixedSender.backed c u -> SelectRetained.resident w md c l u -> active_frame w md os a inner s l u ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc -> rc_framed rc = true ->
  slot (rc_cx rc) KAux = Some off -> 8 <= off <= depth rc -> contents s u off = base -> wrap S64 base = base ->
  packed rc s u e R (buffer_args args) xs zs -> (length args <= 32)%nat -> placed_at (output_lines os) pc (lines ++ [generic_line]) ->
  (forall i, (pc < i <= last)%nat -> cuts os md i = false) ->
  reaches mode c pc u -> (forall v, reaches mode c last v -> prepared s u v base args -> packet_at inner R v 0 (buffer_args args) xs -> FixedSender.backed c v ->
    SelectRuntime.represents_memory w v (lc_mem l) -> nth_error (output_lines os) last = Some generic_line ->
    run_by mode (OutsideStep:=OutsideStep) BufferEntry.owned (BufferedBase.checked OutsideStep w ge) ge lo (cuts os md) after c false l last v) ->
  run_by mode (OutsideStep:=OutsideStep) BufferEntry.owned (BufferedBase.checked OutsideStep w ge) ge lo (cuts os md) after c false l pc u.
Proof.
  intros outer lo f sy lines last Ready Anchor Back Roots State Plan Ctx Framed Aux Range Word Small Given Size Here Inside Reach Next.
  pose proof (BufferedBase.public _ _ _ _ Ready) as Public.
  pose proof (BufferedBase.private_root _ _ _ _ Ready) as Loan.
  pose proof Loan as (Top & _ & Thread & Floor & _).
  destruct (BufferedBase.lookup _ _ _ _ _ _ _ _ Anchor) as (apc & PC & Lookup).
  pose proof (BufferedBase.local OutsideStep w ge) as LocalExit.
  set (result := BufferedBase.checked OutsideStep w ge) in *.
  destruct (placed_split _ _ _ _ Here) as [Start Call]. destruct (placed_cons _ _ _ _ Call) as [Line _].
  pose proof State as [(p & z & P0 & A & Body) _ Area _ [ls [Chain Count]] _ Cont Align Limit _].
  change (Abi.lower_function sy f = Some p) in P0. rewrite Plan in P0. injection P0 as <-.
  change (allocated_context sy f pl = Some z) in A. rewrite Ctx in A. injection A as <-.
  specialize (Area _ _ Plan Ctx). pose proof (body_frame _ _ _ _ _ Body) as Frame.
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Same & TLS).
  destruct (exit_link _ _ _ Area Framed) as (_ & d & Slot & Bound).
  destruct (current_call w md os a inner s f (lc_callers l) Cont) as (parent & Eq & Borrow).
  assert (Bounds : within (PacketTransfer.physical c) s).
  { change (within c s). split; [lia|now rewrite Same]. }
  assert (ThreadEq : tls s = tls (call_machine c)) by now rewrite TLS.
  assert (Mapped : backed (PacketTransfer.physical c) u).
  { unfold FixedSender.backed,BufferedOrigin.lent in Back. rewrite (proj1 Public) in Back. exact Back. }
  pose proof (BufferedBase.limits _ _ _ Public) as (_ & _ & _ & _ & Space & _).
  assert (Nonempty : lines <> []).
  { unfold lines,setup. intro E. repeat apply app_eq_nil in E as [_ E]. discriminate. }
  assert (Len : length (buffer_args args) = length args) by (unfold buffer_args; apply length_map).
  set (post := fun (dst : option target) cfg v => dst = None /\ cfg = l /\ prepared s u v base args /\ packet_at inner R v 0 (buffer_args args) xs).
  assert (Run : fragment result a parent ge lo post lines pc l u).
  { pose proof (run_setup a parent lo l rc u d off base e R (buffer_args args) xs zs (PacketTransfer.physical c)) as Send. cbn zeta in Send. rewrite <- Eq in Send.
    specialize (Send Area Frame Framed Bounds ThreadEq Space Mapped Slot Bound Aux Range Word Small Given ltac:(lia)).
    unfold prepared in Send. rewrite SelectGenericCaller.same_setup,Len in Send.
    eapply trace_fragment; [exact Nonempty|exact Send|]. intros v [Prep Packet]. exists l. split; [apply rt_refl|].
    split; [reflexivity|]. split; [reflexivity|]. split; [exact Prep|].
    eapply move_packet with (c:=parent) (u:=v); [now rewrite <- Eq|intros; reflexivity|lia|lia|exact Packet]. }
  assert (Outer : fragment result a inner ge lo post lines pc l u).
  { destruct Borrow as [->|[Borrow [at' Local]]]; [exact Run|]. rewrite Eq in Chain,Local.
    eapply (nested_fragment LocalExit); [exact Chain|exact Borrow|exact Local|exact Run]. }
  assert (Open : cuts os md last = false) by (apply Inside; unfold last; destruct lines; [contradiction|cbn [length]; lia]).
  assert (Stay : stays_on mode lines).
  { apply ImageLibraryLines.plain. unfold lines,setup. rewrite !ImageLibraryLines.append.
    split.
    - clear -rc args. induction (Abi.generic_args args) as [|[i k [v|j] low] cells IH]; [reflexivity| |].
      all: cbn [flat_map]; apply ImageLibraryLines.append; split; [|exact IH].
      + unfold rgeneric_call_arg. rewrite !ImageLibraryLines.append. split; [apply ImageLibraryLines.load_value|].
        split; [destruct low as [[p|p]|]; try reflexivity; unfold rlower_load,lower_load,slot_load,with_slot; destruct p; try reflexivity; destruct (slot _ _); reflexivity|].
        split; [unfold slot_load,with_slot; destruct (slot _ _); reflexivity|unfold cell_stores; destruct (i <? inline_cells); reflexivity].
      + reflexivity.
    - unfold slot_load,with_slot. destruct (slot (rc_cx rc) KThread), (slot (rc_cx rc) KAux); repeat split. }
  destruct lines; [contradiction|].
  refine (RootSegment.placed_local (OutsideStep:=OutsideStep) mode c ge lo (cuts os md) after _ last l _ _ _ _ _
    Stay (rt_refl _ _ _) Start eq_refl ltac:(intros; apply Inside; lia)
    (LocalNamedPath.follows_by a ge lo c (result:=result) mode post _ _ _ _ _ Stay Start eq_refl Reach (BufferedSegment.adapter_fragment LocalExit c inner a ge lo _ _ _ _ _ apc Loan ltac:(now rewrite PC) Outer))).
  intros dst cfg v i _ [(-> & -> & Prep & Packet) Path] To. specialize (Path i To). change (i = last) in To. rewrite To in Path |- *. rewrite Open.
  pose proof Prep as [Map [_ [_ [_ [Bytes _]]]]]. apply Next; try assumption.
  - unfold FixedSender.backed. now rewrite Map.
  - destruct Roots as (K & ro & arrays & Heap & _).
    refine (proj1 (SelectRetained.entry_stable _ _ _ (BufferedBase.preserve _ _ _ Public) _ v _ (SelectRetained.history_at _ _ _ _ _ _ _ _ Heap) _)).
    intros x Away. split; [apply Bytes; unfold cc; rewrite ThreadEq; intro Hit; apply Away; right; now right|now rewrite Map].
Qed.
Lemma adapter_room public w md os {rt} (a : addresses rt (output_lines os)) c s l u pl rc :
  let outer := call_machine c in let sy := Abi.module_symbols md in let f := lf_fn (lc_frame l) in
  BufferedBase.setup w md public c -> FixedSender.backed public u -> active_frame w md os a c s l u ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc -> rc_framed rc = true -> depth rc mod 16 = 0 ->
  tls s = tls outer /\ 0 <= limit outer - stack_slack /\ limit outer <= stack u <= stack outer.
Proof.
  intros outer sy f Ready Back State Plan Ctx Framed Depth.
  destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & _).
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Same & TLS). fold outer in High,Same,TLS.
  split; [exact TLS|]. split.
  { unfold outer. rewrite (proj1 (proj2 (proj2 (proj2 (BufferedBase.private_root _ _ _ _ Ready))))). exact (proj1 (BufferedBase.limits _ _ _ (BufferedBase.public _ _ _ _ Ready))). }
  pose proof (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) as Area.
  destruct (here _ _ _ _ _ _ _ _ State) as (p & z & P0 & A & Body).
  change (Abi.lower_function sy f = Some p) in P0. rewrite Plan in P0. injection P0 as <-.
  change (allocated_context sy f pl = Some z) in A. rewrite Ctx in A. injection A as <-.
  destruct (BufferedPush.call_space _ _ _ _ _ _ _ _ _ Ready Back Chain (body_frame _ _ _ _ _ Body) Area Framed
    (entry_aligned _ _ _ _ _ _ _ _ State) Depth) as (Range & Floor & _). lia.
Qed.
