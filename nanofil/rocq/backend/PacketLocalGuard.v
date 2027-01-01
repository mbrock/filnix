(** A call through a function pointer leaves the original return
    address above three saved registers. The collector must find the
    caller's pointers there even if the adapter changes the result type. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps Dominance ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Machine Amd64Memory Amd64Flow
  Amd64File Amd64Procedure Amd64AuditCompiler Amd64StaticUsesLines Located LocatedAllocation Gimso
  SelectRep SelectStack SelectCall SelectDriver SelectRuntime SelectRetained SelectEntry SelectInv
  SelectLocal OpenIR OpenLocated OpenReplay SelectImportResult SelectImportRoots SelectStubLive
  SelectGenericSetup SelectVariadicSave SelectPromotionStart SelectMap.
From Backend Require SelectSuspended.
From Backend Require PacketLocalProtect BufferedBase BufferedPush BufferedBuffer LocalStart FixedSender.
Import ListNotations.
Local Open Scope Z_scope.

Lemma protect public w md os {rt} (a : addresses rt (output_lines os)) ge c l site pl rc s u ls K ro arrays v addr t base conv :
  let outer := call_machine c in let f := lf_fn (lc_frame l) in let m := lc_mem l in
  let entry := push_address v addr in let nodes := frame_link rc s :: ls in
  let lf := resume_frame_at site (lc_frame l) (lf_store (lc_frame l)) in
  let pd := mkPending (site_result site) conv in let cs := (lf,pd)::lc_callers l in
  program_ok md ge -> BufferedBase.setup w md public c -> honest w rt -> open_reached LinkedIR.E_boundary md ge public l ->
  invocation_at l site -> active_frame w md os a c s l u -> In (IFunc f) md -> SelectSuspended.call_suffix lf ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> depth rc mod 16 = 0 -> chain md outer (lc_callers l) s u ls ->
  Forall2 (SelectSuspended.caller md rt u) (lc_callers l) ls -> retained_on w md public l u K ro arrays ->
  active_demands w md public l u K ro -> caller_demands w md public l u K ro -> FixedSender.backed public u ->
  mapped_slots w (call_machine public) K m u -> lock_state w (bytes u) (tls (call_machine public)) = released ->
  prepared s u v base (site_args site) -> protected entry t -> tls t = tls outer ->
  frame_link rc s <> 0 /\ frame_link rc s <> tls s + 16 /\
  suspended md outer (lc_callers l) s u ls rc entry entry /\ stack entry + 8 = stack u /\
  chain md outer cs entry entry nodes /\ Forall2 (SelectSuspended.caller md rt entry) cs nodes /\
  (chain md outer (lc_callers l) s u ls /\ waiting_all w md K m ro u (lc_callers l) ls /\ metadata_kept w (call_machine public) u) /\
  Forall2 (waiting w md K m ro entry) cs nodes /\ retained_on w md public l entry K ro arrays /\
  limit outer <= stack u <= stack outer /\ stack t mod 16 = 0 /\
  FixedSender.backed public t /\ retained_on w md public l t K ro arrays /\ lock_state w (bytes t) (tls (call_machine public)) = released /\
  top_link outer t = top_link entry entry /\ limit t = limit outer /\ helper_prefix public t /\
  callers_linked w outer t t /\ mapped_slots w (call_machine public) K m t /\
  forall x, stack entry <= x < stack outer+8 -> bytes t x = bytes entry x.
Proof.
  intros outer f m entry nodes lf pd cs Program Ready Honest Reach Site State Member Suffix Plan Ctx Framed Depth
    Chain Count Heap Active Older Back Slots Free (Map & Thread & _ & _ & Bytes & Regs) Save TLS.
  destruct (here _ _ _ _ _ _ _ _ State) as (p & z & P0 & A & Body).
  change (Abi.lower_function (Abi.module_symbols md) f = Some p) in P0. rewrite Plan in P0. injection P0 as <-.
  change (allocated_context (Abi.module_symbols md) f pl = Some z) in A. rewrite Ctx in A. injection A as <-.
  pose proof (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) as Area. pose proof (body_frame _ _ _ _ _ Body) as Frame.
  destruct (BufferedPush.call_space _ _ _ _ _ _ _ _ _ Ready Back Chain Frame Area Framed (entry_aligned _ _ _ _ _ _ _ _ State) Depth)
    as (Range & Floor & Align & _ & Apart & NZ & Sep & _).
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Limit & Parent). fold outer in High,Limit,Parent,Apart.
  assert (SP : stack v = stack u) by (apply Regs; now left).
  assert (Pos : stack entry = stack v-8) by (apply pushed_stack; lia).
  pose proof (private_bounds md f pl rc s u (proj1 Program) Member Plan Ctx Framed Area) as Bounds.
  assert (Kept : forall p, stack u <= p < stack outer + 8 \/ tls s <= p < tls s + 24 -> bytes v p = bytes u p).
  { intros p [P|P].
    + apply Bytes. unfold cc. rewrite Parent. intro Hit. apply (proj2 (proj2 (BufferedBuffer.space _ _ _ _ Ready) p Hit)). fold outer. unfold stack_slack. lia.
    + apply Bytes. unfold cc,cc_at. lia. }
  destruct (push_packet_frame md outer (lc_callers l) s u ls lf pd pl rc v addr Chain Plan Ctx Body ltac:(lia) ltac:(lia) Thread
    (fun p _ => Kept p) (Regs RBP ltac:(cbn; auto)) ltac:(intros r [<-|[<-|[<-|[<-|[<-|[]]]]]]; apply Regs; cbn; auto 8)
    ltac:(lia) (current_limit _ _ _ _ _ _ _ _ State) ltac:(rewrite (proj1 (proj2 Frame)); exact Bounds) ltac:(auto)) as [Saved Child].
  - rewrite Framed in Child. fold entry cs nodes in Child. fold entry in Saved.
    assert (Same : forall x, x < stack entry \/ stack u <= x -> ~ cc outer x -> bytes entry x = bytes u x).
    { intros x Out Away. unfold entry,push_address. cbn [bytes set_reg set_bytes].
      rewrite wrap_small by (pose proof (get_reg_range S64 RSP v); fold (stack v) in *; lia).
      unfold write_at. rewrite write_bytes_outside by (cbn; lia). apply Bytes. unfold cc. now rewrite Parent. }
    destruct (BufferedBase.private_root _ _ _ _ Ready) as (_ & _ & T0 & L0 & _). fold outer in T0,L0.
    destruct (PacketLocalProtect.adapter_stub_live LinkedIR.E_boundary w md os a ge public c l site pl rc s u ls entry K ro arrays Program Ready Honest Reach Site State Member
      Suffix Plan Ctx Framed Chain Count Saved Map ltac:(intros p P Away; apply Same; [exact P|unfold cc; now rewrite T0]) ltac:(unfold stack_slack; lia) Heap Active Older Back Slots Free)
      as (_ & New & Lock & Parents & Linked & Frames & All).
    split; [exact NZ|]. split; [exact Sep|]. split; [exact Saved|]. split; [lia|]. split; [exact Child|].
    split; [inversion Parents; constructor; assumption|]. split; [exact Frames|]. split; [inversion All; constructor; assumption|].
    split; [exact New|]. split; [lia|]. pose proof Save as (At & M & Keep & _). split.
    + replace (stack t) with (stack u-32) by lia. rewrite Zminus_mod,Align. reflexivity.
    + exact (LocalStart.start w md os rt a public c l s u entry t lf pd ls rc K ro arrays (proj1 Program) Ready Honest Back Member State Framed
        Saved Heap Slots Child Linked New Lock (fun p P => Same p (or_intror P)) Map
        ltac:(fold outer; unfold stack_slack; lia) TLS M ltac:(intros p _ Away; apply Keep; fold outer in Away; unfold stack_slack in Away; lia)).
Qed.
