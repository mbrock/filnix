(** The allocator takes the size and the thread pointer in registers.
    The adapter's private [[frame]] holds both inputs, while the public
    caller supplies the physical stack loan. *)
From Backend Require BufferedPollPrepare.
From Backend Require BufferedBase BufferedSegment BufferedFrame FixedSender FixedAnchor FixedPublic BufferedScan BufferedPins BufferedSaved.
From Backend Require BufferedOrigin.
From Stdlib Require Import List Bool String ZArith Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Emit EmitInst Fuse Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64AuditDecode
  Amd64AuditDecodeProof Amd64AuditEffect Amd64EmitStack Amd64File Amd64Poll Amd64Checks Amd64AuditRegisters
  Amd64AuditTransfer Amd64AuditCompiler Amd64StaticUsesLines Amd64Compiled Amd64Labels Amd64EmitListing
  Located LocatedAllocation Gimso SelectTerms SelectRep SelectFile SelectDriver SelectRuntime SelectRuntimePoll
  SelectRetained SelectStack SelectInv SelectRoutes SelectPoll SelectPollRoots SelectPollStep SelectFragment
  SelectWindows SelectLayout SelectMoves SelectReturn SelectSpill SelectFlightInputs Amd64AllocatedHome.
From Backend Require SelectPollFrame SelectExternal SelectAllocate SelectLet.
From Backend Require Import SelectRouting SelectAllocForm.
From Backend Require RootPollPrepare RootPollLines RootSaved PacketRoot ProviderRoot PacketTransfer BufferEntry ColdOrigin.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma permit {rt code} (a : addresses rt code) lo c l u line :
  permitted FileCall.owned a lo (PacketTransfer.physical c) l u line ->
  permitted BufferEntry.owned a lo c l u line.
Proof.
  intros (o & Decode & Permit). exists o. split; [exact Decode|].
  intros p n r Touch. destruct (Permit p n r Touch) as [[S|[T|[(_ & i & Bad & _)|Rest]]]|Other];
    [left; now left|left; right; now left|contradiction|left; right; right; now right|now right].
Qed.

(** The aligned allocator takes its third argument in EDX. The validator
    limits alignment to 4096 bytes, so the move preserves the full value. *)
Lemma alignment_move_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt code} (a : addresses rt code) c lo ge (mode : routing a) cut rep l pc v al tail :
  let run := run_by mode (OutsideStep:=OutsideStep) BufferEntry.owned result ge lo cut rep c in
  al <= 4096 -> reaches mode c (S (S pc)) v -> cut (S (S (S pc))) = false ->
  placed_at code (S (S pc)) ((if al >=? sixteen then [ins "mov" "l" [imm al; reg "edx"]] else []) ++ tail) ->
  (reaches mode c (call_at al pc) (arguments al v) -> placed_at code (call_at al pc) tail ->
    (if al >=? sixteen then reg64_at (arguments al v) RDX = al else al < 16) ->
    run false l (call_at al pc) (arguments al v)) -> run false l (S (S pc)) v.
Proof.
  intros run Bound Reach Open. unfold call_at,arguments. destruct (al >=? sixteen) eqn:E; intros Here Done.
  - apply Z.geb_le in E. unfold sixteen in E. destruct (placed_cons _ _ _ _ Here) as [Line Rest].
    destruct (small_constant a (PacketTransfer.physical c) lo l v al "edx" RDX ltac:(unfold two32; lia) eq_refl)
      as (op & suf & args & Eq & Permit & Step). injection Eq as <- <- <-.
    eapply routed_line; [exact Line|apply ordinary_here; discriminate|now apply permit|]. intro h. rewrite Step. exists l. split; [apply rt_refl|rewrite Open].
    apply Done; [eapply reach_step; [exact Reach|exact Line|apply ordinary_here; discriminate|exact (Step h _)]|exact Rest|].
    unfold reg64_at. rewrite get_set_reg_same by easy. apply wrap_small. change (0 <= al < 2^64). lia.
  - apply Done; [exact Reach|exact Here|]. rewrite Z.geb_leb,Z.leb_gt in E. exact E.
Qed.

(** The first move does not change the stack address of the second
    move's source. Neither argument register holds a temporary. *)
Theorem alloc_setup_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt os} (a : addresses rt (output_lines os)) ge (mode : routing a) rep c pc u
    w md K ro arrays inner s l pl rc n src d al :
  let sy := Abi.module_symbols md in let f := lf_fn (lc_frame l) in let pm := function_placement sy f in
  let thread := tls (call_machine c) in let t := set_reg S64 RDI thread (set_reg S64 RSI (read_input S64 src u) u) in
  let v := arguments al t in
  let cut := cuts os md in let run := run_by mode (OutsideStep:=OutsideStep) BufferEntry.owned result ge (layout_of md) cut rep c in
  BufferedBase.setup w md c inner -> Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  SelectPollFrame.check pm rc = true -> active_frame w md os a inner s l u -> FixedSender.backed c u ->
  demands w md K (lc_mem l) ro u (lc_frame l) (get_reg S64 RBP u) [] -> suspended_demands w md c l u K ro ->
  retained_on w md c l u K ro arrays -> reaches mode c pc u -> placed_at (output_lines os) pc (alloc_lines rc n d al) ->
  locate rc n = Some src -> allowed rc (PacketTransfer.physical c) (lc_mem l) u S64 src -> cut (S pc) = false -> cut (S (S pc)) = false ->
  al <= 4096 -> cut (S (S (S pc))) = false -> (active_frame w md os a inner s l v -> FixedSender.backed c v ->
    demands w md K (lc_mem l) ro v (lc_frame l) (get_reg S64 RBP v) [] -> suspended_demands w md c l v K ro ->
    retained_on w md c l v K ro arrays -> tls v = tls s -> reg64_at v RSI = read_input S64 src u ->
    (if al >=? sixteen then reg64_at v RDX = al else al < 16) -> reaches mode c (call_at al pc) v ->
    placed_at (output_lines os) (call_at al pc) (ins0 "call" [plt (SelectAllocate.allocator (al >=? sixteen))] :: ins "lea" "q" [Layout.mem 16 "rax";reg "rax"] ::
      ins "mov" "q" [reg "rax";reg "rcx"] :: rflight_store rc d) -> run false l (call_at al pc) v) -> run false l pc u.
Proof.
  intros sy f pm thread t v cut run Setup Plan Ctx Test State Map Live Wait Heap Reach Here Loc AccessSize Open More Bound Third Done.
  pose proof (BufferedBase.public _ _ _ _ Setup) as Ready.
  pose proof (BufferedBase.preserve _ _ _ Ready) as Preserve.
  pose proof (proj1 (BufferedBase.private_root _ _ _ _ Setup)) as Below.
  destruct (BufferedBase.private_root _ _ _ _ Setup) as (_ & _ & T & Lim & Top & _).
  destruct (BufferedBase.limits _ _ _ Ready) as (_ & Apart & _).
  destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & Parents).
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Limit & TLS).
  destruct (here _ _ _ _ _ _ _ _ State) as (pl' & rc' & P & C & Body).
  fold sy f in P,C. rewrite Plan in P. injection P as <-. rewrite Ctx in C. injection C as <-.
  pose proof (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) as Area.
  set (mid := set_reg S64 RSI (read_input S64 src u) u).
  assert (Args : forall z, (z = mid \/ z = v) -> body pm rc s (lf_store (lc_frame l)) z).
  { intros z Which. destruct Body as [Homes (BP & SP & Slot' & Callee & Words)].
    unfold v,arguments in Which. destruct (al >=? sixteen);
    constructor.
    all: try solve [intros y k h Member At; specialize (Homes y k h Member At); destruct Which as [->| ->], h as [[]| |]; exact Homes].
    all: destruct Which as [->| ->]; unfold frame; repeat split; try assumption; intros [] Saved Miss; exact (Callee _ Saved Miss). }
  assert (Area' : exit_area rc s mid) by (destruct Area; constructor; assumption).
  destruct (BufferedPollPrepare.flags w md c inner pm rc s _ mid (lc_mem l) Setup Map Test Area' (Args mid (or_introl eq_refl)) ltac:(lia) ltac:(lia) ltac:(lia))
    as (off & Slot & Fit & _ & Safe & Access & Word & _).
  assert (Local : stays_on mode (rload rc n L "si")).
  { intros line Member y. destruct n as [tmp|z|g]; cbn [rload class_half] in Member.
    - destruct (nm_find tmp _) as [r|]; unfold with_slot in Member;
        try match type of Member with context [slot ?cx ?k] => destruct (slot cx k) end; destruct Member as [<-|[]]; apply ordinary_here; discriminate.
    - unfold load_const_reg in Member. cbn zeta in Member.
      repeat match type of Member with context [if ?b then _ else _] => destruct b end;
        destruct Member as [<-|[]]; apply ordinary_here; discriminate.
    - destruct Member as [<-|[]]. apply ordinary_here. discriminate. }
  destruct (size_move a (PacketTransfer.physical c) (layout_of md) l u rc n src Loc AccessSize) as (op & suf & args & Line & Permit & Step).
  rewrite Line in Local. specialize (Local _ (or_introl eq_refl) u).
  unfold alloc_lines,slot_load,with_slot in Here. rewrite Line,Slot in Here. cbn [app] in Here.
  destruct (placed_cons _ _ _ _ Here) as [First Rest]. destruct (placed_cons _ _ _ _ Rest) as [Load Tail].
  eapply routed_line; [exact First|exact Local|now apply permit|]. intro h. rewrite Step. exists l. split; [apply rt_refl|rewrite Open].
  eapply RootPollLines.advance_by with (i:=Ordinary (ILoad S64 (mkAddress RBP (-off)) RDI));
    [eapply reach_step; [exact Reach|exact First|exact Local|exact (Step h pc)]|exact Load|apply ordinary_here; discriminate|exact (f_equal (option_map Basic) (decode_stack_load off "rdi" RDI Fit eq_refl))|reflexivity| |].
  - intros p len r E. injection E as <- <- <-. exact Safe.
  - intro h'. exists None,(S (S pc)),t. split.
    { change (width false) with S64. fold mid. cbn [audit_step Amd64Step.step]. unfold word_at in Word. now rewrite Access,Word. }
    split; [reflexivity|]. intro At. exists l. split; [apply rt_refl|rewrite More].
    refine (alignment_move_by a c (layout_of md) ge mode cut rep l pc t al _ Bound At Third Tail _).
    intros Call Placed Align.
    assert (After : SelectRep.active md s l v).
    { exists pl,rc. split; [exact Plan|]. split; [exact Ctx|].
      exact (Args v (or_intror eq_refl)). }
    assert (Bytes : bytes v = bytes u) by (unfold v,arguments; destruct (al >=? sixteen); reflexivity).
    assert (Mapped : mapped v = mapped u) by (unfold v,arguments; destruct (al >=? sixteen); reflexivity).
    assert (BP : get_reg S64 RBP v = get_reg S64 RBP u) by (unfold v,arguments; destruct (al >=? sixteen); reflexivity).
    apply Done; [| | | | | | |exact Align|exact Call|exact Placed].
    + eapply keep_frame_metadata with (u:=u); [unfold SelectRuntime.metadata_kept; intros; now rewrite Bytes,Mapped|lia|exact State|exact After|reflexivity|exact Mapped|reflexivity|unfold local_bytes; intros; now rewrite Bytes].
    + unfold FixedSender.backed. rewrite Mapped. exact Map.
    + exact (same_demands _ _ _ _ _ u v _ Bytes Mapped BP Live).
    + assert (Same : forall z, suspended_demands w md c l z K ro <-> suspended_demands w md inner l z K ro).
      { intro z. unfold suspended_demands. cbv zeta. unfold top_link in *. now rewrite T,Top. }
      apply Same in Wait. apply Same. eapply waiting_intro; [exact (chain_bytes _ _ _ _ _ _ v Chain Bytes)|exact After|].
      eapply waiting_change; [exact Chain|exact (waiting_at _ _ _ _ _ _ _ _ _ Chain (here _ _ _ _ _ _ _ _ State) Parents Wait)|
        reflexivity|apply same_rows|unfold SelectRuntime.metadata_kept; intros; now rewrite Bytes,Mapped|intros; now rewrite Bytes].
    + eapply retained_change_by; [exact Preserve|exact Heap|exact Mapped|unfold private_change; intros; now rewrite Bytes,Mapped].
    + rewrite TLS,T. unfold v,arguments. destruct (al >=? sixteen); change (get_reg S64 RDI t = thread);
        unfold t; rewrite get_set_reg_same by easy; apply wrap_small,get_reg_range.
    + unfold v,arguments. destruct (al >=? sixteen); change (get_reg S64 RSI t = read_input S64 src u);
        unfold t; rewrite get_set_reg_other by discriminate; rewrite get_set_reg_same by easy; apply input_range.
Qed.
