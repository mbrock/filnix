(** A local call can run out of stack. The caller must still have
    room for the return address and the callee's saved frame pointer.
    The callee checks the rest of the frame before it uses any slot. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64AuditWorld Amd64AuditInterface Amd64AuditCompiler Amd64Compiled Amd64File
  Located LocatedAllocation Gimso SelectRep SelectStack SelectEntry SelectCall.
From Backend Require Import Amd64Survives Amd64Lowering Amd64AllocatedLayout Amd64Layout
  Amd64Frame Amd64Step Amd64Flow Amd64StaticUsesLines SelectReturn SelectInv SelectFragment SelectFile.
From Backend Require SelectPoll SelectRuntime SelectTrace SelectStoreFrame SelectSuspended.
From Nanofil Require Validate.
Import ListNotations.
Local Open Scope Z_scope.

(** The outer caller lends a single mapped stack interval. Every
    nested entry inherits the part below its own return address. *)
Lemma nested_backing {T} md c cs entry links w : FileCall.admitted_for T (fun _ _ => True) md c ->
  chain md (call_machine c) cs entry entry links -> initial w = entry -> backed c entry ->
  sp w + 8 <= size_modulus S64 /\ thread w + 24 <= size_modulus S64 /\
  backing (limit (initial w) - stack_slack) w.
Proof.
  intros [(_ & spec & outer & _ & _ & _ & Init & (Layout & _ & _ & Low & Apart & Map) & _) _]
    Chain Start Back.
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (Bound & Limit & Thread).
  pose proof (FileCall.entry_top Layout) as High. pose proof (FileCall.entry_thread_top Layout) as Top.
  unfold backing,sp,thread in *. rewrite Start. rewrite <- Init in High,Top,Low,Apart,Map.
  fold (stack entry) (tls entry) in *. fold (stack (call_machine c)) (tls (call_machine c)) in *.
  repeat split; try lia. intros x X.
  rewrite Back; [apply Map; lia|]. destruct X; [apply SelectPoll.lent_stack; lia|right; lia].
Qed.

(** The stack check uses only the frame size. The caller proves
    separately that each pointer argument has a valid lower. *)
Lemma nested_placement {T} md c cs entry links w rc : FileCall.admitted_for T (fun _ _ => True) md c ->
  chain md (call_machine c) cs entry entry links -> initial w = entry -> backed c entry ->
  0 <= depth rc -> depth rc + 8 <= stack entry ->
  limit entry - stack_slack + 8 <= stack entry -> stack entry mod 16 = 8 ->
  depth rc + 8 <= sp w /\ limit (initial w) - stack_slack + 8 <= sp w /\
  sp w + 8 <= size_modulus S64 /\ thread w + 24 <= size_modulus S64 /\
  backing (limit (initial w) - stack_slack) w /\
  (limit (initial w) < sp w - 8 - depth rc -> placed_call T (CallBounds (depth rc + 8 + 16) []) w).
Proof.
  intros Ready Chain Start Back Pos Extent Room Align.
  destruct (nested_backing _ _ _ _ _ _ Ready Chain Start Back) as (Top & High & Map).
  change (stack (initial w) + 8 <= size_modulus S64) in Top.
  unfold sp. rewrite Start in Top |- *. fold (stack entry).
  split; [lia|]. split; [exact Room|]. split; [exact Top|]. split; [exact High|].
  rewrite <- Start. split; [exact Map|]. intro Fits.
  destruct Map as [Low [Apart _]]. unfold sp,stack_slack in Apart,Low. rewrite Start in Apart,Fits,Low.
  constructor; cbn [stack_depth root_registers]; unfold sp; rewrite ?Start; fold (stack entry) in *;
    try assumption; try lia. intros r H. contradiction.
Qed.

(** The callee must preserve every private word of its caller. Some
    slots have no live temporary at the call, so we use the bounds
    the allocator proves for the entire frame. *)
Lemma private_bounds md f pl rc s u :
  let sy := Abi.module_symbols md in
  Validate.valid md = Some true -> In (IFunc f) md ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  rc_framed rc = true -> exit_area rc s u ->
  forall p, private_word rc s p -> at_slot s (depth rc) <= p <= stack s.
Proof.
  intros sy Valid Member Lower Context Linked Area.
  assert (Sized : locals_sized (entry_plan f pl)).
  { pose proof (validated_locals _ _ _ _ Valid Member Lower) as Locals.
    unfold entry_plan,share_param_lowers. destruct (shared_flights _); exact Locals. }
  assert (Slots : slots_laid_out (rc_cx rc)).
  { unfold allocated_context in Context. destruct (number_func_blocks _ _) as [[[tm cm] ns] count].
    destruct (allocate_regs _ _ _ _) as [rm|]; [|discriminate]. injection Context as <-.
    exact (proj1 (allocated_frame_layout _ _ cm rm Sized)). }
  intros p [(key & off & Slot & ->)|[(y & Saved & Away)|[_ ->]]].
  - specialize (Slots _ _ Slot). unfold at_slot,depth. lia.
  - pose proof (SelectStoreFrame.saved_position _ _ _ (SelectPanic.framed_link _ Linked) Area _ _ Saved). lia.
  - destruct (exit_link _ _ _ Area Linked) as [Base _]. unfold frame_link,at_slot. lia.
Qed.

(** A call saves its return address just below the current frame.
    The caller can always write that word, even when the callee's
    first stack check will fail. *)
Theorem call_space w md c cs s u ls rc :
  SelectRuntime.ready w md c -> backed c u -> chain md (call_machine c) cs s u ls ->
  frame rc s u -> exit_area rc s u -> rc_framed rc = true -> stack s mod 16 = 8 ->
  depth rc mod 16 = 0 ->
  8 <= stack u <= stack s /\ limit s <= stack u /\ stack u mod 16 = 0 /\
  accessible S64 (stack u - 8) u = true /\
  (stack (call_machine c) + 8 <= tls s \/ tls s + 24 <= stack u - 8) /\
  frame_link rc s <> 0 /\ frame_link rc s <> tls s + 16 /\
  exists d, slot (rc_cx rc) KThread = Some d /\ fits_signed S32 (-d) = true /\
    0 <= at_slot s d /\ limit s - 16 <= at_slot s d /\ 8 <= d /\ accessible S64 (at_slot s d) u = true.
Proof.
  intros Ready Back Chain [_ [SP _]] Area Linked Align Depth.
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Limit & Thread).
  destruct (exit_link _ _ _ Area Linked) as [Base (d & Slot & Range)].
  pose proof (exit_low _ _ _ Area). pose proof (exit_limit _ _ _ Area).
  destruct (SelectRuntime.ready_at _ _ _ Ready) as
    [[_ (spec & world & _ & _ & _ & Init & (_ & _ & _ & _ & Apart & _) & _)] _].
  change (tls (initial world) + 24 <= limit (initial world) - stack_slack \/
    stack (initial world) + 8 <= tls (initial world)) in Apart.
  rewrite <- Init in Apart. unfold stack_slack in Apart. unfold frame_link,at_slot in *.
  split; [lia|]. split; [lia|]. split.
  - rewrite SP,Zminus_mod,(Zminus_mod (stack s) 8 16),Align,Depth. reflexivity.
  - split; [eapply SelectTrace.stack_word; [exact Ready|exact Back|unfold stack_slack; lia|lia]|].
    split; [lia|]. split; [lia|]. split; [lia|]. exists d. split; [exact Slot|]. split.
    + pose proof (exit_disp _ _ _ Area) as Fits. unfold fits_signed in *.
      rewrite Bool.andb_true_iff,Z.leb_le,Z.ltb_lt in Fits |- *. lia.
    + split; [lia|]. split; [lia|]. split; [lia|]. apply (exit_map _ _ _ Area). left. unfold at_slot. lia.
Qed.

(** A poll can change the caller's [[origin]]. When the collector
    walks back through the callers, it must find the current origin
    in each frame, even after a new call pushes a return address. *)
Theorem suspend_links w md rt c cs s u ls lf pd pl rc snapshot entry :
  let outer := call_machine c in let sy := Abi.module_symbols md in let f := lf_fn lf in
  SelectRuntime.ready w md c -> SelectRuntime.honest w rt -> SelectRuntime.metadata_kept w outer entry ->
  chain md outer cs s u ls -> Forall2 (SelectSuspended.caller md rt u) cs ls ->
  callers_linked w outer s entry -> In (IFunc f) md -> SelectSuspended.call_suffix lf ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  rc_framed rc = true -> frame rc s u -> exit_area rc s u ->
  (exists which, In which ["n"%string;"c"%string] /\
    symbol_address rt (origin_label (name_text (fn_name f)) which) = Some (SelectRuntime.word_at u (frame_link rc s + 8))) ->
  suspended md outer cs s u ls rc snapshot entry ->
  stack snapshot = stack entry -> tls snapshot = tls entry -> bytes snapshot = bytes entry ->
  (stack outer + 8 <= tls entry \/ tls entry + 24 <= stack entry) ->
  Forall2 (SelectSuspended.caller md rt entry) ((lf,pd)::cs) (frame_link rc s::ls) /\
  callers_linked w outer entry entry.
Proof.
  intros outer sy f Ready Honest Meta Chain Callers Older Member Suffix Plan Context Linked Frame Area
    (which & Kind & Origin) (_ & Intact & Order & Same & Slots & TLS & Top & _) SP Thread Bytes Apart.
  rewrite SP in Order. rewrite Thread in TLS. unfold top_link in Top. rewrite Bytes in Same,Top.
  fold (top_link s u) in Top.
  pose proof (suspended_floor _ _ _ Frame Slots) as Floor.
  pose proof (proj1 (chain_bounds _ _ _ _ _ _ Chain)) as High. fold outer in High,Older.
  set (p := frame_link rc s) in *.
  assert (Link : private_word rc s p).
  { right. left. exists (top_link s s). split.
    - unfold saved. rewrite Linked. right. right. right. right. now left.
    - destruct (exit_link _ _ _ Area Linked) as [Base _]. pose proof (exit_apart _ _ _ Area) as Sep.
      unfold p,frame_link,at_slot in *. lia. }
  assert (Low : stack entry + 8 <= p) by (specialize (Slots p Link); lia).
  assert (Upper : p + 16 <= stack s).
  { destruct (exit_link _ _ _ Area Linked) as [Base _]. unfold p,frame_link,at_slot. lia. }
  assert (Word : SelectRuntime.word_at entry (p+8) = SelectRuntime.word_at u (p+8)).
  { apply read_at_agree. intros i I. apply Intact; [right; right; auto|exact I]. }
  rewrite <- Word in Origin. split.
  - constructor.
    + split; [exact Member|]. split; [exact Suffix|]. split; [|now exists which].
      intros pl' rc' Plan' Context'. cbn [fst] in Plan',Context'. fold sy f in Plan',Context'.
      rewrite Plan in Plan'. injection Plan' as <-.
      rewrite Context in Context'. now injection Context' as <-.
    + eapply SelectSuspended.keep_callers; [exact Chain|exact Callers|intros; apply Same; lia].
  - assert (Prev : SelectRuntime.word_at entry p = top_link s s).
    { rewrite <- (frame_parent _ _ _ Frame Linked). apply read_at_agree. intros i I. exact (Intact _ Link i I). }
    assert (Head : top_link entry entry = p).
    { unfold top_link at 1. rewrite TLS. now rewrite (frame_top _ _ _ Frame),Linked in Top. }
    unfold callers_linked. rewrite Head.
    assert (Tail : forall q o, SelectRuntime.frame_chain entry p (SelectRuntime.word_at entry (p+8)) q o ->
      q = p /\ o = SelectRuntime.word_at entry (p+8) \/
      SelectRuntime.frame_chain entry (top_link s s) (SelectRuntime.word_at entry (top_link s s+8)) q o).
    { intros q o Path. induction Path as [NZ|q o Path IH NZ]; [now left|]. right.
      destruct IH as [[-> _]|Old]; [rewrite Prev in NZ |- *; now constructor|now apply (SelectRuntime.parent _ _ _ _ _ Old)]. }
    intros q o Path. destruct (Tail _ _ Path) as [[-> ->]|Old].
    + split; [exact Low|]. split; [lia|]. split.
      * destruct (SelectRuntime.linked_origin _ _ _ _ f which Ready Honest Member ltac:(cbn in Kind |- *; tauto))
          as (o & info & Listed & Address & _). rewrite Origin in Address. injection Address as <-.
        replace (SelectRuntime.word_at entry (SelectRuntime.word_at entry (p+8))) with info; [exact Listed|].
        rewrite <- (proj2 (proj1 (proj2 (SelectRuntime.initial_origins _ _ _ Ready)) _ _ Listed)).
        apply read_at_agree. intros i I. cbn in I. symmetry. apply Meta. right. left.
        eexists _,info. split; [exact Listed|left; lia].
      * split; [left; lia|]. rewrite Prev. intro NZ. left.
        pose proof (proj1 (Older _ _ (SelectRuntime.current _ _ _ NZ))). lia.
    + destruct (Older _ _ Old) as (Above & Sep & Rest). rewrite TLS. split; [lia|]. now split.
Qed.

(** The call instruction changes exactly one stack word. Argument
    preparation changes registers but leaves the stack pointer and
    the memory map alone. *)
Lemma pushed_entry md c cs s u ls t addr :
  let outer := call_machine c in let entry := push_address t addr in
  chain md outer cs s u ls -> backed c u -> 8 <= stack u <= stack s ->
  limit s <= stack u -> stack u mod 16 = 0 ->
  stack t = stack u -> bytes t = bytes u -> mapped t = mapped u ->
  backed c entry /\ mapped entry = mapped u /\ private_change outer u entry /\
  (forall p, stack s <= p -> bytes entry p = bytes u p) /\
  stack entry = stack u - 8 /\ stack entry mod 16 = 8.
Proof.
  intros outer entry Chain Back Range Low Align SP Bytes Map.
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Limit & _).
  assert (New : stack entry = stack u - 8) by (unfold entry; rewrite pushed_stack; lia).
  assert (Same : forall p, p < stack u - 8 \/ stack u <= p -> bytes entry p = bytes u p).
  { intros p Outside. rewrite <- Bytes. unfold entry,push_address. rewrite wrap_small.
    - apply write_bytes_outside. cbn. lia.
    - pose proof (get_reg_range S64 RSP t). unfold stack in *. lia. }
  assert (Mapped : mapped entry = mapped u) by exact Map.
  split; [intros p H; rewrite Mapped; now apply Back|]. split; [exact Mapped|]. split.
  - intros p Away. unfold stack_slack in Away. split; [apply Same; lia|now rewrite Mapped].
  - split; [intros; apply Same; lia|]. split; [exact New|]. rewrite New,Zminus_mod,Align. reflexivity.
Qed.

(** The caller writes overflow arguments above the return address.
    Each word still lies inside the stack that the outer caller lent
    to the module, so we can read it without any heap permission. *)
Lemma borrowed_inputs {T} md c inner cs ls : FileCall.admitted_for T (fun _ _ => True) md c ->
  inline_space c ->
  chain md (call_machine c) cs (call_machine inner) (call_machine inner) ls ->
  backed c (call_machine inner) -> borrowed c inner ->
  (forall i, In (LocStack i) (inputs (call_function inner)) -> 0 <= i) ->
  entry_inputs (call_function inner) (call_machine inner).
Proof.
  intros [(_ & spec & env & _ & _ & _ & Init & (Well & (K & _ & _ & Stack & _) & _ & _ & Apart & Map) & _) _]
    [_ Inline] Chain Back [->|Borrow] Index.
  - rewrite Init. exact (admitted_inputs _ _ _ Stack).
  - destruct (chain_bounds _ _ _ _ _ _ Chain) as (_ & Limit & Thread).
    pose proof (FileCall.entry_top Well) as Top. unfold sp,thread in Top,Apart,Map.
    rewrite <- Init in Top,Apart,Map. fold (stack (call_machine c)) (tls (call_machine c)) in *.
    intros i At. specialize (Borrow i At). specialize (Index i At).
    split; [exact Index|]. split; [lia|]. intros x Inside. split.
    + rewrite Back; [apply Map; left; lia|apply SelectPoll.lent_stack; lia].
    + unfold reserved,cc,cc_at in *. intros [StackByte|[Header|Buffer]]; try lia.
      apply (proj2 (Inline x ltac:(lia))). lia.
Qed.

(** Both kinds of caller leave enough space to push the frame pointer
    and test the limit. The callee can use its frame only after the
    test succeeds. *)
Theorem entry_domain w md os {rt} (a : addresses rt (output_lines os)) c inner cs fuel f pl rc :
  let s := call_machine inner in let sy := Abi.module_symbols md in
  let spec := from_plan pl (rc_cx rc) in
  SelectRuntime.ready w md c -> incoming_frame w md os a c inner cs fuel -> backed c s ->
  call_function inner = f -> allocated_context sy f pl = Some rc -> Abi.lower_function sy f = Some pl ->
  function_interface sy f = Some spec -> 0 <= depth rc ->
  fuel < 0 /\ (inner = c \/ borrowed c inner /\ exists pc, line_at a (caller_pc s) = Some pc) /\
  (exists ls, chain md (call_machine c) cs s s ls /\ Forall2 (SelectSuspended.caller md rt s) cs ls) /\
  callers_linked w (call_machine c) s s /\ returns_to w md os a c s f cs /\ stack s mod 16 = 8 /\
  exists env roots, s = initial env /\ entry_inputs f (initial env) /\
    (match cs with
     | [] => inner = c
     | _::_ => packet_at f (call_arguments inner) (SelectWire.direct_args md f) s end) /\
    depth rc + 8 <= sp env /\ limit (initial env) - stack_slack + 8 <= sp env /\
    sp env + 8 <= size_modulus S64 /\ thread env + 24 <= size_modulus S64 /\
    backing (limit (initial env) - stack_slack) env /\
    (limit (initial env) < sp env - 8 - depth rc -> placed_call (SelectRuntime.function_lower w) (CallBounds (depth rc + 8 + 16) roots) env).
Proof.
  intros s sy spec Ready Incoming Back F Ctx Plan Spec Pos. subst s f.
  pose proof (SelectRuntime.ready_at _ _ _ Ready) as File.
  destruct Incoming as [(-> & -> & ->)|(Neg & Borrow & Local & [ls [Chain Callers]] & Links & Cont & Room & Align & [Index Extent] & Args & Nonempty & Len)].
  - destruct File as [(_ & actual & env & Iface & _ & _ & Machine & (Well & (K & _ & _ & Stack & _) & Room & Mapping) & _) _].
    fold sy in Iface. rewrite Spec in Iface. injection Iface as <-.
    split; [lia|]. split; [now left|]. split; [exists []; split; constructor|].
    split; [exact (outer_links _ _ _ Ready)|]. split; [reflexivity|]. split; [rewrite Machine; exact (FileCall.entry_aligned Well)|].
    exists env,[]. split; [exact Machine|]. split; [exact (admitted_inputs _ _ _ Stack)|]. split; [reflexivity|].
    pose proof (FileCall.entry_extent Well) as Extent.
    change (depth rc + 8 + 16 <= sp env + 16) in Extent.
    split; [lia|]. split; [exact Room|]. split; [exact (FileCall.entry_top Well)|].
    split; [exact (FileCall.entry_thread_top Well)|]. split; [exact Mapping|].
    intro Fits. apply (FileCall.entry_placed Well). change (limit (initial env) < sp env - (depth rc + 8 + 16) + 16). lia.
  - split; [exact Neg|]. split; [right; auto|]. split; [now exists ls|].
    split; [exact Links|]. split; [exact Cont|]. split; [exact Align|].
    exists (World (call_machine inner) (call_memory inner) (fun _ => false) (fun _ => CNone)),[].
    split; [reflexivity|]. split; [exact (borrowed_inputs _ _ _ _ _ File (SelectRuntime.initial_cc _ _ _ Ready) Chain Back Borrow Index)|]. split; [now destruct cs|].
    eapply nested_placement; [exact File|exact Chain|reflexivity|exact Back|exact Pos|exact (Extent _ _ Plan Ctx)|exact Room|exact Align].
Qed.

(** The prologue writes below the return address and can change
    the thread's top link. Neither write touches an older frame. *)
Lemma setup_chain w md rt c cs s ls v :
  let outer := call_machine c in
  SelectRuntime.ready w md c -> chain md outer cs s s ls ->
  Forall2 (SelectSuspended.caller md rt s) cs ls -> callers_linked w outer s s ->
  limit s - stack_slack + 8 <= stack s -> mapped v = mapped s -> untouched s v ->
  chain md outer cs s v ls /\ Forall2 (SelectSuspended.caller md rt v) cs ls /\
  callers_linked w outer s v /\ private_change outer s v.
Proof.
  intros outer Ready Chain Callers Links Room Map Safe.
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Limit & TLS).
  assert (Apart : tls s + 24 <= limit s - stack_slack \/ stack outer + 8 <= tls s).
  { destruct (SelectRuntime.ready_at _ _ _ Ready) as
      [[_ (spec & world & _ & _ & _ & Init & (_ & _ & _ & _ & Sep & _) & _)] _].
    change (tls (initial world) + 24 <= limit (initial world) - stack_slack \/
      stack (initial world) + 8 <= tls (initial world)) in Sep.
    rewrite <- Init in Sep. unfold outer in *. lia. }
  assert (Private : private_change outer s v) by (intros p Away; split; [apply Safe; lia|now rewrite Map]).
  unfold stack_slack in Apart,Room.
  split; [eapply chain_above; [exact Chain|intros; apply Safe; lia]|].
  split; [eapply SelectSuspended.keep_callers; [exact Chain|exact Callers|intros; apply Safe; lia]|].
  split; [eapply keep_links; [exact Ready|exact Links|exact Private|intros; apply Safe; lia]|exact Private].
Qed.

From Backend Require Import Amd64Procedure SelectTerms SelectLocalSpace SelectRuntime.

(** A child can fail its stack check before it installs a local. Only
    a successful check lets us charge the child's locals to its frame.
    The caller has no locals of its own on this path. *)
Lemma child_room w md c cs s v links f rc m :
  SelectRuntime.ready w md c -> nested md -> local_objects f <> [] -> local_target f rc = true ->
  chain md (call_machine c) cs s v links -> exit_area rc s v ->
  SelectRuntime.preserves w (call_memory c) m ->
  room (local_space w) m (budget (local_objects f)).
Proof.
  intros Ready Nested Has Target Chain Area Kept.
  pose proof (initial_locals _ _ _ Ready) as Entry.
  pose proof (exit_limit _ _ _ Area) as Fit. unfold at_slot in Fit.
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (Down & Limit & _).
  assert (Paid : budget (local_objects f) <= depth rc).
  { unfold local_target in Target. destruct (local_objects f); [contradiction|now apply Z.leb_le]. }
  assert (Bound : budget (local_objects f) <= local_credit c).
  { unfold local_credit,stack_slack. pose proof (budget_nonnegative (local_objects (call_function c))). lia. }
  apply Kept; [exact (local_high _ _ _ Entry Nested)|exact (local_stable _ _ _ Entry (or_intror Nested))|apply budget_nonnegative|].
  pose proof (nested_room _ _ _ Entry Nested) as Room. destruct (local_space w) as [lo hi].
  destruct Room as (P & A & End & Top & Free). repeat split; try assumption; try lia.
  intros x Range. apply Free. lia.
Qed.
