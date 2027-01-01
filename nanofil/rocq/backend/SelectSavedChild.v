(** A local callee receives the lower words that the caller actually
    sent. We follow them through the argument moves into the new root
    slots. The older frames keep their own links and their own roots. *)
From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Abi Layout Emit Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Amd64AuditWorld Amd64AuditInterface Amd64AuditCompiler Amd64Compiled
  Amd64StaticUsesLines Amd64Survives Amd64EmitFrame Amd64Labels Amd64EmitListing Amd64AllocatedHome
  Located LocatedAllocation LocatedNeed Gimso SelectTerms SelectRep SelectFile SelectFragment SelectStack
  SelectReturn SelectEntry SelectInstall SelectHomes SelectDriver SelectInv SelectMap SelectRetained
  SelectCall ResultArea ResultExit SelectBuffer SelectRuntime SelectCopy SelectWindows SelectLayout Fuse Amd64LoopGuard.
From Backend Require SelectSavedBody SelectSavedBuffer SelectSavedSend SelectSavedMap SelectSavedSuspend SelectSavedOpen
  SelectSuspended SelectPoll SelectFamilies SelectMapEntry SetjmpExit LocatedLive SelectForwardWindow ResultRow SelectLocalState
  SelectLocalPrefix SelectLibraryRoom Amd64ByteOpenLookup.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Module D := SelectSavedBody.
Module B := SelectSavedBuffer.

(** The caller's live set tells us what a lower means. The packet
    tells us where to find that lower in the callee. Neither fact
    alone identifies the word to publish in a new slot. *)
Lemma received w md outer l u c n K ro :
  let roots := fun lw cap => forall keep flags, active_demands w md outer l u keep flags ->
    home_lower w keep (call_memory c) flags u lw cap in
  active_demands w md outer l u K ro -> metadata_kept w u (entry c) ->
  (forall env, initial env = entry c -> paired env (fun loc cap => exists lw, incoming env loc = Some lw /\ roots lw cap)
    (D.actual (call_function c) n) (bindings (call_function c) (call_arguments c))) ->
  paired (D.bank c ro) (D.lower w c K ro) (D.actual (call_function c) n) (bindings (call_function c) (call_arguments c)).
Proof.
  intros roots Live Meta Pair y. specialize (Pair (D.bank c ro) eq_refl y).
  destruct (lookup y (D.actual _ _)) as [[k loc|addr low]|], (lookup y (bindings _ _)) as [[z|p|d]|]; try exact Pair.
  destruct Pair as (Word & lw & Bits & Held). split; [exact Word|]. exists lw. split; [exact Bits|].
  eapply home_change; [exact (Held K ro Live)|reflexivity|auto|auto|auto|exact Meta].
Qed.

(** The child borrows a subrange of the outer stack. Only the stack
    check and the alignment of the push matter for this range. We
    check pointer arguments separately against the buffered bank. *)
Lemma space w md outer c n lend ro rc : let s := entry c in let o := call_machine outer in
  ready w md outer -> backed outer s -> loan lend c n -> base c <= stack o ->
  limit s = limit o -> tls s = tls o -> stack s mod 16 = 8 -> 0 <= depth rc ->
  stack s + 8 <= size_modulus S64 /\ tls s + 24 <= size_modulus S64 /\
  backing (limit s - stack_slack) (D.bank c ro) /\
  (limit s < stack s - 8 - depth rc ->
    frame_space (function_lower w) (CallBounds (depth rc + 8 + 16) []) (D.bank c ro)).
Proof.
  intros s o Ready Back Loan Upper Limit TLS Align Pos.
  destruct (ready_at _ _ _ Ready) as [(_ & spec & env & _ & _ & _ & Init & (Layout & _ & _ & Low & Apart & Map) & _) _].
  pose proof (FileCall.entry_top Layout) as High. pose proof (FileCall.entry_thread_top Layout) as Top.
  unfold Amd64AuditWorld.sp,Amd64AuditWorld.thread in *. rewrite <- Init in High,Top,Low,Apart,Map.
  fold o (stack o) (tls o) in High,Top,Low,Apart,Map.
  pose proof (SelectBuffer.placement _ _ _ Loan) as Place. fold s in Place.
  pose proof (proj1 (packet_range n (incoming_words c))).
  assert (Map' : backing (limit s - stack_slack) (D.bank c ro)).
  { unfold backing,Amd64AuditWorld.sp,Amd64AuditWorld.thread. cbn [D.bank initial]. fold s (stack s) (tls s). repeat split; try lia.
    intros x X. rewrite Back; [apply Map; lia|]. destruct X; [apply SelectPoll.lent_stack; fold o; lia|right; left; fold o; lia]. }
  split; [lia|]. split; [lia|]. split; [exact Map'|]. intro Room. split.
  - constructor; unfold Amd64AuditWorld.sp,Amd64AuditWorld.thread; cbn [D.bank initial stack_depth root_registers]; fold s (stack s) (tls s);
      unfold stack_slack in *; try lia. intros r Bad. contradiction.
  - split; [change (limit s < stack s - (depth rc + 8 + 16) + 16); lia|exact Map'].
Qed.

(** After the last move we read the allocated homes, rather than
    reinterpreting the incoming registers as an ordinary call. *)
Lemma installed w md c n K ro pl rc im rt b bs cs fuel v :
  let f := call_function c in let s := entry c in let st := D.initial_store rt c n pl rc im in
  let next := entry_state f st b cs (call_memory c) fuel in
  lower_function (module_symbols md) f = Some pl -> allocated_context (module_symbols md) f pl = Some rc ->
  fn_blocks f = b::bs -> metadata_kept w s v -> frame rc s v -> installed_bits (D.represented w c K ro) (allocated_placement f pl rc) s st v ->
  body_demands w md next v K ro.
Proof.
  intros f s st next Plan Ctx Blocks Meta Frame Bits. split.
  2: { split; intros p q ptr [Win _]; now elim (SelectForwardWindow.arrival f b bs None Blocks _ p q Win). }
  intros y [addr cap] Class _ _ Read d Slot. rewrite (proj1 Frame).
  set (pm := lo_place (layout_of md) f).
  assert (Member : In (y,P) (pm_temps pm)) by (unfold pm,layout_of; now rewrite LocatedNeed.allocated_inventory).
  assert (Eq : pm = allocated_placement f pl rc).
  { change (function_placement (module_symbols md) f = allocated_placement f pl rc). unfold function_placement. now rewrite Plan,Ctx. }
  rewrite <- Eq in Bits. specialize (Bits y d Member Slot).
  pose proof (LocatedLive.lower_read pm st y addr cap Read) as Cell.
  change (pm_lower pm y = HSlot d) in Slot. rewrite Slot in Cell. rewrite Cell in Bits.
  eapply home_change; [exact Bits|reflexivity|auto|auto|auto|exact Meta].
Qed.

Definition child (result : FileCall.exit_contract) w md os rt (a : addresses rt (output_lines os)) ge
    outer l parent u K ro arrays rc c n ws site i p r next :=
  let o := call_machine outer in let s := entry c in let g := call_function c in
  let dst := start os (Item i g p r Entry) in let grant := fun x => stack u - buffer_bytes n <= x < stack u in
  0 <= n /\ ResultArea.packet n ws = ResultArea.packet n (incoming_words c) /\
  loan grant c n /\ stack s mod 16 = 8 /\ limit s = limit o /\ tls s = tls o /\
  paired (D.bank c ro) (D.lower w c K ro) (D.actual g n) (bindings g (call_arguments c)) /\
  (exists v ls, passes a (SelectSavedSend.setup rc n ws) u v /\ area_passed rc n ws u v /\ enters v (call_machine c) /\
    call_machine c = push_address v (address_of a (S site)) /\ limit s - stack_slack + 8 <= stack s /\
    suspended md o (lc_callers l) parent u ls rc s s /\
    chain md o (lc_callers next) (push_address (taken v) (address_of a (S site))) s (frame_link rc parent::ls) /\
    Forall2 (SelectSuspended.caller md rt s) (lc_callers next) (frame_link rc parent::ls)) /\
  (depth r + 8 <= stack s ->
    fragment result a outer ge (layout_of md) (fun dest after t => dest = None /\ after = next /\
      mapped t = mapped s /\ untouched s t /\ origin_set rt g r s t /\ SelectRep.active md s next t /\
      SetjmpExit.returns_at r s t (base c) /\ exit_area r s t /\ backed outer t /\
      retained_on w md outer next t K ro arrays /\ body_demands w md next t K ro /\ mapped_slots w o K (call_memory c) t)
      (rentry_lines r (entry_plan g p)) dst next (call_machine c)).

(** The call supplies the push and the incoming packet. On the branch
    where the frame fits, the callee publishes its own slots and keeps
    the caller's heap. The linker resolves the origin from the same
    allocated file that supplied the call target. *)
Theorem enter {result : FileCall.exit_contract} w md os rt (a : addresses rt (output_lines os)) ge
    outer l parent u K ro arrays pl rc lf pd c n ws site tag i p r im b bs fuel :
  let o := call_machine outer in let s := entry c in let g := call_function c in let sy := module_symbols md in
  let dst := start os (Item i g p r Entry) in let line := area_call (fn_name g) tag in
  let grant := fun x => stack u - buffer_bytes n <= x < stack u in
  let roots := fun lw cap => forall keep flags, active_demands w md outer l u keep flags ->
    home_lower w keep (call_memory c) flags u lw cap in
  let next := entry_state g (D.initial_store rt c n p r im) b ((lf,pd)::lc_callers l) (call_memory c) fuel in
  validated md -> force_pieces (module_code_allocated md) = Some os -> ready w md outer -> honest w rt ->
  active_frame w md os a outer parent l u -> backed outer u -> retained_on w md outer l u K ro arrays ->
  mapped_slots w o K (lc_mem l) u -> active_demands w md outer l u K ro ->
  In (IFunc (lf_fn (lc_frame l))) md -> lower_function sy (lf_fn (lc_frame l)) = Some pl ->
  allocated_context sy (lf_fn (lc_frame l)) pl = Some rc -> rc_framed rc = true ->
  lf_fn lf = lf_fn (lc_frame l) -> lf_store lf = lf_store (lc_frame l) -> SelectSuspended.call_suffix lf ->
  call_memory c = lc_mem l -> 0 <= n -> buffer_bytes n + ResultArea.packet n ws + 8 <= stack_slack ->
  ResultArea.packet n ws = ResultArea.packet n (incoming_words c) ->
  (exists v, passes a (SelectSavedSend.setup rc n ws) u v /\ file_decode (output_lines os) line = Some (Direct dst) /\
    forall h, file_step a h site line v = Some (Go dst,call_machine c)) ->
  (forall env, initial env = s -> paired env (fun loc cap => exists lw, incoming env loc = Some lw /\ roots lw cap)
    (D.actual g n) (bindings g (call_arguments c))) ->
  In (IFunc g) md -> setjmp_func g = false -> lower_function sy g = Some p -> allocated_context sy g p = Some r ->
  pl_return p = Buffer n -> fn_blocks g = b::bs -> fits_signed S32 (depth r) = true ->
  B.image_for g p r = Some im -> B.checked r im = true -> origin_image g r im = true ->
  parameters im (allocated_placement g p r) (D.actual g n) (incoming_registers p) = true ->
  free_homes r (allocated_placement g p r) = true -> SelectMapEntry.check_entry_slots r p im (D.actual g n) = true ->
  callers_linked w o s s /\ child result w md os rt a ge outer l parent u K ro arrays rc c n ws site i p r next.
Proof.
  intros o s g sy dst line grant roots next V Built Ready Honest State Back Heap Slots Live Caller Plan Ctx Framed
    Fn Store Suffix Mem N Small Packet (v & Run & Decode & Step) Pair Member Plain Low Alloc Ret Blocks Fits Image Test Origin Params Free Check.
  destruct (SelectSavedSend.send w md os rt a outer l parent u K ro arrays pl rc lf pd c n ws v (fun _ => false) site
    (fn_name g) tag dst V Ready Honest State Back Heap Slots Caller Plan Ctx Framed Fn Store Suffix Mem N Small Packet
    Run Decode (Step _)) as ((ls & Saved & Chain & Count) & Links & Back' & Kept & Loan & Upper & Limit & TLS & Scan & Old & Meta & Passed & Entered & Floor & Align).
  pose proof (received w md outer l u c n K ro Live Meta Pair) as Args.
  split; [exact Links|].
  split; [exact N|]. split; [exact Packet|].
  split; [exact Loan|]. split; [exact Align|]. split; [exact Limit|]. split; [exact TLS|]. split; [exact Args|].
  split.
  { exists v,ls. split; [exact Run|]. split; [exact Passed|]. split; [exact Entered|].
    split; [exact (SelectSavedSend.push a (fun _ => false) site _ _ _ v _ Decode (Step _))|]. auto 6. }
  intro Range.
  destruct (base_bounds _ _ (context_frame _ _ _ _ _ V Member Low Alloc)) as [Cnt Bound]. fold (depth r) in Bound.
  destruct (space w md outer c n grant ro r Ready Back' Loan Upper Limit TLS Align ltac:(lia)) as (High & Top & Map0 & Space).
  destruct (Z_lt_ge_dec (limit s) (stack s - 8 - depth r)) as [Room|Overflow].
  2: { refine (SelectSavedMap.lift a result outer (B.view c) ge (layout_of md) _ _ (rentry_lines r (entry_plan g p)) dst next (call_machine c)
         (SelectSavedMap.outer_owned _ _ _ _ Loan Upper Limit TLS ltac:(lia)) (fun _ _ _ H => H) _).
       rewrite <- (firstn_skipn 7 (rentry_lines r (entry_plan g p))).
       destruct Map0 as (_ & Apart & Map0).
       change (tls s + 24 <= limit s - stack_slack \/ stack s + 8 <= tls s) in Apart. fold s in Floor.
       apply (SelectSavedOpen.checked_prefix a c ge (layout_of md) next r p n _ _ dst Ret ltac:(lia) Fits Range High Top Floor).
       - fold s. lia.
       - intros x X'. apply Map0. change (limit s - stack_slack <= x < stack s + 8 \/ tls s <= x < tls s + 24). fold s in X'. lia.
       - intros t Good. fold s in Good. lia. }
  assert (Prep : D.prepared w grant md c n K ro p r).
  { split; [exact V|]. split; [exact Member|]. split; [exact N|]. split; [exact Ret|]. split; [exact Loan|]. split; [exact Args|].
    exists (fun _ => CNone),[]. exact (Space Room). }
  destruct (In_nth_error _ _ Member) as (j & At).
  assert (X : In (Item j g p r Entry) (items md)).
  { apply item_origin. exists j,g,p,r. split; [exact At|]. split; [exact Plain|]. split; [exact Low|]. split; [exact Alloc|now left]. }
  destruct (SelectSavedMap.emitted a (result:=result) w outer grant md c n K ro p r im ge dst b bs
    ((lf,pd)::lc_callers l) fuel Ready (linked_origins _ _ Honest) (metadata_at _ _ _ _ _ _ _ _ Kept) Upper Limit TLS Scan Old
    Prep Low Alloc Blocks Fits (linked_tail _ _ _ a _ _ _ Built Member Plain Low Alloc)
    (fun _ => SelectFamilies.origin_address _ _ a Built _ "c"%string X (or_introl eq_refl)) Image Test Origin Params Free Check) as [_ Steps].
  refine (result_post md os a ge outer _ _ _ _ _ _ Steps _).
  intros dest after t (Dest & After & Map & Safe & Published & Active & Cell & Bits & _ & Area & New).
  do 8 (split; [assumption|]). split; [intros x X'; rewrite Map; now apply Back'|].
  assert (Change : private_change o s t).
  { pose proof (SelectBuffer.placement _ _ _ Loan) as Place. pose proof (proj1 (packet_range n (incoming_words c))).
    fold s o in Place,Limit,TLS,Upper,Safe. intros x Away. split; [apply Safe; lia|now rewrite Map]. }
  split.
  - assert (Memory : lc_mem l = lc_mem next) by exact (eq_sym Mem).
    pose proof (retained_change _ _ _ _ _ _ _ _ _ Ready Kept Map Change) as NewHeap.
    destruct NewHeap. constructor; rewrite <- ?Memory; assumption.
  - split; [|exact New]. destruct Active as (p' & r' & P & C & Body).
    change (lower_function sy g = Some p') in P. assert (p' = p) by congruence. subst p'.
    change (allocated_context sy g p = Some r') in C. assert (r' = r) by congruence. subst r'.
    exact (installed w md c n K ro p r im rt b bs _ fuel t Low Alloc Blocks (private_metadata _ _ _ _ _ Ready Change)
      (body_frame _ _ _ _ _ Body) Bits).
Qed.

(** Giving one general register to the buffer cannot reduce the
    number of arguments on the stack. Floating arguments use the
    same independent register bank in both conventions. *)
Lemma fewer ks rs ts x i j : (List.length ts <= List.length rs)%nat -> i <= j ->
  snd (fst (bank_locations ks rs x i)) <= snd (fst (bank_locations ks ts x j)).
Proof.
  revert rs ts x i j. induction ks as [|k ks IH]; intros rs ts x i j Len Bound; [exact Bound|].
  cbn [bank_locations]. destruct (float_class k); [destruct (x <? eight)|destruct rs,ts]; try (simpl in Len; lia);
    repeat match goal with |- context [bank_locations ks ?a ?b ?c] =>
      let E := fresh in destruct (bank_locations ks a b c) as [[? ?] ?] eqn:E end;
    match goal with A : bank_locations ks ?r ?x ?i = _, B : bank_locations ks ?t ?x ?j = _ |- _ =>
      specialize (IH r t x i j ltac:(simpl in *; lia) ltac:(lia)); rewrite A,B in IH; exact IH end.
Qed.

Lemma gap f n ws s parent before rc u : 0 <= n -> frame rc parent u ->
  ResultArea.packet n ws = ResultArea.packet n (Abi.fast_params (fn_params f)) ->
  ResultArea.area_passed rc n ws u before -> stack s = stack before - 8 ->
  stack s + 8 + stack_bytes (SelectHomes.stack_words f) < stack parent - 8 - depth rc.
Proof.
  intros N (_ & SP & _) Packet Passed Push.
  pose proof (ResultArea.passed_stack _ _ _ _ _ Passed) as Stack. fold (stack before) (stack u) in Stack.
  pose proof (ResultArea.buffer_holds n N). unfold at_slot in SP. rewrite Packet in Stack.
  pose proof (fewer (map word_class (Abi.fast_params (fn_params f))) (form_short_regs Registers)
    (form_short_regs (Buffer n)) 0 0 0 ltac:(cbn; lia) ltac:(lia)) as Less.
  assert (Size : stack_bytes (SelectHomes.stack_words f) <= ResultArea.packet n (Abi.fast_params (fn_params f))).
  { unfold SelectHomes.stack_words,ResultArea.packet,typed_locations,stack_bytes,sixteen.
    apply Z.mul_le_mono_nonneg_r; [lia|]. apply Z.div_le_mono; lia. }
  lia.
Qed.

Lemma borrow outer inner s : limit s - stack_slack <= stack s + 8 ->
  stack s + 8 + stack_bytes (SelectHomes.stack_words (call_function inner)) <= stack (call_machine outer) ->
  borrowed outer (mkFunctionCall (call_label inner) (call_function inner) (call_arguments inner) (call_memory inner) s).
Proof.
  intros Floor Ceiling. right. cbn [call_function call_machine]. intros i Input.
  unfold inputs,SelectHomes.stack_words,typed_locations in *.
  pose proof (ResultArea.bank_range (map word_class (Abi.fast_params (fn_params (call_function inner))))
    (form_short_regs Registers) 0 0) as Bound.
  destruct (bank_locations _ _ _ _) as [[ls count] floats]. cbn [fst snd] in Input,Ceiling.
  pose proof (proj2 Bound i Input). unfold stack_bytes,sixteen in Ceiling.
  pose proof (Z.div_mod (count+1) 2 ltac:(lia)). pose proof (Z.mod_pos_bound (count+1) 2 ltac:(lia)). lia.
Qed.

(** The link in the caller chain and the return address come from
    the same push. We keep that link so the prologue can install the
    ordinary frame without choosing another outgoing machine. *)
Definition linked w md os rt (a : addresses rt (output_lines os)) outer c next site :=
  exists v ls, let addr := address_of a (S site) in let base := push_address (taken v) addr in
    call_machine c = push_address v addr /\
    chain md (call_machine outer) (lc_callers next) base (entry c) ls /\
    Forall2 (SelectSuspended.caller md rt (entry c)) (lc_callers next) ls /\
    returns_to w md os a outer base (lf_fn (lc_frame next)) (lc_callers next).

(** The caller and the callee use the same outer grant. Each machine
    that reaches the named entry carries both the saved continuation
    and the evidence for the callee's first block. A callee with locals
    witnesses nesting directly. Only an outer caller with declarations
    left after a call to a function without locals needs the module test. *)
Theorem through {result : FileCall.exit_contract} w md os rt (a : addresses rt (output_lines os)) ge
    x outer parent st locals cs b pre lead res g args rest m fuel u eb idx payload reads tag n ch pc K ro arrays :
  let call := Call res (Global (fn_name g)) args in let sy := module_symbols md in
  let l := at_inst (fn x) st locals cs (b_label b) (lead ++ call::rest) (b_jump b) m fuel in
  let saved := mkLFrame (fn x) st locals None (Exec (b_label b) rest (b_jump b)) in
  let rc := context x in let ws := fast_args args in let lines := SelectSavedSend.setup rc n ws in
  let site := (pc + List.length lines)%nat in let name := impl_symbol tag (name_text (fn_name g)) in
  let actions := SelectSavedSuspend.actions g tag n args ch in
  program_ok md ge -> force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  In (IFunc g) md -> setjmp_func g = false -> In x (items md) -> In b (fn_blocks (fn x)) ->
  b_insts b = pre ++ lead ++ call::rest -> prepared_insts lead = [] ->
  In eb (allocated_blocks (lowered x)) -> In (EPlain idx (PAbi actions)) (eb_insts eb) ->
  lower_inst sy payload reads (FPlain call) = Some (PAbi actions) ->
  placed_at (output_lines os) pc (flat_map (raction_lines rc (eb_label eb) (Text.decimal idx)) actions) ->
  rc_framed rc = true -> buffer_bytes n + ResultArea.packet n ws + 8 <= stack_slack ->
  (forall p r, lower_function sy g = Some p -> allocated_context sy g p = Some r ->
    exists im, B.image_for g p r = Some im /\ parameters im (allocated_placement g p r) (D.actual g n) (incoming_registers p) = true /\
      fits_signed S32 (depth r) = true /\ B.checked r im = true /\ origin_image g r im = true /\
      free_homes r (allocated_placement g p r) = true /\ SelectMapEntry.check_entry_slots r p im (D.actual g n) = true) ->
  ready w md outer -> honest w rt -> backed outer u -> borrowed outer parent -> reached md ge outer l ->
  active_frame w md os a outer (call_machine parent) l u -> retained_on w md outer l u K ro arrays ->
  mapped_slots w (call_machine outer) K m u -> active_demands w md outer l u K ro ->
  exists xs first bs i p r im, fn_blocks g = first::bs /\ lower_function sy g = Some p /\
    allocated_context sy g p = Some r /\ listing os i g p r /\ pl_return p = Buffer n /\ B.image_for g p r = Some im /\
    In (Item i g p r Entry) (items md) /\
    label_pc (output_lines os) name = Some (start os (Item i g p r Entry)) /\
    fragment result a outer ge (layout_of md) (fun dest next raw =>
      let c := mkFunctionCall name g xs m raw in dest = Some (Named name) /\
      next = entry_state g (D.initial_store rt c n p r im) first ((saved,mkPending res None)::cs) m fuel /\
      lstep ge (layout_of md) (at_inst (fn x) st locals cs (b_label b) (call::rest) (b_jump b) m fuel) next /\
      callers_linked w (call_machine outer) (entry c) (entry c) /\
      line_at a (caller_pc raw) = Some (S site) /\
      child result w md os rt a ge outer l (call_machine parent) u K ro arrays rc c n ws site i p r next /\
      (forall rs, res = CTuple rs -> pc = start os x -> buffered_site md x g n args rs saved l ->
        SelectLocalState.live w md outer l u ->
        (local_objects g = [] -> fn x = call_function outer -> SelectLocalPrefix.declarations rest <> [] ->
          SelectLibraryRoom.nesting md = true) -> linked w md os rt a outer c next site))
      (lines ++ [area_call (fn_name g) tag]) pc l u.
Proof.
  intros call sy l saved rc ws lines site name actions Program Built Unique Member Plain X Block Split Skip EB At Lower Here Framed Small
    Checks Ready Honest Back Borrow Path State Heap Slots Live.
  destruct (SelectSavedSuspend.suspend w md os rt a ge (result:=fun _ => result outer) x outer parent st locals cs b pre lead res g args rest m fuel u
    eb idx payload reads tag n ch pc Program Built Unique Member Plain X Block Split Skip EB At Lower Here Framed Small
    ltac:(intros p r P R; destruct (Checks p r P R) as (im & E & A & _); now exists im) Ready Back Path State)
    as (xs & zs & first & bs & i & p & r & im & _ & Blocks & Low & Alloc & Ret & Listed & Image & Packet & EntryItem & Label & Steps).
  destruct (Checks _ _ Low Alloc) as (im' & E & Params & Fits & Test & Origin & Free & Check).
  assert (im' = im) by congruence. subst im'.
  exists xs,first,bs,i,p,r,im. split; [exact Blocks|]. split; [exact Low|]. split; [exact Alloc|].
  split; [exact Listed|]. split; [exact Ret|]. split; [exact Image|]. split; [exact EntryItem|]. split; [exact Label|].
  destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & _).
  refine (SelectSavedMap.lift a result outer parent ge (layout_of md) _ _ _ _ _ _
    (fun m v q z need => local_owned md outer parent cs u ls m v q z need Chain Borrow) _ Steps).
  intros dest next raw (Dest & Next & Step & PC & Run & Pair). split; [exact Dest|]. split; [exact Next|]. split; [exact Step|].
  subst next. destruct (item_facts _ _ X) as (Caller & _ & Plan & Ctx & _). apply nth_error_In in Caller.
  pose proof (proj1 Program) as V.
  assert (N : 0 <= n).
  { destruct (proj1 (ResultRow.large_result md g n V Member) ltac:(now rewrite (ResultRow.plan_return _ _ _ Low),Ret))
      as (ks & _ & [Size|[Size|[Size|[]]]]); injection Size; lia. }
  assert (Suffix : SelectSuspended.call_suffix saved).
  { exists b,(pre ++ lead),call,rest. split; [exact Block|]. split; [now rewrite <- app_assoc|now split]. }
  pose proof (enter (result:=result) w md os rt a ge outer l (call_machine parent) u K ro arrays (lowered x) rc saved (mkPending res None)
    (mkFunctionCall name g xs m raw) n ws site tag i p r im first bs fuel V Built Ready Honest State Back Heap Slots Live Caller Plan Ctx Framed
    eq_refl eq_refl Suffix eq_refl N Small Packet Run Pair Member Plain Low Alloc Ret Blocks Fits Image Test Origin Params Free Check) as [Links Child].
  split; [exact Links|]. split; [exact PC|].
  split; [exact Child|]. intros rs Tuple Place Site Local Nest.
  set (c := mkFunctionCall name g xs m raw) in *.
  destruct Child as (_ & _ & _ & _ & _ & _ & _ & (v & links & _ & Passed & Entered & Push & Floor & Susp & Chain' & Count) & _).
  set (addr := address_of a (S site)) in *. set (base := push_address (taken v) addr) in *.
  exists v,(frame_link rc (call_machine parent)::links). split; [exact Push|]. split; [exact Chain'|]. split; [exact Count|].
  fold addr base.
  destruct (SelectSavedMap.anchor v addr) as (SP & _ & Lim & _). rewrite <- Push in SP,Lim. fold base (entry c) in SP,Lim.
  pose proof (entered_stack _ _ Entered) as Height.
  assert (Stack : stack base = stack raw) by exact (eq_trans SP (proj1 (taken_facts raw))).
  assert (Room : 8 <= stack v).
  { pose proof (get_reg_range S64 RSP (call_machine c)). unfold stack in *. lia. }
  destruct (here _ _ _ _ _ _ _ _ State) as (q & t & Q & T & Body).
  fold sy in Plan,Ctx.
  change (lower_function sy (fn x) = Some q) in Q. rewrite Plan in Q. injection Q as <-.
  change (allocated_context sy (fn x) (lowered x) = Some t) in T. rewrite Ctx in T. injection T as <-.
  pose proof (gap g n ws base (call_machine parent) v rc u N (body_frame _ _ _ _ _ Body) Packet Passed
    (eq_trans Stack Height)) as Distance.
  right; right; right; right. exists n. split; [change (return_protocol (fn_ret g) = Some (Buffer n)); now rewrite (ResultRow.plan_return _ _ _ Low),Ret|].
  exists c,(S site),parent,u,l,x,v,links,args,rs. split.
  - unfold caller_pc in *. rewrite Stack. assert (Bytes : bytes base = bytes raw) by (change (bytes base = bytes (call_machine c)); rewrite Push; reflexivity).
    now rewrite Bytes.
  - split.
    { apply (borrow outer c base); [rewrite SP,Lim; lia|].
      pose proof (proj1 (bounds_at _ _ _ _ _ _ _ _ State)).
      pose proof (exit_nonneg _ _ _ (SelectInv.area _ _ _ _ _ _ _ _ State _ _ Plan Ctx)) as Depth.
      change (stack base + 8 + stack_bytes (SelectHomes.stack_words g) <= stack (call_machine outer)). fold rc in Depth. lia. }
    split; [exact Plan|]. split; [exact Ctx|]. split; [exact Distance|]. split; [exact State|].
    split; [reflexivity|]. split; [now rewrite Tuple|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact Borrow|]. split; [exact Back|]. split; [exact Local|]. split; [exact Framed|].
    split; [now split|]. split; [exact Packet|]. split; [exact Passed|]. split; [exact Push|].
    split; [reflexivity|]. split; [exact Room|]. split; [exact Susp|]. split; [unfold site; now rewrite Place|].
    split; [|exact Site]. intros Has Later.
    destruct (proj1 (proj2 (Local Has))) as [Outer|Nested]; [|exact Nested].
    destruct (local_objects g) eqn:Objects.
    + exact (SelectLibraryRoom.nesting_sound md (fn x) Caller Has (Nest eq_refl Outer Later)).
    + exists (fn x),b,g,res,args. split; [exact Caller|]. split; [exact Block|]. split; [exact Member|].
      split; [rewrite Objects; discriminate|]. left. exists (fn_name g). split.
      * rewrite Split. apply in_or_app. right. apply in_or_app. right. now left.
      * exact (Amd64ByteOpenLookup.valid_member_direct _ _ V Member).
Qed.
