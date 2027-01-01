(** When a pointer selects a variadic function, the adapter copies
    the arguments before it calls the private body. We follow the
    original words into the copy and the converted values into the
    named parameters. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Term Syntax Values Semantics ExternalMachine.
From Backend Require Import Asm Amd64Flow SelectTerms Text Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Procedure Amd64ProcedureLoop Amd64AuditCompiler Amd64File Amd64StaticUsesLines Amd64LoopGuard
  Amd64Compiled Amd64Labels Located LocatedAllocation Gimso SelectRep SelectCall SelectInv SelectPacket
  SelectHomes SelectAdapterFrame SelectGenericWords SelectGenericStep SelectGenericSetup
  SelectGenericCaller SelectDynamicForm SelectGenericLocal SelectRuntime SelectRetained SelectImportRoots
  SelectSnapshotLayout SelectLayout SelectNamedTarget Amd64AuditInterface SelectDriver
  SelectRouting.
From Backend Require SelectSuspended SelectImport SelectFlow SelectFunctionGet SelectAdapterCall
  SelectVariadicRoute SelectNamedRun SelectVariadicStep LocatedReplay.
From Backend Require PacketLocalSetup PacketLocalOnlyJump BufferedBase BufferedPins BufferEntry FixedSender.
From Backend Require BufferedOrigin BufferedBuffer BufferedPush BufferedInvoke LocalRoute LocalBody LocalRun PacketLocalReceipt PacketLocalGuard Ledger OpenLocated.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section CallerMode.

Theorem invoke {OutsideStep : OpenIR.effect} {how : BufferedOrigin.binding} public
    w md os {rt} (a : addresses rt (output_lines os)) ge (mode : routing a) c s u pc f st locals b rest j cs m fuel pl rc d q n base off
    args xs zs g first bs need ws res block idx x im body :
  let sy := Abi.module_symbols md in let lo := layout_of md in let outer := call_machine c in let pm := lo_place lo f in
  let r := SelectImportLane.binding_of rc d in let call := RawCall r (Tmp q) args in
  let l := mkLConfig (mkLFrame f st locals None (Exec b (call::rest) j)) cs m fuel in
  let lf := mkLFrame f st locals None (Exec b rest j) in let pd := converted_pending r (fn_ret g) in
  let code := output_lines os in let generic := impl_symbol 0 (name_text n) in
  let lines := setup rc args in let last := S (pc + List.length lines)%nat in let tail := return_lines rc block idx d in
  let k := List.length (Abi.fast_params (fn_params g)) in
  let R := fun lw cap => forall K ro, active_demands w md public l u K ro -> home_lower w K m ro u lw cap in
  let after := rep os md (BufferedInvoke.indexed (how:=how) w md os a ge c OutsideStep mode) in
  force_pieces (module_code_allocated md) = Some os -> unique_labels code = true ->
  balance w true public lf cs m -> SelectRuntime.local_target g (context x) = true ->
  program_ok md ge -> honest w rt -> BufferedBase.setup w md public c -> FixedSender.ready w md public how -> BufferedBase.anchor w md os a how public c u -> returns_outside a public /\ BufferedBase.support w md os a mode public ->
  (exists i, label_pc code (call_label public) = Some i) -> reaches mode public pc u -> reached md ge public l ->
  LocatedReplay.replay md ge public l -> OpenLocated.open_reached OutsideStep md ge public l -> Ledger.account w (call_memory public) m -> FixedSender.backed public u -> resident w md public l u ->
  active_frame w md os a c s l u -> fuel < 0 -> In (IFunc f) md -> SelectSuspended.call_suffix lf ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc -> rc_framed rc = true -> depth rc mod 16 = 0 ->
  saved_locals md c lf cs ->
  (local_objects f <> [] -> SelectLocalState.live w md public l u /\ SelectLocalState.done_at (lc_frame l)) -> SelectImportLane.dynamic_home pm rc d -> lookup q (view pm st) = Some (WPtr (mkPtr base (Fn n))) ->
  function_pointer ge n = Some (mkPtr base (Fn n)) -> packed rc s u (view pm st) R (SelectImport.buffer_args args) xs zs ->
  map_option (arg_x ge (view pm st)) args = Some xs ->
  slot (rc_cx rc) KAux = Some off -> 8 <= off <= depth rc -> contents s u off = base -> wrap S64 base = base ->
  function_lower w n = Some base -> (exists q, label_pc code generic = Some q /\ SelectImport.generic_header w base (address_of a q)) ->
  SelectFunctionGet.function_ok md n = true ->
  find_direct n md = Some (Semantics.Defined g) -> Abi.public_object g = Some (GenericOnly need ws res) ->
  fn_blocks g = first::bs -> Forall (fun p => In (fst p) [W;L;P]) (fn_params g) -> In (fn_ret g) [RVoid;RClass W;RClass L;RClass P] ->
  (local_objects g <> [] -> SelectRuntime.nested md) -> variadic_func g = true -> separate g = true ->
  (List.length (fn_params g) <= List.length args <= 32)%nat -> pop k + 48 + Z.max 0 (depth (context x)) <= stack_slack ->
  In x (items md) -> fn x = g -> action x = Entry -> listing os (index x) g (lowered x) (context x) ->
  body_image g (lowered x) (context x) = Some im ->
  Abi.lower_function sy g = Some (lowered x) -> allocated_context sy g (lowered x) = Some (context x) ->
  parameters im (allocated_placement g (lowered x) (context x)) (body_sources g) (incoming_registers (lowered x)) = true ->
  linked_word rt (generic ++ ".body") 0 = Some body -> body_read rt code body 8 Read ->
  (forall v m, represents_memory w v m -> accessible S64 body v = true /\ read_at S64 (bytes v) body = address_of a (start os x)) ->
  (start os x < List.length code)%nat ->
  placed_at code pc (lines ++ [SelectAdapterCall.generic_line]) -> (last < List.length code)%nat -> placed_at code last tail ->
  (forall i, (pc <= i < last + List.length tail)%nat -> cuts os md i = false) -> channel_exit md os lf cs (last + List.length tail)%nat ->
  (forall v dst, line_at a (word_at v (effective_address (mkAddress RSI 8) v)) = Some dst -> stays mode SelectAdapterCall.generic_line v) ->
  (forall v, line_at a (word_at v (get_reg S64 RSI v)) = Some (start os x) -> stays mode SelectFastCall.indirect_line v) ->
  run_by mode (OutsideStep:=OutsideStep) BufferEntry.owned (BufferedBase.checked OutsideStep w ge) ge lo (cuts os md) after public false l pc u.
Proof.
  intros sy lo outer pm r call l lf pd code generic lines last tail k R after Built Unique Reserve Paid Program Honest Ready Sender Anchor External Origin
    Machine Path Replay ActualPath Account Back Roots State Neg Member Suffix Plan Ctx Framed Depth Objects Live Home Q Global Given Actual Aux Off Word Small
    Pin Header Ok Find Object Blocks Types Ret Nested Var Sep [Enough Len] Room X Fn Act Listing Image Lower Context
    Inputs Link Own Read Bound Here Last There Free Exit Generic Private.
  destruct (BufferedBase.lookup _ _ _ _ _ _ _ _ Anchor) as (apc & PC & Lookup).
  assert (ReturnPC : exists i, line_at a (SelectReturn.caller_pc (call_machine c)) = Some i) by (exists apc; now rewrite PC).
  pose proof (BufferedBase.local OutsideStep w ge) as LocalExit.
  refine (PacketLocalSetup.setup_segment_by w md os a ge mode public c s u l pc pl rc off base _ R args xs zs after Ready Anchor Back Roots State Plan Ctx Framed
    Aux Off Word Small Given Len Here ltac:(intros; apply Free; unfold last,lines; lia) Machine _).
  intros v Reach Prep Packet Mapped Hist Line. pose proof Prep as (_ & Thread & Base & Size & _ & Regs).
  assert (SP : stack v = stack u) by (apply Regs; now left).
  destruct (PacketLocalSetup.adapter_room _ _ _ _ _ _ _ _ _ _ _ Ready Back State Plan Ctx Framed Depth) as (TLS & Low & Floor).
  fold outer in TLS,Low,Floor. unfold stack_slack in Low.
  set (saved := SelectImport.buffer_args args) in *.
  assert (Same : List.length saved = List.length args) by apply length_map.
  destruct (converted c R v _ ltac:(intros K ro _; apply SelectFlow.null_home; reflexivity) Types 0 saved xs
    ltac:(lia) ltac:(lia) ltac:(lia) Packet) as (ys & words & Conv & _).
  assert (Width : (k <= 64)%nat).
  { unfold k. enough (forall ps, (List.length (Abi.fast_params ps) <= 2 * List.length ps)%nat) by
      (specialize (H (fn_params g)); lia).
    unfold Abi.fast_params. induction ps as [|[cl id] ps IH]; [easy|]. destruct cl; cbn; lia. }
  assert (Protocol : need = 8 * Z.of_nat (List.length (fn_params g)) /\ Abi.adapter_return (fn_ret g) = Some res /\ ar_return res = Registers).
  { unfold Abi.public_object in Object. cbn zeta in Object. destruct (Abi.adapter_return _) as [ar|] eqn:Result; [|discriminate].
    rewrite Var in Object. injection Object as <- _ <-. split; [now rewrite Zlength_correct,length_map|]. split; [reflexivity|].
    destruct Ret as [H|[H|[H|[H|[]]]]]; rewrite <- H in Result; injection Result as <-; reflexivity. }
  destruct Protocol as (Need & Result & Protocol).
  refine (PacketLocalOnlyJump.only_jump public w md os a c ge lo mode l v _ g n base need ws res after Built Unique LocalExit ReturnPC Ready Honest Pin Header Ok
    Find Object (BufferedPins.backing _ _ _ _ Ready _ Mapped) Hist Base Reach ltac:(fold outer; lia) ltac:(fold outer; unfold stack_slack; lia) Line Last (Generic v) _).
  intros index To Pos Body Inside. set (entry := push_address v (address_of a last)) in *.
  change (stack entry = stack v - 8) in Pos.
  assert (Cells : SelectGenericSend.packet_at c R entry 0 saved xs).
  { eapply move_packet with (c:=c) (u:=v); [reflexivity| |lia|lia|exact Packet].
    intros x' Cell. pose proof (proj2 (proj2 (BufferedBuffer.space _ _ _ _ Ready) _ Cell)) as Away. fold outer in Away.
    unfold entry,push_address. cbn [bytes set_reg set_bytes].
    rewrite wrap_small by (pose proof (get_reg_range S64 RSP v); fold (stack v) in *; lia).
    apply write_bytes_outside. cbn. unfold stack_slack in Away. lia. }
  rewrite <- Same in Size,Len.
  refine (LocalRoute.to_helper public w md os a c ge mode after l index entry R saved xs generic need ws res Unique LocalExit ReturnPC Ready (BufferedPins.backing _ _ _ _ Ready _ Mapped) To
    ltac:(fold outer; lia) ltac:(fold outer; unfold stack_slack; lia) (eq_trans Thread TLS) Size Cells Len ltac:(lia) Body Inside _).
  intros t at_call Protected TLS' BX RSI Passed Reached Call Tail Silent.
  destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & Count).
  destruct Roots as (K & ro & arrays & Old & Homes & [Active _] & Older & Slots & Lock).
  set (site := mkCallSite b r n args rest j).
  assert (At : invocation_at l site) by (exists call; split; [reflexivity|right; now exists q]).
  destruct (PacketLocalGuard.protect public w md os a ge c l site pl rc s u ls K ro arrays v (address_of a last) t base (pd_conv pd)
    Program Ready Honest Path At State Member Suffix Plan Ctx Framed Depth Chain Count Old Active Older Back Slots Lock Prep Protected TLS')
    as (NZ & Apart & Saved & Send & Child & Parents & Frames & Wait & New & Range & Align & Map & Heap & FreeT & Head & Lim & Help & Linked & Scan & Above).
  assert (Meta : metadata_kept w u t).
  { intros z Z. destruct (metadata_at _ _ _ _ _ _ _ _ Heap z Z) as [A B], (metadata_at _ _ _ _ _ _ _ _ Old z Z) as [C D].
    now rewrite A,B,C,D. }
  assert (Payload : SelectGenericSend.packet_at c (home_lower w K m ro t) t 0 saved xs).
  { eapply SelectNamedRun.packet_change; [exact Passed|]. intros lw cap Root.
    eapply home_change; [exact (Root K ro Active)|reflexivity|auto|auto|auto|exact Meta]. }
  destruct (separate_spec _ Sep) as [Fresh Distinct]. pose proof (proj1 Protected) as T.
  pose proof (proj1 (packed_size _ _ _ _ _ _ _ _ Given)) as Length.
  assert (Found : find_fn ge n = Some (Semantics.Defined g)) by (unfold find_fn; now rewrite (proj1 (proj2 (proj2 (proj2 Program)))),Find).
  assert (Change : private_change outer u t).
  { pose proof Protected as (AtT & MapT & Keep & _).
    intros p Away. split; [|rewrite MapT; exact (f_equal (fun z => z p) (proj1 Prep))].
    assert (Far : p < limit outer - stack_slack \/ stack outer <= p) by lia.
    rewrite Keep by (unfold stack_slack in *; lia). unfold entry,push_address. cbn [bytes set_reg set_bytes].
    rewrite wrap_small by (pose proof (get_reg_range S64 RSP v); fold (stack v) in *; lia).
    unfold write_at. rewrite write_bytes_outside by (cbn; unfold stack_slack in *; lia).
    apply (proj1 (proj2 (proj2 (proj2 (proj2 Prep))))). unfold cc in *. rewrite TLS. tauto. }
  refine (LocalBody.invoke_to (how:=how) (result:=BufferedBase.checked OutsideStep w ge) public w md os a mode ge c at_call t K ro arrays f st locals b rest j cs m fuel d
    (Exec b (call::rest) j) pd saved g xs ys first bs rc s u R zs pl im generic need ws res body x entry ls
    Reserve Objects Paid Program (proj1 (BufferedBase.public _ _ _ _ Ready)) Sender Honest (ex_intro _ os (conj Built (conj eq_refl Unique))) External Origin Path Replay Neg ActualPath Account Anchor Change (BufferedPins.backing _ _ _ _ Ready _ Back) State Framed NZ Apart Plan Ctx Saved _
    Child Parents (LocalRun.waiting_on_entry public w md c l s u entry ls pl rc K ro arrays lf pd _ Plan Ctx (here _ _ _ _ _ _ _ _ State) Saved Frames New Wait) New Map Heap FreeT Head Lim Help Linked Scan Above TLS' BX RSI Payload Len Reached Call
    _ _ Align _ Given (or_intror (conj Types Conv)) _ _ Width Blocks Nested Var _ Distinct X Fn Act Listing Image Lower
    Context Inputs Object Ret Link Own Read Private Bound Unique Tail Silent _); try (fold outer k; lia).
  - destruct (here _ _ _ _ _ _ _ _ State) as (p0 & r0 & P0 & C0 & Body0).
    change (Abi.lower_function sy f = Some p0) in P0. rewrite Plan in P0. injection P0 as <-.
    change (allocated_context sy f pl = Some r0) in C0. rewrite Ctx in C0. injection C0 as <-.
    refine (SelectCallRoots.suspend_cells w md c public f st locals b (call::rest) rest j cs m fuel pl rc s u ls entry K ro pd
      (proj1 (proj1 Objects)) Framed (fun H => proj1 (Live H) H) eq_refl Homes Plan Ctx Body0 Chain _ (proj1 (proj2 (proj2 (proj2 Saved))))).
    intros z Z. destruct (metadata_at _ _ _ _ _ _ _ _ New z Z) as [A B], (metadata_at _ _ _ _ _ _ _ _ Old z Z) as [C D].
    exact (conj (eq_trans A (eq_sym C)) (eq_trans B (eq_sym D))).
  - intros base' init Extent Words FreshB Load.
    unfold saved in Conv. rewrite saved_conversion in Conv.
    destruct (PacketLocalReceipt.indirect_receipt w md public ge f st locals b rest j cs m fuel r q args n base g xs ys (pd_conv pd) first bs init base'
      Program (BufferedBase.public _ _ _ _ Ready) Replay Extent ltac:(unfold value_x; fold lo pm; now rewrite Q) Global Actual Found
      (conversion _ _ _ _ _ Enough ltac:(clear -Ret; cbn in Ret |- *; tauto) Conv) Blocks Var (Fresh ys) Load Words FreshB) as (One & Two & Past).
    split; [eapply rt_trans; [apply rt_step; exact One|apply rt_step; exact Two]|exact Past].
  - right. split; [reflexivity|]. split; [exact Home|]. split; [exact Send|]. split; [exact Protected|].
    intros t' resume Addr End Clear SavedPC. unfold promoted_window,tail,return_lines in *.
    destruct (Abi.generic_result (SelectImportLane.binding_of rc d)).
    exists res,(generic ++ ".done")%string,(local_label (rc_cx rc) block (decimal idx) "retok"),
      (special_label (rc_cx rc) "exc"),(local_label (rc_cx rc) block (decimal idx) "done"),last.
    split; [exact Result|]. split; [exact Protocol|]. split; [exact Ret|]. split; [exact Addr|].
    split; [rewrite SavedPC; unfold entry; rewrite saved_address by exact Last; exact (Amd64File.returns_to _ _ a _ _ _ Line Last)|].
    split; [exact End|]. split; [exact There|]. split; [exact Clear|]. split; [|exact Exit].
    intros i I. apply Free. split; [unfold last in *; lia|exact (proj2 I)].
Qed.
End CallerMode.
