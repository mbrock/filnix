(** A local call with a different signature has two outcomes at entry.
    A short packet reaches the argument-size reporter. Otherwise the
    body receives converted values and a pending return conversion. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Amd64Flow SelectTerms Plan Layout Regs Amd64Word Amd64Machine Amd64Step Amd64ProcedureLoop
  Amd64AuditCompiler Amd64File Amd64StaticUsesLines Amd64LoopGuard Amd64Compiled Amd64Labels Located
  LocatedAllocation Gimso SelectRep SelectEntry SelectCall SelectDriver SelectInv SelectPacket
  SelectHomes SelectAdapterFrame SelectGenericSetup SelectGenericShort SelectGenericCaller
  SelectGenericArrive SelectDynamicForm SelectGenericStack SelectGenericLocal SelectRouting.
From Backend Require SelectSuspended SelectRuntime SelectRetained SelectImport SelectFlow
  SelectFunctionGet SelectAdapterCall ObjectWords.
From Backend Require PacketLocalSetup BufferedBase BufferedPins BufferEntry FixedSender.
From Backend Require PacketLocalJump PacketLocalArrive.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Theorem local_call {OutsideStep : OpenIR.effect} {how : BufferedOrigin.binding} public w md os {rt} (a : addresses rt (output_lines os)) ge (mode:routing a) c s u pc f st locals b rest j cs m fuel pl rc d q n base off
    args xs zs g first bs init dst tag addr need ws res block idx (after : function_call -> lconfig -> nat -> machine -> Prop) :
  let sy := Abi.module_symbols md in let lo := layout_of md in let outer := call_machine c in let pm := lo_place lo f in
  let r := SelectImportLane.binding_of rc d in let call := RawCall r (Tmp q) args in
  let l := mkLConfig (mkLFrame f st locals None (Exec b (call::rest) j)) cs m fuel in
  let lf := mkLFrame f st locals None (Exec b rest j) in let pd := converted_pending r (fn_ret g) in
  let callers := (lf,pd)::cs in let code := output_lines os in let target := impl_symbol tag (name_text n) in
  let lines := setup rc args in let last := S (pc + List.length lines)%nat in let tail := return_lines rc block idx d in
  let pop := stack_bytes (stack_words g) in
  let R := fun lw cap => forall K ro, SelectRetained.active_demands w md public l u K ro -> SelectRuntime.home_lower w K m ro u lw cap in
  force_pieces (module_code_allocated md) = Some os -> unique_labels code = true ->
  validated md -> SelectRuntime.honest w rt -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  BufferedBase.setup w md public c -> BufferedBase.anchor w md os a how public c u -> reaches mode public pc u -> reached md ge public l -> FixedSender.backed public u -> SelectRetained.resident w md public l u ->
  active_frame w md os a c s l u -> fuel < 0 -> In (IFunc f) md -> SelectSuspended.call_suffix lf ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc -> rc_framed rc = true -> depth rc mod 16 = 0 ->
  saved_locals md c lf cs ->
  (local_objects f <> [] -> SelectLocalState.live w md public l u /\ SelectLocalState.done_at (lc_frame l)) -> SelectImportLane.dynamic_home pm rc d -> lookup q (view pm st) = Some (WPtr (mkPtr base (Fn n))) ->
  function_check_res ge (mkPtr base (Fn n)) = Some ok -> packed rc s u (view pm st) R (SelectImport.buffer_args args) xs zs ->
  map_option (arg_x ge (view pm st)) args = Some xs ->
  slot (rc_cx rc) KAux = Some off -> 8 <= off <= depth rc -> contents s u off = base -> wrap S64 base = base ->
  SelectRuntime.function_lower w n = Some base ->
  (exists j, label_pc code (".L" ++ name_text n ++ "..generic")%string = Some j /\ ObjectWords.header w base (Some addr) (address_of a j) tag) ->
  (forall t j, line_at a (SelectRuntime.word_at t (effective_address (mkAddress RSI 8) t)) = Some j -> stays mode SelectAdapterCall.generic_line t) ->
  (forall t, line_at a (SelectRuntime.word_at t (get_reg S64 RSI t)) = Some dst -> stays mode SelectFastCall.indirect_line t) ->
  SelectRuntime.fast_object w n = Some (tag,addr) -> SelectFunctionGet.function_ok md n = true ->
  find_direct n md = Some (Semantics.Defined g) -> Abi.public_object g = Some (FastAndGeneric tag need ws res) ->
  (forall p r, Abi.lower_function sy g = Some p -> allocated_context sy g p = Some r -> SelectRuntime.local_target g r = true) ->
  fn_blocks g = first::bs -> Forall (fun p => In (fst p) [W;L;P;Double]) (fn_params g) ->
  In (fn_ret g) [RVoid;RClass W;RClass L;RClass P;RClass Double] ->
  (List.length args <= 32)%nat ->
  (((List.length args < List.length (fn_params g))%nat /\ 8 * Z.of_nat (List.length (fn_params g)) < 2147483648) \/
    ((List.length (fn_params g) <= 32)%nat /\ pop + 32 <= stack_slack)) ->
  ((List.length (fn_params g) <= List.length args)%nat -> forall p r, Abi.lower_function sy g = Some p ->
    allocated_context sy g p = Some r -> pop + 32 + Z.max 0 (depth r) <= stack_slack) ->
  ((List.length (fn_params g) <= List.length args)%nat -> forall ys e,
    packet_at g ys (SelectWire.direct_args md g) e -> loaded (lo_place lo g) (bindings g ys) (init ys e)) ->
  label_pc code target = Some dst -> (dst < List.length code)%nat -> cuts os md dst = true ->
  placed_at code pc (lines ++ [SelectAdapterCall.generic_line]) -> (last < List.length code)%nat -> placed_at code last tail ->
  (forall i, (pc <= i < last + List.length tail)%nat -> cuts os md i = false) -> channel_exit md os lf cs (last + List.length tail)%nat ->
  ((List.length (fn_params g) <= List.length args)%nat -> forall ys pre ret,
    let entry := push_address (preload md g pre) ret in let next := entry_state g (init ys entry) first callers m fuel in
    List.length ys = List.length (fn_params g) -> lstep ge lo l next -> private_change outer u entry -> FixedSender.backed public entry -> SelectRetained.resident w md public next entry ->
    incoming_frame w md os a c (mkFunctionCall target g ys m entry) callers fuel -> packet_at g ys (SelectWire.direct_args md g) entry ->
    8 <= stack (preload md g pre) -> limit outer - stack_slack <= stack entry -> stack entry + 24 <= stack outer ->
    after public next dst (push_address pre ret)) ->
  run_by mode (OutsideStep:=OutsideStep) BufferEntry.owned (BufferedBase.checked OutsideStep w ge) ge lo (cuts os md) after public false l pc u.
Proof.
  intros sy lo outer pm r call l lf pd callers code target lines last tail pop R Built Unique Valid Honest Plain Reads Env Ready Anchor Machine Path
    Back Roots State Neg Member Suffix Plan Ctx Framed Depth Objects Cells Home Q Checked Given Sent Aux Off Word Small Pin Header Generic Stay Row
    Ok Find Object Paid Blocks Types Ret Len Fit Reserve Load Label Bound Cut Here Last There Free Exit End.
  destruct (BufferedBase.lookup _ _ _ _ _ _ _ _ Anchor) as (apc & PC & Lookup).
  assert (ReturnPC : exists i, line_at a (SelectReturn.caller_pc (call_machine c)) = Some i) by (exists apc; now rewrite PC).
  pose proof (BufferedBase.local OutsideStep w ge) as LocalExit.
  refine (PacketLocalSetup.setup_segment_by w md os a ge mode public c s u l pc pl rc off base _ R args xs zs after Ready Anchor Back Roots State Plan Ctx Framed
    Aux Off Word Small Given Len Here ltac:(intros; apply Free; unfold last,lines; lia) Machine _).
  intros v _ Prep Packet Mapped Hist Line. pose proof Prep as (_ & Thread & Base & Size & _ & Regs).
  assert (SP : stack v = stack u) by (apply Regs; now left).
  destruct (PacketLocalSetup.adapter_room _ _ _ _ _ _ _ _ _ _ _ Ready Back State Plan Ctx Framed Depth) as (TLS & Low & Floor).
  fold outer in TLS,Low,Floor.
  assert (Found : find_fn ge n = Some (Semantics.Defined g)) by (unfold find_fn; now rewrite (proj1 Env),Find).
  pose proof (PacketLocalJump.jump (result:=BufferedBase.checked OutsideStep w ge) (OutsideStep:=OutsideStep) public w md os a c ge lo mode l v (pc + List.length lines)%nat g (SelectImport.buffer_args args) xs R n base tag addr dst need ws res after) as Jump.
  assert (Length : List.length (SelectImport.buffer_args args) = List.length args) by apply length_map.
  cbn zeta in Jump. rewrite !Length in Jump.
  refine (Jump Built Unique
    LocalExit ReturnPC Ready Honest Pin Header Generic Stay Row Ok Find Object _ Types Ret Len _ (BufferedPins.backing _ _ _ _ Ready _ Mapped) Packet Hist (eq_trans Thread TLS) Size Base
    ltac:(fold outer; unfold stack_slack in Low; lia) ltac:(fold outer; unfold stack_slack; lia) Line Last Label Bound Cut _ _).
  - intros K ro _. apply SelectFlow.null_home. reflexivity.
  - destruct Fit as [Short|[Full Space]]; [now left|]. right. split; [exact Full|].
    pose proof (SelectMixedWire.wire_layout (Abi.fast_params (fn_params g))) as (_ & _ & _ & Nonneg & _).
    change (0 <= pop) in Nonneg. fold pop outer. lia.
  - exact (short_call ge lo f st locals b rest j cs m fuel r q n base args g xs Q Checked Sent Found).
  - intros resume h ys words t Enough Fixed Return Protocol Conv Count Receipt Stores Index At Inside.
    rewrite saved_conversion in Conv.
    destruct (PacketLocalArrive.arrive public w md os a ge c s u f st locals b rest j cs m fuel pl rc d q n base args xs g first bs (init ys) target last
      resume v need h ys words t res (".L" ++ name_text n ++ "..generic")%string block idx Valid Honest Plain Reads Env Ready Path
      Back Roots State Neg Member Suffix Plan Ctx Framed Depth Objects Cells Home Prep Q Checked Sent Found Blocks Fixed Paid Enough Ret Conv
      Count Receipt Len Stores ltac:(intros p z P0 A; specialize (Reserve Enough p z P0 A); fold outer pop; lia) (Load Enough ys) Return Protocol Index At Inside
      (Amd64File.returns_to _ _ a _ _ _ Line Last)
      There ltac:(intros i I; apply Free; fold tail in I; unfold last; split; [lia|exact (proj2 I)]) Exit) as (Step & Change & Back' & Live & Incoming & Args & Room & Bot & Top).
    eexists. split; [exact (rt_step _ _ _ _ Step)|].
    exact (End Enough ys t (address_of a resume) Count Step Change Back' Live Incoming Args Room Bot Top).
Qed.
