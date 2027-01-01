(** A generic entry checks the packet size before it copies arguments.
    When the packet is too short, the caller can reach the error reporter
    without knowing the address of the private body. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Amd64Flow SelectTerms Plan Layout Regs Amd64Word Amd64Machine Amd64Step Amd64ProcedureLoop
  Amd64AuditCompiler Amd64File Amd64StaticUsesLines Amd64LoopGuard Amd64Compiled Amd64Labels Located
  Gimso SelectRep SelectCall SelectDriver SelectInv SelectPacket SelectGenericSetup SelectGenericShort
  SelectGenericCaller SelectRouting.
From Backend Require SelectRuntime SelectRetained SelectImport SelectFunctionGet SelectAdapterCall.
From Backend Require PacketLocalSetup PacketLocalOnlyJump PacketLocalShort BufferedBase BufferedPins BufferEntry FixedSender.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Lemma only_short {OutsideStep : OpenIR.effect} {how : BufferedOrigin.binding} public w md os {rt} (a : addresses rt (output_lines os)) ge (mode:routing a) c s u pc f st locals b rest j cs m fuel pl rc r q n base off
    args xs zs R g need ws res (after : function_call -> lconfig -> nat -> machine -> Prop) :
  let sy := Abi.module_symbols md in let lo := layout_of md in let pm := lo_place lo f in
  let l := mkLConfig (mkLFrame f st locals None (Exec b (RawCall r (Tmp q) args::rest) j)) cs m fuel in
  let code := output_lines os in let lines := setup rc args in let last := (pc + List.length lines)%nat in
  force_pieces (module_code_allocated md) = Some os -> unique_labels code = true ->
  SelectRuntime.honest w rt -> program_environment md ge -> BufferedBase.setup w md public c -> BufferedBase.anchor w md os a how public c u -> reaches mode public pc u ->
  FixedSender.backed public u -> SelectRetained.resident w md public l u -> active_frame w md os a c s l u ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc -> rc_framed rc = true -> depth rc mod 16 = 0 ->
  lookup q (view pm st) = Some (WPtr (mkPtr base (Fn n))) ->
  function_check_res ge (mkPtr base (Fn n)) = Some ok -> packed rc s u (view pm st) R (SelectImport.buffer_args args) xs zs ->
  map_option (arg_x ge (view pm st)) args = Some xs ->
  slot (rc_cx rc) KAux = Some off -> 8 <= off <= depth rc -> contents s u off = base -> wrap S64 base = base ->
  SelectRuntime.function_lower w n = Some base -> (exists j, label_pc code (impl_symbol 0 (name_text n)) = Some j /\ SelectImport.generic_header w base (address_of a j)) ->
  (forall v dst, line_at a (SelectRuntime.word_at v (effective_address (mkAddress RSI 8) v)) = Some dst -> stays mode SelectAdapterCall.generic_line v) -> SelectFunctionGet.function_ok md n = true ->
  find_direct n md = Some (Semantics.Defined g) -> Abi.public_object g = Some (GenericOnly need ws res) ->
  (List.length args <= 32)%nat -> (List.length args < List.length (fn_params g))%nat -> need < 2147483648 -> 40 <= stack_slack ->
  placed_at code pc (lines ++ [SelectAdapterCall.generic_line]) -> (S last < List.length code)%nat ->
  (forall i, (pc < i <= last)%nat -> cuts os md i = false) ->
  run_by mode (OutsideStep:=OutsideStep) BufferEntry.owned (BufferedBase.checked OutsideStep w ge) ge lo (cuts os md) after public false l pc u.
Proof.
  intros sy lo pm l code lines last Built Unique Honest Env Ready Anchor Machine Back Roots State Plan Ctx Framed Depth Q Checked Given Sent
    Aux Off Word Small Pin Header Generic Ok Find Object Len Few Fits Room Here Last Free.
  destruct (BufferedBase.lookup _ _ _ _ _ _ _ _ Anchor) as (apc & PC & Lookup).
  assert (ReturnPC : exists i, line_at a (SelectReturn.caller_pc (call_machine c)) = Some i) by (exists apc; now rewrite PC).
  pose proof (BufferedBase.local OutsideStep w ge) as LocalExit.
  refine (PacketLocalSetup.setup_segment_by w md os a ge mode public c s u l pc pl rc off base _ R args xs zs after Ready Anchor Back Roots State Plan Ctx Framed
    Aux Off Word Small Given Len Here Free Machine _).
  intros v Path (_ & _ & Base & Size & _ & Regs) _ Mapped Hist Line.
  assert (SP : stack v = stack u) by (apply Regs; now left).
  destruct (PacketLocalSetup.adapter_room _ _ _ _ _ _ _ _ _ _ _ Ready Back State Plan Ctx Framed Depth) as (_ & Low & Range).
  assert (Need : need = 8 * Z.of_nat (List.length (fn_params g))).
  { unfold Abi.public_object in Object. cbn zeta in Object. destruct (Abi.adapter_return _); [|discriminate].
    destruct (variadic_func g).
    - injection Object as <- _ _. now rewrite Zlength_correct,length_map.
    - destruct (Abi.signature _ _) as [sg|]; [|discriminate]. destruct (Z.eqb sg Abi.never_signature); [|discriminate].
      injection Object as <- _ _. now rewrite Zlength_correct,length_map. }
  refine (PacketLocalOnlyJump.only_jump public w md os a c ge lo mode l v last g n base need ws res after Built Unique LocalExit ReturnPC Ready Honest Pin Header
    Ok Find Object (BufferedPins.backing _ _ _ _ Ready _ Mapped) Hist Base Path _ _ Line Last (Generic v) _); try lia.
  intros index _ Pos Body Inside.
  refine (PacketLocalShort.early_stop public w md os a c ge lo mode l (push_address v (address_of a (S last))) index (impl_symbol 0 (name_text n)) need ws res true after
    Built Unique LocalExit ReturnPC Ready (BufferedPins.backing _ _ _ _ Ready _ Mapped) _ _ Body Inside _ _ _); try lia.
  1: change (get_reg S64 RDX v < need); lia.
  assert (Found : find_fn ge n = Some (Semantics.Defined g)) by (unfold find_fn; now rewrite (proj1 Env),Find).
  exact (short_call ge lo f st locals b rest j cs m fuel r q n base args g xs Q Checked Sent Found Few).
Qed.
