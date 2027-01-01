(** The adapter leaves the caller and the body separated by three
    words. We recover both return addresses and show that the caller
    keeps its roots while the body starts with the converted packet. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance Steps.
From Backend Require Import Asm Text Plan Layout Emit Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditWorld Amd64AuditCompiler Amd64File
  Amd64StaticUsesLines Amd64LoopGuard Located LocatedAllocation Gimso SelectRep SelectStack SelectEntry SelectCall
  SelectReturn SelectMoves SelectDriver SelectInv SelectLocal SelectFragment SelectFile SelectDirect SelectLiveness
  SelectInvoke SelectPacket SelectInstall SelectHomes SelectAdapterFrame SelectGenericWords SelectGenericStep
  SelectGenericLive SelectGenericFrame SelectGenericStack SelectGenericSetup SelectGenericEntry SelectGenericLines
  SelectDynamicForm.
From Backend Require SelectSuspended SelectRuntime SelectRetained SelectResult.
From Backend Require BufferedBase BufferedPush BufferedPins BufferedBuffer BufferedLoan FixedSender RootInstall.
From Backend Require Import SelectRuntime SelectRetained.
From Backend Require PacketLocalLive.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Theorem arrive public w md os {rt} (a : addresses rt (output_lines os)) ge c s u f st locals b rest j cs m fuel pl rc d q n base args xs
    g first bs init target last resume v need h ys zs installed res name block idx :
  let sy := Abi.module_symbols md in let lo := layout_of md in let outer := call_machine c in let pm := lo_place lo f in
  let r := SelectImportLane.binding_of rc d in let call := RawCall r (Tmp q) args in
  let l := mkLConfig (mkLFrame f st locals None (Exec b (call::rest) j)) cs m fuel in
  let lf := mkLFrame f st locals None (Exec b rest j) in let pd := converted_pending r (fn_ret g) in
  let callers := (lf,pd)::cs in let adapter := push_address v (address_of a last) in
  let pop := stack_bytes (stack_words g) in
  let t := preload md g installed in let entry := push_address t (address_of a resume) in
  let next := entry_state g (init entry) first callers m fuel in let code := output_lines os in
  let tail := return_lines rc block idx d in let body := epilogue name res pop in
  validated md -> SelectRuntime.honest w rt -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  BufferedBase.setup w md public c -> reached md ge public l -> FixedSender.backed public u -> SelectRetained.resident w md public l u ->
  active_frame w md os a c s l u -> fuel < 0 -> In (IFunc f) md -> SelectSuspended.call_suffix lf ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc -> rc_framed rc = true -> depth rc mod 16 = 0 ->
  saved_locals md c lf cs ->
  (local_objects f <> [] -> SelectLocalState.live w md public l u /\ SelectLocalState.done_at (lc_frame l)) -> SelectImportLane.dynamic_home pm rc d -> prepared s u v base args -> lookup q (view pm st) = Some (WPtr (mkPtr base (Fn n))) ->
  function_check_res ge (mkPtr base (Fn n)) = Some ok -> map_option (arg_x ge (view pm st)) args = Some xs ->
  find_fn ge n = Some (Semantics.Defined g) -> fn_blocks g = first::bs -> variadic_func g = false ->
  (forall p r, Abi.lower_function sy g = Some p -> allocated_context sy g p = Some r -> SelectRuntime.local_target g r = true) ->
  (List.length (fn_params g) <= List.length args)%nat -> In (fn_ret g) [RVoid;RClass W;RClass L;RClass P;RClass Double] ->
  convert (fn_params g) args xs = Some ys ->
  List.length ys = List.length (fn_params g) ->
  SelectGenericRead.receipt (fun lw cap => forall K ro, SelectRetained.active_demands w md public l u K ro ->
    SelectRuntime.home_lower w K m ro u lw cap) (fn_params g) ys zs installed -> (List.length args <= 32)%nat ->
  SelectGenericRead.installed (ready_bank c adapter need h) installed pop ->
  (forall p r, Abi.lower_function sy g = Some p -> allocated_context sy g p = Some r -> pop + depth r + 32 <= limit outer) ->
  (forall e, packet_at g ys (SelectWire.direct_args md g) e -> loaded (lo_place lo g) (bindings g ys) (init e)) ->
  Abi.adapter_return (fn_ret g) = Some res -> ar_return res = Plan.Registers ->
  line_at a (address_of a resume) = Some resume -> placed_at code resume body ->
  (forall i, (resume <= i < resume + List.length body)%nat -> cuts os md i = false) ->
  line_at a (address_of a last) = Some last -> placed_at code last tail ->
  (forall i, (last <= i < last + List.length tail)%nat -> cuts os md i = false) ->
  channel_exit md os lf cs (last + List.length tail)%nat ->
  lstep ge lo l next /\ private_change outer u entry /\ FixedSender.backed public entry /\ SelectRetained.resident w md public next entry /\
  incoming_frame w md os a c (mkFunctionCall target g ys m entry) callers fuel /\ packet_at g ys (SelectWire.direct_args md g) entry /\
  8 <= stack t /\ limit outer - stack_slack <= stack entry /\ stack entry + 24 <= stack outer.
Proof.
  intros sy lo outer pm r call l lf pd callers adapter pop t entry next code tail body Valid Honest Plain Reads Env Ready Path
    Back Roots State Neg Member Suffix Plan Ctx Framed Depth Objects Cells Home Prep Q Checked Sent Find Blocks Fixed PaidTarget Enough Ret Conv
    Size Receipt Len Stores Reserve Load Return Reg Bound Here Inside Last There Free Exit.
  pose proof State as [(p & z & P0 & R & Body) _ Area _ [ls [Chain Count]] _ Cont Align Limit _].
  change (Abi.lower_function sy f = Some p) in P0. rewrite Plan in P0. injection P0 as <-.
  change (allocated_context sy f pl = Some z) in R. rewrite Ctx in R. injection R as <-.
  specialize (Area _ _ Plan Ctx). pose proof (body_frame _ _ _ _ _ Body) as Frame.
  destruct (BufferedPush.call_space _ _ _ _ _ _ _ _ _ Ready Back Chain Frame Area Framed Align Depth)
    as (Range & Floor & Aligned & _ & _ & NZ & Sep & _).
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & SameLimit & Thread). fold outer in High,SameLimit,Thread.
  assert (Low : 0 <= limit outer - stack_slack /\
    (tls outer + 24 <= limit outer - stack_slack \/ stack outer + 8 <= tls outer)).
  { destruct (BufferedBase.private_root _ _ _ _ Ready) as (Below & _ & T & L & _).
    destruct (BufferedBase.limits _ _ _ (BufferedBase.public _ _ _ _ Ready)) as (Low & Sep0 & _). unfold outer. lia. }
  unfold stack_slack in Low.
  pose proof Stores as (Room & Multiple & _).
  destruct (before_body md g c s u v base args (address_of a last) need h installed Prep Thread ltac:(lia) Stores)
    as (Map & SP & TLS & Bytes & BP & BX & Saved & Addr & Regs).
  fold adapter pop t in Map,SP,TLS,Bytes,BP,BX,Saved,Addr,Regs.
  assert (Pos : stack entry = stack t - 8) by (apply pushed_stack; lia).
  assert (Apart : stack outer + 8 <= tls entry \/ tls entry + 24 <= stack entry)
    by (change (stack outer + 8 <= tls t \/ tls t + 24 <= stack entry); lia).
  assert (Same : forall x, (x < stack t \/ stack u <= x) -> ~ cc outer x -> bytes t x = bytes u x)
    by (unfold cc in *; rewrite <- Thread; exact Bytes).
  pose proof (private_bounds md f pl rc s u Valid Member Plan Ctx Framed Area) as Bounds.
  destruct (adapter_chain md c cs s u ls lf pd pl rc t (address_of a resume) pop Chain Plan Ctx Body
    (BufferedBuffer.space _ _ _ _ Ready) ltac:(fold outer; unfold stack_slack; lia) ltac:(lia) Multiple ltac:(lia) ltac:(lia) SP TLS Same
    BP BX Saved Regs ltac:(fold outer; lia) Limit ltac:(rewrite (proj1 (proj2 Frame)); exact Bounds) ltac:(auto))
    as [Link Child]. rewrite Framed in Child. fold entry in Link,Child.
  assert (Small : wrap S64 (stack t - 8) = stack t - 8).
  { apply wrap_small. pose proof (get_reg_range S64 RSP t). fold (stack t) in *. lia. }
  assert (Image : bytes entry = write_at S64 (bytes t) (stack t-8) (address_of a resume)).
  { unfold entry,push_address. cbn [bytes set_bytes set_reg]. now rewrite Small. }
  assert (Window : adapter_window md os a lf cs rc (SelectImportLane.binding_of rc d) g entry resume).
  { unfold adapter_window. unfold tail,return_lines in There,Free,Exit.
    destruct (Abi.generic_result (SelectImportLane.binding_of rc d)) as [amount out].
    fold pop. split; [lia|].
    split.
    { destruct Receipt as [Given _]. clear -Given. induction Given; constructor; cbn in *; intuition. }
    exists res,(name ++ ".done")%string,(local_label (rc_cx rc) block (decimal idx) "retok"),
      (special_label (rc_cx rc) "exc"),(local_label (rc_cx rc) block (decimal idx) "done"),last.
    split; [exact Return|]. split; [exact Reg|]. split; [exact Ret|].
    split; [unfold entry; rewrite saved_address by exact (proj1 (located _ _ a _ _ Bound)); exact Bound|]. split.
    - rewrite Image,Pos,read_write_at_apart by (cbn; lia). replace (stack t-8+pop+16) with (stack t+pop+8) by ring.
      rewrite Addr,wrap_small; [exact Last|apply address_word; exact (proj1 (located _ _ a _ _ Last))].
    - exact (conj Here (conj There (conj Inside (conj Free Exit)))). }
  assert (Private : private_change outer u entry).
  { intros x Away. unfold stack_slack in Away. split; [|now rewrite <- Map]. rewrite Image.
    assert (Out : ~ (limit outer - 32768 <= x < stack outer)) by tauto.
    unfold write_at. rewrite write_bytes_outside by (change (x < stack t-8 \/ stack t-8+8 <= x); lia). apply Same; [lia|tauto]. }
  assert (Above : forall x, stack s <= x -> ~ cc outer x -> bytes entry x = bytes u x).
  { intros x X Out. rewrite Image. unfold write_at. rewrite write_bytes_outside by (change (x < stack t-8 \/ stack t-8+8 <= x); lia). apply Same; auto; lia. }
  assert (Unique : forall x k, In (k,x) (fn_params g) -> In (P,x) (fn_params g) -> k = P).
  { pose proof (find_fn_in _ _ _ Find) as G. rewrite (proj1 Env) in G.
    intros x k A B. apply (LocatedCuts.unique_class _ x k P (valid_function_temps _ _ Valid G));
      unfold function_temps,Abi.body_params; rewrite Fixed; apply in_or_app; left; apply in_map_iff.
    - now exists (k,x).
    - now exists (P,x). }
  assert (Mod : stack entry mod 16 = 8).
  { replace (stack entry) with (stack u - pop - 24) by lia. rewrite Zminus_mod,(Zminus_mod (stack u) pop 16),Aligned,Multiple. reflexivity. }
  pose proof (paired_packet md g _ ys zs installed (address_of a resume) Receipt ltac:(fold t; lia) Unique) as Pair.
  destruct (PacketLocalLive.enter_body w md os a ge public c s u f st locals b [] rest j cs m fuel pl rc d q args g first bs (init entry) target resume
    ls entry ys Valid Plain Reads Env Honest Ready Path Back Roots State Neg
    eq_refl Member Suffix Plan Ctx Framed NZ Objects Cells Home Size Pair Blocks Fixed PaidTarget
    ltac:(intros p z P0 Z; specialize (Reserve p z P0 Z); lia) (Load entry) Chain Count Link Child Window Apart
    ltac:(fold outer; lia) ltac:(fold outer; unfold stack_slack; lia) Mod Map Private Above)
    as (Back' & NextRoots & Incoming & Packet).
  split; [|split; [exact Private|]; split; [exact Back'|]; split; [exact NextRoots|]; split; [exact Incoming|]; split; [exact Packet|unfold stack_slack; lia]].
  eapply suspend; [exact Q|exact Checked|exact Sent|exact Find|exact Enough|exact Ret|exact Conv| |exact Blocks|exact Fixed|exact (Load entry Packet)].
  exact Size.
Qed.
