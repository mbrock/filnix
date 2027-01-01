(** A call must leave the collector a path to every pointer the
    caller will read after the return. The result does not exist
    yet, so the collector need not follow the old value in its slot. *)
From Backend Require BufferedBase BufferedAccess FixedSender BufferedLoan BufferedScan.
From Backend Require BufferedOrigin.

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require SelectLocalStart SelectLocalState SelectRest.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64StaticUsesLines
  Located LocatedAllocation LocatedNeed LocatedLive Gimso SelectRep SelectStack SelectEntry SelectCall
  SelectRuntime SelectDriver SelectRetained SelectLiveness.
From Backend Require SelectSuspended SelectMapActive SelectMapMove SelectInv.
Import ListNotations.
Local Open Scope Z_scope.
From Backend Require RootSaved RootScan PacketRoot ColdOrigin ProviderRoot.
Lemma suspend_cells w md base c f st locals b ins rest j cs m fuel pl rc s u ls entry K ro pd :
  let sy := Abi.module_symbols md in
  let l := mkLConfig (mkLFrame f st locals None (Exec b ins j)) cs m fuel in
  let lf := mkLFrame f st locals None (Exec b rest j) in
  SelectLocalState.done_at lf -> rc_framed rc = true ->
  (local_objects f <> [] -> SelectLocalState.live w md c l u /\ SelectLocalState.done_at (lc_frame l)) ->
  local_roots w md c l u K ro ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  body (function_placement sy f) rc s st u -> chain md (call_machine base) cs s u ls ->
  metadata_kept w u entry -> (forall p, stack u <= p < stack (call_machine base)+8 -> bytes entry p = bytes u p) ->
  waiting w md K m ro entry (lf,pd) (frame_link rc s) ->
  resting w md K m ro entry (SelectLocalState.local_cursor (fst (local_space w)) cs) (lf,pd) (frame_link rc s).
Proof.
  intros sy l lf Done Framed Local [Excluded Homes] Plan Ctx Body Chain Meta Same Temps. split; [exact Temps|].
  split; [exact Done|]. intro Has. destruct (Local Has) as [Alive Complete].
  assert (Base : SelectRest.linked_bp md f u (frame_link rc s)).
  { intros p r P R. fold sy in P,R. rewrite Plan in P. injection P as <-. rewrite Ctx in R. injection R as <-.
    split; [exact Framed|rewrite (proj1 (body_frame _ _ _ _ _ Body)); unfold frame_link,at_slot; lia]. }
  destruct (Alive Has) as (_ & _ & Once & Unique & Low & Span & High & _ & Layout).
  split; [exact Once|]. split; [exact Unique|]. split; [exact Excluded|]. split; [exact Low|]. split; [exact High|].
  intros p r P R bp x n Member. change (Abi.lower_function sy f = Some p) in P. rewrite Plan in P. injection P as <-.
  change (allocated_context sy f pl = Some r) in R. rewrite Ctx in R. injection R as <-.
  destruct (Layout pl rc Plan Ctx x n Member) as [Test Known]. rewrite (proj2 Complete) in Known.
  destruct Known as (id & At & Installed).
  rewrite (SelectRest.full_cursor w l _ _ _ eq_refl Complete),(proj2 (Base pl rc Plan Ctx)) in Installed.
  destruct (SelectLocalInit.storage rc x) as [[obj root]|] eqn:Store;
    [|unfold SelectLocalInit.layout_ok in Test; now rewrite Store in Test].
  split; [exact Test|]. exists id,obj,root. split; [exact At|].
  assert (Aux := Homes pl rc Plan Ctx Framed x n id obj root Member At Test Store).
  rewrite (proj2 (Base pl rc Plan Ctx)) in Aux.
  assert (Preserve : forall a, frame_link rc s + cx_base (rc_cx rc) - depth rc <= a < frame_link rc s + cx_base (rc_cx rc) -> bytes entry a = bytes u a).
  { intros a' A. apply Same. pose proof (proj1 (chain_bounds _ _ _ _ _ _ Chain)).
    pose proof (proj1 (proj2 (body_frame _ _ _ _ _ Body))). unfold at_slot,frame_link in *. unfold at_slot in *. lia. }
  destruct (saved_cell w K m ro u K m ro entry _ _ _ _ _ _ _ _ _ _ Test Store (Excluded x n id Member At)
    (same_rows _ _) ltac:(intros; eapply home_change; eauto) Preserve Installed Aux) as [NewCell Roots]. auto.
Qed.

(** A caller can suspend after an adapter converts its arguments. The
    history of the body tells us which pointers survive the call even
    when the original arguments differ from the current bindings. *)
Theorem push_live_body w md ge base c f st locals b lead rest j cs m fuel res conv call g first bs init pl rc s u ls snapshot entry :
  let outer := call_machine base in let sy := Abi.module_symbols md in
  let l := mkLConfig (mkLFrame f st locals None (Exec b (lead ++ call :: rest) j)) cs m fuel in
  let lf := mkLFrame f st locals None (Exec b rest j) in
  let callers := (lf,mkPending res conv)::cs in
  SelectLocalState.done_at lf -> rc_framed rc = true ->
  (local_objects f <> [] -> SelectLocalState.live w md c l u /\ SelectLocalState.done_at (lc_frame l)) ->
  map fst (Validate.inst_temp_defs call) = Single.result_names res ->
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  BufferedAccess.setup w md c base -> body_history md l -> resident w md c l u -> Fuse.prepared_insts lead = [] ->
  fn_blocks g = first::bs -> Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  body (function_placement sy f) rc s st u -> chain md outer cs s u ls ->
  (exists rt, Forall2 (SelectSuspended.caller md rt u) cs ls) ->
  suspended md outer cs s u ls rc snapshot entry -> bytes snapshot = bytes entry ->
  chain md outer callers entry entry (frame_link rc s::ls) ->
  mapped entry = mapped u -> private_change outer u entry ->
  (forall p, stack s <= p -> ~ cc outer p -> bytes entry p = bytes u p) ->
  (exists os rt (a : Amd64File.addresses rt (Amd64AuditCompiler.output_lines os)),
    origin_links w rt /\ FixedSender.backed c u /\ In (IFunc f) md /\ SelectInv.active_frame w md os a base s l u) ->
  (forall K ro, active_demands w md c l u K ro -> metadata_kept w u entry ->
    incoming_roots w md K m ro entry (lc_frame (entry_state g init first callers m fuel))) ->
  resident w md c (entry_state g init first callers m fuel) entry.
Proof.
  intros outer sy l lf callers Done Framed Local Defs V Plain Reads Env Ready Path (K & ro & arrays & Heap & [Excluded Homes] & [Active _] & Older & [Pages Words] & Free)
    Skip Blocks Plan Ctx Body Chain [rt Count] (_ & Intact & Order & Same & Bounds & _ & Top & _) Bytes Child Map Change Above
    (os & link & a & Origins & Backed & Fn & Frame) Incoming.
  unfold top_link in Top. rewrite Bytes in Same,Top.
  pose proof (suspended_floor _ _ _ (body_frame _ _ _ _ _ Body) Bounds) as Floor.
  pose proof (BufferedAccess.public _ _ _ _ Ready) as G.
  pose proof (BufferedLoan.private _ _ _ _ (BufferedAccess.private_root _ _ _ _ Ready) Change) as Public.
  pose proof (BufferedAccess.preserve _ _ _ G) as Pres.
  pose proof (private_metadata_by _ _ _ _ _ Pres Public) as Meta.
  pose proof (retained_change_by _ _ _ _ _ _ _ _ _ Pres Heap Map Public) as New.
  destruct (BufferedAccess.private_root _ _ _ _ Ready) as (_ & _ & Thread & _ & Head & _).
  fold outer in Thread,Head.
  exists K,ro,arrays. split; [destruct New; constructor; assumption|].
  split.
  { split; [intros x n id Member Eq|intros pl' rc' P' C' F' x n id obj root Member Eq];
      change (lookup x (SelectLocalStart.pending g) = Some (Some id)) in Eq;
      rewrite (SelectLocalStart.undeclared g x n Member) in Eq; discriminate. }
  split; [apply at_cut; [eapply SelectForwardWindow.arrival; exact Blocks|exact (Incoming K ro Active Meta)]|]. split.
  2: { split; [|exact (eq_trans (proj2 (entry_stable _ _ _ Pres _ _ _ (history_at _ _ _ _ _ _ _ _ Heap) Public)) Free)].
       refine (BufferedScan.push_map_access w md os link a base c s l u K ro arrays entry V Ready Origins Backed Fn Frame Heap
         (conj Pages Words) Map Meta Top _).
       intros p P Away. destruct (Z_le_dec (stack s) p); [apply Above;[assumption|unfold cc;now rewrite Thread]|].
       pose proof (proj1 (chain_bounds _ _ _ _ _ _ Chain)). apply Same. lia. }
  exists (frame_link rc s::ls). split.
  2: { pose proof (chain_links _ _ _ _ _ _ Child) as Prefix. unfold top_link in *.
       now rewrite (proj2 (proj2 (chain_bounds _ _ _ _ _ _ Child))),Thread,Head in Prefix. }
  constructor.
  2: { assert (State : SelectRep.active md s l u) by (exists pl,rc; auto).
       assert (Older' : suspended_demands w md base l u K ro).
       { change (suspended_demands w md c l u K ro) in Older. unfold suspended_demands in *.
         cbn zeta in *. unfold top_link in Head,Older |- *. fold outer. now rewrite Thread,Head. }
       pose proof (waiting_at w md base l u K ro s ls Chain State Count Older') as Prev.
       eapply waiting_change; [exact Chain|exact Prev|reflexivity|apply same_rows|exact Meta|intros; apply Same; lia]. }
  refine (suspend_cells w md base c f st locals b (lead ++ call::rest) rest j cs m fuel pl rc s u ls entry K ro (mkPending res conv) Done Framed Local (conj Excluded Homes) Plan Ctx Body Chain Meta Same _).
  intros plan ctx Lower Alloc n p Class Need SkipResult Read off Low.
  change (Abi.lower_function sy f = Some plan) in Lower. rewrite Plan in Lower. injection Lower as <-.
  change (allocated_context sy f pl = Some ctx) in Alloc. rewrite Ctx in Alloc. injection Alloc as <-.
  pose proof (local_locations ge (layout_of md) [] f st locals cs b lead (call::rest) j m fuel Skip) as Locs.
  destruct (carry_path_body _ _ _ _ _ V Plain Reads Env Path Locs) as ((state & Link & _) & _ & Back).
  assert (Before : exists D, LocatedLive.ready f D (Exec b (call::rest) j)) by (inversion Link; subst; eexists; eassumption).
  destruct Before as [D Before].
  assert (Live : needed f (Exec b (call::rest) j) n).
  { eapply carry; [exact Before|apply instr|exact Need|]. rewrite Defs. exact SkipResult. }
  pose proof (Active n p Class (proj1 (Back n Live Class ltac:(auto) off Low)) ltac:(auto) Read off Low) as Root.
  change (pm_lower (function_placement sy f) n = HSlot off) in Low.
  unfold function_placement in Low. rewrite Plan,Ctx in Low.
  destruct (home_slot _ _ _ n P off (or_intror (conj eq_refl (eq_sym Low)))) as [key Slot].
  replace (frame_link rc s + cx_base (rc_cx rc)) with (get_reg S64 RBP u) by
    (rewrite (proj1 (body_frame _ _ _ _ _ Body)); unfold frame_link,at_slot; lia).
  unfold word_at. rewrite (read_at_agree S64 (bytes entry) (bytes u)).
  - eapply home_change; [exact Root|reflexivity|auto|auto|auto|exact Meta].
  - rewrite (proj1 (body_frame _ _ _ _ _ Body)). apply Intact. left. now exists key,off.
Qed.

Definition push_live w md ge base c f st locals b lead rest j cs m fuel res conv call g first bs init pl rc s u ls snapshot entry
    done_at framed live defs V plain reads env setup path :=
  push_live_body w md ge base c f st locals b lead rest j cs m fuel res conv call g first bs init pl rc s u ls snapshot entry
    done_at framed live defs V plain reads env (BufferedAccess.prepared _ _ _ _ setup)
    (reached_body md ge c _ V plain reads env (BufferedBase.member _ _ _ (BufferedBase.public _ _ _ _ setup)) path).

(** Each call saves the state that its own return must restore. The
    younger frame inherits the thread and stack bounds, while the
    older frames keep their own register saves and return addresses. *)

From Stdlib Require Import List String Bool ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance Steps.
From Nanofil Require Interval Evidence.
From Backend Require Import SelectCallee SelectWindows SelectHomes SelectInstall Amd64Survives SelectPacket SelectRelease SelectReservation.
From Backend Require Import Asm Plan Layout Emit Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditWorld Amd64AuditInterface
  Amd64AuditCompiler Amd64Compiled Amd64File Amd64StaticUsesLines Amd64LoopGuard
  Located LocatedAllocation Gimso SelectRep SelectStack SelectEntry SelectCall SelectReturn SelectMoves
  SelectDriver SelectInv SelectLocal SelectFragment SelectFile SelectCallRoots SelectDirect SelectLiveness.
From Backend Require Import SelectTransmit SelectImportLane SelectDirectSend SelectDirectPacket SelectRouting.
From Backend Require SelectMixed SelectMixedWire SelectLocalState.
From Backend Require Import SelectAdapterFrame.
From Backend Require SelectSuspended SelectRuntime SelectRetained SelectLet LocatedCuts SelectResult SelectWire SelectTrace.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.
From Backend Require Import SelectInvoke.
From Backend Require RootSaved PacketRoot ProviderRoot RootScan.
Theorem call_space_access w md public c cs s u ls rc :
  BufferedAccess.setup w md public c -> FixedSender.backed public u -> chain md (call_machine c) cs s u ls ->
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
  destruct (BufferedAccess.limits _ _ _ (BufferedAccess.public _ _ _ _ Ready)) as (_ & Apart & _).
  pose proof (proj1 (BufferedAccess.private_root _ _ _ _ Ready)).
  destruct (BufferedAccess.private_root _ _ _ _ Ready) as (_ & _ & T & L & _).
  unfold stack_slack in Apart. unfold frame_link,at_slot in *.
  split; [lia|]. split; [lia|]. split.
  - rewrite SP,Zminus_mod,(Zminus_mod (stack s) 8 16),Align,Depth. reflexivity.
  - split; [eapply BufferedScan.stack_word_access; [exact (BufferedAccess.public _ _ _ _ Ready)|exact Back|unfold stack_slack; lia|lia]|].
    split; [lia|]. split; [lia|]. split; [lia|]. exists d. split; [exact Slot|]. split.
    + pose proof (exit_disp _ _ _ Area) as Fits. unfold fits_signed in *.
      rewrite Bool.andb_true_iff,Z.leb_le,Z.ltb_lt in Fits |- *. lia.
    + split; [lia|]. split; [lia|]. split; [lia|]. apply (exit_map _ _ _ Area). left. unfold at_slot. lia.
Qed.
Definition call_space w md public c cs s u ls rc setup :=
  call_space_access w md public c cs s u ls rc (BufferedAccess.prepared _ _ _ _ setup).
Theorem suspend_links_access w md rt public c cs s u ls lf pd pl rc snapshot entry :
  let outer := call_machine c in let sy := Abi.module_symbols md in let f := lf_fn lf in
  BufferedAccess.setup w md public c -> SelectRuntime.honest w rt -> SelectRuntime.metadata_kept w (call_machine public) entry ->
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
    - unfold saved. rewrite Linked. right. right. right. right. right. now left.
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
      * pose proof (BufferedScan.origins_access _ _ _ (BufferedAccess.public _ _ _ _ Ready)) as Tables.
        destruct (proj1 Tables f Member which ltac:(cbn in Kind |- *; tauto)) as (o & info & Item & _).
        pose proof (proj1 (SelectRuntime.linked_origins _ _ Honest _ _ _ _ Item)) as Address.
        rewrite Origin in Address. injection Address as <-.
        assert (Listed : SelectRuntime.listed w (SelectRuntime.word_at entry (p+8)) info) by (eexists;exact Item).
        replace (SelectRuntime.word_at entry (SelectRuntime.word_at entry (p+8))) with info; [exact Listed|].
        rewrite <- (proj2 (proj1 (proj2 Tables) _ _ Listed)).
        apply read_at_agree. intros i I. cbn in I. symmetry. apply Meta. right. left.
        eexists _,info. split; [exact Listed|left; lia].
      * split; [left; lia|]. rewrite Prev. intro NZ. left.
        pose proof (proj1 (Older _ _ (SelectRuntime.current _ _ _ NZ))). lia.
    + destruct (Older _ _ Old) as (Above & Sep & Rest). rewrite TLS. split; [lia|]. now split.
Qed.
Definition suspend_links w md rt public c cs s u ls lf pd pl rc snapshot entry setup :=
  suspend_links_access w md rt public c cs s u ls lf pd pl rc snapshot entry (BufferedAccess.prepared _ _ _ _ setup).
Section Call.
Context {how : BufferedOrigin.binding}.
Context {OutsideStep : OpenIR.effect}.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv).
Let sy := Abi.module_symbols md.
Let lo := layout_of md.
Hypothesis Valid : validated md.
Hypothesis Honest : SelectRuntime.honest w rt.
Lemma push_snapshot_access public c f st locals b rest j cs m fuel pl rc s u ls entry d resume pt target g xs :
  let outer := call_machine c in let lf := mkLFrame f st locals None (Exec b rest j) in
  let pd := mkPending (binding_of rc d) None in
  let inner := mkFunctionCall target g xs m entry in let pm := lo_place lo f in
  let l := mkLConfig (mkLFrame f st locals None pt) cs m fuel in
  BufferedAccess.setup w md public c -> backed c u -> fuel < 0 -> active_frame w md os a c s l u ->
  SelectRuntime.metadata_kept w (call_machine public) entry -> private_change outer u entry ->
  (forall p, stack s <= p -> bytes entry p = bytes u p) ->
  (stack outer + 8 <= tls entry \/ tls entry + 24 <= stack entry) ->
  limit s - stack_slack + 8 <= stack entry -> stack entry mod 16 = 8 ->
  SelectResult.compatible_result (fn_ret g) (type_of rc d) ->
  List.length xs = List.length (fn_params g) ->
  borrowed c inner -> (forall i, In (LocStack i) (inputs g) -> 0 <= i) ->
  (forall p r, Abi.lower_function sy g = Some p -> allocated_context sy g p = Some r -> depth r + 8 <= stack entry) ->
  packet_at g xs (SelectWire.direct_args md g) entry ->
  chain md outer cs s u ls -> Forall2 (SelectSuspended.caller md rt u) cs ls ->
  suspended md outer cs s u ls rc entry entry -> chain md outer ((lf,pd)::cs) entry entry (frame_link rc s::ls) ->
  rc_framed rc = true -> frame_link rc s <> 0 -> In (IFunc f) md -> SelectSuspended.call_suffix lf ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  saved_locals md c lf cs -> local_home pm rc d ->
  resume_suffix md os resume -> caller_window md os f st locals b rest j cs rc d (packet_bytes inner) resume ->
  (forall m fuel, exists x, site os md x (mkLConfig lf cs m fuel) resume) ->
  line_at a (caller_pc entry) = Some resume -> 0 <= packet_bytes inner <= stack_slack - 16 ->
  stack entry + 8 + packet_bytes inner = get_reg S64 RBP entry - depth rc ->
  variadic_func g = false ->
  (forall p r, Abi.lower_function sy g = Some p -> allocated_context sy g p = Some r -> SelectRuntime.local_target g r = true) ->
  incoming_frame w md os a c inner ((lf,pd)::cs) fuel.
Proof.
  intros outer lf pd inner pm l Ready Back Neg State Meta Change Same Apart Floor Align Ret Len Borrow Index Depth Args
    Chain Count Saved Child Framed NZ Member Suffix Plan Ctx Local Result Resume Window Site Address Room SP Fixed Target.
  destruct (here _ _ _ _ _ _ _ _ State) as (p & q & P & Q & Body).
  change (Abi.lower_function sy f = Some p) in P. rewrite Plan in P. injection P as <-.
  change (allocated_context sy f pl = Some q) in Q. rewrite Ctx in Q. injection Q as <-.
  pose proof (links _ _ _ _ _ _ _ _ State) as Earlier.
  assert (Next : callers_linked w outer s entry).
  { refine (keep_nodes_metadata w c s u entry _ Earlier _).
    - intros x M. apply Change. destruct (proj2 (proj2 (BufferedScan.origins_access _ _ _ (BufferedAccess.public _ _ _ _ Ready))) x M) as [_ Away].
      destruct (BufferedAccess.private_root _ _ _ _ Ready) as (_ & _ & T & L & _).
      pose proof (proj1 (BufferedAccess.private_root _ _ _ _ Ready)). unfold reserved,cc,cc_at,outer in *. lia.
    - intros p o x C X. pose proof (proj1 (Earlier _ _ C)). apply Same. lia. }
  destruct (suspend_links_access w md rt public c cs s u ls lf pd pl rc entry entry Ready Honest Meta Chain Count Next
    Member Suffix Plan Ctx Framed (body_frame _ _ _ _ _ Body)
    (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) (current_origin _ _ _ _ _ _ _ _ State _ _ Plan Ctx Framed)
    Saved eq_refl eq_refl eq_refl Apart) as [Parents Links].
  split.
  { refine (SelectRest.credit_at_call w md c s lf cs entry g pd pl rc (paid _ _ _ _ _ _ _ _ State) Plan Ctx _ _ Target).
    - pose proof (proj2 (proj1 (proj2 (proj2 Saved)))). pose proof (proj1 (proj2 (body_frame _ _ _ _ _ Body))). unfold at_slot in *. lia.
    - rewrite (proj1 (proj2 (chain_bounds _ _ _ _ _ _ Child))), (proj1 (proj2 (chain_bounds _ _ _ _ _ _ Chain))). reflexivity. }
  right. split; [exact Neg|]. split; [exact Borrow|]. split.
  - now exists resume.
  - split; [eexists; split; [exact Child|exact Parents]|]. split; [exact Links|]. split.
    + exact (save_caller w md os a Valid c inner f st locals pt b rest j cs m fuel pl rc s u ls entry d resume Back eq_refl Borrow
        Apart Ret State Saved Framed NZ Member Plan Ctx Local Result Resume Window Site Address Room SP Fixed).
    + split.
      * change (limit entry - stack_slack + 8 <= stack entry). rewrite (proj1 (proj2 (chain_bounds _ _ _ _ _ _ Child))),
          <- (proj1 (proj2 (chain_bounds _ _ _ _ _ _ Chain))). exact Floor.
      * split; [exact Align|]. split.
        { exact (conj Index Depth). }
        split; [exact Args|].
        split; [discriminate|exact Len].
Qed.
Definition push_snapshot public c f st locals b rest j cs m fuel pl rc s u ls entry d resume pt target g xs setup :=
  push_snapshot_access public c f st locals b rest j cs m fuel pl rc s u ls entry d resume pt target g xs
    (BufferedAccess.prepared _ _ _ _ setup).
End Call.
