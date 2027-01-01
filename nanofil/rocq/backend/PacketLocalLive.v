(** The adapter can turn an integer into a pointer. The corresponding
    lower is zero because the caller cleared the second word. For a
    pointer argument the lower comes from the caller's live roots. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64AuditWorld Amd64AuditCompiler Amd64File Amd64StaticUsesLines Amd64Flow Amd64ProcedureLoop
  Located LocatedAllocation Gimso SelectRep SelectStack SelectCall SelectDriver SelectEntry SelectInv
  SelectLocal SelectCallRoots SelectPacket SelectGenericWords SelectGenericStep.
From Backend Require SelectResult SelectRetained SelectRuntime SelectWire SelectSuspended LocatedNeed SelectMixedWire.
From Backend Require BufferedBase BufferedPush BufferedPins BufferedBuffer BufferedLoan FixedSender RootInstall.
From Backend Require Import SelectRuntime SelectRetained.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section Body.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv).
Let sy := Abi.module_symbols md.
Let lo := layout_of md.

(* The argument stores change the inline buffer. Older stack links
   either lie in the private stack or survive from the public loan. *)
Lemma saved_links public c s u entry :
  let outer := call_machine c in
  BufferedBase.setup w md public c -> callers_linked w outer s u ->
  metadata_kept w u entry -> limit outer - stack_slack <= stack s ->
  (forall x, stack s <= x -> ~ cc outer x -> bytes entry x = bytes u x) ->
  callers_linked w outer s entry.
Proof.
  intros outer Ready Old Meta Low Same.
  refine (keep_nodes_metadata w c s u entry Meta Old _).
  intros p o x Node X. destruct (Old _ _ Node) as (Hi & _ & _ & Where & _).
  apply Same; [lia|]. destruct Where as [Inside|Outside].
  - intro Hit. apply (proj2 (proj2 (BufferedBuffer.space _ _ _ _ Ready) x Hit)). fold outer in Inside |- *. lia.
  - destruct (BufferedBase.private_root _ _ _ _ Ready) as (_ & _ & TLS & _ & Top & _).
    destruct (BufferedBase.callers _ _ _ (BufferedBase.public _ _ _ _ Ready)) as (K' & _ & Links & _).
    assert (Eq : top outer = top (call_machine public)).
    { change (top_link (call_machine c) (call_machine c) = top_link (call_machine public) (call_machine public)). unfold top_link. rewrite TLS. exact Top. }
    unfold linked_frame,saved_origin in Outside. fold outer in Outside. rewrite Eq in Outside.
    assert (Nonzero : top (call_machine public) <> 0) by (clear -Outside; induction Outside; assumption).
    rewrite (proj2 (Z.eqb_neq _ _) Nonzero) in Outside.
    destruct (Links p o (RootInstall.reverse _ _ (BufferedBase.prior _ _ _ _ Ready) _ _ Outside)) as (_ & _ & _ & _ & _ & _ & [[_ Away] _] & _).
    unfold cc,outer. rewrite TLS. exact (Away x X).
Qed.

Theorem enter_body public c s u f st locals b lead rest j cs m fuel pl rc d q args g first bs init target resume ls entry ys :
  let outer := call_machine c in let pm := lo_place lo f in
  let res := SelectImportLane.binding_of rc d in let pt := Exec b (lead ++ RawCall res (Tmp q) args :: rest) j in
  let l := mkLConfig (mkLFrame f st locals None pt) cs m fuel in
  let lf := mkLFrame f st locals None (Exec b rest j) in let pd := converted_pending res (fn_ret g) in
  let callers := (lf,pd)::cs in let next := entry_state g init first callers m fuel in
  let inner := mkFunctionCall target g ys m entry in
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  SelectRuntime.honest w rt -> BufferedBase.setup w md public c -> reached md ge public l -> FixedSender.backed public u ->
  SelectRetained.resident w md public l u -> active_frame w md os a c s l u -> fuel < 0 -> Fuse.prepared_insts lead = [] ->
  In (IFunc f) md -> SelectSuspended.call_suffix lf -> Abi.lower_function sy f = Some pl ->
  allocated_context sy f pl = Some rc -> rc_framed rc = true -> frame_link rc s <> 0 -> saved_locals md c lf cs ->
  (local_objects f <> [] -> SelectLocalState.live w md public l u /\ SelectLocalState.done_at (lc_frame l)) -> SelectImportLane.dynamic_home pm rc d ->
  length ys = length (fn_params g) ->
  (forall world, initial world = entry -> paired_at world (fun lw cap => forall K ro,
    SelectRetained.active_demands w md public l u K ro -> SelectRuntime.home_lower w K m ro u lw cap)
    (fn_params g) [] (SelectWire.direct_args md g) (bindings g ys)) ->
  fn_blocks g = first::bs -> variadic_func g = false ->
  (forall p r, Abi.lower_function sy g = Some p -> allocated_context sy g p = Some r -> SelectRuntime.local_target g r = true) ->
  (forall p r, Abi.lower_function sy g = Some p -> allocated_context sy g p = Some r -> depth r + 8 <= stack entry) ->
  (packet_at g ys (SelectWire.direct_args md g) entry -> loaded (lo_place lo g) (bindings g ys) init) ->
  chain md outer cs s u ls -> Forall2 (SelectSuspended.caller md rt u) cs ls ->
  adapter_link md outer cs s u ls rc entry (stack_bytes (SelectHomes.stack_words g)) -> chain md outer callers entry entry (frame_link rc s::ls) ->
  adapter_window md os a lf cs rc res g entry resume ->
  (stack outer + 8 <= tls entry \/ tls entry + 24 <= stack entry) ->
  stack u <= stack outer -> limit outer - stack_slack + 8 <= stack entry -> stack entry mod 16 = 8 ->
  mapped entry = mapped u -> private_change outer u entry ->
  (forall x, stack s <= x -> ~ cc outer x -> bytes entry x = bytes u x) ->
  FixedSender.backed public entry /\ SelectRetained.resident w md public next entry /\
  incoming_frame w md os a c inner callers fuel /\ packet_at g ys (SelectWire.direct_args md g) entry.
Proof.
  intros outer pm res pt l lf pd callers next inner Valid Plain Reads Env Honest Ready Path Back Roots State Neg Skip
    Member Suffix Plan Ctx Framed NZ Objects Live Home Len Pair Blocks Fixed Target Depth Load Chain Count Link Child Window
    Apart HighStack Floor Align Map Change Same.
  destruct (here _ _ _ _ _ _ _ _ State) as (p & r & P0 & C & Body).
  change (Abi.lower_function sy f = Some p) in P0. rewrite Plan in P0. injection P0 as <-.
  change (allocated_context sy f pl = Some r) in C. rewrite Ctx in C. injection C as <-.
  destruct (SelectMixedWire.wire_layout (Abi.fast_params (fn_params g))) as (_ & _ & _ & _ & Slots).
  assert (Args : packet_at g ys (SelectWire.direct_args md g) entry) by (intros world E; exact (packet_pair _ _ _ _ (Pair world E))).
  specialize (Load Args).
  assert (Incoming : forall K ro, SelectRetained.active_demands w md public l u K ro -> SelectRuntime.metadata_kept w u entry ->
    SelectRetained.incoming_roots w md K m ro entry (lc_frame next)).
  { intros K ro Active Meta. unfold SelectRetained.incoming_roots. cbn [next entry_state lc_frame lf_fn].
    rewrite (SelectRetained.fixed_body_params g Fixed), Fixed. intros n Param.
    assert (Temp : In (n,P) (pm_temps (lo_place lo g))).
    { unfold lo,layout_of. rewrite LocatedNeed.allocated_inventory. unfold function_temps,Abi.body_params. rewrite Fixed.
      apply in_or_app. left. apply in_map_iff. now exists (P,n). }
    pose proof (Pair (Amd64AuditWorld.World entry m ro (fun _ => CNone)) eq_refl) as Paired.
    destruct (SelectPacket.packet_root _ _ _ _ _ Paired Param) as (addr & low & p & lw & Src & Val & Word & Root).
    exists addr,low,p,lw. split; [exact Src|].
    split; [exact (Load n P _ Temp Val)|]. split; [exact Word|].
    eapply SelectRetained.home_change with (K:=K) (m:=m) (ro:=ro); [exact (Root K ro Active)|reflexivity|auto|auto|auto|exact Meta]. }
  pose proof (BufferedPush.push_live w md ge c public f st locals b lead rest j cs m fuel res (pd_conv pd) (RawCall res (Tmp q) args) g first bs init
    pl rc s u ls _ entry (proj1 (proj1 Objects)) Framed (fun H => proj1 (Live H) H) eq_refl (Single.raw_call_defs _ _ _) Valid Plain Reads Env Ready Path Roots Skip Blocks Plan Ctx Body Chain
    (ex_intro _ rt Count) (proj1 Link) eq_refl Child Map Change Same (ex_intro _ os (ex_intro _ rt (ex_intro _ a
      (conj (SelectRuntime.linked_origins _ _ Honest) (conj Back (conj Member State)))))) Incoming) as NextRoots.
  split; [intros x X; rewrite Map; now apply Back|]. split; [exact NextRoots|]. split; [|exact Args].
  destruct NextRoots as (K & ro & arrays & Heap & _).
  assert (Old : callers_linked w outer s entry).
  { refine (saved_links public c s u entry Ready (links _ _ _ _ _ _ _ _ State)
      (private_metadata_by _ _ _ _ _ (BufferedBase.preserve _ _ _ (BufferedBase.public _ _ _ _ Ready))
        (BufferedLoan.private _ _ _ _ (BufferedBase.private_root _ _ _ _ Ready) Change)) _ Same).
    pose proof (proj1 (proj1 (proj2 (proj2 (proj1 Link))))) as Order.
    change (stack entry + 8 <= stack s) in Order. fold outer. lia. }
  destruct (BufferedPush.suspend_links w md rt public c cs s u ls lf pd pl rc _ entry Ready Honest (SelectRetained.metadata_at _ _ _ _ _ _ _ _ Heap)
    Chain Count Old Member Suffix Plan Ctx Framed (body_frame _ _ _ _ _ Body) (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx)
    (current_origin _ _ _ _ _ _ _ _ State _ _ Plan Ctx Framed) (proj1 Link) eq_refl eq_refl eq_refl Apart) as [Parents Links].
  assert (Borrow : borrowed c inner).
  { right. intros i At. specialize (Slots i At).
    destruct (chain_bounds _ _ _ _ _ _ Child) as (_ & Lim & _).
    pose proof (proj1 (proj2 (proj2 (proj2 Link)))) as Pos.
    change (0 <= i /\ 8*i+8 <= stack_bytes (SelectHomes.stack_words g)) in Slots.
    cbn [inner call_machine]. fold outer. lia. }
  split.
  { refine (SelectRest.credit_at_call w md c s lf cs entry g pd pl rc (paid _ _ _ _ _ _ _ _ State) Plan Ctx _ _ Target).
    - pose proof (proj2 (proj1 (proj2 (proj2 (proj1 Link))))) as Down. change (stack entry + 8 <= stack u) in Down.
      pose proof (proj1 (proj2 (body_frame _ _ _ _ _ Body))). unfold at_slot in *. lia.
    - rewrite (proj1 (proj2 (chain_bounds _ _ _ _ _ _ Child))), (proj1 (proj2 (chain_bounds _ _ _ _ _ _ Chain))). reflexivity. }
  right. split; [exact Neg|]. split; [exact Borrow|]. split.
  - exists resume. unfold adapter_window in Window. destruct (Abi.generic_result _) in Window.
    destruct Window as (_ & _ & res' & done & retok & exc & finish & last & _ & _ & _ & Addr & _). exact Addr.
  - split; [eexists; split; [exact Child|exact Parents]|]. split; [exact Links|]. split.
    + exact (save_adapter w md os a c inner f st locals pt b rest j cs m fuel pl rc s u ls entry d resume
        (BufferedPins.backing _ _ _ _ Ready _ Back) eq_refl Borrow Apart State Link Framed NZ Plan Ctx Home Objects Window Fixed).
    + split; [change (limit entry - stack_slack + 8 <= stack entry); now rewrite (proj1 (proj2 (chain_bounds _ _ _ _ _ _ Child)))|].
      split; [exact Align|]. split; [split; [intros i At; exact (proj1 (Slots i At))|exact Depth]|]. split.
      * exact Args.
      * split; [discriminate|exact Len].
Qed.
End Body.
