(** A variadic function must see the same arguments in both runs.
    We use the address that the runtime returns for the IR's copy of
    the arguments. We then follow both runs into the function. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs EmitObject Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64AuditCompiler Amd64AuditInterface Amd64StaticUsesLines Amd64AuditWorld Amd64File Amd64Procedure
  Amd64ProcedureLoop Amd64LoopGuard Amd64Labels Located LocatedAllocation Gimso SelectRep SelectStack
  SelectDriver SelectCall SelectPacket SelectFile SelectRoutes SelectRetained SelectHomes SelectImportLane SelectReturn
  SelectMap SelectLayout SelectWindows SelectInv SelectRuntime SelectPromotion SelectPromotionRoots
  SelectVariadicSave SelectImportFrame SelectSnapshotLayout SelectSnapshotStage SelectSnapshotLines.
From Backend Require LocatedReplay SelectResult SelectSuspended SelectGenericSend SelectVariadicRoute
  SelectSnapshotEnter SelectNamedEntry SelectNamedFrame SelectSnapshotLive SelectVariadicStep
  SelectMapActive SelectCollect SelectTrace SelectAuxOrigin.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Theorem invoke {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} w md os {rt}
    (a : addresses rt (output_lines os)) hs ge c pc u K ro arrays f st label tail j cs m fuel d name actual args g xs first bs
    rc parent before R raw pl im generic need ws res body x entry mid outgoing alloc resume ls :
  let code := output_lines os in let s := call_machine c in let sy := Abi.module_symbols md in let lo := layout_of md in
  let r := SelectResult.result_binding rc d in let pt := Exec label (Call r (Global name) actual::tail) j in
  let l := mkLConfig (mkLFrame f st [] None pt) cs m fuel in let lf := mkLFrame f st [] None (Exec label tail j) in
  let pd := mkPending r None in let callers := (lf,pd)::cs in let links := frame_link rc parent::ls in
  let k := List.length (Abi.fast_params (fn_params g)) in let n := List.length (fn_params g) in
  let target := start os x in let cut := cuts os md in let rel := rep os md (inv w md os a ge) in
  let program := SelectVariadicRoute.rest generic need ws res in
  SelectRuntime.preserves w (call_memory c) m -> program_ok md ge -> ready w md c -> honest w rt -> compiles_to_amd64 md code -> returns_outside a c /\ sites_for w md c a ->
  (exists i, label_pc code (call_label c) = Some i) -> reached md ge c l -> LocatedReplay.replay md ge c l -> fuel < 0 ->
  backed c before -> active_frame w md os a c parent l before -> rc_framed rc = true -> frame_link rc parent <> 0 ->
  frame_link rc parent <> tls parent+16 -> Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  (forall m fuel, saved_continuation md os a entry outgoing lf cs m fuel rc (General d) resume) ->
  suspended md s cs parent before ls rc entry entry -> stack entry + 8 + outgoing = stack before ->
  stack mid + 32 + alloc = stack entry -> 0 <= outgoing -> 0 <= alloc -> outgoing + alloc + 64 <= 1072 ->
  thunk_saves entry mid -> protected mid u -> get_reg S64 RBX mid = tls s ->
  chain md s callers entry entry links -> Forall2 (SelectSuspended.caller md rt entry) callers links ->
  Forall2 (waiting w md K m ro entry) callers links -> retained_on w md c l entry K ro arrays ->
  backed c u -> retained_on w md c l u K ro arrays -> lock_state w (bytes u) (tls s) = released ->
  top_link s u = top_link entry entry -> limit u = limit s -> helper_prefix c u ->
  callers_linked w s u u -> mapped_slots w s K m u ->
  (forall p, stack entry <= p < stack s+8 -> bytes u p = bytes entry p) ->
  tls u = tls s -> get_reg S64 RBX u = tls s -> get_reg S64 RSI u = 8 * Z.of_nat (List.length args) ->
  SelectGenericSend.packet_at c (home_lower w K m ro u) u 0 args xs -> (List.length args <= 32)%nat ->
  amd64_reaches a c pc u -> nth_error code pc = Some SelectVariadicRoute.helper ->
  limit s - 1072 <= stack u -> 504 <= stack u <= stack s-24 -> stack u mod 16 = 0 ->
  limit s - stack_slack + 16 + pop k + depth (context x) <= stack u ->
  packed rc parent before (view (lo_place lo f) st) R args xs raw ->
  map_option (arg_x ge (view (lo_place lo f) st)) actual = Some xs -> find_fn ge name = Some (Semantics.Defined g) ->
  map fst (fn_params g) = firstn n (map arg_class args) -> (n <= List.length xs)%nat -> (n <= 32)%nat -> (k <= 64)%nat ->
  fn_blocks g = first::bs -> (local_objects g <> [] -> SelectRuntime.nested md) -> variadic_func g = true -> fn_ret g = SelectResult.result_type rc d ->
  lookup va_snapshot (bindings g (firstn n xs)) = None ->
  (forall x k, In (k,x) (fn_params (private_body g)) -> In (P,x) (fn_params (private_body g)) -> k = P) ->
  In x (items md) -> fn x = g -> action x = Entry -> SelectLayout.listing os (index x) g (lowered x) (context x) ->
  body_image g (lowered x) (context x) = Some im ->
  Abi.lower_function sy g = Some (lowered x) -> allocated_context sy g (lowered x) = Some (context x) ->
  parameters im (allocated_placement g (lowered x) (context x)) (body_sources g) (incoming_registers (lowered x)) = true ->
  Abi.public_object g = Some (GenericOnly need ws res) -> In (fn_ret g) [RVoid;RClass W;RClass L;RClass P] ->
  linked_word rt (generic ++ ".body") 0 = Some body -> body_read rt code body 8 Read ->
  (forall v m, represents_memory w v m -> accessible S64 body v = true /\ read_at S64 (bytes v) body = address_of a target) ->
  (target < List.length code)%nat -> unique_labels code = true -> placed_at code (S pc) program ->
  (forall i, (S pc <= i < S pc + List.length program)%nat -> cut i = false) ->
  (forall t last, caller_pc t = address_of a last -> (last < List.length code)%nat ->
    placed_at code last (finish generic res (pop k)) ->
    (forall i, (last <= i < last + List.length (finish generic res (pop k)))%nat -> cut i = false) ->
    thunk_window md os a rc d g mid t (pop k)) ->
  segment FileCall.owned result a hs ge lo cut rel c false l pc u.
Proof.
  intros code s sy lo r pt l lf pd callers links k n target cut rel program Reserve Program Ready Honest Built External Origin Reach Replay Neg
    Back State Framed NZ Apart Plan Ctx Saved Susp Send Adapter Out Size Room Saves Protect Reg Chain Parents Wait Old
    Map Heap Lock Head Limit Prefix Linked Slots Same TLS BX Length Packet Count Path Line Low Range Align Depth
    Pack Values Find Types Enough Small Fit Blocks Locals Var ResultType Absent Unique Member F EntryAt Listed Image Lower CtxG Inputs
    Object Ret Link Own Read Bound Labels HerePC Open Window.
  destruct (here _ _ _ _ _ _ _ _ State) as (p & q & P & Q & Body).
  change (Abi.lower_function sy f = Some p) in P. rewrite Plan in P. injection P as <-.
  change (allocated_context sy f pl = Some q) in Q. rewrite Ctx in Q. injection Q as <-.
  assert (Floor : limit s - stack_slack <= stack u - 512) by (unfold stack_slack; lia).
  set (J := fun d => K d /\ traced w K u (saved_origin u) m d).
  assert (TopU : top u = top_link s u) by (change (top_link u u = top_link s u); unfold top_link; now rewrite TLS).
  assert (NZU : top u <> 0) by (rewrite TopU; exact (proj1 (proj2 Prefix))).
  assert (Seen : forall p cap, roots (registered_frame w) p cap -> word_at u p <> 0 ->
      traced_slot w u (saved_origin u) (word_at u p)).
  { destruct Prefix as (_ & _ & _ & nodes & L). eapply SelectCollect.numbered_trace;
      [exact Ready|exact Heap|exact NZU|rewrite TopU; exact L]. }
  assert (Pins : forall i, pins (registered_frame w) i -> traced w K u (saved_origin u) m i).
  { destruct Prefix as (_ & _ & _ & nodes & L). eapply pin_at_cut with (l:=l) (ls:=nodes);
      [exact Ready|exact Heap|exact NZU|rewrite TopU; exact L]. }
  pose proof (proj1 (collecting _ _ _ _ _ _ _ _ _ Heap Seen Pins)) as Traced.
  assert (Reduced : retained_on w md c l u (small w K u m xs) ro arrays).
  { refine (narrow_retained w md c l u K ro arrays (saved_origin u) (visible w K u m xs) _ (fun _ T => or_introl T) Heap Seen Pins).
    intros owner obj location dest targetObj [Trace|Carry] Ki Found Pos Cap Target Life;
      [left; eapply through_shadow|right; eapply packet_edge]; eassumption. }
  pose proof (chain_above _ _ _ _ _ _ u Chain Same) as Here.
  pose proof (SelectSuspended.keep_callers _ _ _ _ _ _ _ u Chain Parents Same) as Now.
  assert (LowE : limit s - stack_slack + 8 <= stack entry) by (pose proof (proj1 Protect); lia).
  assert (OriginU : saved_origin u = word_at u (top u+8)) by (unfold saved_origin; now rewrite (proj2 (Z.eqb_neq _ _) NZU)).
  assert (TopE : top u = top_link entry entry) by congruence.
  pose proof Program as (Valid & Plain & Reads & _).
  assert (ScanU : mapped_slots w s J m u).
  { destruct Slots as (Outer & Words & Rows & Cover).
    pose proof (SelectMapActive.caller_shape _ _ _ _ _ _ _ _ Valid Ready (linked_origins _ _ Honest) Map
      (links_held _ _ _ _ _ _ _ _ (outside_at _ _ _ _ _ _ _ _ Heap)) Outer (metadata_at _ _ _ _ _ _ _ _ Heap) Here Now ltac:(fold s; lia)) as Shape.
    rewrite <- TopE,(proj2 (proj2 (chain_bounds _ _ _ _ _ _ Chain))) in Shape.
    rewrite <- TopU in Words,Rows,Cover. unfold mapped_slots,J. rewrite <- TopU,OriginU.
    split; [exact Outer|]. split; [exact (proj2 (scan_small _ _ _ _ _ _ _ (conj Shape Words)))|].
    split; [|exact Cover]. eapply SelectAuxOrigin.scan_aux; [|reflexivity|reflexivity|reflexivity|exact Shape|exact Rows].
    unfold stack. pose proof (get_reg_range S64 RSP s). lia. }
  pose proof (metadata_at _ _ _ _ _ _ _ _ Old) as OldMeta.
  assert (MetaU : metadata_kept w entry u).
  { intros z Z. destruct (OldMeta z Z), (metadata_at _ _ _ _ _ _ _ _ Heap z Z). split; congruence. }
  assert (WaitU : Forall2 (waiting w md J m ro u) callers links).
  { refine (SelectCollect.waiting_slots w md rt c l u (saved_origin u) K ro arrays callers links Ready Honest Heap _ _).
    - eapply waiting_change; [exact Chain|exact Wait|reflexivity|exact MetaU|intros; apply Same; lia].
    - apply (SelectTrace.suspended_word _ _ _ _ _ _ _ _ (saved_origin u) Valid Plain Reads Ready Map Here Now LowE).
      pose proof (chain_links _ _ _ _ _ _ Here) as L. rewrite <- TopE in L. unfold links in L |- *.
      destruct L as [Eq [Nonzero Tail]]. rewrite <- Eq in Tail |- *. intros q [<-|I].
      + rewrite <- OriginU. now constructor.
      + eapply SelectTrace.older; [exact (current _ _ _ NZU)|exact Tail|exact I]. }
  assert (WaitJ : Forall2 (waiting w md J m ro entry) callers links).
  { eapply waiting_change; [exact Here|exact WaitU|reflexivity| |intros; symmetry; apply Same; lia].
    intros z Z. destruct (MetaU z Z). split; congruence. }
  refine (SelectPromotion.call w md a hs ge lo cut rel c l pc u args xs K ro arrays Ready Honest Built External Path Line
    ltac:(fold s; lia) Align TLS Length Count Packet Reduced Prefix (proj1 (proj2 Replay)) _).
  intros v more flags arr b mem Space Loan Call Pair Words Fresh Extent Empty Root Ext Held At.
  destruct (above _ _ _ _ _ Ready Map ltac:(fold s; lia) Loan Call) as (Stack & BackV & _).
  destruct (older w md c l u v J ro arrays more mem flags Ready TLS Prefix Linked Traced ScanU Lock Loan Call Ext)
    as (Links & Scan & Top & Free). fold s in Links,Scan,Top,Free.
  refine (SelectSnapshotEnter.enter w md a hs ge cut rel c (S pc) v more flags arr l callers m fuel (view (lo_place lo f) st) args g xs (firstn n xs) first b
    rc parent before R raw (lowered x) (context x) im generic need ws res body target _ Ready BackV Held Fresh Empty Root
    eq_refl Pair Words ltac:(fold s; lia) ltac:(fold s; lia) Pack (or_introl (conj Types eq_refl)) Enough Small Fit Var Unique Lower CtxG Inputs
    Object Ret Link Own (fun h => Read h _) Bound Labels HerePC Open _).
  { intros init Load. eapply SelectVariadicStep.receipt; [exact Program|exact Ready|exact Replay|exact Extent|
      exact Values|exact Find|exact Enough|exact Blocks|exact Var|
      exact Absent|exact Load|exact Words|exact Fresh]. }
  intros y last final arrays' zs h inner t init next Steps Past Grow New Typed Load Receive SP Pages Outside Keep Len Bank Last End Clear.
  destruct (SelectNamedFrame.frame w md c parent before cs lf pd ls pl rc entry mid u v y body (address_of a last) k h _ zs outgoing alloc
    Ready Map Loan Call TLS Limit BX Fit ltac:(fold s; lia) ltac:(fold s; lia) Align SP Pages Outside Keep Len Bank Susp Send Adapter
    Out Size Room Saves Protect Reg Head Top Same Plan Ctx Body Framed NZ Apart)
    as (LinkedFrame & Child & Pos & Aligned & Limit' & Head' & Older & Mapped & Change & Above).
  change (stack t + 8 + pop k = stack u) in Pos. change (limit t = limit s) in Limit'.
  pose proof (pop_size k Fit) as Drop.
  destruct (Receive Change ltac:(lia) ltac:(fold s k; lia)) as (Args & Incoming & Borrow & Index).
  destruct (SelectSnapshotLive.live w md rt c l entry u v t callers links g first bs init fuel mem J ro more flags arrays' final
    Ready ltac:(discriminate) Blocks Chain Parents WaitJ OldMeta Child Older Ext Grow New Incoming TLS ltac:(fold s; lia) Top Head' Links Scan Free Mapped Change Above)
    as (Roots & Stack' & All).
  assert (BackT : backed c t) by (intros p L; change (mapped t = mapped v) in Mapped; rewrite Mapped; now apply BackV).
  assert (Return : caller_pc t = address_of a last) by exact (saved_address a _ _ Last).
  assert (Cut : cut target = true) by (apply (cut_member os md x); [exact Member|now left]).
  assert (LowStack : 0 <= limit s - stack_slack).
  { destruct (ready_at _ _ _ Ready) as [[_ (spec & world & _ & _ & _ & Init & (_ & _ & _ & LowStack & _) & _)] _].
    unfold s. now rewrite Init. }
  rewrite Cut. apply leaf.
  exact (SelectNamedEntry.enter w md os a ge c f st label tail j cs m fuel pt parent before rc d entry mid outgoing alloc (pop k) resume ls
    generic g first bs _ mem y body (address_of a last) im x (SelectBank.chain _ _ _ _ Reserve Space) Program Ready External Origin Reach Steps Past Neg Back State Framed NZ Saved
    ResultType Var Blocks Locals LinkedFrame (Window t last Return Last End Clear) Member F EntryAt Listed Image Typed Load Args Borrow Index
    ltac:(change (limit t - stack_slack + 8 <= stack t); lia) Aligned
    ltac:(change (depth (context x) + 8 <= stack t); lia) BackT Child Stack' All Roots).
Qed.
