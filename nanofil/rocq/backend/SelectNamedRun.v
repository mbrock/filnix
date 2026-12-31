(** Calling a variadic function takes several machine calls. We follow
    the processor from the original call until the function receives
    its arguments. The collector can use the caller's stack map
    to find its [[root|roots]] throughout that preparation. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs EmitObject Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64AuditCompiler Amd64AuditInterface Amd64StaticUsesLines Amd64AuditWorld Amd64File Amd64Procedure
  Amd64ProcedureLoop Amd64LoopGuard Amd64Labels Amd64Layout Amd64Compiled Located LocatedAllocation Gimso SelectRep SelectStack
  SelectDriver SelectCall SelectPacket SelectFile SelectRoutes SelectRetained SelectHomes SelectImportLane SelectReturn
  SelectMap SelectLayout SelectWindows SelectInv SelectRuntime SelectImport SelectImportPacket SelectOutsideForm
  SelectSnapshotLayout SelectVariadicDepth SelectNamedSpan SelectInvoke SelectImportRun SelectRouting.
From Backend Require SelectResult SelectSuspended SelectGenericSend SelectVariadicRoute SelectNamedGetter
  SelectNamedBody SelectPromotionStart SelectMixed SelectMixedCaller SelectTrace SelectNamedSend.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** The packet holds the same lower words when the adapter has saved
    its registers. Each lower word still denotes the same capability. *)
Section CallerMode.
Context {allow_locals : bool}.

Lemma packet_change c R (S : Z -> cap -> Prop) u i args xs :
  SelectGenericSend.packet_at c R u i args xs -> (forall lw cap, R lw cap -> S lw cap) ->
  SelectGenericSend.packet_at c S u i args xs.
Proof.
  revert xs i. induction args as [|[k src] args IH]; intros [|x xs] i Pack Change; try exact Pack.
  destruct Pack as [(a & b & Cell & Data) Tail]. split; [|exact (IH _ _ Tail Change)].
  exists a,b. split; [exact Cell|]. destruct k,x; try exact Data. destruct Data as [Eq Root]. split; [exact Eq|now apply Change].
Qed.

Lemma waiting_on_entry w md c l parent u entry ls pl rc K ro arrays lf pd :
  let sy := Abi.module_symbols md in let f := lf_fn (lc_frame l) in
  (waiting w md K (lc_mem l) ro entry (lf,pd) (frame_link rc parent) ->
   resting w md K (lc_mem l) ro entry (SelectLocalState.local_cursor (fst (local_space w)) (lc_callers l)) (lf,pd) (frame_link rc parent)) ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  SelectRep.active md parent l u -> suspended md (call_machine c) (lc_callers l) parent u ls rc entry entry ->
  SelectLibraryLocals.prior_frames w md c l parent u ls K ro -> retained_on w md c l entry K ro arrays ->
  Forall2 (waiting w md K (lc_mem l) ro entry) ((lf,pd)::lc_callers l) (frame_link rc parent::ls) ->
  waiting_all w md K (lc_mem l) ro entry ((lf,pd)::lc_callers l) (frame_link rc parent::ls).
Proof.
  intros sy f Head Plan Ctx (p & z & P0 & A & Body) Saved (Chain & Older & Images) New All.
  split.
  - apply Head. inversion All; assumption.
  - refine (waiting_change _ _ _ _ _ _ _ _ _ _ entry _ Chain Older eq_refl (same_rows _ _) _ _).
    + intros q Q. destruct (metadata_at _ _ _ _ _ _ _ _ New q Q) as [B D], (Images q Q) as [E G]. now rewrite B,D,E,G.
    + change (Abi.lower_function sy f = Some p) in P0. rewrite Plan in P0. injection P0 as <-.
      change (allocated_context sy f pl = Some z) in A. rewrite Ctx in A. injection A as <-.
      destruct Saved as (_ & _ & _ & Bytes & Bounds & _).
      pose proof (suspended_floor _ _ _ (body_frame _ _ _ _ _ Body) Bounds). intros q Q. apply Bytes. lia.
Qed.

(** The caller uses the original classes to choose registers. After the
    thunk saves them, the packet description must give the same values
    and the same instructions for sending them to the adapter. *)
Theorem named_to {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} w md os {rt}
    (a : addresses rt (output_lines os)) (mode : routing a) ge c pc u f st locals label lead tail j cs m fuel d name sig args cells g xs first bs
    rc parent raw pl im need ws res body x rel :
  SelectNamedBody.records w m c (rep os md (inv_by w md os a ge allow_locals mode)) rel ->
  let code := output_lines os in let base := call_machine c in let sy := Abi.module_symbols md in let lo := layout_of md in
  let r := SelectResult.result_binding rc d in let insts := Call r (Global name) args::tail in
  let initial := mkLConfig (mkLFrame f st locals None (Exec label (lead ++ insts) j)) cs m fuel in
  let lf := mkLFrame f st locals None (Exec label tail j) in let cut := cuts os md in
  let k := List.length (Abi.fast_params (fn_params g)) in let n := List.length (fn_params g) in
  let generic := impl_symbol 0 (name_text name) in let target_pc := start os x in
  let words := Abi.fast_args args in let outgoing := import_pop args in let alloc := import_alloc args in
  let lines := SelectMixedCaller.invoke rc words (target name sig) in
  let resume := SelectCall.continuation false (pc + List.length (SelectMixedCaller.setup rc words))%nat in
  let R := fun lw cap => forall K ro, active_demands w md c initial u K ro -> home_lower w K m ro u lw cap in
  SelectCall.local_exit result -> honest w rt -> compiles_to_amd64 md code ->
  force_pieces (module_code_allocated md) = Some os -> unique_labels code = true ->
  variadic_link w md a name g -> variadic_site md name g -> SelectFunctionGet.function_ok md name = true ->
  reaches mode c pc u -> inv_by w md os a ge allow_locals mode c initial pc u -> active_frame w md os a c parent initial u ->
  fuel < 0 -> Fuse.prepared_insts lead = [] -> In (IFunc f) md -> SelectSuspended.call_suffix lf ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc -> rc_framed rc = true -> depth rc mod 16 = 0 ->
  saved_locals md c lf cs -> (allow_locals = false -> local_objects f = []) -> home_of (lo_place lo f) rc (General d) ->
  SelectMixed.mixed rc parent u (view (lo_place lo f) st) R args xs raw ->
  packed rc parent u (view (lo_place lo f) st) R cells xs raw ->
  SelectNamedSend.lines cells = SelectNamedSend.lines args -> (List.length args <= 32)%nat ->
  0 < sig < size_modulus S64 -> 0 <= need <= 8 * Z.of_nat (List.length args) ->
  promotion_depth args + pop k + 16 + Z.max 0 (depth (context x)) <= stack_slack ->
  spans os md name sig args rc d res = true -> resume = (pc + List.length lines)%nat -> placed_at code pc lines ->
  (forall i, (pc < i < resume)%nat -> cut i = false) -> resume_suffix md os resume ->
  channel_window md os lf cs rc (channels_of (General d)) outgoing resume ->
  (forall m fuel, exists y, SelectDriver.site os md y (mkLConfig lf cs m fuel) resume) ->
  find_fn ge name = Some (Semantics.Defined g) -> map fst (fn_params g) = firstn n (map arg_class cells) ->
  (n <= List.length args)%nat -> (k <= 64)%nat -> fn_blocks g = first::bs -> (local_objects g <> [] -> SelectRuntime.nested md) ->
  local_target g (context x) = true -> fn_ret g = SelectResult.result_type rc d -> lookup va_snapshot (bindings g (firstn n xs)) = None ->
  (forall x k, In (k,x) (fn_params (private_body g)) -> In (P,x) (fn_params (private_body g)) -> k = P) ->
  In x (items md) -> fn x = g -> action x = Entry -> SelectLayout.listing os (index x) g (lowered x) (context x) ->
  body_image g (lowered x) (context x) = Some im ->
  Abi.lower_function sy g = Some (lowered x) -> allocated_context sy g (lowered x) = Some (context x) ->
  parameters im (allocated_placement g (lowered x) (context x)) (body_sources g) (incoming_registers (lowered x)) = true ->
  Abi.public_object g = Some (GenericOnly need ws res) -> In (fn_ret g) [RVoid;RClass W;RClass L;RClass P] ->
  linked_word rt (generic ++ ".body") 0 = Some body -> body_read rt code body 8 Read ->
  (forall v m, represents_memory w v m -> accessible S64 body v = true /\ read_at S64 (bytes v) body = address_of a target_pc) ->
  (target_pc < List.length code)%nat ->
  stays_on mode lines ->
  (forall state, stays mode (ins0 "call" [plt (getter_symbol (name_text name))]) state) ->
  (forall v dst, line_at a (word_at v (effective_address (mkAddress RSI 8) v)) = Some dst -> stays mode SelectAdapterCall.generic_line v) ->
  (forall v, line_at a (word_at v (get_reg S64 RSI v)) = Some target_pc -> stays mode SelectFastCall.indirect_line v) ->
  run_by mode FileCall.owned result ge lo cut rel c false initial pc u.
Proof.
  intros RecordAt code base sy lo r insts initial lf cut k n generic target_pc words outgoing alloc lines resume R
    Local Honest Comp Built Unique Links Site Ok Machine Inv State Neg Skip Member Suffix Plan Ctx Framed Depth
    SavedLocal Objects Home Mixed Pack Lines Count Sig Enough Budget Spans Len Here Inside Resume Window Next Find Params Fixed Small Blocks
    Nested Paid Ret Fresh Distinct X Fn Act Listing Image Lower Context Installed Object Result Link Read Word Bound Stay Getter Generic Private.
  pose proof Inv as [Ready External Origin _ _ Back _ _ Program _ Spare].
  destruct (SelectMixed.mixed_size _ _ _ _ _ _ _ _ Mixed) as [Size Width].
  pose proof (proj1 (packed_size _ _ _ _ _ _ _ _ Pack)) as Cells.
  destruct (mixed_depth args Count) as (Out & Alloc & Total). unfold promotion_depth in Total,Budget.
  fold outgoing alloc in Total,Budget,Out,Alloc. fold words in Width.
  destruct (round16_bounds (8 + 8 * Zlength words)) as [Fit Align].
  change (8 + 8 * Zlength words <= alloc) in Fit. change (alloc mod 16 = 0) in Align.
  rewrite Zlength_correct,Width in Fit.
  assert (Room : import_room args = true).
  { unfold import_room,stack_slack. apply Z.leb_le. fold outgoing alloc. lia. }
  destruct (spans_spec os md a name sig args rc d g need ws res Object Result Spans)
    as (entry_pc & send & Label & [Prefix Clear] & Send & [Transfer Quiet] & Last & Finish).
  refine (transmit_to w md os a ge c mode rel Local parent u pc f st locals label lead tail j cs m fuel pl rc (General d) name (SelectOutsideForm.target name sig) args xs raw entry_pc
    Stay Honest Machine Inv State Neg Skip Member Suffix Plan Ctx Framed Depth Room Mixed Label Len Here Inside (proj1 Window) _).
  intros ls entry K ro arrays links Route Reach Replay Address NZ Sep Frame Saved SP Base Range Aligned Map Bytes Live Homes Active Packet Old New Slots Scan Lock Child Parents Linked Frames All.
  fold outgoing in SP. fold base in Range.
  pose proof (save_resume md os a (proj1 Program) outgoing f st locals label tail j cs pl rc entry (General d) resume Member Plan Ctx (proj1 SavedLocal) Home
    Resume Window Next Address
    ltac:(unfold stack_slack; lia) (eq_trans SP Base)) as Continue.
  destruct (chain_bounds _ _ _ _ _ _ Child) as (High & Limit & Thread).
  pose proof (limit_apart _ _ _ _ _ _ _ Ready (chain_nil md base base)) as Apart.
  assert (Low : 0 <= limit base - stack_slack).
  { destruct (ready_at _ _ _ Ready) as [[_ (spec & world & _ & _ & _ & Init & (_ & _ & _ & Low & _) & _)] _].
    unfold base. now rewrite Init. }
  assert (MapEntry : backed c entry) by (unfold backed; now rewrite Map).
  set (l := mkLConfig (mkLFrame f st locals None (Exec label insts j)) cs m fuel).
  set (p := prefix_name name sig).
  assert (Floor : limit base - stack_slack <= stack entry-24-alloc-32) by (unfold stack_slack; lia).
  rewrite (Clear entry_pc) by (split; [lia|apply Nat.lt_add_pos_r; apply Nat.lt_0_succ]).
  refine (SelectNamedGetter.named_prefix (result:=result) w md os a c ge mode rel l entry_pc entry name g words alloc raw
    (p ++ ".fail") sig (p ++ ".generic") send Built Unique Honest Ready Links Site Ok (history_at _ _ _ _ _ _ _ _ New)
    Thread Limit ltac:(fold base; lia) (SelectMixed.mixed_fit _ _ _ _ _ _ _ _ Mixed) Packet _ Fit _ _ _ _ Route Prefix _ Sig Send Getter _).
  - change (stack entry + 8 + outgoing <= stack base). lia.
  - change (outgoing + alloc + 24 <= stack_slack). unfold stack_slack. lia.
  - lia.
  - fold base. lia.
  - intros q A B. fold base in B. apply (SelectTrace.stack_word _ _ _ _ _ Ready MapEntry); fold base; lia.
  - intros q [A B]. apply Clear. split; [lia|exact B].
  - intros v Path Guard.
    rewrite <- Lines in Transfer,Quiet,Last,Finish. rewrite <- Size,Cells in Count,Enough.
    refine (SelectVariadicRoute.route (result:=result) w md os a c ge mode rel l send entry alloc rc parent u _ R cells xs raw
      name g v need ws res Built Unique Honest Ready Links Site Ok Object Guard MapEntry _ _ _ _ Pack Count Enough Path Transfer Last Quiet Generic _).
    + unfold stack_slack. lia.
    + lia.
    + fold base. lia.
    + fold base. lia.
    + intros mid t at_call Given Protected TLS BX RSI Passed Reached Call Tail Silent.
      destruct Given as (Mid & PC & Saves & MapMid & Same & RBX & _). pose proof Protected as (SPT & MapT & Keep & _).
      assert (RangeT : limit base - 1072 <= stack t <= stack entry) by lia.
      destruct (SelectPromotionStart.start w md os rt a c l parent u entry t lf (mkPending r None) ls rc K ro arrays
        (proj1 Program) Ready Honest Back Member Frame Framed Saved Old Slots Child Linked New Lock (fun p P _ => Bytes p P) Map
        ltac:(fold base; unfold stack_slack; lia) TLS (eq_trans MapT MapMid)
        ltac:(intros q Q Away; rewrite Keep by (fold base in Away; unfold stack_slack in Away; lia); now apply Same))
        as (BackT & Held & Free & Head & Lim & Help & Callers & ScanT & Above).
      assert (Meta : metadata_kept w u t).
      { intros q Q. destruct (metadata_at _ _ _ _ _ _ _ _ Held q Q) as [A B], (metadata_at _ _ _ _ _ _ _ _ Old q Q) as [C D].
        now rewrite A,B,C,D. }
      assert (Payload : SelectGenericSend.packet_at c (home_lower w K m ro t) t 0 cells xs).
      { eapply packet_change; [exact Passed|]. intros lw cap Root. eapply home_change; [exact (Root K ro Active)|reflexivity|auto|auto|auto|exact Meta]. }
      assert (AlignedT : stack t mod 16 = 0).
      { replace (stack t) with (stack entry - alloc - 56) by lia. rewrite Zminus_mod,(Zminus_mod (stack entry) alloc),Align,Aligned. reflexivity. }
      assert (Waiting : waiting_all w md K m ro entry ((lf,mkPending r None)::cs) links).
      { refine (waiting_on_entry w md c l parent u entry ls pl rc K ro arrays lf (mkPending r None)
          _ Plan Ctx (here _ _ _ _ _ _ _ _ Frame) Saved Frames New All).
        destruct (here _ _ _ _ _ _ _ _ Frame) as (p0 & r0 & P0 & C0 & Body).
        change (Abi.lower_function sy f = Some p0) in P0. rewrite Plan in P0. injection P0 as <-.
        change (allocated_context sy f pl = Some r0) in C0. rewrite Ctx in C0. injection C0 as <-.
        refine (SelectCallRoots.suspend_cells w md c f st locals label insts tail j cs m fuel pl rc parent u ls entry K ro _
          (proj1 SavedLocal) Framed (fun _ => conj Live (conj (proj1 (proj1 SavedLocal)) (proj2 (proj1 SavedLocal))))
          Homes Plan Ctx Body (proj1 Frames) _ (proj1 (proj2 (proj2 (proj2 Saved))))).
        intros q Q. destruct (metadata_at _ _ _ _ _ _ _ _ New q Q) as [A B], (metadata_at _ _ _ _ _ _ _ _ Old q Q) as [C D]. now rewrite A,B,C,D. }
      refine (SelectNamedBody.invoke_to (result:=result) w md os a mode ge c at_call t K ro arrays f st locals label tail j cs m fuel (General d)
        (Exec label insts j) (mkPending r None) cells g xs (firstn n xs) first bs rc parent u R raw pl im generic need ws res body x entry ls rel RecordAt
        Spare SavedLocal Objects Paid Program Ready Honest Comp External Origin Reach Replay Neg Back Frame Framed NZ Sep Plan Ctx Saved (proj2 RangeT)
        Child Parents Waiting New BackT Held Free Head Lim Help Callers ScanT Above TLS BX RSI Payload Count Reached Call
        (proj1 RangeT) _ _ _ Pack (or_introl (conj Params eq_refl)) _ _ Small Blocks Nested (proj1 (proj2 Site)) _ Distinct X Fn Act Listing Image Lower
        Context Installed Object Result Link Read Word Private Bound Unique Tail Silent _).
      * fold base. unfold stack_slack in Low. lia.
      * exact AlignedT.
      * fold base k. lia.
      * fold n. lia.
      * fold n. lia.
      * intros b init Extent Words FreshB Load. eapply SelectVariadicStep.receipt;
          [exact Program|exact Ready|exact Replay|exact Extent|exact (SelectMixed.mixed_values _ _ _ _ _ _ _ _ _ Mixed)|exact Find|
           fold n; lia|exact Blocks|exact (proj1 (proj2 Site))|exact Fresh|exact Load|exact Words|exact FreshB].
      * left. exists d,mid,outgoing,alloc,resume. split; [reflexivity|]. split; [reflexivity|]. split; [exact Ret|]. split; [exact Continue|].
        split; [exact SP|]. split; [exact Mid|]. split; [exact Out|]. split; [exact Alloc|]. split; [exact Total|].
        split; [exact Saves|]. split; [exact Protected|]. split; [exact RBX|].
        intros t' last Addr End ClearEnd. exact (Finish mid t' _ last PC Addr (conj End ClearEnd)).
Qed.
Theorem named_run {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} w md os {rt}
    (a : addresses rt (output_lines os)) (mode : routing a) ge c pc u f st locals label lead tail j cs m fuel d name sig args cells g xs first bs
    rc parent raw pl im need ws res body x :
  let code := output_lines os in let base := call_machine c in let sy := Abi.module_symbols md in let lo := layout_of md in
  let r := SelectResult.result_binding rc d in let insts := Call r (Global name) args::tail in
  let initial := mkLConfig (mkLFrame f st locals None (Exec label (lead ++ insts) j)) cs m fuel in
  let lf := mkLFrame f st locals None (Exec label tail j) in let cut := cuts os md in
  let k := List.length (Abi.fast_params (fn_params g)) in let n := List.length (fn_params g) in
  let generic := impl_symbol 0 (name_text name) in let target_pc := start os x in
  let words := Abi.fast_args args in let outgoing := import_pop args in let alloc := import_alloc args in
  let lines := SelectMixedCaller.invoke rc words (target name sig) in
  let resume := SelectCall.continuation false (pc + List.length (SelectMixedCaller.setup rc words))%nat in
  let R := fun lw cap => forall K ro, active_demands w md c initial u K ro -> home_lower w K m ro u lw cap in
  SelectCall.local_exit result -> honest w rt -> compiles_to_amd64 md code ->
  force_pieces (module_code_allocated md) = Some os -> unique_labels code = true ->
  variadic_link w md a name g -> variadic_site md name g -> SelectFunctionGet.function_ok md name = true ->
  reaches mode c pc u -> inv_by w md os a ge allow_locals mode c initial pc u -> active_frame w md os a c parent initial u ->
  fuel < 0 -> Fuse.prepared_insts lead = [] -> In (IFunc f) md -> SelectSuspended.call_suffix lf ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc -> rc_framed rc = true -> depth rc mod 16 = 0 ->
  saved_locals md c lf cs -> (allow_locals = false -> local_objects f = []) -> home_of (lo_place lo f) rc (General d) ->
  SelectMixed.mixed rc parent u (view (lo_place lo f) st) R args xs raw ->
  packed rc parent u (view (lo_place lo f) st) R cells xs raw ->
  SelectNamedSend.lines cells = SelectNamedSend.lines args -> (List.length args <= 32)%nat ->
  0 < sig < size_modulus S64 -> 0 <= need <= 8 * Z.of_nat (List.length args) ->
  promotion_depth args + pop k + 16 + Z.max 0 (depth (context x)) <= stack_slack ->
  spans os md name sig args rc d res = true -> resume = (pc + List.length lines)%nat -> placed_at code pc lines ->
  (forall i, (pc < i < resume)%nat -> cut i = false) -> resume_suffix md os resume ->
  channel_window md os lf cs rc (channels_of (General d)) outgoing resume ->
  (forall m fuel, exists y, SelectDriver.site os md y (mkLConfig lf cs m fuel) resume) ->
  find_fn ge name = Some (Semantics.Defined g) -> map fst (fn_params g) = firstn n (map arg_class cells) ->
  (n <= List.length args)%nat -> (k <= 64)%nat -> fn_blocks g = first::bs -> (local_objects g <> [] -> SelectRuntime.nested md) ->
  local_target g (context x) = true -> fn_ret g = SelectResult.result_type rc d -> lookup va_snapshot (bindings g (firstn n xs)) = None ->
  (forall x k, In (k,x) (fn_params (private_body g)) -> In (P,x) (fn_params (private_body g)) -> k = P) ->
  In x (items md) -> fn x = g -> action x = Entry -> SelectLayout.listing os (index x) g (lowered x) (context x) ->
  body_image g (lowered x) (context x) = Some im ->
  Abi.lower_function sy g = Some (lowered x) -> allocated_context sy g (lowered x) = Some (context x) ->
  parameters im (allocated_placement g (lowered x) (context x)) (body_sources g) (incoming_registers (lowered x)) = true ->
  Abi.public_object g = Some (GenericOnly need ws res) -> In (fn_ret g) [RVoid;RClass W;RClass L;RClass P] ->
  linked_word rt (generic ++ ".body") 0 = Some body -> body_read rt code body 8 Read ->
  (forall v m, represents_memory w v m -> accessible S64 body v = true /\ read_at S64 (bytes v) body = address_of a target_pc) ->
  (target_pc < List.length code)%nat ->
  stays_on mode lines ->
  (forall state, stays mode (ins0 "call" [plt (getter_symbol (name_text name))]) state) ->
  (forall v dst, line_at a (word_at v (effective_address (mkAddress RSI 8) v)) = Some dst -> stays mode SelectAdapterCall.generic_line v) ->
  (forall v, line_at a (word_at v (get_reg S64 RSI v)) = Some target_pc -> stays mode SelectFastCall.indirect_line v) ->
  run_by mode FileCall.owned result ge lo cut (rep os md (inv_by w md os a ge allow_locals mode)) c false initial pc u.
Proof.
  exact (named_to (OutsideStep:=OutsideStep) (result:=result) w md os a mode ge c pc u f st locals label lead tail j cs m fuel d name sig args cells g xs first bs
    rc parent raw pl im need ws res body x _ (fun _ _ _ _ _ _ _ _ State => State)).
Qed.
End CallerMode.
