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
From Backend Require Export SelectAdapterFrame.
From Backend Require SelectSuspended SelectRuntime SelectRetained SelectLet LocatedCuts SelectResult SelectWire SelectTrace.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma direct_resume {rt code} (a : addresses rt code) pc prefix rc private target :
  let resume := SelectCall.continuation private (pc + List.length prefix)%nat in
  placed_at code pc (prefix ++ direct_lines rc private [] target) ->
  (resume < List.length code)%nat -> line_at a (address_of a resume) = Some resume.
Proof.
  intros resume Here Bound.
  set (k := if private then 1%nat else 2%nat).
  assert (At : nth_error code (pc + (List.length prefix + k)) = Some (ins0 "call" [sym target])).
  { apply Here. rewrite nth_error_app2 by lia. rewrite Nat.add_comm, Nat.add_sub.
    unfold k. destruct private; unfold direct_lines,rprivate_call,rfast_call;
      cbn; unfold EmitInst.entry_call,slot_load,with_slot; destruct (slot (rc_cx rc) KThread); reflexivity. }
  replace resume with (S (pc + (List.length prefix + k))) in Bound |- * by
    (unfold resume,SelectCall.continuation,k; destruct private; lia).
  exact (Amd64File.returns_to _ _ a _ _ _ At Bound).
Qed.

Definition wide_home pm rc n := temp_is_w rc n = false /\ call_home pm rc (SelectResult.Plain (Some n)).

Definition local_home pm rc d := match d with
  | Longs x y =>
      wide_home pm rc x /\ wide_home pm rc y /\ pm_home pm x <> pm_home pm y
  | _ => home_of pm rc d end.

Section Call.
Context {OutsideStep : OpenIR.effect}.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv).
Let sy := Abi.module_symbols md.
Let lo := layout_of md.
Hypothesis Valid : validated md.
Hypothesis Honest : SelectRuntime.honest w rt.

(** A direct call and a call through a thunk resume at the same kind
    of result move. The caller reserves the outgoing area in both cases. *)
Lemma save_resume outgoing f st locals b rest j cs pl rc entry d resume :
  let lf := mkLFrame f st locals None (Exec b rest j) in
  let pm := lo_place lo f in
  In (IFunc f) md -> Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  SelectLocalState.done_at lf -> local_home pm rc d ->
  resume_suffix md os resume -> channel_window md os lf cs rc (channels_of d) outgoing resume ->
  (forall m fuel, exists x, site os md x (mkLConfig lf cs m fuel) resume) ->
  line_at a (caller_pc entry) = Some resume -> 0 <= outgoing <= stack_slack - 16 ->
  stack entry + 8 + outgoing = get_reg S64 RBP entry - depth rc ->
  forall m fuel, saved_continuation md os a entry outgoing lf cs m fuel rc d resume.
Proof.
  intros lf pm Member Plan Ctx Local Result Suffix Window Site Address Room SP.
  - intros m' fuel'. split; [exact Local|]. split; [exact Suffix|]. split; [exact Window|]. split; [apply Site|].
    split; [intros; discriminate|].
    split; [exact Address|]. split; [exact Room|]. split; [exact SP|]. exists pl.
      split; [exact Plan|]. split; [exact Ctx|].
      assert (Only : forall n k, In (n,k) (pm_temps pm) -> forall t, In (n,t) (pm_temps pm) -> t = k).
      { intros n k Class t Temp. unfold pm,lo,layout_of in Class,Temp. rewrite LocatedNeed.allocated_inventory in Class,Temp.
        eapply LocatedCuts.unique_class; [exact (valid_function_temps _ _ Valid Member)|exact Temp|exact Class]. }
      destruct d as [[[d|]|d]|p d|x y]; [|exact I| | |].
      * destruct Result as [(r & Dest & Home & Class)|(e & Dest & At & Home & Class)];
          refine (conj Class (conj (Only _ _ Class) _)).
        -- left. exists r. exact (conj Dest (conj Home (SelectLet.saved_destination _ _ _ _ _ _ Ctx Dest))).
        -- right. now exists e.
      * destruct Result as [(r & off & Dest & Wide & Slot & Home & Low & Class)|
          (e & off & Dest & At & Home & Wide & Slot & Low & ApartSlots & Class)];
          exists off; refine (conj Wide (conj Slot (conj Low (conj Class (conj (Only _ _ Class) _))))).
        -- left. exists r. exact (conj Dest (conj Home (SelectLet.saved_destination _ _ _ _ _ _ Ctx Dest))).
        -- right. now exists e.
      * destruct Result as (Class & Wide & Home). refine (conj Wide (conj Class (conj (Only _ _ Class) _))).
        destruct (nm_find d (rc_reg rc)) as [r|] eqn:Dest; [|exact Home].
        exact (conj Home (SelectLet.saved_destination _ _ _ _ _ _ Ctx Dest)).
      * assert (Long : forall n, wide_home pm rc n -> long_home pm rc n).
        { intros n [Wide [(r & Dest & Home & Class)|(e & Dest & At & Home & Class)]];
            rewrite Wide in Class; unfold long_home; rewrite Dest;
            refine (conj Wide (conj Class (conj (Only _ _ Class) _))).
          - exact (conj Home (SelectLet.saved_destination _ _ _ _ _ _ Ctx Dest)).
          - now exists e. }
        destruct Result as (X & Y & Apart). exact (conj (Long _ X) (conj (Long _ Y) Apart)).
Qed.

(** The caller saves the raw source suffix. Only a scalar return can
    cross location markers before it copies the result. The machine
    uses the same return address at both source points. *)
Definition caller_window f st locals b raw j cs rc d pop pc :=
  let frame xs := mkLFrame f st locals None (Exec b xs j) in
  channel_window md os (frame raw) cs rc (channels_of d) pop pc \/
  exists dest marks rest, d = General (SelectResult.Plain dest) /\
    raw = marks ++ rest /\ Fuse.prepared_insts marks = [] /\
    result_window md os (frame rest) cs rc dest pop pc /\
    forall m fuel, exists x, site os md x (mkLConfig (frame rest) cs m fuel) pc.

Lemma caller_lines f st locals b raw j cs rc d pop pc :
  caller_window f st locals b raw j cs rc d pop pc ->
  placed_at (output_lines os) pc (release pop ++ rfast_result rc Plan.Registers (channels_of d)).
Proof.
  intros [[At _]|(dest & marks & rest & -> & _ & _ & [At _] & _ )]; exact At.
Qed.

Lemma save_caller c inner f st locals pt b rest j cs m fuel pl rc s u ls entry d resume :
  let outer := call_machine c in let lf := mkLFrame f st locals None (Exec b rest j) in
  let pd := mkPending (binding_of rc d) None in
  let pm := lo_place lo f in
  backed c u -> call_machine inner = entry -> borrowed c inner ->
  (stack outer + 8 <= tls entry \/ tls entry + 24 <= stack entry) ->
  SelectResult.compatible_result (fn_ret (call_function inner)) (type_of rc d) ->
  active_frame w md os a c s (mkLConfig (mkLFrame f st locals None pt) cs m fuel) u ->
  suspended md outer cs s u ls rc entry entry -> rc_framed rc = true -> frame_link rc s <> 0 ->
  In (IFunc f) md -> Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  saved_locals md c lf cs -> local_home pm rc d ->
  resume_suffix md os resume -> caller_window f st locals b rest j cs rc d (packet_bytes inner) resume ->
  (forall m fuel, exists x, site os md x (mkLConfig lf cs m fuel) resume) ->
  line_at a (caller_pc entry) = Some resume -> 0 <= packet_bytes inner <= stack_slack - 16 ->
  stack entry + 8 + packet_bytes inner = get_reg S64 RBP entry - depth rc ->
  variadic_func (call_function inner) = false -> returns_to w md os a c entry (call_function inner) ((lf,pd)::cs).
Proof.
  intros outer lf pd pm Back Machine Borrow Apart Ret State Suspended Linked NZ Member Plan Ctx
    Local Result Suffix Window Site Address Room SP Fixed.
  left. exists inner,rc,d,resume. split; [now symmetry|]. split; [exact Borrow|]. split; [exact Apart|].
  split; [reflexivity|]. split; [exact Ret|]. split.
  - rewrite Machine. intros mem z.
    destruct Window as [Window|(dest & marks & tail & -> & -> & Empty & Window & Next)].
    + apply direct_exact. exact (save_resume _ _ _ _ _ _ _ _ _ _ _ _ _ Member Plan Ctx (proj1 Local) Result Suffix Window Site Address Room SP mem z).
    + split; [apply Site|]. eexists. split; [apply scalar_cross; exact Empty|].
      refine (save_resume _ _ _ _ _ _ _ _ _ _ _ _ _ Member Plan Ctx _ Result Suffix Window Next Address Room SP mem z).
      unfold lf in Local. clear -Empty Local. induction marks as [|i marks IH]; [exact (proj1 Local)|].
      destruct i; try discriminate. now apply IH.
  - split; [exact Fixed|]. split; [reflexivity|]. exists s,u,ls. split; [exact Suspended|]. split; [exact Linked|]. split; [exact NZ|]. split; [exact Back|].
    split; [reflexivity|]. split; [|intros; destruct State; constructor; assumption].
    exact Local.
Qed.

(** The callee inherits the same stack limit, even if the push has
    crossed it. The first check in the prologue can then report an
    overflow without allocating the rest of the frame. *)
Lemma push_snapshot c f st locals b rest j cs m fuel pl rc s u ls entry d resume pt target g xs :
  let outer := call_machine c in let lf := mkLFrame f st locals None (Exec b rest j) in
  let pd := mkPending (binding_of rc d) None in
  let inner := mkFunctionCall target g xs m entry in let pm := lo_place lo f in
  let l := mkLConfig (mkLFrame f st locals None pt) cs m fuel in
  SelectRuntime.ready w md c -> backed c u -> fuel < 0 -> active_frame w md os a c s l u ->
  SelectRuntime.metadata_kept w outer entry -> private_change outer u entry ->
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
  resume_suffix md os resume -> caller_window f st locals b rest j cs rc d (packet_bytes inner) resume ->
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
  destruct (suspend_links w md rt c cs s u ls lf pd pl rc entry entry Ready Honest Meta Chain Count
    (keep_links _ _ _ _ _ _ Ready (links _ _ _ _ _ _ _ _ State) Change ltac:(intros; apply Same; lia))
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
    + exact (save_caller c inner f st locals pt b rest j cs m fuel pl rc s u ls entry d resume Back eq_refl Borrow
        Apart Ret State Saved Framed NZ Member Plan Ctx Local Result Resume Window Site Address Room SP Fixed).
    + split.
      * change (limit entry - stack_slack + 8 <= stack entry). rewrite (proj1 (proj2 (chain_bounds _ _ _ _ _ _ Child))),
          <- (proj1 (proj2 (chain_bounds _ _ _ _ _ _ Chain))). exact Floor.
      * split; [exact Align|]. split.
        { exact (conj Index Depth). }
        split; [exact Args|].
        split; [discriminate|exact Len].
Qed.

(** A nested call can use the caller's stack space. To show that
    each access also lies in the outer call's storage, we follow the
    saved address back to the enclosing function. *)
Lemma current_call c s f cs : returns_to w md os a c s f cs -> exists parent,
  s = call_machine parent /\ (parent = c \/ borrowed c parent /\ exists pc, line_at a (caller_pc s) = Some pc).
Proof.
  destruct cs as [|[lf pd] cs].
  - intro Same. exists c. split; [exact Same|now left].
  - intro Cont. destruct (nested_address w md os a c s f _ Cont ltac:(discriminate))
      as (parent & resume & Eq & Borrow & Addr).
    exists parent. split; [exact Eq|]. right. split; [exact Borrow|]. now exists resume.
Qed.

Hypothesis Plain : plain_module md.
Hypothesis Reads : no_dropped_reads md.
Hypothesis Env : program_environment md ge.

(** Once the processor pushes the return address, the collector can
    find the callee's pointers in the argument registers. It can also
    find the pointers the caller will need after the call returns. *)
Lemma pushed_call c s u f st locals b lead rest j cs m fuel pl rc d call args xs zs g first bs init target resume ls entry :
  let outer := call_machine c in let pm := lo_place lo f in
  let res := SelectResult.result_binding rc d in let pt := Exec b (lead ++ call::rest) j in
  let l := mkLConfig (mkLFrame f st locals None pt) cs m fuel in
  let lf := mkLFrame f st locals None (Exec b rest j) in let callers := (lf,mkPending res None)::cs in
  let next := entry_state g (init entry) first callers m fuel in
  map fst (Validate.inst_temp_defs call) = Single.result_names res ->
  SelectRuntime.ready w md c -> reached md ge c l -> backed c u -> SelectRetained.resident w md c l u ->
  active_frame w md os a c s l u -> fuel < 0 -> Fuse.prepared_insts lead = [] ->
  In (IFunc f) md -> SelectSuspended.call_suffix lf -> Abi.lower_function sy f = Some pl ->
  allocated_context sy f pl = Some rc -> rc_framed rc = true -> depth rc mod 16 = 0 -> saved_locals md c lf cs ->
  (local_objects f <> [] -> SelectLocalState.live w md c l u /\ SelectLocalState.done_at (lc_frame l)) -> call_home pm rc d ->
  packed rc s u (view pm st)
    (fun lw cap => forall K ro, SelectRetained.active_demands w md c l u K ro -> SelectRuntime.home_lower w K m ro u lw cap)
    args xs zs -> (List.length zs <= List.length bank)%nat ->
  SelectResult.compatible_result (fn_ret g) (SelectResult.result_type rc d) ->
  map fst (fn_params g) = map arg_class args -> fn_blocks g = first::bs -> variadic_func g = false ->
  (forall n k, In (k,n) (fn_params g) -> In (P,n) (fn_params g) -> k = P) ->
  (forall p r, Abi.lower_function sy g = Some p -> allocated_context sy g p = Some r -> SelectRuntime.local_target g r = true) ->
  (forall p r, Abi.lower_function sy g = Some p -> allocated_context sy g p = Some r -> depth r + 24 <= limit outer) ->
  (forall entry, packet g xs entry -> loaded (lo_place lo g) (bindings g xs) (init entry)) ->
  resume_suffix md os resume -> channel_window md os lf cs rc (SelectResult.result_slots d) 0 resume ->
  (forall m fuel, exists x, site os md x (mkLConfig lf cs m fuel) resume) ->
  chain md outer cs s u ls -> Forall2 (SelectSuspended.caller md rt u) cs ls ->
  suspended md outer cs s u ls rc entry entry -> chain md outer callers entry entry (frame_link rc s::ls) ->
  packet g xs entry -> line_at a (caller_pc entry) = Some resume -> wrap S64 (stack entry + 8) = get_reg S64 RBP entry - depth rc ->
  (exists t, entry = push_address t (address_of a resume) /\ stack t = stack u /\ bytes t = bytes u /\ mapped t = mapped u) ->
  (forall r, In r bank -> get_reg S64 (snd r) entry = get_reg S64 (snd r) (SelectPacket.place bank zs u)) ->
  backed c entry /\ SelectRetained.resident w md c next entry /\
  incoming_frame w md os a c (mkFunctionCall target g xs m entry) callers fuel.
Proof.
  intros outer pm res pt l lf callers next Defs Ready Path Back Roots State Neg Skip Member Suffix Plan Ctx Framed Depth
    Objects Cells Result Given FitsBank Ret Params Blocks Fixed Unique Target Reserve Load Resume Window Site Chain Count Saved Child Args Address SP
    (t & EqEntry & Stack & Bytes & Mapped) Lanes.
  destruct (here _ _ _ _ _ _ _ _ State) as (p & q & P & Q & Body).
  change (Abi.lower_function sy f = Some p) in P. rewrite Plan in P. injection P as <-.
  change (allocated_context sy f pl = Some q) in Q. rewrite Ctx in Q. injection Q as <-.
  destruct (call_space _ _ _ _ _ _ _ _ Ready Back Chain (body_frame _ _ _ _ _ Body)
    (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) Framed (entry_aligned _ _ _ _ _ _ _ _ State) Depth)
    as (Range & Floor & Aligned & Push & Apart & NZ & _).
  destruct (pushed_entry _ _ _ _ _ _ t (address_of a resume) Chain Back Range Floor Aligned Stack Bytes Mapped)
    as (Back' & Map & Change & Same & SP' & Align').
  rewrite <- EqEntry in Back',Map,Change,Same,SP',Align'.
  assert (NoStack : forall i, ~ In (LocStack i) (inputs g)).
  { rewrite (packet_inputs _ _ _ _ _ _ _ _ _ Given FitsBank Params).
    intros i Bad. apply in_map_iff in Bad as (r & Bad & _). discriminate. }
  assert (Size : List.length xs = List.length (fn_params g)).
  { apply (f_equal (@List.length class)) in Params. rewrite !length_map in Params.
    now rewrite (proj1 (packed_size _ _ _ _ _ _ _ _ Given)),Params. }
  assert (Incoming : forall K ro, SelectRetained.active_demands w md c l u K ro -> SelectRuntime.metadata_kept w u entry ->
    SelectRetained.incoming_roots w md K m ro entry (lc_frame next)).
  { intros K ro Active Meta. unfold SelectRetained.incoming_roots. cbn [next entry_state lc_frame lf_fn].
    rewrite (SelectRetained.fixed_body_params g Fixed), Fixed. intros n Param.
    assert (Temp : In (n,P) (pm_temps (lo_place lo g))).
    { unfold lo,layout_of. rewrite LocatedNeed.allocated_inventory. unfold function_temps,Abi.body_params. rewrite Fixed.
      apply in_or_app. left. apply in_map_iff. now exists (P,n). }
    pose proof (fun x => Load entry Args n P x Temp) as Loaded.
    set (world := World entry m ro (fun _ => CNone)).
    pose proof (received _ _ _ _ _ _ _ _ g world Given FitsBank Params Unique Lanes) as Paired.
    destruct (packet_root _ _ _ _ _ Paired Param) as (addr & low & p & lw & Src & Val & Word & Root).
    exists addr,low,p,lw. split; [cbn [next entry_state lc_frame lf_fn]; now rewrite SelectWire.register_args|].
    split; [now apply Loaded|]. split; [exact Word|].
    eapply SelectRetained.home_change with (K:=K) (m:=m) (ro:=ro); [exact (Root K ro Active)|reflexivity|auto|auto|auto|exact Meta]. }
  pose proof (push_live w md ge c f st locals b lead rest j cs m fuel res None call g first bs (init entry)
    pl rc s u ls entry entry (proj1 Objects) Framed Cells Defs Valid Plain Reads Env Ready Path Roots Skip Blocks Plan Ctx Body Chain (ex_intro _ rt Count)
    Saved eq_refl Child Map Change (fun p P _ => Same p P) (ex_intro _ os (ex_intro _ rt (ex_intro _ a
      (conj (SelectRuntime.linked_origins _ _ Honest) (conj Back (conj Member State)))))) Incoming) as NextRoots.
  split; [exact Back'|]. split; [exact NextRoots|].
  destruct NextRoots as (K & ro & arrays & Heap & _).
  pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Saved)))))) as Thread.
  assert (Zero : packet_bytes (mkFunctionCall target g xs m entry) = 0).
  { change (stack_bytes (stack_words g) = 0). unfold stack_words,typed_locations.
    rewrite (packed_classes _ _ _ _ _ _ _ _ _ Given Params).
    change (form_short_regs Registers) with (map fst bank). now rewrite (packed_bank _ _ _ _ _ _ _ _ _ Given FitsBank). }
  refine (push_snapshot c f st locals b rest j cs m fuel pl rc s u ls entry (General d) resume pt target g xs Ready Back Neg State
    (SelectRetained.metadata_at _ _ _ _ _ _ _ _ Heap) Change Same ltac:(lia) ltac:(unfold stack_slack; lia) Align' Ret Size _ _ _ _
    Chain Count Saved Child Framed NZ Member Suffix Plan Ctx Objects Result Resume _ Site Address _ _ Fixed Target).
  - right. intros i At. now elim (NoStack i).
  - intros i At. now elim (NoStack i).
  - intros p r Lower Alloc. specialize (Reserve _ _ Lower Alloc). unfold outer in Reserve.
    rewrite (proj1 (proj2 (chain_bounds _ _ _ _ _ _ Chain))) in Floor. unfold outer in Floor. lia.
  - rewrite SelectWire.register_args by exact NoStack. exact Args.
  - rewrite Zero. now left.
  - rewrite Zero. unfold stack_slack. lia.
  - rewrite Zero,Z.add_0_r. rewrite wrap_small in SP; [exact SP|]. pose proof (get_reg_range S64 RSP u). unfold stack in *. lia.
Qed.

Theorem invoke_segment {result : FileCall.exit_contract} (LocalExit : SelectCall.local_exit result) (route : routing a) c s u pc f st locals b lead rest j cs m fuel pl rc d name sig args xs zs
    g first bs init dst (after : function_call -> lconfig -> nat -> machine -> Prop) :
  let outer := call_machine c in let pm := lo_place lo f in
  let res := binding_of rc d in
  let private := private_callee rc name in
  let target := if private then private_label (name_text name) else impl_symbol sig (name_text name) in
  let call := Call res (Global name) args in let pt := Exec b (lead ++ call::rest) j in
  let l := mkLConfig (mkLFrame f st locals None pt) cs m fuel in
  let lf := mkLFrame f st locals None (Exec b rest j) in let callers := (lf,mkPending res None)::cs in
  let ws := Abi.fast_args args in let pop := reservation ws in
  let resume := SelectCall.continuation private (pc + List.length (direct_setup rc private ws))%nat in
  let lines := direct_send rc private ws target in
  stays_on route lines ->
  SelectRuntime.ready w md c -> reached md ge c l -> backed c u -> SelectRetained.resident w md c l u ->
  active_frame w md os a c s l u -> fuel < 0 -> Fuse.prepared_insts lead = [] ->
  In (IFunc f) md -> SelectSuspended.call_suffix lf -> Abi.lower_function sy f = Some pl ->
  allocated_context sy f pl = Some rc -> rc_framed rc = true -> depth rc mod 16 = 0 ->
  saved_locals md c lf cs -> (local_objects f <> [] -> SelectLocalState.live w md c l u /\ SelectLocalState.done_at (lc_frame l)) -> local_home pm rc d ->
  SelectMixed.mixed rc s u (view pm st)
    (fun lw cap => forall K ro, SelectRetained.active_demands w md c l u K ro -> SelectRuntime.home_lower w K m ro u lw cap)
    args xs zs ->
  supported private ws ->
  ((List.length zs <= 4)%nat \/ private = SelectWire.direct_mode md g) ->
  0 <= pop <= stack_slack - 16 ->
  find_fn ge name = Some (Semantics.Defined g) ->
  fn_ret g = type_of rc d -> map fst (fn_params g) = map arg_class args -> fn_blocks g = first::bs -> variadic_func g = false ->
  (forall p r, Abi.lower_function sy g = Some p -> allocated_context sy g p = Some r -> SelectRuntime.local_target g r = true) ->
  (forall p r, Abi.lower_function sy g = Some p -> allocated_context sy g p = Some r -> depth r + 8 <= stack u - pop - 8) ->
  (forall entry, packet_at g xs (SelectWire.direct_args md g) entry ->
    loaded (lo_place lo g) (bindings g xs) (init entry)) ->
  label_pc (output_lines os) target = Some dst -> cuts os md dst = true ->
  resume_suffix md os resume -> caller_window f st locals b rest j cs rc d pop resume ->
  (forall m fuel, exists x, site os md x (mkLConfig lf cs m fuel) resume) ->
  resume = (pc + List.length lines)%nat -> placed_at (output_lines os) pc lines ->
  (forall i, (pc < i < resume)%nat -> cuts os md i = false) ->
  (forall entry, let next := entry_state g (init entry) first callers m fuel in
    lreachable ge lo l next -> backed c entry -> SelectRetained.resident w md c next entry ->
    incoming_frame w md os a c (mkFunctionCall target g xs m entry) callers fuel ->
    packet_at g xs (SelectWire.direct_args md g) entry -> after c next dst entry) ->
  run_by route (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts os md) after c false l pc u.
Proof.
  intros outer pm res private target call pt l lf callers ws pop resume lines Stay Ready Path Back Roots State Neg Skip
    Member Suffix Plan Ctx Framed Depth Complete Alive Result Given Types Mode Room Find Ret Params Blocks Fixed Target Reserve Load Label Cut
    Resume Window Site Len Here Inside Exit.
  pose proof State as [(p & q & P & Q & Body) _ Area _ [ls [Chain Count]] _ Cont Align Limit _].
  change (Abi.lower_function sy f = Some p) in P. rewrite Plan in P. injection P as <-.
  change (allocated_context sy f pl = Some q) in Q. rewrite Ctx in Q. injection Q as <-.
  specialize (Area _ _ Plan Ctx). pose proof (body_frame _ _ _ _ _ Body) as Frame.
  destruct (call_space _ _ _ _ _ _ _ _ Ready Back Chain Frame Area Framed Align Depth)
    as (Range & Floor & Aligned & Push & Apart & NZ & Sep & off & Slot & Fits & Low & Bot & Pos & Access).
  assert (Bound : (resume < List.length (output_lines os))%nat).
  { pose proof (caller_lines _ _ _ _ _ _ _ _ _ _ _ Window) as At. unfold release in At. destruct (pop >? 0),d as [[]|p n| ]; specialize (At 0%nat _ eq_refl); rewrite Nat.add_0_r in At;
      apply nth_error_Some; congruence. }
  pose proof (private_bounds md f pl rc s u Valid Member Plan Ctx Framed Area) as Bounds.
  pose proof (direct_resume a pc (direct_setup rc private ws) rc private target Here Bound) as Lookup.
  destruct (current_call c s f cs Cont) as (parent & Eq & Borrow).
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & SameLimit & SameThread).
  assert (LowStack : 0 <= limit outer - stack_slack /\
    (tls outer + 24 <= limit outer - stack_slack \/ stack outer + 8 <= tls outer)).
  { destruct (SelectRuntime.ready_at _ _ _ Ready) as
      [[_ (spec & world & _ & _ & _ & Init & (_ & _ & _ & LowStack & Separate & _) & _)] _].
    unfold outer. rewrite Init. now split. }
  fold outer in High,SameLimit,SameThread.
  assert (AccessAll : forall p, stack u - pop - 8 <= p -> p + 8 <= stack u -> accessible S64 p u = true).
  { intros. apply (SelectTrace.stack_word _ _ _ _ _ Ready Back); fold outer; lia. }
  pose proof (local_run _ _ _ _ _ (local_locations ge lo [] f st locals cs b lead (call::rest) j m fuel Skip)) as Prefix.
  pose proof (direct_transmit (result:=result) md outer a parent ge pc f st locals b rest j cs m fuel res name dst args xs zs
    (fun lw cap => forall K ro, SelectRetained.active_demands w md c l u K ro -> SelectRuntime.home_lower w K m ro u lw cap)
    g first bs init pl rc u ls off l target Prefix) as Run.
  cbn zeta in Run. rewrite <- Eq in Run.
  assert (Unique : forall n k, In (k,n) (fn_params g) -> In (P,n) (fn_params g) -> k = P).
  { pose proof (find_fn_in _ _ _ Find) as G. rewrite (proj1 Env) in G.
    intros n k A B. apply (LocatedCuts.unique_class _ n k P (valid_function_temps _ _ Valid G));
      unfold function_temps,Abi.body_params; rewrite Fixed; apply in_or_app; left; apply in_map_iff.
    - now exists (k,n).
    - now exists (P,n). }
  fold ws pop in Run.
  specialize (Run Chain Plan Ctx Body Area Given Types Find Params Blocks Fixed Unique Load Slot Fits Low Bot Pos Access Label Bound
    Mode Room ltac:(lia) ltac:(lia) Floor AccessAll ltac:(lia) Limit ltac:(rewrite (proj1 (proj2 Frame)); exact Bounds) ltac:(auto)).
  match type of Run with fragment _ _ _ _ _ ?post _ _ _ _ => assert (Outer : fragment result a c ge lo post lines pc l u) end.
  { destruct Borrow as [->|[Borrow [at' Local]]]; [exact Run|]. rewrite Eq in Chain,Local.
    eapply (nested_fragment LocalExit); [exact Chain|exact Borrow|exact Local|exact Run]. }
  destruct lines; [unfold resume,SelectCall.continuation in Len; destruct private; cbn in Len; lia|].
  refine (segment_local route c ge lo (cuts os md) after _ resume l _ _ _ _ _
    Stay (rt_refl _ _ _) Here (eq_sym Len) Inside Outer).
  intros dest next entry where' Reach (-> & -> & Address & SP & Base & Map & Bytes & [Saved Child] & Pair) To.
  assert (Landing : line_at a (caller_pc entry) = Some resume) by (rewrite Address; exact Lookup).
  change (label_pc (output_lines os) target = Some where') in To. rewrite Label in To. injection To as <-.
  rewrite Framed in Child. split; [exact Cut|].
  fold ws pop in SP,Bytes.
  assert (Args : packet_at g xs (SelectWire.direct_args md g) entry).
  { intros env Init. exact (packet_pair _ _ _ _ (Pair env Init)). }
  assert (Back' : backed c entry) by (intros p H; rewrite Map; now apply Back).
  assert (Change : private_change outer u entry).
  { intros p Away. split; [apply Bytes; lia|now rewrite Map]. }
  assert (Same : forall p, stack s <= p -> bytes entry p = bytes u p) by (intros; apply Bytes; lia).
  destruct (SelectMixedWire.wire_layout ws) as (_ & _ & Al & _ & Indices). fold pop in Al,Indices.
  assert (Align' : stack entry mod 16 = 8) by (rewrite SP,Zminus_mod,(Zminus_mod (stack u) pop),Aligned,Al; reflexivity).
  assert (Size : List.length xs = List.length (fn_params g)).
  { apply (f_equal (@List.length class)) in Params. rewrite !length_map in Params.
    now rewrite (proj1 (SelectMixed.mixed_size _ _ _ _ _ _ _ _ Given)),Params. }
  assert (Incoming : forall K ro, SelectRetained.active_demands w md c l u K ro -> SelectRuntime.metadata_kept w u entry ->
    SelectRetained.incoming_roots w md K m ro entry (lc_frame (entry_state g (init entry) first callers m fuel))).
  { intros K ro Active Meta. unfold SelectRetained.incoming_roots. cbn [entry_state lc_frame lf_fn].
    rewrite (SelectRetained.fixed_body_params g Fixed), Fixed. intros n Param.
    assert (Temp : In (n,P) (pm_temps (lo_place lo g))).
    { unfold lo,layout_of. rewrite LocatedNeed.allocated_inventory. unfold function_temps,Abi.body_params. rewrite Fixed.
      apply in_or_app. left. apply in_map_iff. now exists (P,n). }
    pose proof (fun x => Load entry Args n P x Temp) as Loaded.
    set (world := World entry m ro (fun _ => CNone)).
    pose proof (Pair world eq_refl) as Paired.
    destruct (packet_root _ _ _ _ _ Paired Param) as (addr & low & p & lw & Src & Val & Word & Root).
    exists addr,low,p,lw. split; [exact Src|].
    split; [now apply Loaded|]. split; [exact Word|].
    eapply SelectRetained.home_change with (K:=K) (m:=m) (ro:=ro); [exact (Root K ro Active)|reflexivity|auto|auto|auto|exact Meta]. }
  pose proof (push_live w md ge c f st locals b lead rest j cs m fuel res None call g first bs (init entry)
    pl rc s u ls entry entry (proj1 Complete) Framed Alive (Single.call_defs _ _ _) Valid Plain Reads Env Ready Path Roots Skip Blocks Plan Ctx Body Chain (ex_intro _ rt Count)
    Saved eq_refl Child Map Change (fun p P _ => Same p P) (ex_intro _ os (ex_intro _ rt (ex_intro _ a
      (conj (SelectRuntime.linked_origins _ _ Honest) (conj Back (conj Member State)))))) Incoming) as NextRoots.
  apply Exit; [exact Reach|exact Back'|exact NextRoots| |exact Args].
  destruct NextRoots as (K & ro & arrays & Heap & _).
  pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Saved)))))) as Thread.
  assert (Packet : packet_bytes (mkFunctionCall target g xs m entry) = pop).
  { change (stack_bytes (stack_words g) = pop). unfold stack_words,typed_locations.
    now rewrite (SelectMixed.mixed_classes _ _ _ _ _ _ _ _ _ Given Params). }
  assert (Slots : forall i, In (LocStack i) (inputs g) -> 0 <= i /\ 8*i + 8 <= pop).
  { unfold inputs,typed_locations. rewrite (SelectMixed.mixed_classes _ _ _ _ _ _ _ _ _ Given Params). exact Indices. }
  pose proof (proj1 (proj2 (chain_bounds _ _ _ _ _ _ Child))) as EntryLimit. fold outer in EntryLimit.
  refine (push_snapshot c f st locals b rest j cs m fuel pl rc s u ls entry d resume pt target g xs Ready Back Neg State
    (SelectRetained.metadata_at _ _ _ _ _ _ _ _ Heap) Change Same ltac:(fold outer; lia) ltac:(lia) Align' (or_introl Ret) Size _ _ _ Args
    Chain Count Saved Child Framed NZ Member Suffix Plan Ctx Complete Result Resume _ Site Landing _ _ Fixed Target).
  - right. intros i At. specialize (Slots i At). cbn [call_machine]. fold outer. lia.
  - intros i At. exact (proj1 (Slots i At)).
  - intros p r Lower Alloc. specialize (Reserve _ _ Lower Alloc). lia.
  - now rewrite Packet.
  - now rewrite Packet.
  - rewrite Packet. lia.
Qed.
End Call.

(** The caller and callee must agree on the width of every argument.
    A pointer takes two words even when the first word fits in the
    last argument register. *)
Fixpoint same_classes (xs ys : list class) := match xs,ys with
  | [],[] => true
  | k::ks,j::js => class_eqb k j && same_classes ks js
  | _,_ => false end.

Lemma same_classes_eq xs ys : same_classes xs ys = true -> xs = ys.
Proof.
  revert ys. induction xs; intros [|j js]; cbn; try discriminate; auto.
  rewrite andb_true_iff. intros [H T]. now rewrite (Interval.class_eqb_true _ _ H),(IHxs _ T).
Qed.

Definition same_return a b := match a,b with
  | RTuple ks,RTuple js => same_classes ks js
  | RVoid,RVoid => true | RClass k,RClass j => class_eqb k j | _,_ => false end.

Lemma same_return_eq a b : same_return a b = true -> a = b.
Proof. destruct a,b; try discriminate; auto; intro E; f_equal; [now apply Interval.class_eqb_true|now apply same_classes_eq]. Qed.

(** A short call can use the public entry proof when the shim moves
    no words. For a longer call we check the actual entry registers
    and leave room for the callee to test its stack limit. *)
Definition packet_target md private g pl rc ws :=
  if Nat.leb (List.length ws) 4 then
    match shim g pl rc with [] | [Label (LSym _)] => true | _ => false end
  else Bool.eqb private (has_private_entry (entry_plan g pl)) &&
    (reservation ws + 16 + Z.max 0 (depth rc) <=? stack_slack) &&
    match SelectWire.direct_image g pl rc with
    | Some im => SelectWire.direct_check md g pl rc im
    | None => false end.

Lemma packet_target_spec md private g pl rc ws : packet_target md private g pl rc ws = true ->
  ((List.length ws <= 4)%nat /\ shim_regs g Original (shim g pl rc) = Some Original) \/
  (private = has_private_entry (entry_plan g pl) /\ reservation ws + 16 + Z.max 0 (depth rc) <= stack_slack /\
   exists im, SelectWire.direct_image g pl rc = Some im /\ SelectWire.direct_check md g pl rc im = true).
Proof.
  unfold packet_target. destruct (Nat.leb _ _) eqn:Short.
  - intro Shim. left. split; [now apply Nat.leb_le|].
    destruct (shim _ _ _) as [|line [|]]; try reflexivity; destruct line; try discriminate.
    all: match goal with H : match ?x with _ => _ end = true |- _ => destruct x; reflexivity || discriminate end.
  - rewrite !andb_true_iff,Bool.eqb_true_iff,Z.leb_le. intros [[Mode Bound] Check]. right.
    split; [exact Mode|]. split; [exact Bound|]. destruct (SelectWire.direct_image _ _ _); [eauto|discriminate].
Qed.

Definition no_local_objects g := match local_objects g with [] => true | _ => false end.

Definition fixed_target g rc := no_local_objects g ||
  (SelectRuntime.local_target g rc && SelectLocalState.local_return (fn_ret g)).

Lemma fixed_nested md g pl rc :
  Abi.lower_function (Abi.module_symbols md) g = Some pl ->
  allocated_context (Abi.module_symbols md) g pl = Some rc -> fixed_target g rc = true ->
  local_objects g <> [] -> SelectRuntime.nested md -> SelectLocalState.nested_kind md g.
Proof.
  intros Lower Alloc Test Has Nested. apply orb_true_iff in Test as [NoneHere|Both].
  - unfold no_local_objects in NoneHere. destruct (local_objects g); congruence.
  - apply andb_true_iff in Both as [Paid Kind]. right. split; [exact Kind|]. split; [exact Nested|].
    intros p r P0 R0. rewrite Lower in P0. injection P0 as <-. rewrite Alloc in R0. now injection R0 as <-.
Qed.

Definition scalar_target md private target name args result :=
  let sy := Abi.module_symbols md in
  match find_direct name md with
  | Some (Semantics.Defined g) =>
    match Abi.lower_function sy g with
    | Some pl => match allocated_context sy g pl with
      | Some rc =>
          fixed_target g rc && negb (setjmp_func g) && negb (variadic_func g) &&
          same_classes (map fst (fn_params g)) (map arg_class args) && same_return (fn_ret g) result &&
          String.eqb (body_label g pl rc) target &&
          packet_target md private g pl rc (Abi.fast_args args)
      | _ => false end
    | _ => false end
  | _ => false end.

Lemma target_spec md private target name args result : scalar_target md private target name args result = true ->
  exists g pl rc, find_direct name md = Some (Semantics.Defined g) /\ setjmp_func g = false /\ variadic_func g = false /\
    fixed_target g rc = true /\
    Abi.lower_function (Abi.module_symbols md) g = Some pl /\
    allocated_context (Abi.module_symbols md) g pl = Some rc /\
    map fst (fn_params g) = map arg_class args /\ fn_ret g = result /\
    body_label g pl rc = target /\ packet_target md private g pl rc (Abi.fast_args args) = true.
Proof.
  unfold scalar_target. destruct (find_direct _ _) as [[g|]|]; try discriminate.
  destruct (Abi.lower_function _ _) as [pl|] eqn:Plan; [|discriminate].
  destruct (allocated_context _ _ _) as [rc|] eqn:Ctx; [|discriminate].
  rewrite !andb_true_iff,!negb_true_iff,String.eqb_eq. intros [[[[[[Empty Plain] Fixed] Arg] Result] Label] Shim].
  apply same_classes_eq in Arg. apply same_return_eq in Result. subst. exists g,pl,rc.
  split; [reflexivity|]. split; [exact Plain|]. split; [exact Fixed|]. split; [|repeat split; assumption].
  exact Empty.
Qed.

Definition named_op idx d target args :=
  EPlain idx (PAbi [AOrigin; AReserveResult Plan.Registers;
    AInvoke target Plan.Registers (Abi.fast_args args);
    AResult Plan.Registers (channels_of d); AReleaseResult Plan.Registers]).

Definition scalar_op idx d name sig args := named_op idx d (TImplementation name sig) args.

Definition decode_named op := match op with
  | EPlain idx (PAbi [AOrigin; AReserveResult Plan.Registers;
      AInvoke target Plan.Registers ws;
      AResult Plan.Registers slots; AReleaseResult Plan.Registers]) =>
    let packet := fun d : output => option_map (fun args => (idx,d,target,args)) (unpack ws) in
    match slots with
    | ChFloat Single d => packet (Lane Amd64Xmm.SingleLane d)
    | ChFloat Double d => packet (Lane Amd64Xmm.DoubleLane d)
    | ChSlots [] => packet (General (SelectResult.Plain None))
    | ChSlots [KTmp d] => packet (General (SelectResult.Plain (Some d)))
    | ChSlots [KTmp d;KLower (KTmp e)] => if name_eqb d e then packet (General (SelectResult.Pair d)) else None
    | ChSlots [KTmp x;KTmp y] => match target with
        | TImplementation _ _ => if name_eqb x y then None else packet (Longs x y)
        | _ => None end
    | _ => None end
  | _ => None end.

Lemma named_spec op idx d target args : decode_named op = Some (idx,d,target,args) ->
  op = named_op idx d target args.
Proof.
  unfold decode_named. repeat match goal with
  | |- (if name_eqb ?d ?e then None else _) = _ -> _ => destruct (name_eqb d e); [discriminate|]
  | |- (if name_eqb ?d ?e then _ else _) = _ -> _ => destruct (name_eqb d e) eqn:Eq; [apply name_eqb_true in Eq; subst e|discriminate]
  | |- option_map _ (unpack ?ws) = _ -> _ =>
      destruct (unpack ws) eqn:Same; [apply unpack_spec in Same; subst ws|discriminate]
  | |- match ?v with _ => _ end = _ -> _ => destruct v; cbn beta zeta; try discriminate end.
  all: injection 1; intros; subst; reflexivity.
Qed.

Definition decode_scalar op := match decode_named op with
  | Some (idx,d,TImplementation n sig,args) => Some (idx,d,n,sig,args)
  | _ => None end.

Lemma decode_spec op idx d n sig args : decode_scalar op = Some (idx,d,n,sig,args) ->
  op = scalar_op idx d n sig args.
Proof.
  unfold decode_scalar. destruct (decode_named op) as [[[[i dst] target] xs]|] eqn:Dec; try discriminate.
  destruct target; try discriminate. injection 1; intros; subst. now apply named_spec.
Qed.

(** The plan no longer records the result width. We check the
    original call before choosing the width for the return step. *)
Fixpoint same_args (xs ys : list arg) := match xs,ys with
  | [],[] => true
  | Arg k v::ks,Arg j u::js => class_eqb k j && Validate.value_eqb v u && same_args ks js
  | _,_ => false end.

Lemma same_args_eq xs ys : same_args xs ys = true -> xs = ys.
Proof.
  revert ys. induction xs as [|[k v] xs IH]; intros [|[j u] ys]; cbn; try discriminate; auto.
  rewrite !andb_true_iff. intros [[K V] T]. apply Interval.class_eqb_true in K. apply Evidence.value_eqb_eq in V.
  now rewrite K,V,(IH _ T).
Qed.

Definition same_result a b := match a,b with
  | CTuple xs,CTuple ys => match xs,ys with
    | [(x,L);(y,L)],[(u,L);(v,L)] => name_eqb x u && name_eqb y v
    | _,_ => false end
  | CVoid,CVoid => true | CResult d k,CResult e j => name_eqb d e && class_eqb k j | _,_ => false end.

Lemma same_result_eq a b : same_result a b = true -> a = b.
Proof.
  destruct a,b; try discriminate; auto; unfold same_result.
  - rewrite andb_true_iff,name_eqb_true. intros [-> H]. apply Interval.class_eqb_true in H. now subst.
  - repeat match goal with |- match ?v with _ => _ end = _ -> _ => destruct v; try discriminate end.
    rewrite andb_true_iff,!name_eqb_true. now intros [-> ->].
Qed.

Definition source_ok xs result name args := match xs with
  | Call res (Global n) actual :: tail =>
    same_result res result && name_eqb n name && same_args actual args &&
    match tail with Loc _ _ :: _ => false | _ => true end
  | _ => false end.

Lemma source_spec xs result name args : source_ok xs result name args = true ->
  exists rest, xs = Call result (Global name) args :: rest /\ real_head rest.
Proof.
  unfold source_ok. destruct xs as [|i rest]; [discriminate|].
  repeat match goal with | |- match ?v with _ => _ end = _ -> _ => destruct v; try discriminate end.
  rewrite !andb_true_iff,!name_eqb_true. intros [[[R ->] A] Head].
  apply same_result_eq in R. apply same_args_eq in A. subst.
  exists rest. split; [reflexivity|]. destruct rest as [|i rest]; [exact I|]. destruct i; exact I || discriminate.
Qed.

(** A return cannot land on the boundary after the call because
    the caller still has to test the exception flag. *)
Lemma scalar_start os md x pc before d : force_pieces (module_code_allocated md) = Some os ->
  In x (items md) -> item_start os md pc ->
  emitted x = before ++ rfast_result (context x) Plan.Registers (channels_of d) ->
  ~ In pc (resumes os md x).
Proof.
  intros Built X [y [Y ->]] Code Resume. pose proof (resume_bound os md _ _ Resume) as Range.
  assert (Last : start os y = finish os x).
  { destruct (file_apart os md x y Built X Y) as [->|[Apart|Apart]]; unfold finish in *; lia. }
  apply numbered_in in Resume as (i & l & At & Hit). destruct (plan_call os md l) eqn:Call; [|contradiction].
  destruct Hit as [Eq|[]]. unfold finish in Last. rewrite Code,length_app in Last.
  assert (Bound : (List.length before <= i)%nat).
  { destruct d as [[]| | ]; unfold rfast_result in Last; cbn [channels_of SelectResult.result_slots channel SelectResult.pointer_channel app List.length] in Last; lia. }
  rewrite Code,nth_error_app2 in At by exact Bound.
  pose proof (result_free os md (context x) d 0) as Free. apply forallb_forall with (x:=l) in Free;
    [now rewrite Call in Free|now apply nth_error_In in At].
Qed.
