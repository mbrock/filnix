(** The processor must have permission to read the arguments it
    just copied. We first let the IR make its [[snapshot]]. Its
    pointer to the copy then authorizes those reads. *)

From Stdlib Require Import List String ZArith Lia.
From Backend Require SelectLocalStart.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import SelectFootprint SelectRouting Asm Plan Layout Regs EmitObject Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64AuditInterface Amd64StaticUsesLines Amd64AuditWorld Amd64File Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard
  Amd64Labels Located LocatedAllocation Gimso SelectRep SelectStack SelectDriver SelectCall SelectPacket
  SelectFile SelectRoutes SelectRetained SelectGenericWords SelectHomes SelectVariadicStep SelectVariadicRoute
  SelectSnapshotAccess SelectSnapshotArgs SelectSnapshotLoad SelectSnapshotBank SelectSnapshotLayout
  SelectSnapshotStage SelectSnapshotReceive SelectSnapshotPredict SelectSnapshotPacket SelectSnapshotRun
  SelectSnapshotLines SelectSnapshotSeed SelectSnapshotLive.
From Backend Require SelectRuntime SelectInv LocatedReplay.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma length_body g ys b R zs : variadic_func g = true ->
  SelectGenericWords.delivered R (fn_params (private_body g)) ys (zs ++ [b;b]) ->
  List.length zs = List.length (Abi.fast_params (fn_params g)).
Proof.
  intros Var Given. pose proof (proj1 (expanded _ _ _ _ Given)) as Len.
  cbn [private_body fn_params] in Len. unfold Abi.body_params,Abi.fast_params in Len. rewrite Var,flat_map_app,!length_app in Len.
  cbn in Len. unfold Abi.fast_params. lia.
Qed.

(** The caller supplies the path to the new frame and the words the
    adapter will read. Both local and linked calls then use the same
    stack writes and register loads to start the private body. *)
Theorem enter_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} w md {rt code}
    (a : addresses rt code) (mode : routing a) ge cut rep c pc v K ro arrays callers m fuel g xs prefix_values first b
    pl ctx im generic need ws res body target (path replay : lconfig -> Prop) :
  let s := call_machine c in let sy := Abi.module_symbols md in let lo := layout_of md in
  let ps := fn_params g in let n := List.length ps in let k := List.length (Abi.fast_params ps) in
  let mem := promoted m xs b in let ys := prefix_values ++ [SelectVariadicStep.hidden m xs b] in let fn := private_body g in
  let run := run_by mode FileCall.owned result ge lo cut rep c in
  let program := rest generic need ws res in
  (forall init, loaded (lo_place lo g) (put va_snapshot (SelectVariadicStep.hidden m xs b) (bindings g prefix_values)) init ->
    let next := mkLConfig (mkLFrame g init (SelectLocalStart.pending g) None (Enter (b_label first) None)) callers mem fuel in
    path next /\ replay next) ->
  preservation w md c -> (forall t p, backed c t -> limit s - stack_slack <= p -> p <= stack s -> accessible S64 p t = true) ->
  backed c v -> (forall cfg, lc_mem cfg = mem -> retained_on w md c cfg v K ro arrays) ->
  (xs <> [] -> fresh m (packet_request xs) b) -> (xs = [] -> b = 0) -> (xs <> [] -> K (Memory.new_id m b) /\ ro (Memory.new_id m b) = true) ->
  get_reg S64 RAX v = b -> get_reg S64 RDX v = b -> forallb snapshot_word xs = true ->
  504 <= stack v <= stack s-24 -> limit s - stack_slack <= stack v - 504 ->
  (forall tmp, lc_mem tmp = mem -> exists (more : tracked) arr zs,
    (forall d, K d -> more d) /\ (forall k i, handles K k i -> handles more k i) /\
    (forall d e, object_region d (m_regions mem) = Some (mkRegion d e Stack Live) -> more d -> K d) /\
    retained_on w md c tmp v more ro arr /\
    SelectGenericWords.delivered (SelectRuntime.home_lower w more mem ro v) (fn_params fn) ys (zs ++ [b;b]) /\
    Forall2 (fetch v b mem n) (params 0 ps) zs) ->
  (n <= List.length xs)%nat -> (n <= 32)%nat -> (k <= 64)%nat -> variadic_func g = true ->
  (forall x k, In (k,x) (fn_params fn) -> In (P,x) (fn_params fn) -> k = P) ->
  Abi.lower_function sy g = Some pl -> allocated_context sy g pl = Some ctx ->
  parameters im (allocated_placement g pl ctx) (body_sources g) (incoming_registers pl) = true ->
  Abi.public_object g = Some (GenericOnly need ws res) -> In (fn_ret g) [RVoid;RClass W;RClass L;RClass P] ->
  linked_word rt (generic ++ ".body") 0 = Some body -> body_read rt code body 8 Read ->
  (forall h, SelectRuntime.represents_memory w h mem -> accessible S64 body h = true /\ line_at a (read_at S64 (bytes h) body) = Some target) ->
  (forall state, line_at a (SelectRuntime.word_at state (get_reg S64 RSI state)) = Some target -> stays mode SelectFastCall.indirect_line state) ->
  unique_labels code = true -> placed_at code pc program ->
  (forall i, (pc < i < pc + List.length program)%nat -> cut i = false) ->
  (forall y resume (more : tracked) arr words h,
    let inner := child generic g ys mem y body (address_of a resume) in let t := call_machine inner in
    let init := seed rt inner im (lo_place lo g) (body_sources g) (bindings fn ys) in
    let next := mkLConfig (mkLFrame g init (SelectLocalStart.pending g) None (Enter (b_label first) None)) callers mem fuel in
    path next -> replay next ->
    (forall d, K d -> more d) -> (forall k i, handles K k i -> handles more k i) ->
    (forall d e, object_region d (m_regions mem) = Some (mkRegion d e Stack Live) -> more d -> K d) ->
    retained_on w md c next v more ro arr ->
    Forall2 (fun p x => word_at_class (fst p) x = Some x) (fn_params fn) ys ->
    loaded (lo_place lo g) (bindings fn ys) init ->
    (private_change s v t -> limit t - stack_slack <= stack t -> stack t + 8 + pop k <= stack s ->
      SelectCall.packet fn ys t /\ incoming_roots w md more mem ro t (lc_frame next) /\ borrowed c inner /\
      forall i, In (LocStack i) (inputs fn) -> 0 <= i) ->
    stack h = stack v - pop k -> mapped h = mapped v ->
    (forall p, p < stack h \/ stack v <= p -> bytes h p = bytes v p) ->
    (forall r, r <> RSP -> r <> RAX -> r <> R12 -> r <> R13 -> get_reg S64 r h = get_reg S64 r v) ->
    List.length (firstn 4 ws) = List.length words -> bare y = fill bank (firstn 4 ws) words h ->
    line_at a (address_of a resume) = Some resume -> placed_at code resume (finish generic res (pop k)) ->
    (forall i, (resume <= i < resume + List.length (finish generic res (pop k)))%nat -> cut i = false) ->
    run (cut target) next target t) -> exists cfg, path cfg /\ run false cfg pc v.
Proof.
  intros s sy lo ps n k mem ys fn run program Receipt Ready Mapped Back Held Fresh Empty Root A D Words
    Range Floor Pack Enough Count Fit Var Unique Plan Ctx Inputs Object Ret Link Own Read LocalTarget Labels Here Open Done.
  set (tmp := mkLConfig (mkLFrame g (fun _ => CWord (WInt 0)) [] None (Enter (b_label first) None)) callers mem fuel).
  destruct (Pack tmp eq_refl)
    as (more & arr & zs & Grow & Handles & Prior & New & Given & Fetch).
  change (Forall2 (fetch v b mem n) (params 0 ps) zs) in Fetch.
  pose proof (length_body _ _ _ _ _ Var Given) as Len. fold ps k in Len.
  destruct (split_body generic g need ws res _ _ _ _ Var Object Ret Fetch) as (Return & Reg & Form & Split).
  fold program in Split. rewrite Len in Split. rewrite Split in Here,Open. rewrite !length_app in Open.
  destruct (packet_layout _ _ _ _ _ _ generic Fetch) as (_ & _ & _ & Bank & Stack & Slots).
  fold ps in Form. rewrite <- Form in Bank,Stack. rewrite Len in Slots.
  rename zs into fixed. set (zs := fixed ++ [b;b]) in *.
  set (ts := firstn 4 ws) in *. set (values := firstn 4 zs) in *.
  set (ops := skipn 4 ws) in *. set (vals := skipn 4 zs) in *. set (h := staged k ops vals v b).
  set (prefix := SelectSnapshotRun.lines k ts values ops vals generic) in *. set (resume := (pc + List.length prefix)%nat) in *.
  destruct (placed_split _ _ _ _ Here) as [Head More]. destruct (placed_split _ _ _ _ More) as [End _]. fold resume in End.
  assert (Last : (resume < List.length code)%nat).
  { apply nth_error_Some. unfold finish in End. destruct (tl _) as [|op rest]; specialize (End O _ eq_refl); rewrite Nat.add_0_r in End; congruence. }
  assert (Small : wrap S64 b = b) by (rewrite <- A; apply wrap_small,get_reg_range).
  assert (Wide : Forall (fun z => wrap S64 z = z) zs) by (unfold zs; apply Forall_app; split; [exact (full_words _ _ _ _ _ _ Fetch Small)|repeat constructor; exact Small]).
  pose proof (Forall2_length Bank) as Size. set (z := fill bank ts values h).
  set (inner := child generic g ys mem z body (address_of a resume)).
  set (init := seed rt inner im (lo_place lo g) (body_sources g) (bindings fn ys)).
  pose proof (pop_size k Fit) as Drop.
  destruct (stage_by a w md c lo tmp v b k ops vals K ro arrays m xs Ready (Held tmp eq_refl) Back eq_refl Fresh Root A Fit
    ltac:(fold s; lia) ltac:(fold s; lia) (Forall2_length Stack) Slots (full_words _ _ _ _ _ _ Stack Small))
    as (State & SP & Pages & Same & Extra & _ & _ & Kept). fold h in State,SP,Pages,Same,Extra,Kept.
  assert (Packet : SelectCall.packet fn ys (call_machine inner)).
  { intros world Eq. apply (packet_pair fn ys world (SelectRuntime.home_lower w more mem ro v)).
    exact (packet_entry world _ fn ys zs z h body _ Given Wide Unique (filled bank ts values h Size) ltac:(lia) Extra Eq). }
  pose proof (installed rt md generic g ys mem z body _ pl ctx im Plan Ctx Inputs Packet) as Load. fold inner fn lo init in Load.
  set (next := mkLConfig (mkLFrame g init (SelectLocalStart.pending g) None (Enter (b_label first) None)) callers mem fuel).
  pose proof (classes _ _ _ _ Given Wide) as Typed.
  assert (CountFixed : List.length prefix_values = List.length (fn_params g)).
  { pose proof (Forall2_length Typed) as SizeFixed. unfold fn,ys in SizeFixed. cbn [private_body fn_params] in SizeFixed.
    unfold Abi.body_params in SizeFixed. rewrite Var,!length_app in SizeFixed. cbn in SizeFixed. lia. }
  destruct (Receipt init ltac:(rewrite <- converted_bindings by assumption; exact Load)) as [Step Past].
  assert (Start : retained_on w md c next v more ro arr) by (destruct New; constructor; assumption).
  destruct (Read h (history_at _ _ _ _ _ _ _ _ State)) as [Map Word].
  pose proof (after_spill_by w md c lo next v K ro arrays m xs b (b_label first) Ready (Held next eq_refl) eq_refl Fresh
    Root Enough Var eq_refl (snapshot m md g xs b init _ Var CountFixed Load)) as Reads.
  exists next. split; [exact Step|].
  refine (execute_by w md a mode ge lo cut rep c next pc v K ro arrays m xs b generic k ts values ops vals n body target
    Ready Mapped (Held next eq_refl) Back eq_refl Fresh Empty Root A D Fit ltac:(fold s; lia) ltac:(fold s; lia) Enough Count
    ltac:(unfold values; rewrite length_firstn; lia) Reads Bank Stack Slots Link Own Map Word LocalTarget Last Labels Head
    ltac:(intros j J; change (pc < j < resume)%nat in J; apply Open; unfold resume in *; lia) _).
  intros y Image. fold h z in Image. set (t := push_address (prepared y body) (address_of a resume)).
  assert (Init : seed rt (child generic g ys mem y body (address_of a resume)) im (lo_place lo g) (body_sources g) (bindings fn ys) = init).
  { unfold init,inner. rewrite <- Image. symmetry. apply flags. }
  pose proof (filled bank ts values h Size) as Scratch. fold z in Scratch. rewrite <- Image in Scratch.
  assert (Pair : forall world, initial world = t -> paired_at world (SelectRuntime.home_lower w more mem ro v) (fn_params fn) [] (args_of fn) (bindings fn ys)).
  { intros world Eq. exact (packet_entry world _ fn ys zs y h body _ Given Wide Unique Scratch ltac:(lia) Extra Eq). }
  specialize (Done y resume more arr values h). cbn zeta in Done. rewrite Init in Done.
  assert (Lookup : line_at a (address_of a resume) = Some resume).
  { apply (placed_return a pc prefix Head Last). unfold prefix,SelectSnapshotRun.lines,SelectSnapshotJump.jump.
    rewrite !app_assoc. eexists (_ ++ [_;_])%list. do 2 eexists.
    rewrite <- (app_assoc _ [_;_] [_]). reflexivity. }
  refine (Done Step Past Grow Handles Prior Start Typed Load _ SP Pages Same Kept Size Image Lookup End _).
  - intros Private Low High.
    pose proof (private_metadata_by _ _ _ _ _ Ready Private) as Meta.
    destruct (roots w md g (b_label first) init ys mem ro t more v Var Load Meta Pair) as [Args Incoming].
    split; [exact Args|]. split; [exact Incoming|].
    refine (slots c (child generic g ys mem y body (address_of a resume)) _ ys zs k Given _ Low High).
    unfold zs. rewrite length_app. cbn [List.length]. lia.
  - assert (L : List.length prefix <> 0%nat) by discriminate.
    intros; apply Open; unfold resume in *; lia.
Qed.

Theorem enter {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} w md {rt code}
    (a : addresses rt code) (mode : routing a) ge cut rep c pc v K ro arrays l callers m fuel e args g xs prefix_values first b
    rc parent before R raw pl ctx im generic need ws res body target :
  let s := call_machine c in let sy := Abi.module_symbols md in let lo := layout_of md in
  let ps := fn_params g in let n := List.length ps in let k := List.length (Abi.fast_params ps) in
  let mem := promoted m xs b in let ys := prefix_values ++ [SelectVariadicStep.hidden m xs b] in let fn := private_body g in
  let run := run_by mode FileCall.owned result ge lo cut rep c in
  let program := rest generic need ws res in
  (forall init, loaded (lo_place lo g) (put va_snapshot (SelectVariadicStep.hidden m xs b) (bindings g prefix_values)) init ->
    let next := mkLConfig (mkLFrame g init (SelectLocalStart.pending g) None (Enter (b_label first) None)) callers mem fuel in
    lreachable ge lo l next /\ LocatedReplay.replay md ge c next) ->
  SelectRuntime.ready w md c -> backed c v -> (forall cfg, lc_mem cfg = mem -> retained_on w md c cfg v K ro arrays) ->
  (xs <> [] -> fresh m (packet_request xs) b) -> (xs = [] -> b = 0) -> (xs <> [] -> K (Memory.new_id m b) /\ ro (Memory.new_id m b) = true) ->
  get_reg S64 RAX v = b -> get_reg S64 RDX v = b -> forallb snapshot_word xs = true ->
  504 <= stack v <= stack s-24 -> limit s - stack_slack <= stack v - 504 ->
  packed rc parent before e R args xs raw ->
  ((map fst ps = firstn n (map arg_class args) /\ prefix_values = firstn n xs) \/
   (Forall (fun p => In (fst p) [W;L;P]) ps /\ convert ps args xs = Some prefix_values)) ->
  (n <= List.length xs)%nat -> (n <= 32)%nat -> (k <= 64)%nat -> variadic_func g = true ->
  (forall x k, In (k,x) (fn_params fn) -> In (P,x) (fn_params fn) -> k = P) ->
  Abi.lower_function sy g = Some pl -> allocated_context sy g pl = Some ctx ->
  parameters im (allocated_placement g pl ctx) (body_sources g) (incoming_registers pl) = true ->
  Abi.public_object g = Some (GenericOnly need ws res) -> In (fn_ret g) [RVoid;RClass W;RClass L;RClass P] ->
  linked_word rt (generic ++ ".body") 0 = Some body -> body_read rt code body 8 Read ->
  (forall h, SelectRuntime.represents_memory w h mem -> accessible S64 body h = true /\ line_at a (read_at S64 (bytes h) body) = Some target) ->
  (forall state, line_at a (SelectRuntime.word_at state (get_reg S64 RSI state)) = Some target -> stays mode SelectFastCall.indirect_line state) ->
  unique_labels code = true -> placed_at code pc program ->
  (forall i, (pc <= i < pc + List.length program)%nat -> cut i = false) ->
  (forall y resume (more : tracked) arr words h,
    let inner := child generic g ys mem y body (address_of a resume) in let t := call_machine inner in
    let init := seed rt inner im (lo_place lo g) (body_sources g) (bindings fn ys) in
    let next := mkLConfig (mkLFrame g init (SelectLocalStart.pending g) None (Enter (b_label first) None)) callers mem fuel in
    lreachable ge lo l next -> LocatedReplay.replay md ge c next ->
    (forall d, K d -> more d) -> (forall k i, handles K k i -> handles more k i) ->
    (forall d e, object_region d (m_regions mem) = Some (mkRegion d e Stack Live) -> more d -> K d) ->
    retained_on w md c next v more ro arr ->
    Forall2 (fun p x => word_at_class (fst p) x = Some x) (fn_params fn) ys ->
    loaded (lo_place lo g) (bindings fn ys) init ->
    (private_change s v t -> limit t - stack_slack <= stack t -> stack t + 8 + pop k <= stack s ->
      SelectCall.packet fn ys t /\ incoming_roots w md more mem ro t (lc_frame next) /\ borrowed c inner /\
      forall i, In (LocStack i) (inputs fn) -> 0 <= i) ->
    stack h = stack v - pop k -> mapped h = mapped v ->
    (forall p, p < stack h \/ stack v <= p -> bytes h p = bytes v p) ->
    (forall r, r <> RSP -> r <> RAX -> r <> R12 -> r <> R13 -> get_reg S64 r h = get_reg S64 r v) ->
    List.length (firstn 4 ws) = List.length words -> bare y = fill bank (firstn 4 ws) words h ->
    line_at a (address_of a resume) = Some resume -> placed_at code resume (finish generic res (pop k)) ->
    (forall i, (resume <= i < resume + List.length (finish generic res (pop k)))%nat -> cut i = false) ->
    run (cut target) next target t) -> exists cfg, lreachable ge lo l cfg /\ run (cut pc) cfg pc v.
Proof.
  intros s sy lo ps n k mem ys fn run program Receipt Ready Back Held Fresh Empty Root A D Words
    Range Floor Pack Types Enough Count Fit Var Unique Plan Ctx Inputs Object Ret Link Own Read LocalTarget Labels Here Open Done.
  assert (L : List.length program <> 0%nat).
  { unfold program,rest,variadic_adapter. cbn zeta. destruct (typed_locations _ _) as [[ls ns] nx]. discriminate. }
  rewrite Open by lia.
  refine (enter_by w md a mode ge cut rep c pc v K ro arrays callers m fuel g xs prefix_values first b
    pl ctx im generic need ws res body target (lreachable ge lo l) (LocatedReplay.replay md ge c) Receipt
    (fixed_preservation w md c Ready) (fun t p => SelectTrace.stack_word w md c t p Ready) Back Held Fresh Empty Root A D Words
    Range Floor _ Enough Count Fit Var Unique Plan Ctx Inputs Object Ret Link Own Read LocalTarget Labels Here
    (fun i I => Open i (conj (Nat.lt_le_incl _ _ (proj1 I)) (proj2 I))) Done).
  intros tmp Eq. rewrite <- Eq.
  exact (packet_values w md c tmp v K ro arrays m xs b _ _ _ _ _ _ _ g _ Pack Types Var Enough Eq Fresh Empty Root (Held tmp Eq)).
Qed.
