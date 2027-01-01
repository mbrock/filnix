(** A variadic adapter calls a private body after it copies the arguments.
    The IR records this copy as a [[snapshot]] in the public function.
    We follow the private prologue until the two executions reach the
    first block of that function. The prologue reads registers after
    any argument moves, but the original machine still supplies the
    stack bounds and the pointer arguments. *)
From Stdlib Require Import String List ZArith Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Runtime Single Evidence Identity.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64AuditInterface Amd64AuditWorld Amd64AuditCompiler Amd64Survives Amd64StaticUsesLines Amd64File
  Amd64Compiled Located LocatedAllocation Gimso SelectTerms SelectRep SelectFile SelectLayout SelectFragment
  SelectReturn SelectEntry SelectDriver SelectInstall SelectHomes SelectRetained Amd64Labels SelectInv SelectRuntime
  SelectRouting SelectVariadicStep SelectCopy PacketBodyCut OpenLocated SelectStack SelectSnapshotPacket.
From Backend Require PacketRoot ProviderRoot SelectFamilies SelectCall SelectMapActive SelectMapEntry SelectAuxEntry SelectLocalState SelectInvoke
  SelectLocalStart Amd64EmitListing RootKind RootCut RootInstall History SelectBank SelectReserved PacketFacts ProviderReceipt
  SelectNamedTarget LocatedNeed LocatedLive LocatedReplay OpenReplay OpenIR SelectForwardWindow SelectSnapshotLines BufferEntry Ledger.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

(** The adapter puts overflow arguments below the public stack pointer.
    The caller's loan covers those bytes and keeps them apart from the thread record. *)
Lemma stack_inputs w md c inner rc ro :
  let base := call_machine c in let s := call_machine inner in
  let env := Amd64AuditWorld.World s (call_memory inner) ro (fun _ => CNone) in
  RootInstall.public w md c -> ProviderRoot.root c inner -> PacketRoot.backed c s ->
  stack s mod 16 = 8 -> (forall i, In (LocStack i) (SelectRep.inputs (call_function inner)) -> 0 <= i) ->
  0 <= depth rc ->
  entry_inputs (call_function inner) s /\ stack s + 8 <= size_modulus S64 /\ tls s + 24 <= size_modulus S64 /\
  backing (limit s - stack_slack) env /\ (limit s < stack s - 8 - depth rc ->
    placed_call (function_lower w) (CallBounds (depth rc + 8 + 16) []) env).
Proof.
  intros base s env Ready Root Map Align Index Pos.
  pose proof (ProviderRoot.below _ _ Root) as High. fold s base in High.
  destruct Root as (Adapter & (_ & _ & _ & Floor & TLS & Limit & _) & Loan). fold s base in Floor,TLS,Limit.
  destruct Ready as (_ & _ & _ & [Thread Away] & _ & Bound & pl & rc0 & K & ro0 & _ & _ & _ & (Low & Apart & Pages) & _).
  change (tls base + 24 <= limit base - stack_slack \/ stack base + 8 <= tls base) in Apart.
  change (forall x, limit base - stack_slack <= x < stack base+8 \/ tls base <= x < tls base+24 -> mapped base x = true) in Pages.
  fold base in Low,Bound,Thread,Away.
  assert (Read : forall x, limit base - stack_slack <= x < stack base+8 \/ tls base <= x < tls base+24 -> mapped s x = true).
  { intros x X. rewrite Map; [now apply Pages|]. unfold PacketRoot.lent,PacketRoot.stack_end. rewrite Adapter. fold base. intuition lia. }
  split.
  - intros i Arg. pose proof (Index i Arg). destruct Loan as [Eq|Loan]; [unfold s,base in High;rewrite Eq in High;lia|].
    specialize (Loan _ Arg). fold s base in Loan. split; [assumption|]. split; [lia|]. intros x X.
    split; [apply Read;left;lia|]. unfold reserved,cc. rewrite TLS,Limit. intros [Bad|[Bad|Bad]]; try lia.
    exact (proj2 (Away x Bad) ltac:(lia)).
  - split; [lia|]. split; [lia|]. split.
    + change (0 <= limit s - stack_slack /\ (tls s + 24 <= limit s - stack_slack \/ stack s + 8 <= tls s) /\
        forall x, limit s - stack_slack <= x < stack s+8 \/ tls s <= x < tls s+24 -> mapped s x = true).
      split; [lia|]. split; [lia|]. intros x X. apply Read;lia.
    + intro Room. unfold stack_slack in *. constructor; cbn [stack_depth root_registers];
        unfold Amd64AuditWorld.sp,Amd64AuditWorld.thread,env; cbn [Amd64AuditWorld.initial];
        fold (stack s) (tls s); try lia. intros r Bad. contradiction.
Qed.

(** The prologue installs the actual [[lower]] words that the adapter
    supplied, including any that arrived on the stack. *)
Lemma install w md c inner os rt (a : addresses rt (output_lines os)) ge index pl rc b bs im pc K ro result rs pre :
  let sy := Abi.module_symbols md in let f := call_function c in let g := private_body f in
  let s := call_machine inner in let m := call_memory inner in let xs := call_arguments inner in
  let pm := lo_place (layout_of md) f in let src := body_sources f in
  let st := seed rt inner im pm src (bindings g xs) in let l := entry_state f st b [] m (-1) in
  let env := Amd64AuditWorld.World s m ro (fun _ => CNone) in
  let bound := CallBounds (depth rc + 8 + 16) [] in
  let R := fun cap lw => SelectRuntime.home_lower w K m ro s lw cap in
  RootInstall.public w md c -> ProviderRoot.root c inner -> PacketRoot.backed c s ->
  stack s mod 16 = 8 -> (forall i, In (LocStack i) (inputs g) -> 0 <= i) ->
  call_function inner = g -> loaded pm (bindings g xs) st -> SelectCall.packet g xs s ->
  incoming_roots w md K m ro s (lc_frame l) ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc -> listing os index f pl rc ->
  fn_blocks f = b::bs -> pl_return pl = Registers ->
  shim_regs g Original (shim f pl rc) = Some rs -> before_setup rt inner rs pre ->
  0 <= depth rc -> fits_signed S32 (depth rc) = true ->
  (forall name, In name (symbolic_labels (Amd64EmitListing.allocated_tail f pl rc)) -> exists p, symbol_address rt name = Some p) ->
  free_homes rc (allocated_placement f pl rc) = true -> body_image f pl rc = Some im ->
  saved_image rc im = true -> origin_image f rc im = true ->
  (exists p, symbol_address rt (origin_label (cx_name (rc_cx rc)) "c"%string) = Some p /\ 0 <= p < size_modulus S64) ->
  parameters im (allocated_placement f pl rc) src (incoming_registers pl) = true ->
  fragment result a inner ge (layout_of md) (fun dst next v => dst = None /\ next = l /\ mapped v = mapped s /\ untouched s v /\
    origin_set rt f rc s v /\ SelectRep.active md s l v /\ (installed_bits R pm s st v /\ agrees rt rc inner im v) /\
    frame_space (SelectRuntime.function_lower w) bound env) (rentry_lines rc (entry_plan f pl)) pc l pre.
Proof.
  intros sy f g s m xs pm src st l env bound R Ready Root Back Align Nonneg Fn Load Args Roots Plan Ctx List Blocks Ret Shim Before Pos Fits Names Free Run Saves Origin Symbol Params.
  pose proof Root as (Adapter & (_ & _ & Offset & Low & _ & Limit & _) & _). fold s in Low,Limit,Offset.
  pose proof (proj1 (Bool.andb_true_iff _ _ ) Adapter) as [Var _]. fold f in Var.
  pose proof Ready as (_ & _ & _ & _ & _ & _ & pl0 & rc0 & K0 & ro0 & P & C & Depth & (Floor & _) & _).
  fold sy f in P,C. rewrite Plan in P. injection P as <-. rewrite Ctx in C. injection C as <-.
  assert (Range : depth rc + 8 <= stack s).
  { fold f in Offset,Depth. lia. }
  destruct (stack_inputs w md c inner rc ro Ready Root Back Align ltac:(now rewrite Fn) Pos) as (Stack & Top & Thread & Map & Place).
  assert (Eq : pm = allocated_placement f pl rc).
  { change (function_placement sy f = allocated_placement f pl rc). unfold function_placement. now rewrite Plan,Ctx. }
  unfold body_image in Run. fold g in Run. rewrite Shim in Run.
  set (root := fun low cap => exists lw, incoming env low = Some lw /\ R cap lw).
  assert (Pair : paired env root src (bindings g xs)).
  { exact (SelectMapActive.body_values w md K ro s m f g xs st (SelectLocalStart.pending f) (Enter (b_label b) None)
      src eq_refl ltac:(now rewrite Var) Args Load Roots). }
  assert (Sent : delivers rt inner (bounds (from_plan pl (rc_cx rc))) root R).
  { intros loc cap key From _ (lw & Word & H). rewrite (location_value rt inner env loc key eq_refl From) in Word. now injection Word as ->. }
  refine (proj2 (proj2 (prologue (functions:=SelectRuntime.function_lower w) (result:=result) md inner a ge index f pl rc b bs st [] (-1) pc
    (transfers f pl rc) bound pre env (fun v => installed_bits R pm s st v /\ agrees rt rc inner im v) eq_refl Stack Range
    ltac:(change (limit s - stack_slack + 8 <= stack s);lia) Top Thread Map Place Plan Ctx List Blocks eq_refl Pos Fits
    (proj1 Before) (SelectFamilies.entry_lines f pl rc Ret) _))).
  intros u Placed Open. unfold st. change (lo_place (allocated_layout (Abi.module_symbols md)) f) with pm. rewrite Eq. rewrite Fn in Stack.
  refine (install_image rt rc inner f pl im env u rs pre [] root R src (bounds (from_plan pl (rc_cx rc))) Fn eq_refl Pos Placed Pair Sent _ Names Free Run Saves Origin Symbol Params Before Open).
  intros i I. destruct (Stack i I) as (N & Bound & Read). split; [exact N|]. split; [exact Bound|]. intros x X. exact (proj2 (Read x X)).
Qed.

(** The public call can take the snapshot step with the same address
    that the adapter received from its allocation helper. *)
Lemma journey w md ge c first bs init base :
  let g := call_function c in let xs := call_arguments c in let m := call_memory c in
  let ys := firstn (List.length (fn_params g)) xs ++ [hidden m xs base] in
  let l := mkLConfig (mkLFrame g init (SelectLocalStart.pending g) None
    (Enter (b_label first) None)) [] (promoted m xs base) (-1) in
  program_ok md ge -> PacketRoot.Generic.ready w md c -> fn_blocks g = first::bs ->
  (xs <> [] -> fresh m (packet_request xs) base) ->
  (xs <> [] -> base + req_extent (packet_request xs) <= 2^48) ->
  loaded (lo_place (layout_of md) g) (bindings (private_body g) ys) init ->
  reached md ge c l /\ LocatedReplay.replay md ge c l.
Proof.
  intros g xs m ys l (V & Plain & Reads & Env) Ready Blocks Fresh End Load.
  destruct (PacketRoot.Generic.initial_call _ _ _ Ready) as
    (M & Adapter & _ & _ & Sep & _ & _ & _ & _ & _ & _ & args & pl & rc & K & ro & _ & _ & _ & _ & _ & _ & _ & _ &
      (([Few _] & _) & _ & Packet & _) & _).
  assert (Var : variadic_func g = true) by (apply Bool.andb_true_iff in Adapter; exact (proj1 Adapter)).
  pose proof (proj2 (PacketFacts.described _ _ _ _ _ _ Packet)) as Types.
  pose proof (Forall2_length Types) as Len. rewrite length_map in Len. fold g in Few. fold xs in Len,Types.
  assert (Enough : (List.length (fn_params g) <= List.length xs)%nat) by lia.
  assert (Words : forallb snapshot_word xs = true).
  { clear -Types. induction Types as [|k x ks ys [_ Good] _ IH]; [reflexivity|]. destruct x; simpl; tauto. }
  unfold ys in Load. rewrite converted_bindings in Load by (try exact Var;rewrite firstn_length;lia).
  split; [exact (ProviderReceipt.receipt LinkedIR.E_boundary w md ge c first bs (-1) init base Ready Blocks Var ltac:(lia) Enough Words Fresh Load)|].
  set (fixed := bindings g (firstn (List.length (fn_params g)) xs)) in *.
  assert (Absent : lookup va_snapshot fixed = None) by (apply (proj1 (SelectNamedTarget.separate_spec g Sep))).
  set (fr := Semantics.mkFrame g fixed (SelectLocalStart.pending g) None (Snapshot xs (b_label first))).
  assert (Frame : call_frame g xs = Some fr) by (unfold call_frame;apply Nat.ltb_ge in Enough;now rewrite Enough,Blocks,Var).
  set (pre := mkLConfig (placed fr init) [] m (-1)).
  assert (Loaded : loaded (lo_place (layout_of md) g) fixed init).
  { intros n k x Temp Read. apply (Load n k x Temp). rewrite Single.lookup_put_ne; [exact Read|congruence]. }
  destruct (PacketRoot.Generic.initial_regions _ _ _ Ready) as [Fit Empty]. fold m in Fit,Empty.
  assert (Start : LocatedReplay.replay md ge c pre).
  { split; [exact Fit|]. split; [exact Empty|]. intro Valid.
    exists (mkConfig fr [] m (-1)),(-1),(mkConfig fr [] m (-1)),pre.
    split; [exists fr,init;exact (conj Frame (conj Loaded (conj eq_refl eq_refl)))|]. split; [apply rt_refl|]. split.
    - exact (LocatedLive.initial LocatedNeed.needed (layout_of md) md g (xs,xs) fr init [] [] m (-1)
        (needed_layout md V Plain Reads) V M Frame Loaded (LocatedLive.empty_stack _ _)).
    - exact (OpenReplay.justified_entry ge md g xs fr m (-1) Valid M Frame). }
  assert (Step : lstep ge (layout_of md) pre l) by
    exact (ProviderReceipt.copy_packet md ge [] m (-1) g xs first init base fixed Load Words Fresh).
  refine (OpenReplay.open_replay_member _ _ _ _ _ _ V Plain Reads Env M Start (OpenLocated.located_core _ _ _ _ _ Step) _ _ _).
  all: change (lc_mem l) with (promoted m xs base); change (lc_mem pre) with m;
    destruct xs as [|x xs]; [first [apply persists_refl|exact Fit|exact Empty]|];
    cbn [promoted]; try rewrite snapshot_values_regions.
  1: exact (persists_trans _ _ _ (allocated_persists m (packet_request (x::xs)) base) (persists_same _ _ (snapshot_values_regions _ _ _))).
  all: assert (Size : 0 <= req_extent (packet_request (x::xs))) by
    (cbn [packet_request heap_req req_extent]; apply Z.mul_nonneg_nonneg; [apply Z.div_pos|]; lia).
  all: specialize (End ltac:(discriminate)); destruct (OpenIR.grant_bounds _ _ _ (conj Fit Empty)
    (Fresh ltac:(discriminate)) ltac:(lia) End); assumption.
Qed.

(** Both the prologue and the return run on the private stack.
    The public call owns the bytes that these instructions touch. *)
Lemma transport {rt code} (a : addresses rt code) c inner ge lo result lines pc l u
    (P Q : option target -> lconfig -> machine -> Prop) :
  ProviderRoot.root c inner -> fragment (fun _ => result c) a inner ge lo P lines pc l u ->
  (forall dst next v, P dst next v -> Q dst next v) ->
  fragment_with BufferEntry.owned result a c ge lo Q lines pc l u.
Proof.
  intros Root. revert pc l u. induction lines as [|line tail IH]; intros pc l u Run Imp; [now apply Imp|].
  destruct line as [[|name]| |op suf args|]; try contradiction; [now apply IH|].
  destruct Run as [(o & Decode & Safe) Run]. split.
  - exists o. split; [exact Decode|]. intros p n need At. destruct (Safe p n need At) as [Own|Other]; [left|now right].
    exact (ProviderRoot.nested c inner [] [] inner u [] _ _ _ _ _ Root (chain_nil _ _ _) (or_introl eq_refl) Own).
  - intro h. specialize (Run h). destruct (file_step a h pc (Ins op suf args) u) as [[[j|why] v]|]; [|exact Run|contradiction].
    destruct Run as (l' & Reach & [[-> Rest]|(dst & At & End)]); exists l'; split; try assumption.
    + left. split; [reflexivity|now apply IH].
    + right. exists dst. split; [exact At|now apply Imp].
Qed.

(** Entering a block extends the public execution without changing the heap. *)
Lemma paths E md ge c l next results : program_ok md ge -> In (IFunc (call_function c)) md ->
  local_path ge (layout_of md) results l next -> reached md ge c l -> LocatedReplay.replay md ge c l ->
  open_reached E md ge c l -> reached md ge c next /\ LocatedReplay.replay md ge c next /\ open_reached E md ge c next.
Proof.
  intros (V & Plain & Reads & Env) M Path. induction Path as [l next (Step & _ & Same & _)|l|l mid next _ A _ B].
  - intros (fuel & init & first & Neg & Start & Run) Replay (k & d & t & N & S & R). split.
    + exists fuel,init,first. split; [exact Neg|]. split; [exact Start|]. eapply rt_trans; [exact Run|apply rt_step;now constructor].
    + split.
      * refine (OpenReplay.open_replay_member _ md ge c l next V Plain Reads Env M Replay (located_core _ _ _ _ _ Step)
          (Identity.persists_same _ _ Same) _ _); rewrite Same;apply Replay.
      * exists k,d,t. split; [exact N|]. split; [exact S|]. eapply rt_trans; [exact R|apply rt_step;now constructor].
  - auto.
  - intros H I J. destruct (A H I J) as (X & Y & Z). exact (B X Y Z).
Qed.

(** The snapshot has already spent its share of the allocation budget. *)
Lemma bank w c m f : History.paid w (call_memory c) m ->
  SelectBank.spare w c (SelectLocalStart.pending f) m.
Proof.
  intros [_ Keep]. specialize (Keep c [] ltac:(intros b H;contradiction)).
  assert (Spare : SelectBank.spare w c [] (call_memory c)) by (intros H S lo n P N Room; now apply SelectBank.initially).
  pose proof (SelectReserved.extend _ _ _ _ (SelectLocalStart.pending f) (Keep Spare)) as More.
  now rewrite app_nil_r in More.
Qed.

(** The public call owns the pending names. Its private prologue supplies
    the cleared slots, and the snapshot helper preserves the room for
    those names. Skipping source locations consumes none of that room. *)
Lemma start_locals w md c inner os rt (a : addresses rt (output_lines os)) allow pl rc im st b bs locs rest v :
  let f := call_function c in let sy := Abi.module_symbols md in let mem := call_memory inner in
  let next := at_inst f st (SelectLocalStart.pending f) [] (b_label b) rest (b_jump b) mem (-2) in
  validated md -> In (IFunc f) md -> Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  fn_blocks f = b::bs -> b_insts b = locs ++ rest -> Fuse.prepared_insts locs = [] ->
  (SelectInvoke.no_local_objects f || SelectLocalInit.locals_ok f pl rc)%bool = true ->
  SelectMapEntry.check_entry_slots rc pl im (body_sources f) = true -> agrees rt rc inner im v ->
  active_frame w md os a inner (call_machine inner) next v -> History.paid w (call_memory c) mem ->
  (local_objects f <> [] -> SelectLocalSpace.room (local_space w) mem (SelectLocalState.cost f)) ->
  frame_ready next /\ SelectLocalState.live w md c next v /\ balance w allow c (lc_frame next) [] mem.
Proof.
  intros f sy mem next Valid Member Plan Ctx Blocks Split Erased Layout Slots Agree Frame Paid Room.
  split.
  - split; [reflexivity|]. split; [|split; [cbn;lia|discriminate]].
    change (local_objects f = [] -> SelectLocalStart.pending f = []). unfold SelectLocalStart.pending. now intros ->.
  - split.
    + destruct Frame as [Active _].
      eapply SelectLocalStart.start_live; [exact Active|exact Blocks|exact Split|exact Erased|].
      intro Has. apply Bool.orb_true_iff in Layout as [Empty|Layout].
      { unfold SelectInvoke.no_local_objects in Empty. destruct (local_objects f); congruence. }
      split; [contradiction|]. split; [now left|]. split.
      { change (SelectLocalSpace.room (fst (local_space w),snd (local_space w)) mem (SelectLocalState.cost f)).
        rewrite <- surjective_pairing. now apply Room. }
      split; [now apply Bool.andb_true_iff in Layout as [Once _]|].
      intros p q P C. unfold sy in Plan,Ctx. rewrite Plan in P. injection P as <-.
      rewrite Ctx in C. injection C as <-. split; [exact Layout|].
      intros x n Decl. exact (SelectAuxEntry.fresh_name _ _ _ _ _ _ _ _ _ _ _ Valid Member Plan Ctx Agree Slots Decl).
    + pose proof (bank w c mem f Paid) as Spare. destruct allow.
      * unfold balance. cbn [next at_inst lc_frame lf_locals flat_map]. now rewrite app_nil_r.
      * split; [constructor|]. intros H S n N Free. apply (Spare H S _ n (Z.le_refl _) N). now rewrite <- surjective_pairing.
Qed.

(** The continuation of [ProviderBody.enter] supplies the private entry
    machine and the return address. The IR steps past any leading source
    locations because the compiler emits no instructions for them. *)
Theorem entry E w md os rt (a : addresses rt (output_lines os)) allow_locals sites ge c x b bs im base t resume result
    (test : PacketRoot.adapter c = true) (locs rest : list inst)
    (Split : b_insts b = locs ++ rest) (Erased : Fuse.prepared_insts locs = []) :
  let f := call_function c in let g := private_body f in let public := call_machine c in
  let pl := lowered x in let rc := context x in let xs := call_arguments c in let m := call_memory c in
  let ys := firstn (List.length (fn_params f)) xs ++ [hidden m xs base] in let mem := promoted m xs base in
  let inner := mkFunctionCall (impl_symbol (pl_sig pl) (name_text (fn_name f))) g ys mem t in
  let st := seed rt inner im (lo_place (layout_of md) f) (body_sources f) (bindings g ys) in
  let l := entry_state f st b [] mem (-1) in
  let next := at_inst f st (SelectLocalStart.pending f) [] (b_label b) rest (b_jump b) mem (-2) in
  let pc := (start os x + List.length (shim f pl rc))%nat in let lines := rentry_lines rc (entry_plan f pl) in let last := (pc + List.length lines + 1)%nat in
  let inv := RootCut.at_root E w md os a ge (o:=c) (RootKind.Adapter inner test) allow_locals sites [] in
  PacketRoot.Generic.ready w md c -> ImageOrigin.facts w md c -> returns_outside a c -> sites c ->
  (exists p, label_pc (output_lines os) (call_label c) = Some p) -> program_ok md ge ->
  force_pieces (module_code_allocated md) = Some os -> In x (items md) -> fn x = f -> action x = Entry ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  listing os (index x) f pl rc -> fn_blocks f = b::bs -> b_phis b = [] -> item_start os md last ->
  pl_return pl = Registers ->
  0 <= depth rc -> fits_signed S32 (depth rc) = true -> 0 <= stack_words g ->
  (forall name, In name (symbolic_labels (Amd64EmitListing.allocated_tail f pl rc)) -> exists p, symbol_address rt name = Some p) ->
  free_homes rc (allocated_placement f pl rc) = true -> body_image f pl rc = Some im ->
  saved_image rc im = true -> origin_image f rc im = true -> origin_links w rt ->
  (exists p, symbol_address rt (origin_label (cx_name (rc_cx rc)) "c"%string) = Some p /\ 0 <= p < size_modulus S64) ->
  parameters im (allocated_placement f pl rc) (body_sources f) (incoming_registers pl) = true ->
  SelectMapEntry.check_entry_slots rc pl im (body_sources f) = true ->
  (xs = [] -> base = 0) -> (xs <> [] -> fresh m (packet_request xs) base) ->
  (xs <> [] -> base + req_extent (packet_request xs) <= 2^48) -> open_reached E md ge c l ->
  Forall2 (fun p z => word_at_class (fst p) z = Some z) (fn_params g) ys ->
  loaded (lo_place (layout_of md) f) (bindings g ys) st -> SelectCall.packet g ys t ->
  (forall i, In (LocStack i) (inputs g) -> 0 <= i) -> ProviderRoot.root c inner ->
  resume_at a c t resume -> line_at a (address_of a resume) = Some resume -> PacketRoot.backed c t -> stack t mod 16 = 8 ->
  body_resident w md c l t -> callers_linked w public t t -> History.paid w m mem -> Ledger.account w m mem ->
  (forall res, Abi.adapter_return (fn_ret f) = Some res -> forall j,
    (resume <= j < resume + List.length (SelectSnapshotLines.finish (call_label c) res (PacketRoot.drop f)))%nat -> cuts os md j = false) ->
  inv l (start os x) t /\ forall rs pre, shim_regs g Original (shim f pl rc) = Some rs ->
    before_setup rt inner rs pre -> fragment_with BufferEntry.owned result a c ge (layout_of md) (fun dst here v => dst = None /\ here = l /\
    lreachable ge (layout_of md) here next /\ inv next last v /\ open_reached E md ge c next /\ Ledger.account w m (lc_mem next)) lines pc l pre.
Proof.
  intros f g public pl rc xs m ys mem inner st l next pc lines last inv Ready Facts Out Sites Label Program Pieces X Fn Act Plan Ctx
    List Blocks Phis Last Ret Pos Fits Words Names Free Run Saves Origin Origins Symbol Params Test
    Empty Fresh End Path Canon Load Args Nonneg Root Resume Addr Back Align Residents Links Paid Account Tail.
  destruct (PacketRoot.Generic.initial_call _ _ _ Ready) as
    (M & Adapter & No & _ & _ & _ & _ & _ & _ & _ & _ & args & pl0 & rc0 & K0 & ro0 & P & C & Start & Depth & (Floor & _) & _).
  fold f in No,P,C. rewrite Plan in P. injection P as <-. rewrite Ctx in C. injection C as <-.
  pose proof Resume as (_ & (_ & _ & Offset & _ ) & _). fold f public in Offset,Depth,Start,Floor.
  split.
  - right. split; [reflexivity|]. exists x,b,bs,st,(-1),base,resume,im.
    split; [unfold l,entry_state;now rewrite No|]. split; [reflexivity|]. split; [exact Pieces|]. split; [exact X|].
    split; [exact Fn|]. split; [exact Act|]. split; [reflexivity|]. split; [exact Blocks|]. split; [lia|]. split; [exact No|].
    split; [exact Empty|]. split; [intros H;split;auto|]. split; [exact Path|]. split; [exact Run|]. split; [reflexivity|].
    split; [exact Load|]. split; [exact Canon|]. split; [exact Args|]. split; [exact (proj2 (proj2 Root))|]. split; [exact Nonneg|].
    split; [exact Residents|]. split; [exact Links|]. split; [exact Back|]. split; [exact Resume|]. split; [exact Align|].
    change (depth rc + 8 <= stack t /\ limit public - stack_slack + 8 + Z.max 0 (depth rc) <= stack t). lia.
  - intros rs pre Shim Before. destruct Residents as (K & ro & arr & Heap & _ & Roots & _ & _ & _ & Pages & Lock).
    pose proof (install w md c inner os rt a ge (index x) pl rc b bs im pc K ro (fun _ => result c) rs pre
      (RootInstall.ordinary_public _ _ _ Ready) Root Back Align Nonneg eq_refl Load Args Roots Plan Ctx List Blocks Ret Shim Before Pos Fits Names Free Run Saves Origin Symbol Params) as Segment.
    refine (transport a c inner ge _ result lines pc l pre _ _ Root Segment _).
    intros dst here v (-> & -> & Map & Safe & Installed & Active & [Bits Agree] & Space).
    assert (Vacant : SelectForwardWindow.vacant f (lf_at (lc_frame next))).
    { intros pm p q Win. apply (SelectForwardWindow.arrival f b bs None Blocks pm p q).
      refine (SelectForwardWindow.block_start f (b_label b) b locs rest _ Split Erased pm p q Win).
      rewrite Blocks. cbn. now rewrite Walk.name_eqb_refl. }
    destruct (RootInstall.after w md c inner os rt a pl rc b im K ro arr v rest (RootInstall.ordinary_public _ _ _ Ready) Root Align eq_refl Load Args Heap Roots Pages Lock
      Plan Ctx Origins Pos Fits Words Free Saves Test Vacant Map Safe Installed Active Bits Agree Space) as (Frame & Hold & Keep).
    destruct (journey w md ge c b bs st base Program Ready Blocks Fresh End Load) as [Reach Replay].
    pose proof (SelectFamilies.enter ge (layout_of md) f st b bs [] (-1) mem locs rest ltac:(lia) Blocks Phis Split Erased) as Path0.
    destruct (paths E md ge c l next [] Program M Path0 Reach Replay Path) as (Reached & Replayed & Actual).
    split; [reflexivity|]. split; [reflexivity|]. split; [exact (local_run _ _ _ _ _ Path0)|]. split; [|now split].
    assert (Control : frame_ready next).
    { split; [reflexivity|]. split; [intro;unfold next,at_inst,SelectLocalStart.pending;cbn;now rewrite No|]. split; [cbn;lia|discriminate]. }
    left. constructor; try assumption.
    + now split.
    + unfold ImageOrigin.backed,ImageOrigin.lent. rewrite Adapter. intros p H. rewrite Map. exact (Back p H).
    + unfold RootKind.anchor. rewrite Adapter. exists pl,base,resume. split; [exact Plan|]. split; [exact Empty|].
      split; [intros H;split;auto|]. split; [reflexivity|]. split; [exact Resume|]. split; [exact Addr|]. split; [exact Tail|].
      split; [exact (proj2 (proj2 Root))|]. split.
      * unfold ImageOrigin.backed,ImageOrigin.lent. rewrite Adapter. exact Back.
      * exact (conj (links_held _ _ _ _ _ _ _ _ (outside_at _ _ _ _ _ _ _ _ Heap)) (conj (metadata_at _ _ _ _ _ _ _ _ Heap) (conj Links Keep))).
    + now intros.
    + left. split; [exact Last|apply running; [exact Control|now exists t|exact Last]].
    + intro Bad. exfalso. exact (Bad No).
    + pose proof (bank w c mem f Paid) as Spare. destruct allow_locals.
      * unfold balance. cbn [next at_inst lc_frame lc_callers lf_locals flat_map]. now rewrite app_nil_r.
      * split; [constructor|]. intros H S n N Room. apply (Spare H S _ n (Z.le_refl _) N). now rewrite <- surjective_pairing.
Qed.
