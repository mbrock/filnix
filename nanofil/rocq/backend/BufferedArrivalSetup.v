(** A nested callee must install its arguments without disturbing the
    adapter's return address or the collector's roots. Fixed and variadic
    callees run the same prologue once we know where each argument is. *)
From Backend Require BufferedArrivalMap BufferedArrivalStack BufferedArrivalSpace.
From Backend Require BufferedBase BufferedSegment BufferedFrame FixedSender BufferedLoan BufferedScan BufferedSaved.
From Backend Require BufferedOrigin BufferedAccess.
From Stdlib Require Import List Bool String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import Asm Plan Layout Emit Regs Fuse Amd64Word Amd64Memory Amd64Machine Amd64AllocatedHome
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64Labels
  Amd64AuditInterface Amd64AuditOperand Amd64AuditWorld Amd64AuditCompiler Amd64Survives Amd64StaticUsesLines
  Amd64Compiled Amd64File Amd64EmitSetup Amd64FlightAdd Amd64AuditDecode Located LocatedAllocation LocatedTyped Gimso SelectRep SelectFile
  SelectLayout SelectEdges SelectFragment SelectCopy SelectMoves SelectJump SelectReturn SelectEntry SelectDriver SelectInv SelectWindows.
From Backend Require Import SelectInstall SelectHomes SelectWire Amd64NativeHeap.
From Backend Require Import SelectIdentity.
From Backend Require Import SelectEndLocals SelectTrack SelectRouting.
From Backend Require SelectMapActive SelectMapLocal SelectMapEntry SelectAuxEntry SelectLocalStart SelectLocalInit
  SelectRuntime SelectPacket SelectCall Amd64EmitListing SelectRetained SelectRest.
From Backend Require Import SelectInvoke SelectCallee SelectDirect SelectReservation SelectImportLane.
From Backend Require Import Amd64Checks Text.
From Backend Require Import SelectFamilies.
From Backend Require RootSaved RootCut RootCarry RootSegment PacketRoot ProviderRoot ImageOrigin RootEntry
  ColdOrigin RootRecovery OpenIR OpenLocated Ledger AdapterExit BufferEntry.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Section Setup.
Context {how : BufferedOrigin.binding}.
Context {OutsideStep : OpenIR.effect}.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (route : routing a).
Let result := BufferedBase.checked OutsideStep w ge.
Let LocalExit := BufferedBase.local OutsideStep w ge.
Let sy := Abi.module_symbols md.
Let lo := layout_of md.

(** Each entry proof follows the emitted lines to the next cut. The
    continuation can then use the new [[frame]] and the same IR memory. *)
Definition handler (fam : plan_item -> bool) :=
  SelectRuntime.honest w rt -> force_pieces (module_code_allocated md) = Some os ->
  forall x c inner sites l pc u (rep : function_call -> lconfig -> nat -> machine -> Prop),
  BufferedOrigin.buffered c = true -> fam x = true -> site os md x l pc -> cuts os md pc = true ->
  BufferedBase.current w md os a how ge sites [] c inner l pc u -> OpenLocated.open_reached OutsideStep md ge c l ->
  Ledger.account w (call_memory c) (lc_mem l) ->
  (forall next j v, (exists y, site os md y next j) -> BufferedBase.current w md os a how ge sites [] c inner next j v ->
    OpenLocated.open_reached OutsideStep md ge c next -> Ledger.account w (call_memory c) (lc_mem next) -> rep c next j v) ->
  run_by route (OutsideStep:=OutsideStep) BufferEntry.owned result ge lo (cuts os md) rep c false l pc u.

Hypothesis Built : force_pieces (module_code_allocated md) = Some os.

(** Only a callee with local objects needs the ordinary allocation
    history. The prologue otherwise needs just the stack loan and roots. *)
Record start_state c baseCall l u : Prop := {
  ready : BufferedAccess.setup w md c baseCall;
  lookup_pc : exists pc, caller_pc (call_machine baseCall) = address_of a pc /\ line_at a (address_of a pc) = Some pc;
  program : program_ok md ge;
  mapping : FixedSender.backed c u;
  retained : SelectRetained.resident w md c l u;
  live_state : SelectLocalState.live w md c l u;
  budget : balance w true c (lc_frame l) (lc_callers l) (lc_mem l);
  objects : local_objects (lf_fn (lc_frame l)) <> [] -> BufferedBase.setup w md c baseCall /\
    SelectRuntime.local_credit baseCall <= SelectRuntime.local_credit c /\ reached md ge c l
}.

Definition continuation c baseCall l u (rep : function_call -> lconfig -> nat -> machine -> Prop) :=
  forall next j v, (exists y, site os md y next j) -> local_path ge lo [] l next ->
    lc_mem next = lc_mem l -> lc_callers next <> [] -> private_change (call_machine baseCall) u v ->
    (forall p, stack (call_machine baseCall) <= p < stack (call_machine c) + 8 -> bytes v p = bytes u p) ->
    FixedSender.backed c v -> item_start os md j -> phase w md os a baseCall next j v ->
    SelectRetained.resident w md c next v -> SelectLocalState.live w md c next v ->
    balance w true c (lc_frame next) (lc_callers next) (lc_mem next) ->
    lc_callers next = lc_callers l -> lf_fn (lc_frame next) = lf_fn (lc_frame l) ->
    BufferedAccess.level next v = BufferedAccess.level l u -> rep c next j v.

Lemma ordinary c baseCall sites l pc u rep : BufferedOrigin.buffered c = true ->
  BufferedBase.current w md os a how ge sites [] c baseCall l pc u ->
  OpenLocated.open_reached OutsideStep md ge c l -> Ledger.account w (call_memory c) (lc_mem l) ->
  (forall next j v, (exists y, site os md y next j) -> BufferedBase.current w md os a how ge sites [] c baseCall next j v ->
    OpenLocated.open_reached OutsideStep md ge c next -> Ledger.account w (call_memory c) (lc_mem next) -> rep c next j v) ->
  start_state c baseCall l u /\ continuation c baseCall l u rep.
Proof.
  intros Adapter [Facts Outside Origin Program Path Replay Map Anchor _ _ Roots StateLocals ReserveSpace] OpenPath Account Resume.
  pose proof (BufferedBase.start _ _ _ _ how _ _ _ Adapter Facts Anchor) as Ready.
  split.
  - constructor; try assumption.
    + now apply BufferedAccess.prepared.
    + exact (BufferedBase.lookup _ _ _ _ how _ _ _ Anchor).
    + intros _. exact (conj Ready (conj (BufferedLoan.credit _ _ _ _ _ _ _ _ Anchor) Path)).
  - intros next j v Site Steps Mem Nonempty Private _ Back At Phase New Live Bank _ _ _.
    destruct (RootEntry.paths _ _ _ _ _ _ _ Program (BufferedBase.member _ _ _ (BufferedBase.public _ _ _ _ Ready)) Steps Path Replay OpenPath) as (Path' & Replay' & Open').
    apply Resume; [exact Site| |exact Open'|now rewrite Mem].
    constructor; try assumption.
    + exact (BufferedBase.carry _ _ _ _ how _ _ _ _ Adapter Facts Anchor (rt_step _ _ _ _ (BufferedSaved.spill _ _ _ _ _ _ Private))).
    + contradiction.
    + left. now split.
Qed.

(** The prologue links the new frame to the private caller. The public
    call still supplies the stack mapping and the space for local objects. *)
Lemma setup_run_by (exit : FileCall.exit_contract) (Exit : SelectCall.local_exit exit) c baseCall inner i f pl rc act b bs st cs fuel v0 g start_regs actual world regs ls srcs checked
    (rep : function_call -> lconfig -> nat -> machine -> Prop) :
  let s := call_machine inner in let xs := call_arguments inner in
  let l := entry_state f st b cs (call_memory inner) fuel in
  SelectRuntime.honest w rt -> In (Item i f pl rc act) (items md) -> listing os i f pl rc ->
  act = (if has_private_entry (entry_plan f pl) then PrivateEntry else Entry) ->
  BufferedOrigin.buffered c = true -> cs <> [] ->
  start_state c baseCall l v0 ->
  fn_blocks f = b::bs -> b_phis b = [] -> (no_local_objects f || SelectLocalInit.locals_ok f pl rc) = true ->
  SelectLocalState.entry_credit w md baseCall s f cs -> (cs <> [] -> local_objects f <> [] -> SelectRuntime.nested md) ->
  pl_return pl = Plan.Registers -> 0 <= depth rc -> fits_signed S32 (depth rc) = true -> 0 <= stack_words g ->
  free_homes rc (allocated_placement f pl rc) = true ->
  call_function inner = g -> before_setup rt inner start_regs v0 ->
  compute rc g (symbolic_labels (Amd64EmitListing.allocated_tail f pl rc)) (start_image start_regs) (transfers f pl rc) = Some actual ->
  saved_image rc actual = true -> origin_image f rc actual = true ->
  SelectMapEntry.check_entry_slots rc pl actual srcs = true ->
  parameters actual (allocated_placement f pl rc) srcs (root_registers checked) = true ->
  st = seed rt inner actual (allocated_placement f pl rc) srcs (bindings g xs) ->
  loaded (lo_place lo f) (bindings g xs) st ->
  (fn_params g = Abi.body_params f /\
       (if variadic_func f then SelectRetained.body_sources f else direct_args md f) = srcs /\
       SelectCall.packet_at g xs srcs s /\
       forall K ro, SelectRetained.incoming_roots w md K (call_memory inner) ro v0 (lc_frame l) ->
         SelectRetained.incoming_roots w md K (call_memory inner) ro s (lc_frame l)) ->
  fuel < 0 -> (inner = baseCall \/ SelectStack.borrowed baseCall inner /\ exists pc, line_at a (caller_pc s) = Some pc) ->
  chain md (call_machine baseCall) cs s s ls -> Forall2 (SelectSuspended.caller md rt s) cs ls ->
  callers_linked w (call_machine baseCall) s s -> returns_to w md os a baseCall s f cs -> stack s mod 16 = 8 ->
  s = initial world -> entry_inputs (call_function inner) (initial world) ->
  depth rc + 8 <= Amd64AuditWorld.sp world -> limit (initial world) - stack_slack + 8 <= Amd64AuditWorld.sp world ->
  Amd64AuditWorld.sp world + 8 <= size_modulus S64 -> Amd64AuditWorld.thread world + 24 <= size_modulus S64 ->
  backing (limit (initial world) - stack_slack) world ->
  (limit (initial world) < Amd64AuditWorld.sp world - 8 - depth rc ->
    placed_call (SelectRuntime.function_lower w) (CallBounds (depth rc + 8 + 16) regs) world) ->
  continuation c baseCall l v0 rep ->
  run_by route (OutsideStep:=OutsideStep) BufferEntry.owned exit ge lo (cuts os md) rep c false l (start os (Item i f pl rc act)) v0.
Proof.
  intros s xs l Honest X List BodyEntry Adapter Nonempty [Ready [apc [Addr Lookup0]] Program Map Roots StateLocals ReserveSpace Objects]
    Blocks Phis Locals Credit TargetSize Ret Pos Fits Words Free F Setup Run Saves ActualOrigin SlotTest Checked Store Load Args
    Negative Local Chain Callers Links Cont Align Machine Stack Extent Room Top Thread Mapping Place Resume.
  subst s xs. rename srcs into sources.
  destruct (item_facts _ _ X) as (Index & Plain & P & R & MemberItem).
  cbn [index fn lowered context] in Index,Plain,P,R,MemberItem.
  assert (Member : In (IFunc f) md) by (now apply nth_error_In in Index).
  assert (PublicItem : In (Item i f pl rc Entry) (items md)).
  { apply item_origin. exists i,f,pl,rc. repeat split; try assumption. now left. }
  pose proof (BufferedAccess.private_root _ _ _ _ Ready) as Root.
  pose proof (proj1 Root) as Less.
  pose proof Root as (_ & _ & TLS0 & Lim0 & Top0 & _).
  assert (Backed : FixedSender.backed c (call_machine inner)).
  {
    intros p H; rewrite <- (proj1 (proj2 (proj1 Setup))); now apply Map. }
  pose proof (entry_lines f pl rc Ret) as Lines.
  set (x := Item i f pl rc act) in *.
  set (body := setup_lines rc ++ transfers f pl rc).
  assert (Code : emitted x = body).
  { unfold x. rewrite BodyEntry. destruct (has_private_entry _) eqn:H; cbn [emitted fn action lowered context]; now rewrite ?H,Lines. }
  destruct (transfer_lines _ _ _ _ _ _ Run) as (Forms & _ & No).
  assert (NoCall : resumes os md x = []) by (unfold resumes; rewrite Code; apply No).
  assert (Pm : lo_place lo f = allocated_placement f pl rc).
  { change (function_placement (Abi.module_symbols md) f = allocated_placement f pl rc). unfold function_placement. now rewrite P,R. }
  set (root := SelectPacket.lower_argument g (call_arguments inner) sources).
  set (mode := fun cap lw => exists low, root low cap /\ incoming world low = Some lw).
  assert (Pair : paired world root sources (bindings g (call_arguments inner))).
  { destruct Args as (_ & _ & Packet & _); now apply Packet. }
  assert (Sent : delivers rt inner checked root mode).
  { intros loc cap src From Allowed At. exists loc. split; [exact At|now apply location_value]. }
  set (bound := CallBounds (depth rc + 8 + 16) regs).
  assert (Moves : forall u, placed_call (SelectRuntime.function_lower w) bound world ->
    opened rc v0 u -> installs rt rc inner (fun v => origin_set rt f rc (call_machine inner) v /\ frame rc (call_machine inner) v /\
      homes (lo_place lo f) rc (call_machine inner) st v /\
      (installed_bits mode (lo_place lo f) (call_machine inner) st v /\ agrees rt rc inner actual v)) (transfers f pl rc) u).
  { intros u Placed Open. rewrite Store,Pm. rewrite F in Stack.
    refine (install_image rt rc inner f pl actual world u start_regs v0 regs root mode _ _ F (eq_sym Machine) Pos Placed Pair Sent _
      (linked_tail _ _ _ a _ _ _ Built Member Plain P R) Free Run Saves ActualOrigin (origin_address md os a Built x "c" X (or_introl eq_refl)) Checked Setup Open).
    intros k InK. rewrite Machine. destruct (Stack k InK) as (Nonneg & Bound & Granted).
    split; [exact Nonneg|]. split; [exact Bound|]. intros p Inside. exact (proj2 (Granted p Inside)). }
  destruct (prologue (functions:=SelectRuntime.function_lower w) (result:=exit) md inner a ge i f pl rc b bs st cs fuel (start os x) (transfers f pl rc)
    bound v0 world (fun v => installed_bits mode (lo_place lo f) (call_machine inner) st v /\ agrees rt rc inner actual v) Machine Stack Extent Room
    Top Thread Mapping Place P R List Blocks eq_refl Pos Fits (proj1 Setup) Lines Moves)
    as (Label & _ & Steps). rewrite Lines in Steps.
  destruct (first_site os md i f pl rc b bs PublicItem List Blocks) as ([End Begin] & locs & rest & Insts & Empty & Site).
  set (next := at_inst f st (SelectLocalStart.pending f) cs (b_label b) rest (b_jump b) (call_memory inner) (fuel-1)).
  set (lines := body ++ [label (target_name rc b)]).
  set (pre := output_lines (firstn i os) ++ symbol_lines (entry_plan f pl) (rc_cx rc) ++ shim f pl rc).
  assert (Start : start os x = List.length pre).
  { unfold x,pre. rewrite BodyEntry. destruct (has_private_entry _) eqn:H; [reflexivity|].
    unfold shim. rewrite H,app_nil_r. reflexivity. }
  assert (Head : head os i f pl rc = pre ++ body).
  { unfold head,allocated_head,pre,shim,body. rewrite Lines. now rewrite <- !app_assoc. }
  assert (Here : placed_at (output_lines os) (start os x) lines).
  { destruct List as [tail File]. rewrite File,nth_error_app2,Nat.sub_diag in Label by lia.
    destruct (reblocks_lines_acc _ _ [] ++ tail) as [|line more] eqn:E; [discriminate|].
    injection Label as ->. rewrite File,Head, <- app_assoc,Start.
    pose proof (placed_in_piece pre lines more) as H. unfold lines in H. rewrite <- app_assoc in H. exact H. }
  assert (Len : List.length (head os i f pl rc) = (start os x + List.length body)%nat) by (rewrite Head,length_app,Start; reflexivity).
  set (post := fun (last : lconfig) v => last = l /\ mapped v = mapped (call_machine inner) /\
    untouched (call_machine inner) v /\ origin_set rt f rc (call_machine inner) v /\ active md (call_machine inner) l v /\
    (installed_bits mode (lo_place lo f) (call_machine inner) st v /\ agrees rt rc inner actual v) /\ frame_space (SelectRuntime.function_lower w) bound world).
  pose proof (enter ge lo f st b bs cs fuel (call_memory inner) locs rest Negative Blocks Phis Insts Empty) as EntrySteps.
  refine (placed_by route BufferEntry.owned exit ge lo (cuts os md) rep c
    (fun dst last v => dst = None /\ last = next /\ exists prev, post prev v) (S (List.length (head os i f pl rc))) l _ lines
    (start os x) l v0 (OpenLocated.lift_run _ _ _ _ _ (rt_refl _ _ _)) Here _ _ _).
  - intros dst last v j Reach [-> [-> (prev & _ & M & Safe & Installed & Active & [Bits Agrees] & Space)]] Dst.
    change (j = S (List.length (head os i f pl rc))) in Dst. subst j.
    destruct (BufferedArrivalStack.setup_chain_access _ _ _ _ _ _ _ _ _ Ready Chain Callers Links
      ltac:(rewrite Machine; exact Room) M Safe) as (Older & Parents & Linked & Private).
    rewrite End. apply RootSegment.local_leaf. apply Resume; [now apply Site|exact EntrySteps|reflexivity|exact Nonempty| | | |exact Begin| | | |exact ReserveSpace|reflexivity|reflexivity|].
    7: { change (get_reg S64 RBP v + 8 = stack v0). rewrite (SelectLocalState.active_base _ _ _ _ Active).
         unfold stack. rewrite (proj1 (proj2 (proj2 (proj1 Setup)))). lia. }
    + intros p Away. rewrite (proj1 (proj1 Setup)),(proj1 (proj2 (proj1 Setup))). now apply Private.
    + intros p Range. rewrite (proj1 (proj1 Setup)). apply Safe.
      * destruct (SelectStack.chain_bounds _ _ _ _ _ _ Chain) as (High & _). lia.
      * destruct (BufferedAccess.limits _ _ _ (BufferedAccess.public _ _ _ _ Ready)) as (_ & Sep & _).
        destruct (SelectStack.chain_bounds _ _ _ _ _ _ Chain) as (_ & _ & TLS). destruct Root as (_ & Floor & _). lia.
    + intros p H. rewrite M,<- (proj1 (proj2 (proj1 Setup))). now apply Map.
    + apply running; [| |exact Begin].
      { split; [reflexivity|]. split; [intro Absent; change (local_objects f = []) in Absent;
          unfold next,at_inst,SelectLocalStart.pending; now rewrite Absent|].
        split; [change (fuel-1 < 0); lia|intros; discriminate]. }
      exists (call_machine inner). assert (Back : backed inner v) by (intros p _; now rewrite M).
      rewrite <- F in Words. fold sy in P,R. constructor.
      * exact Active.
      * refine (SelectRest.credit_after_check _ _ _ _ _ _ v Credit _).
        intros plan ctx Plan Context. fold sy in Plan,Context. rewrite P in Plan. injection Plan as <-.
        rewrite R in Context. injection Context as <-.
        exact (exit_image rc inner world regs v actual Pos Fits Saves Words Machine Space Back).
      * intros plan ctx Plan Context. change (Abi.lower_function sy f = Some plan) in Plan.
        rewrite P in Plan. injection Plan as <-. change (allocated_context sy f pl = Some ctx) in Context.
        rewrite R in Context. injection Context as <-.
        exact (exit_image rc inner world regs v actual Pos Fits Saves Words Machine Space Back).
      * intros plan ctx temp k d func pm Plan Context Member' Home.
        change (Abi.lower_function sy f = Some plan) in Plan. rewrite P in Plan. injection Plan as <-.
        change (allocated_context sy f pl = Some ctx) in Context. rewrite R in Context. injection Context as <-. subst pm func.
        pose proof (free_at _ _ _ _ _ Free Member' Home) as Test. apply andb_true_iff in Test as [_ Spare].
        exact (spare_ok _ _ _ regs _ _ Spare Words Machine Space Back).
      * now exists ls.
      * exact Linked.
      * exact Cont.
      * exact Align.
      * apply read_at_agree. intros i' I. cbn in I. apply Safe; destruct Mapping as [_ [Apart _]];
          rewrite Machine; unfold tls,stack; fold (Amd64AuditWorld.sp world) (Amd64AuditWorld.thread world); lia.
      * intros plan ctx func Plan Context Framed. change (Abi.lower_function sy f = Some plan) in Plan.
        rewrite P in Plan. injection Plan as <-. change (allocated_context sy f pl = Some ctx) in Context.
        rewrite R in Context. injection Context as <-. exists "c". split; [right; now left|now apply Installed].
    + destruct Setup as [(Bytes & M0 & _) _].
      pose proof (BufferedAccess.preserve _ _ _ (BufferedAccess.public _ _ _ _ Ready)) as Preserve.
      eapply RootRecovery.change_roots; [exact Preserve|exact Roots|reflexivity|congruence| |reflexivity|reflexivity| |].
      { apply (BufferedLoan.private _ _ _ _ Root). intros p Ex. rewrite Bytes,M0. now apply Private. }
      { intros K ro Meta Homes pl' rc' P' C' F' y n base obj slotY MemberY Lookup.
        change (lookup y (SelectLocalStart.pending f) = Some (Some base)) in Lookup.
        now rewrite (SelectLocalStart.undeclared f y n MemberY) in Lookup. }
      intros K ro Meta [Inputs _] Waiting InitMeta Scan.
      assert (Input : SelectRetained.incoming_roots w md K (call_memory inner) ro v0 (lc_frame l)).
      { destruct cs; [contradiction|exact Inputs]. }
      clear Inputs. rename Input into Inputs. split.
      { pose proof Roots as (K0 & ro0 & arrays & Heap & _).
        pose proof (SelectRetained.links_held _ _ _ _ _ _ _ _ (SelectRetained.outside_at _ _ _ _ _ _ _ _ Heap)) as Survive.
        destruct Active as (p & q & Plan & Ctx & Body). change (Abi.lower_function sy f = Some p) in Plan.
        fold sy in P,R. rewrite P in Plan. injection Plan as <-. change (allocated_context sy f pl = Some q) in Ctx.
        rewrite R in Ctx. injection Ctx as <-.
        assert (Back : backed inner v) by (intros p _; now rewrite M).
        rewrite <- F in Words.
        refine (BufferedArrivalMap.install_map_access w md rt c baseCall inner cs ls f pl rc actual v K ro sources (bindings g (call_arguments inner)) (proj1 Program) Ready
          (SelectRuntime.linked_origins _ _ Honest) Backed _ _ Chain Callers _ _ _ M Safe Member P (body_frame _ _ _ _ _ Body)
          (exit_image rc inner world regs v actual Pos Fits Saves Words Machine Space Back) Align Installed _ Agrees SlotTest).
        - intros p o Link. specialize (Survive p o Link). unfold SelectRuntime.same_word,SelectRuntime.word_at,accessible in *.
          now rewrite Bytes,M0 in Survive.
        - intros p H. rewrite <- Bytes,<- M0. now apply InitMeta.
        - pose proof (proj1 (proj2 (SelectStack.chain_bounds _ _ _ _ _ _ Chain))) as Lim.
          change (limit (initial world) - stack_slack + 8 <= stack (initial world)) in Room. rewrite <- Machine in Room. lia.
        - exact (SelectMapLocal.same_words _ _ _ _ _ _ (eq_sym Bytes) (eq_sym M0) Scan).
        - intros p H. rewrite <- Bytes,<- M0. now apply Meta.
        - destruct Args as (Params & Src & Packet & Direct).
            exact (SelectMapActive.body_values w md K ro (call_machine inner) (call_memory inner) f g (call_arguments inner)
              st (SelectLocalStart.pending f) (Enter (b_label b) None) sources Params Src Packet Load (Direct K ro Inputs)). }
      split.
      * apply SelectRetained.at_cut.
        { intros pm' i' j' Win. eapply (SelectForwardWindow.arrival _ _ _ None Blocks pm' i' j').
          eapply (SelectForwardWindow.block_start f (b_label b) b locs rest); [rewrite Blocks; cbn [find_block]; now rewrite Walk.name_eqb_refl|exact Insts|exact Empty|exact Win]. }
        destruct Active as (plan & ctx & _ & _ & Body).
        pose proof (proj1 (body_frame _ _ _ _ _ Body)) as BP.
        change (SelectRetained.demands w md K (call_memory inner) ro v
          (mkLFrame f st [] None (Exec (b_label b) rest (b_jump b))) (get_reg S64 RBP v) []).
        unfold mode,root in Bits. intros n [addr cap] Class _ _ Read d Low. rewrite BP.
           assert (T : In (n,Syntax.P) (pm_temps (lo_place lo f))) by (unfold lo,layout_of; now rewrite LocatedNeed.allocated_inventory).
           specialize (Bits n d T Low). pose proof (LocatedLive.lower_read (lo_place lo f) st n addr cap Read) as Cell.
           change (pm_lower (lo_place lo f) n = HSlot d) in Low. rewrite Low in Cell. rewrite Cell in Bits.
           destruct Bits as (low & (nm & primary & ptr & Param & Src & Value & ->) & Word).
           destruct Args as (Params & Srcs & Packet & Direct). apply (Direct K ro) in Inputs. rewrite Params in Param.
           change (SelectRetained.incoming_roots w md K (call_memory inner) ro (call_machine inner) (mkLFrame f st (SelectLocalStart.pending f) None (Enter (b_label b) None))) in Inputs.
           unfold SelectRetained.incoming_roots in Inputs. cbn [lf_fn] in Inputs.
           rewrite Srcs in Inputs.
           destruct (Inputs nm Param) as (a' & low' & p' & lw & Src' & Value' & Word' & Home).
           cbn [lf_fn lc_frame placed fr_fn entry_state] in Src'. rewrite Src in Src'. injection Src' as <- <-.
           assert (Temp : In (nm,Syntax.P) (pm_temps (lo_place lo f))).
           { unfold lo,layout_of. rewrite LocatedNeed.allocated_inventory. unfold function_temps.
             apply in_or_app. left. apply in_map_iff. now exists (Syntax.P,nm). }
           pose proof (Load nm Syntax.P _ Temp Value) as ReadArg.
           change (read_temp (lo_place lo f) st nm Syntax.P = Some (WPtr p')) in Value'.
           pose proof (eq_trans (eq_sym ReadArg) Value') as SamePtr. injection SamePtr as <-.
           unfold incoming,root_word,Amd64AuditWorld.sp in Word,Word'.
           cbn [initial] in Word'. rewrite Machine in Word'. rewrite Word in Word'. injection Word' as <-.
           eapply SelectRetained.home_change; [exact Home|reflexivity|auto|auto|auto|].
           intros z InZ. rewrite <- Bytes,<- M0. now apply Meta.
      * destruct Waiting as (nodes & Wait & Read).
        pose proof (chain_bytes _ _ _ _ _ _ v0 Chain Bytes) as Chain0.
        pose proof (SelectStack.chain_links _ _ _ _ _ _ Chain0) as Seen.
        rewrite <- Top0 in Read. unfold top_link in Read,Seen. rewrite Bytes in Read.
        rewrite (proj2 (proj2 (SelectStack.chain_bounds _ _ _ _ _ _ Chain))),TLS0 in Seen.
        rewrite <- (SelectRetained.prefix_unique _ _ _ _ _ Seen Read
          (eq_trans (eq_sym (Forall2_length Callers)) (Forall2_length (SelectRetained.waiting_all_temps _ _ _ _ _ _ _ _ Wait)))) in Wait.
        change (SelectRetained.suspended_demands w md c next v K ro).
        unfold SelectRetained.suspended_demands. cbn zeta. rewrite <- Top0.
        unfold top_link. rewrite <- TLS0.
        eapply (SelectRetained.waiting_intro w md baseCall next v K ro); [exact Older|exact Active|].
        eapply SelectRetained.waiting_change; [exact Chain0|exact Wait|reflexivity|apply SelectRetained.same_rows|exact Meta|].
        intros addr Range. rewrite Bytes. apply Safe; [lia|].
        destruct (BufferedAccess.limits _ _ _ (BufferedAccess.public _ _ _ _ Ready)) as (_ & Sep & _).
        unfold stack_slack in Sep. destruct (SelectStack.chain_bounds _ _ _ _ _ _ Chain) as (_ & Lim & TLS).
        change (limit (initial world) - stack_slack + 8 <= stack (initial world)) in Room.
        rewrite <- Machine in Room. unfold stack_slack in Room. lia.
    + eapply SelectLocalStart.start_live; [exact Active|exact Blocks|exact Insts|exact Empty|].
      intro Has. destruct (StateLocals Has) as (Outer & SameFn & Mem).
      apply orb_true_iff in Locals as [NoneHere|Layout].
      { unfold no_local_objects in NoneHere. destruct (local_objects f); congruence. }
      split; [exact Outer|]. split; [exact SameFn|]. split.
      { pose proof (TargetSize Nonempty Has) as Nested.
          assert (Back : backed inner v) by (intros p _; now rewrite M).
          rewrite <- F in Words.
          destruct (Objects Has) as (Ordinary & Paid & Path).
          refine (BufferedArrivalSpace.nested_space w md ge c baseCall (call_machine inner) f _ st b _ fuel pl rc v0 ls Ordinary Paid Nested _ P R
            (chain_bytes _ _ _ _ _ _ v0 Chain (proj1 (proj1 Setup))) Roots Program Path ReserveSpace).
          + refine (SelectRest.credit_after_check _ _ _ _ _ _ v Credit _).
            intros plan ctx Plan Context. unfold sy in P,R. rewrite P in Plan. injection Plan as <-.
            rewrite R in Context. injection Context as <-.
            exact (exit_image rc inner world regs v actual Pos Fits Saves Words Machine Space Back).
          }
      split; [now apply andb_true_iff in Layout as [Once _]|].
      intros plan ctx Plan Context. unfold sy in P,R. rewrite P in Plan. injection Plan as <-.
      rewrite R in Context. injection Context as <-. split; [exact Layout|].
      intros id n Decl. eapply SelectAuxEntry.fresh_name; eassumption || exact (proj1 Program).
  - unfold lines. rewrite length_app. cbn [List.length]. lia.
  - intros j Range. destruct (Nat.eq_dec j (List.length (head os i f pl rc))) as [->|Ne].
    + eapply prologue_label; [exact Built|exact PublicItem|exact Blocks|rewrite <- BodyEntry; exact NoCall].
    + apply (straight md os Built _ _ X Code NoCall). lia.
  - apply SelectRun.instruction_fragment_lift.
    { eapply Forall_impl with (P:=fun x => match x with Ins op _ _ => op <> "call" | _ => True end).
      { intros [| |op suf args|] H; try exact I. intro state. now apply (ordinary_here route). }
      unfold lines,body. apply Forall_app. split; [|repeat constructor].
      apply Forall_app. split; [repeat constructor; discriminate|eapply local_transfers; exact Run]. }
    apply (BufferedSegment.adapter_fragment Exit c baseCall a ge lo _ _ _ _ _ apc Root ltac:(now rewrite Addr)).
    apply (through_label a baseCall ge lo post body); [discriminate| | |].
    + unfold body. apply Forall_app. split; [repeat constructor|exact Forms].
    + intros last v [-> _]. exact (local_run _ _ _ _ _ EntrySteps).
    + destruct Local as [->|[Borrow [resume Target]]]; [exact Steps|].
      eapply (SelectCall.nested_fragment Exit); eassumption.
Qed.
End Setup.
