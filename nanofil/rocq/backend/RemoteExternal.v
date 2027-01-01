(** The variadic caller still holds the original packet when a named
    call crosses into a fixed function in another file. The linker
    must route that call to the provider's fast entry. *)
From Backend Require RemoteHistory BufferedChildDirect FixedActivation RootJump.
From Backend Require BufferedAccess BufferedCompiled BufferedSplitSetup BufferedRegister BufferedOrigin
  RemoteReturn RemoteReplay RemoteSnapshot ConvertedChild ConvertedCut ConvertedLive ConvertedDelivery MissEntry
  PacketTransfer PacketRoot FixedSender BufferEntry CallerCut SelectCopy SelectImportSegment Abi
  SelectImportPacket ImageViews SelectRuntime SelectCall SelectOutsideForm SelectStubGetter
  SelectMixedCaller SelectRoutes SelectSuspended SelectCrossEdge FunctionImage ImageLibraryLines
  LinkedIR SelectLibrary NextChoice DirectManifest RootCallRow Joint JointFamilies JointInvariant SelectLocalState SelectFragment SelectRetained SelectMixed LibraryOffer PacketChoice LiveReturn.
From Stdlib Require Import List String Bool ZArith Lia Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance ExternalMachine.
From Backend Require Import SelectTerms SelectCrossEdge FunctionImage.
From Backend Require Import Asm Plan Layout Emit Regs Fuse Amd64Word Amd64Memory Amd64Machine Amd64AllocatedHome
  Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64Labels Amd64AuditCompiler
  Amd64Compiled Amd64File Located LocatedAllocation LocatedTyped Gimso SelectRep SelectFile SelectLayout
  SelectMoves SelectReturn SelectDriver SelectInv SelectWindows SelectRouting SelectInvoke SelectDirect
  SelectReservation SelectImportLane SelectFamilies SelectImportRun ImageLibrary.
From Backend Require SendCut ColdRequest ChosenCall ColdLinked JointPolicy JointReceipt.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
From Backend Require Import ImageRedirect OpenLocated SelectTrack.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Image.
Context {count : nat}.
Context {arms : JointFamilies.tests count}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @ImageViews.views count.
Variable providers : list (name * id).
Let provider := DirectManifest.owner providers.
Let files := NextChoice.image raw provider V.
Let L := NextChoice.links files provider.
Variable i : id.
Variable D : SelectRuntime.footprint.
Variable c : function_call.
Variable ys : list Values.word.
Variable incoming : call_site.
Let how := BufferedOrigin.packet ys (call_arguments c).
Let A := files i.
Let w := ImageViews.active_world V i D.
Let md := program A.
Let ge := env A.
Let sy := Abi.module_symbols md.
Let lo := layout_of md.
Variable library : id -> LibraryOffer.manifest.
Variable root : id.
Variable first : function_call.
Variable evidence : @SendCut.evidence count.
Hypothesis Ordinary : SendCut.ordinary (extra:=extra) raw V providers evidence.
Variable Linker : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Hypothesis Gates : SendCut.image_facts (extra:=extra) raw V providers locate units relocate root first.
Hypothesis Targets : BufferedChildDirect.targets raw V providers first i.
Hypothesis Pop : JointFamilies.Pop (extra:=extra) raw V providers.
Hypothesis DirectReturn : JointFamilies.DReturn (extra:=extra) raw locate units relocate V providers root first.
(** A packet entry came from a signature miss. Its registration bounds
    the private bytes by the sender's stack, even after the caller
    resumes from another child. *)
Lemma bounded_with {loader} : JointInvariant.entry_with (loader:=loader) (extra:=extra) raw locate units relocate V providers root first i D c how ->
  BufferedRegister.bounded w c.
Proof.
  intros ((log & rest & pc & _ & _ & Why) & _).
  destruct (proj1 (RemoteHistory.history_with (loader:=loader) (extra:=extra) raw locate units relocate V providers root first log rest i i D c how Why) eq_refl)
    as [Bad|(j & p & u & q & d & parent & prev & receive & tail & zs & xs & _ & _ & Miss & _)]; [discriminate|].
  destruct Miss as (call & site & cfg & F & sent & words & fr & Ask & _ & -> & _).
  destruct Ask as (_ & _ & _ & _ & _ & args & f & symbol & sig & thread & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
    _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ((Bound & _) & _) & _).
  destruct (Z_le_dec (stack (call_machine call)) (stack thread)) as [Le|Gt].
  - exists thread. split; [exact Le|intros x X; exact (proj1 (Bound x X))].
  - exists (call_machine call). split; [apply Z.le_refl|]. intros x X.
    pose proof (proj1 (Bound x X)). lia.
Qed.
Definition bounded := @bounded_with None.

(** A library fallback or a missing owner cannot justify a transfer to
    a compiled entry. The route check verifies the override in the same link unit. *)
Definition accepts x := Joint.outside md x && match ImageRedirect.request x with
  | Some (n,_,_,_) => match provider n,SelectRuntime.fast_object (ImageViews.shared_world V) n with
    | Some _,Some _ => PacketChoice.route raw locate units relocate V providers library i x
    | _,_ => false end
  | None => false end.

Section Loaded.
Context {loader : option ColdRequest.snapshot}.
Variable chosen : bool.
Variable route : JointPolicy.policy raw locate relocate V providers i.
Variable effect : OpenIR.effect.
Let result := ConvertedDelivery.returned effect w ge incoming.
Hypothesis ChosenPath : chosen = true -> effect = ColdLinked.framed extra L.
Hypothesis Erase : LinkedIR.includes effect (LinkedIR.E_link_roots extra L).
Hypothesis Receipt : SendCut.ordinary_by raw V providers effect evidence.
Hypothesis Promote : forall origin pc line u accept,
  JointPolicy.request (private:=extra) raw locate units relocate V providers i D how
    (ChosenCall.policy_with (extra:=extra) (loader:=loader) chosen (JointFamilies.ptr arms) raw locate units relocate V providers root first evidence i D) origin pc line u accept ->
  SelectRun.request (policy_of (JointPolicy.mode (private:=extra) raw locate units relocate V providers i D how route Linker (Services i))) origin pc line u accept.
Hypothesis Image : SendCut.image_with (loader:=loader) (extra:=extra) raw V providers locate units relocate root first.
Hypothesis Report : JointReceipt.report_with (loader:=loader) (extra:=extra) raw locate units relocate V providers root first effect.

(** The ordinary caller cut forgets the loader's frame. We retain the
    original converted execution to justify the chosen packet as well. *)
Theorem row_with K0 flags words ctx :
  JointInvariant.entry_with (loader:=loader) (extra:=extra) raw locate units relocate V providers root first i D c how ->
  FixedActivation.admission (ImageViews.at_file V root) (files root) first ->
  MissEntry.entry w md c K0 flags incoming ys words ctx ->
  forall os (a : addresses (rt A) (output_lines os)) (mode : routing a),
    force_pieces (Regs.module_code_allocated md) = Some os ->
    A = File md (output_lines os) (rt A) a ge (table A) ->
    policy_of mode = policy_of (JointPolicy.mode (private:=extra) raw locate units relocate V providers i D how route Linker (Services i)) ->
    forall x l pc u, site os md x l pc -> ConvertedCut.first effect w md os a ge c ys c l pc u ->
    accepts x = true ->
    run_by mode (OutsideStep:=effect) BufferEntry.owned result ge lo (cuts os md)
      (ConvertedCut.first effect w md os a ge c ys) c false l pc u.
Proof.
  intros Entry Initial Miss os a mode Built Listing Policy x l pc u (X & Fn & List & Match)
    (_ & _ & Start & CS & Name & Control & Actual & Replay & Account & Bank & Backed & Roots & Live & base & Anchor & State)
    Passed.
  unfold accepts in Passed. apply andb_true_iff in Passed as [Passed Packet].
  destruct (ImageRedirect.request x) as [[[[n z] out] params]|] eqn:Req; [|discriminate].
  destruct (provider n) as [j|] eqn:Owner; [|discriminate].
  destruct (SelectRuntime.fast_object (ImageViews.shared_world V) n) as [pair|] eqn:Fast0; [|discriminate].
  pose proof (bounded_with Entry) as Bounded.
  pose proof Image as (Good & Place & _ & _ & Laws & Runtime & _).
  assert (Adapter : PacketRoot.adapter c = true).
  { destruct Anchor as (pl & addr & resume & _ & _ & _ & _ & Return & _). exact (proj1 Return). }
  pose proof (BufferedChildDirect.converted_with (loader:=loader) (extra:=extra) raw locate units relocate V providers root first
    Good Place Laws Runtime i D c K0 flags incoming ys words ctx Targets Initial Adapter Miss) as DirectChild.
  destruct (Good i) as (Vld & [Plain0 Reads0] & _ & Env0).
  assert (Program : program_ok md ge) by exact (conj Vld (conj Plain0 (conj Reads0 (environment_base _ _ _ Env0)))).
  pose proof (proj1 (proj1 Miss)) as Public.
  pose proof Miss as (_ & _ & _ & _ & _ & No & _).
  destruct (ConvertedChild.setup _ _ _ a _ _ _ _ _ _ _ _ _ Miss Anchor) as [Setup (apc & Address & FoundPC)].
  pose proof (ConvertedChild.local_exit effect w ge incoming) as Exit.
  set (s := call_machine base) in *.
  assert (Back : FixedSender.backed c u).
  { intros p H. apply Backed. unfold BufferedOrigin.lent in H. rewrite (proj1 (BufferedAccess.public _ _ _ _ Setup)) in H.
    destruct Anchor as (pl & addr & resume & _ & _ & _ & _ & Return & _). exact (proj2 (PacketTransfer.physical_loan _ _ (proj1 Return)) H). }
  pose proof Entry as (_ & _ & _ & Honest & _).
  rename Passed into Ok. unfold Joint.outside,thunk_with in Ok.
  destruct (action x) as [| |ord eb off op| |] eqn:Act; try discriminate.
  destruct (decode_named (unmark op)) as [[[[idx d] [|name tag]] args]|] eqn:Dec; try discriminate.
  destruct (nth_error _ _) as [b|] eqn:Index; [|discriminate].
  rename tag into sig.
  assert (Request : PacketChoice.packet_request x = Some (name,sig,binding_of (context x) d,args)).
  { unfold PacketChoice.packet_request. now rewrite Act,Dec. }
  apply named_spec in Dec. destruct (unmark_spec op (context x) (eb_label eb)) as [Lines Count].
  rewrite Dec in Lines,Count.
  apply andb_true_iff in Ok as [_ Ok]. rewrite !andb_true_iff,Z.eqb_eq in Ok. destruct Ok as [[[[[[[Kind Linked] Depth] Dest] Input] Source] Room] Check].
  set (rc := context x) in *. set (res := binding_of rc d) in *.
  set (target := SelectLibrarySpan.symbol_for name sig) in *.
  set (invoke := SelectCall.direct_lines rc false (Abi.fast_args args) target).
  assert (Code : emitted x = invoke ++ rfast_result rc Plan.Registers (channels_of d)).
  { unfold emitted. rewrite Act. unfold rc in Lines. rewrite Lines. unfold named_op.
    cbn [reinst_lines rpinst_lines flat_map raction_lines app]. now rewrite app_nil_r. }
  unfold matches in Match. rewrite Act in Match.
  destruct l as [[f st locals doom pt] cs m fuel]. destruct Control as (Doom & Local & Neg & _).
  cbn [lc_frame lf_fn lf_locals lf_doomed lf_at] in Fn,Match,Doom,Local. subst f doom.
  destruct pt as [|label [pred|]|]; try contradiction. destruct Match as [[-> At]|[Bad _]]; [|now elim (scalar_start os md x pc invoke d Built X Start Code)].
  pose proof (instruction_position os _ _ _ _ _ _ Act At) as Pos.
  destruct At as (block & pre & group & post & Block & E & Align & Prefix & Pick & Point & _).
  rewrite Index in Block. injection Block as <-.
  destruct (call_source _ _ _ _ _ _ _ _ Align Prefix Pick Count) as (lead & insn & trail & Src & Skip & Trail & Tail).
  destruct (source_spec _ _ _ _ Source) as (rest & Orig & Head). rewrite Orig in Tail. injection Tail as Step Rest.
  pose proof Head as Real. rewrite Rest in Head. apply no_prefix in Head; [subst trail|exact Trail]. cbn [app] in Rest. subst insn.
  rewrite Src,<- app_assoc in Point. cbn [app] in Point. rewrite <- Rest in Point. injection Point as -> -> ->.
  pose proof Program as (Valid & Plain & Reads & Env).
  destruct (item_facts _ _ X) as (Member & _ & Plan & Ctx & _). apply nth_error_In in Member.
  set (call := Call res (Global name) args) in *.
  pose proof (local_locations ge lo [] (fn x) st locals cs (b_label b) lead (call::rest) (b_jump b) m fuel Skip) as Loc.
  pose proof (RemoteReplay.local _ _ _ _ _ _ _ _ Program Public Replay Loc) as AtCall.
  pose proof (RemoteReplay.local _ _ _ _ _ _ _ _ Program Public Actual Loc) as Reached.
  set (atcall := mkLConfig (mkLFrame (fn x) st locals None (Exec (b_label b) (call::rest) (b_jump b))) cs m fuel).
  assert (State2 : active_frame w md os a base s atcall u) by (destruct State; constructor; assumption).
  destruct (RootCallRow.packet_at_call w md os a x c base s st locals cs b [] call rest m fuel u args X
    (proj1 (ConvertedLive.typed _ _ _ _ _ _ _ _ _ _ _ Program Miss AtCall)) State2 Input (incl_refl _) (fun K ro Active => Active))
    as (xs & zs & Given).
  assert (InBlock : In b (fn_blocks (fn x))) by now apply nth_error_In in Index.
  assert (SourceAt : b_insts b = (flat_map source pre ++ lead) ++ call::rest).
  { rewrite (proj1 (proj2 (proj2 Align))),flat_map_app. cbn [flat_map]. rewrite Src,<- !app_assoc. cbn [app]. now rewrite Rest. }
  assert (InCall : In call (b_insts b)) by (rewrite SourceAt; apply in_or_app; right; now left).
  unfold invoke in Code. clear invoke. rewrite SelectMixedCaller.invoke_lines,<- app_assoc in Code.
  set (invoke := SelectMixedCaller.invoke rc (Abi.fast_args args) target) in *.
  destruct (exit_link _ _ _ (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) Linked) as (_ & q & Slot & _).
  pose proof (position_lines _ _ _ _ _ List _ _ _ Pos) as Placed.
  rewrite Rest in Real.
  assert (Older : SelectSuspended.call_suffix (mkLFrame (fn x) st locals None (Exec (b_label b) rest (b_jump b)))).
  { exists b,(flat_map source pre ++ lead),call,rest. split; [exact InBlock|]. split; [exact SourceAt|now split]. }
  assert (Pm : lo_place lo (fn x) = placement_of x).
  { change (function_placement sy (fn x) = placement_of x). unfold function_placement,sy. now rewrite Plan,Ctx. }
  pose proof (import_destination_spec _ _ Dest) as Home. rewrite <- Pm in Home.
  pose proof Req as Numeric. rewrite PacketChoice.numeric,Request in Req. destruct sig as [sig|]; [|discriminate].
  injection Req as <- <- <- <-. clear Request. rename Numeric into Request.
  destruct (Abi.call_signature _ _) as [actual|] eqn:Sig; [|discriminate]. rewrite Built,!andb_true_iff,Z.eqb_eq in Check.
  destruct Check as [[[_ Eq] Thunk] _]. subst actual.
  destruct (SelectOutsideForm.thunk_spec _ _ _ _ _ Thunk) as (Getter & entry & exit & Target & NoEntry & _).
  destruct (SelectStubGetter.external_spec _ _ _ _ Getter) as (_ & NoGetter & Direct & Alias & GetName & Data).
  destruct (scalar_resume os md x rc false target _ d q (Abi.fast_args args) _ (mixed_free rc (Abi.fast_args args) _) Slot Target Code) as [Len Returns].
  change (entry_at os md entry || variadic_thunk md (ins0 "call" [sym target]) = false) in NoEntry. change (label_pc (output_lines os) target = Some entry) in Target. rewrite NoEntry in Returns. fold (SelectMixedCaller.invoke rc (Abi.fast_args args) target) invoke in Len.
  rewrite Code in Placed. destruct (SelectRoutes.placed_split _ _ _ _ Placed) as [Here Moves].
  pose proof (SelectFamilies.straight md os Built _ _ X Code Returns) as Quiet. rewrite length_app in Quiet.
  assert (Straight : SelectImportSegment.straight md os (start os x + List.length invoke)%nat
    (release (SelectImportPacket.import_pop args) ++ rfast_result rc Plan.Registers (channels_of d))).
  { split; [exact Moves|]. intros k J. apply Quiet. unfold SelectImportPacket.import_pop in J.
    unfold SelectCall.continuation in Len. lia. }
  destruct (call_successor os md x ord eb b pre group post off op X List Act Index E Align Prefix Pick Real) as [Done Next].
  rewrite <- Rest in Next. unfold finish in Done,Next. rewrite Code,length_app,Nat.add_assoc in Done,Next.
  set (site0 := mkCallSite (b_label b) res name args rest (b_jump b)).
  assert (NoLoc : local_objects (fn x) = []) by (cbn [lc_frame lf_fn] in Name; now rewrite Name).
  assert (Alive : SelectLocalState.live w md c atcall u).
  { eapply RootJump.local_live; [exact State|exact Live|discriminate|discriminate|reflexivity|reflexivity|reflexivity|reflexivity| |
      exact (SelectFragment.unchanged_words _ _ _ _ eq_refl)|exact (here _ _ _ _ _ _ _ _ State2)].
    intro. symmetry. exact (SelectFragment.skip_declarations _ _ Skip). }
  assert (Caller : CallerCut.cut (extra:=extra) raw V providers i D how c atcall site0 xs).
  { split.
    - destruct (RemoteReplay.path _ _ _ _ _ _ Reached) as (z0 & fr & seed & Neg0 & Frame & Load & Run).
      eexists. split; [exists fr,seed,z0; exact (conj Neg0 (conj Frame (conj Load eq_refl)))|].
      clear -Run Erase. induction Run.
      + apply rt_step. destruct H; [now apply located_core|].
        eapply located_import; [eassumption|eassumption|eassumption|apply Erase; eassumption|eassumption..].
      + apply rt_refl.
      + eapply rt_trans; eassumption.
    - split; [reflexivity|]. split; [exact (SelectMixed.mixed_values _ _ _ _ _ _ _ _ _ Given)|].
      unfold SelectInv.balance,LiveReturn.waiting,atcall. cbn [lc_frame lc_callers lf_locals].
      cbn [lc_callers] in CS. rewrite CS. cbn [flat_map]. rewrite app_nil_r. split; [exact Bank|].
      rewrite (Local NoLoc). intros p Bad. contradiction. }
  assert (Sent : find_fn ge name = None -> external_target ge name = true -> is_free_name name = false ->
    ChosenCall.sent extra chosen raw V providers i how c site0 xs (lc_mem atcall)).
  { intros Find Global Free On. exists atcall. split.
    - rewrite (ChosenPath On) in Reached.
      destruct (RemoteReplay.path _ _ _ _ _ _ Reached) as (z0 & fr & seed & Neg0 & Frame & Load & Run).
      eexists. split; [exists fr,seed,z0; exact (conj Neg0 (conj Frame (conj Load eq_refl)))|exact Run].
    - split; [left; exact (conj eq_refl (conj eq_refl (conj Find (conj Global Free))))|].
      exact (conj (proj1 (proj2 (proj2 Caller))) eq_refl). }
  assert (Outside : SelectRuntime.outside_name md name).
  { split; [exists (fn x),b,res,args; auto|]. apply negb_true_iff in Kind. exact (conj Direct (conj Alias (conj GetName (conj Data Kind)))). }
  assert (Residents : SelectRetained.resident w md c atcall u).
  { refine (proj1 (ConvertedLive.during _ _ _ _ a _ _ _ _ _ atcall u base [] _ _ _ _ _ Program
      (SelectRuntime.linked_origins _ _ Honest) Miss Name Live ltac:(intros; discriminate) ltac:(intros; discriminate)
      Actual Roots Anchor State (here _ _ _ _ _ _ _ _ State2) _ Loc eq_refl (SelectFragment.unchanged_words _ _ _ _ eq_refl)
      (SelectFragment.fixed_slots _ _ _ _ _ _ eq_refl))).
    split; [reflexivity|]. split; [reflexivity|]. split; [intros h cap Eq _; now exists h|].
    split; [reflexivity|]. split; [reflexivity|intros p H; reflexivity]. }
  set (rel := ConvertedCut.first effect w md os a ge c ys).
  assert (ReadyAt : frame_ready atcall) by (split; [reflexivity|split; [exact Local|split; [exact Neg|intros; discriminate]]]).
  refine (BufferedSplitSetup.setup_access (OutsideStep:=effect) w md os a ge c base rel mode Exit
    s u (start os x) (fn x) st locals (b_label b) lead rest (b_jump b) cs m fuel (lowered x) rc d name target args xs zs
    Program Setup Back
    (ex_intro _ apc (eq_trans (f_equal (line_at a) Address) FoundPC)) State Skip Member Plan Ctx Linked Depth Room Given Len Here _ _ _).
  - intros; apply Quiet; lia.
  - rewrite Len. exact Moves.
  - intros p v Resume Range Space Prepared Bound Line Open.
    assert (Label : label_pc (output_lines os) target <> None) by congruence.
    assert (Empty : LiveReturn.waiting atcall = []).
    { unfold LiveReturn.waiting,atcall. cbn [lc_frame lc_callers lf_locals] in CS |- *. now rewrite CS,(Local NoLoc). }
    refine (BufferedCompiled.cross_by_with (extra:=extra) (arms:=arms) (loader:=loader) (result:=result) raw locate units relocate V providers i D c how library root first evidence Linker Services
      effect Erase Receipt chosen route Promote Report DirectChild Pop Entry os a mode Listing Policy rel rel x sig j pair base atcall site0 (lowered x) rc s u v p xs zs d
      Request Packet Owner Fast0 Outside Sig Caller Sent Image (fun _ _ _ => or_introl Empty) (fun _ _ _ H => proj2 H) _ Residents Alive Range Honest State2 ReadyAt
      Member Older Plan Ctx Linked Depth Home eq_refl eq_refl Given Space Prepared Bound Line Label Open _ _ _).
    + intros binding inner Site Ret Params Amount Even.
      refine (RemoteReturn.push (E:=effect) Exit w md os a ge mode c base atcall site0 binding (lowered x) rc u v (S p) xs zs d K0 flags incoming ys words ctx
        Program Miss Bounded Setup Back Anchor CS Name Reached AtCall Account Residents Alive (proj2 Range) Honest State2 ReadyAt Member Older Plan Ctx Linked Depth Home
        eq_refl Site (SelectMixed.mixed_values _ _ _ _ _ _ _ _ _ Given) Ret Params Given Amount Space Even Prepared Bound _ _ _).
      all: rewrite <- Resume,Len; cbn [site0 site_args].
      * exact Straight.
      * exact Done.
      * intros; apply Next; reflexivity.
    + rewrite <- Resume,Len; cbn [site0 site_args]. exact Straight.
    + rewrite <- Resume,Len; cbn [site0 site_args]. exact Done.
    + rewrite <- Resume,Len; cbn [site0 site_args]. intros; apply Next; reflexivity.
Qed.
End Loaded.

Definition row := @row_with None false
  (JointInvariant.policy_by (extra:=extra) (JointFamilies.ptr arms) raw locate units relocate V providers root first evidence i D)
  (LinkedIR.E_link_roots extra L) (fun Bad => ltac:(discriminate Bad)) (fun _ _ _ _ _ _ h => h)
  (SendCut.ordinary_return (extra:=extra) raw V providers evidence Ordinary) (fun _ _ _ _ _ ask => ask) Gates DirectReturn.
End Image.
End PrivateRoots.
