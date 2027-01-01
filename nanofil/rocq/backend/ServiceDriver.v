(** Before the first service request, a caller can run other instructions
    and call named functions. We follow the processor from the entry
    label and keep the caller's receipts alongside the image log. *)
From Stdlib Require Import List ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Amd64Compiled Amd64AuditCompiler Amd64Labels
  Located Gimso SelectTerms SelectDriver SelectInv SelectRouting SelectImportLane SelectCompare
  SelectRep SelectCrossEdge FunctionImage ImageViews ImageExtended.
From Backend Require SelectRun SelectRuntime SelectScope SelectFamilies SelectDynamicForm SelectWindows
  OpaqueSite OpaqueService OpaqueLoader ServiceBranch BufferedOrigin ImagePolicy
  JointFamilies JointInvariant SendCut DirectManifest NextChoice ServiceStraight ServiceImageAccess
  ServiceCallerCuts ServiceImageJoin ServiceRequest ServiceOrdinary FastRow Dispatch ReturnCut
  Joint PacketChoice ImageRedirect ImageHistory Spine StackWindow UniqueCheck JointPolicy LibraryOffer.
Import ListNotations.
Local Open Scope Z_scope.

Section Driver.
Context {count : nat} {extra : list Values.ptr} {arms : JointFamilies.tests count}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> String.string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable root : id.
Variable first : function_call.
Variable evidence : @SendCut.evidence count.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Let why := explains_extended_roots (extra:=extra) files locate units relocate V L root first.
Let full := StackWindow.full (BufferedOrigin.lender first).
Let run := FunctionImage.reaches files locate relocate.
Let step := FunctionImage.step files locate relocate.

(** The child can make further calls. Its steps determine the log at
    the return instruction. The stack proof must still account for the
    suspended caller there and accept the machine that actually returned. *)
Definition receipts pushed later j i pc u v t := full u /\ full v /\ full t /\
  forall frames caller d child how, why pushed frames j caller d child how ->
    why later frames j caller d child how /\ Spine.matched evidence frames j caller d child how i pc t.

(** Only the outer invocation needs the caller's instruction checks.
    A nested run records the same machine steps without imposing the
    caller's choice of instruction families on the child. *)
Section Trace.
Variable tick : id -> nat -> havoc -> line -> machine -> option (@FunctionImage.action count * machine).
Variable check : list (@event count) -> list (@event count) -> id -> id -> nat -> machine -> machine -> machine -> Prop.
Variable lines : id -> list line.
Inductive path : (nat -> Prop) -> bool -> id -> list (@event count) -> nat -> machine -> list (@event count) -> nat -> machine -> Prop :=
| here test outer i log p u : path test outer i log p u log p u
| label (test : nat -> Prop) outer i log p u name endlog r z : test p ->
    nth_error (lines i) p = Some (Label (LSym name)) ->
    path test outer i log (S p) u endlog r z -> path test outer i log p u endlog r z
| move (test : nat -> Prop) outer i log p u op suf args h q v endlog r z : test p ->
    nth_error (lines i) p = Some (Ins op suf args) ->
    tick i p h (Ins op suf args) u = Some (next i q None,v) ->
    path test outer i log q v endlog r z -> path test outer i log p u endlog r z
| call (test : nat -> Prop) outer i log p u op suf args h j q v later b y op' suf' args' h' t endlog r z : test p ->
    nth_error (lines i) p = Some (Ins op suf args) ->
    tick i p h (Ins op suf args) u = Some (next j q (Some (into i p u j q)),v) ->
    path (fun _ => True) false j (into i p u j q :: log) q v later b y ->
    nth_error (lines j) b = Some (Ins op' suf' args') ->
    tick j b h' (Ins op' suf' args') y = Some (next i (S p) (Some (back j i (S p) t)),t) ->
    (outer = true -> check (into i p u j q :: log) later j i (S p) u v t) ->
    path test outer i (back j i (S p) t :: later) (S p) t endlog r z -> path test outer i log p u endlog r z.
End Trace.
Local Abbreviation walk := (path step receipts (fun i => code (files i))).

(** The root keeps the exact log. Replaying the same instructions from
    a different invocation preserves its depth but may start with a
    different log. Neither conclusion implies the other. *)
Lemma history test outer i log p u later r z : walk test outer i log p u later r z ->
  (run root first log i p u -> run root first later i r z) /\
  ImageHistory.replay files locate relocate i p u i r z.
Proof.
  intro Path. induction Path as [test outer i log p u|test outer i log p u name endlog r z _ At _ [Exact Replay]|
    test outer i log p u op suf args h q v endlog r z _ At Go _ [Exact Replay]|
    test outer i log p u op suf args h j q v later b y op' suf' args' h' t endlog r z _ At Push _ [Child Inside] Line Pop _ _ [Exact Replay]].
  - split; [auto|intros s c l n Run Depth; now exists l].
  - split; [intro Run; apply Exact; eapply skip; eassumption|].
    intros s c l n Run Depth. eapply Replay; [eapply skip; eassumption|exact Depth].
  - split; [intro Run; apply Exact; exact (execute files locate relocate root first log i p u op suf args h i q None v Run At Go)|].
    intros s c l n Run Depth. exact (Replay s c l n (execute files locate relocate s c l i p u op suf args h i q None v Run At Go) Depth).
  - split.
    + intro Run. apply Exact. eapply execute with (change:=Some (back j i (S p) t)); [apply Child|exact Line|exact Pop].
      eapply execute with (change:=Some (into i p u j q)); eassumption.
    + intros s c l n Run Depth. destruct (Inside s c (into i p u j q::l) (S n)
        (execute files locate relocate s c l i p u op suf args h j q (Some (into i p u j q)) v Run At Push)
        (deeper l n i p u j q Depth)) as (more & End & Size).
      apply (Replay s c (back j i (S p) t::more) n); [|now apply shallower].
      eapply execute with (change:=Some (back j i (S p) t)); eassumption.
Qed.

Variable library : id -> LibraryOffer.manifest.
Variable provide : id -> name -> bool.
Variable marks : id -> bool.
Variable linked : image_linked files locate units relocate.
Variable runtime : direct_services files locate V.
Hypothesis Named : SendCut.named (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks root first.
Hypothesis Exit : SendCut.ordinary (extra:=extra) raw V providers evidence.
Hypothesis Return : JointFamilies.DReturn (extra:=extra) raw locate units relocate V providers root first.
Hypothesis Pop : JointFamilies.Pop (extra:=extra) raw V providers.
Variable i : id.
Variable D : SelectRuntime.footprint.
Variable c : function_call.
Let A := files i.
Let w := active_world V i D.
Let md := program A.
Let ge := env A.
Let ordinary := BufferedOrigin.ordinary.
Let prefix := ImagePolicy.prefix files locate relocate i c.
Let arms_at := JointInvariant.policy_by (extra:=extra) (JointFamilies.ptr arms) raw locate units relocate V providers root first evidence i D.
Let policy := JointPolicy.pol (private:=extra) raw locate units relocate V providers i D ordinary arms_at.
Hypothesis Direct : JointFamilies.DirectRow (extra:=extra) raw locate units relocate V providers root first i D c ordinary.
Hypothesis Entry : JointInvariant.entry (extra:=extra) raw locate units relocate V providers root first i D c ordinary.
Context (os : list (list (list line))) (a : addresses (rt A) (output_lines os)) (route : routing a).
Hypothesis Built : force_pieces (module_code_allocated md) = Some os.
Hypothesis Listing : A = File md (output_lines os) (rt A) a ge (table A).
Hypothesis Policy : policy_of route = policy.
Lemma listing_facts : unique_labels (output_lines os) = true /\ program_ok md ge /\ returns_outside a c.
Proof.
  destruct (proj1 Named i) as (Valid & [Plain Reads] & (_ & _ & _ & Unique) & Env).
  pose proof Entry as (_ & _ & _ & _ & Outside & _).
  change (unique_labels (code A) = true) in Unique. rewrite Listing in Unique.
  change (returns_outside (addr A) c) in Outside. rewrite Listing in Outside.
  exact (conj Unique (conj (conj Valid (conj Plain (conj Reads (environment_base _ _ _ Env)))) Outside)).
Qed.

Let state := ServiceCallerCuts.cut extra L w md os a ge route [].
Let point k l p u := (cuts os md p = true /\ ServiceOrdinary.active extra L md ge w os a route k l p u) /\
  SelectRouting.reaches route k p u.
Let tree := SelectRun.tree a (LinkedIR.E_link_roots extra L) policy FileCall.owned
  (ReturnCut.result (extra:=extra) L w ge) ge (layout_of md) c (cuts os md) point.
Definition pending p u := exists l, tree (cuts os md p) l p u.

(** An item that emits no code can share the next item's address.
    We check the item that remains after the caller has copied those
    results. Only the named arm needs a fast object. *)
Definition covered p := forall x l, site os md x l p -> SelectFamilies.fam_silent x = false ->
  Dispatch.handles md x = true \/ (Joint.outside md x = true /\ resumes os md x = [] /\
    PacketChoice.route raw locate units relocate V providers library i x = true /\
    exists n sig d args j pair, ImageRedirect.request x = Some (n,sig,d,args) /\ owner n = Some j /\
      SelectRuntime.fast_object (shared_world V) n = Some pair).

Lemma restart p u : covered p -> pending p u -> exists l, tree false l p u.
Proof.
  intros Check [l Tree]. destruct (cuts os md p) eqn:Cut; [|now exists l].
  inversion Tree as [r pc v End| | |]; subst. destruct End as [[_ [State (x & Site & Active)]] Reach].
  pose proof Entry as (_ & _ & _ & Honest & _).
  pose proof Named as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Free).
  exists l. unfold tree. rewrite <- Policy. apply as_tree.
  apply (ServiceOrdinary.next_cut extra L md ge (Free i) w os a route c l p u Built Honest Reach).
  destruct (Check x l Site Active) as [Plain|(Passed & NoneLeft & Test & Object)].
  - exact (ServiceOrdinary.row extra L md ge (Free i) w os a route x c l p u Built (proj1 listing_facts) Honest Plain Site Cut Reach State).
  - pose proof (proj2 State) as [Ready _ _ _ _ _ _ _ _ _ _].
    exact (FastRow.paid (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks root first
      linked runtime Named evidence Exit Return Pop i D c Direct Entry Ready os a route Built Listing Policy x l p u
      Passed NoneLeft Test Object Site Cut Reach State).
Qed.

Variable rest : list (@suspended count * BufferedOrigin.binding).
Definition on_path log p u := run root first log i p u /\ why log rest i i D c ordinary /\ prefix p u /\ pending p u.

Lemma inside log p u op suf args h q v : on_path log p u -> covered p ->
  nth_error (code A) p = Some (Ins op suf args) -> step i p h (Ins op suf args) u = Some (next i q None,v) ->
  on_path log q v.
Proof.
  intros (Past & Why & Prefix & Before) Check At Go.
  pose proof (ServiceImageAccess.extend raw locate relocate V providers i c p u op suf args h q v Prefix At Go) as After.
  split; [exact (execute files locate relocate root first log i p u op suf args h i q None v Past At Go)|].
  split; [exact Why|]. split; [exact After|]. destruct (restart p u Check Before) as [l Tree].
  assert (Lines : code A = output_lines os) by now rewrite Listing.
  rewrite Lines in At. inversion Tree as [| |l0 p0 u0 o s xs x Line _ Stay Next _ _|
    l0 p0 u0 o s xs accept x Line _ _ Ask Resume]; subst; [congruence| |].
  - unfold x in *. rewrite At in Line. injection Line as <- <- <-.
    change (ImagePolicy.leaves files locate relocate i (Ins op suf args) u = false) in Stay.
    unfold ImagePolicy.leaves in Stay.
    destruct (ServiceImageAccess.silent raw locate relocate V providers i p h _ u q v Go) as [No Run].
    fold owner files in No, Run. rewrite No in Stay. unfold routed_line in Run.
    destruct (outside_call files locate relocate i (Ins op suf args)); [discriminate|].
    fold A in Run. rewrite Listing in Run. destruct (Next h q v I Run) as (m & _ & Tail). now exists m.
  - unfold x in *. rewrite At in Line. injection Line as <- <- <-.
    destruct (proj2 (ServiceImageAccess.transfer raw locate units relocate V providers i extra D arms_at linked c p _ u accept Ask)
      h q v Go) as [-> Answer]. destruct (Resume v Answer After) as (m & _ & Tail). now exists m.
Qed.

(** The request selects a child before we inspect the reply. When the
    processor returns, the stack must supply that child's evidence for
    this machine, including any changes the child made to memory. *)
Lemma resume log p u op suf args h j q v later t : on_path log p u -> covered p ->
  nth_error (code A) p = Some (Ins op suf args) ->
  step i p h (Ins op suf args) u = Some (next j q (Some (into i p u j q)),v) ->
  receipts (into i p u j q::log) later j i (S p) u v t ->
  run root first (back j i (S p) t::later) i (S p) t ->
  ImageHistory.replay files locate relocate i p u i (S p) t -> on_path (back j i (S p) t::later) (S p) t.
Proof.
  intros (Past & Why & Prefix & Before) Check At Push (Full & Entered & Returned & All) Now Replay.
  pose proof (proj1 (UniqueCheck.away files locate relocate i _ _ _ _ _ _ _ Push)) as Away.
  destruct (restart p u Check Before) as [l Tree].
  assert (Lines : code A = output_lines os) by now rewrite Listing.
  pose proof At as Here. rewrite Lines in Here.
  inversion Tree as [| |l0 p0 u0 o s xs x Line _ Stay _ _ _|
    l0 p0 u0 o s xs accept x Line _ _ Ask Resume]; subst; [congruence| |].
  - unfold x in *. rewrite Here in Line. injection Line as <- <- <-.
    change (ImagePolicy.leaves files locate relocate i (Ins op suf args) u = false) in Stay.
    unfold ImagePolicy.leaves in Stay. rewrite Away in Stay. discriminate.
  - unfold x in *. rewrite Here in Line. injection Line as <- <- <-.
    destruct Ask as [[[Bad _]|(dst & pc & Hit & _ & _ & Offer)]|(service & No & _)];
      [contradiction| |fold owner files in No; rewrite Away in No; discriminate].
    fold owner files in Hit. rewrite Away in Hit. injection Hit as <- <-.
    destruct (Offer log rest v (conj Past (conj Full (conj Entered (ex_intro _ op (ex_intro _ suf
      (ex_intro _ args (ex_intro _ h (conj At Push)))))))) At Why Entry Prefix)
      as (receive & who & d & child & how & Child & Answer).
    destruct (All _ _ _ _ _ Child) as (Last & frame & prev & tail & Eq & _ & _ & Accept & Actual).
    injection Eq as E H _. subst frame prev.
    split; [exact Now|]. split; [exact (resume_at files locate units relocate V L root first later rest
      (Suspend i (S p) D c receive) ordinary j who d child how t Last Accept)|].
    destruct Prefix as (old & Local & Depth). pose proof (Replay i c old O Local Depth) as After.
    split; [exact After|]. destruct (Resume t (Answer t Accept Actual Returned Replay) After) as (m & _ & Tail).
    now exists m.
Qed.

(** The entry and exit logs agree on how many calls are still outstanding.
    In particular, the initial caller has depth zero again after
    any number of completed calls. *)
Lemma balanced test outer k log p u later r z : walk test outer k log p u later r z ->
  forall n, depth log n -> depth later n.
Proof.
  intro Path. induction Path as [| | |test outer k log p u op suf args h j q v later b y op' suf' args' h' t
    endlog r z _ _ _ _ Inside _ _ _ _ After]; auto.
  intros n Depth. apply After, shallower, Inside, deeper, Depth.
Qed.

Lemma follow : forall log p u endlog r z, walk covered true i log p u endlog r z ->
  on_path log p u -> on_path endlog r z.
Proof.
  fix IH 7. intros log p u endlog r z Path Before.
  inversion Path as [|test outer k l pc m name last dst out Check At Tail|
    test outer k l pc m op suf args h q v last dst out Check At Go Tail|
    test outer k l pc m op suf args h j q v later b y op' suf' args' h' t last dst out Check At Push Body Line Back All Tail]; subst.
  - exact Before.
  - apply (IH _ _ _ _ _ _ Tail). destruct Before as (Past & Why & (local & Seen & Depth) & Pending).
    split; [eapply skip; eassumption|]. split; [exact Why|]. split.
    + exists local. split; [eapply skip; eassumption|exact Depth].
    + destruct (restart _ _ Check Pending) as [l Tree].
      change (nth_error (code A) p = Some (Label (LSym name))) in At. rewrite Listing in At. cbn [code] in At.
      inversion Tree as [|l0 m p0 u0 n Here _ End|a1 a2 a3 o s xs x Line|a1 a2 a3 o s xs accept x Line];
        subst; [now exists m|unfold x in Line; congruence|unfold x in Line; congruence].
  - apply (IH _ _ _ _ _ _ Tail). exact (inside _ _ _ _ _ _ h _ _ Before Check At Go).
  - apply (IH _ _ _ _ _ _ Tail).
    pose proof (call step receipts (fun k => code (files k)) covered true i log p u op suf args h j q v later b y
      op' suf' args' h' t _ _ _ Check At Push Body Line Back All
      (here step receipts (fun k => code (files k)) covered true i _ (S p) t)) as One.
    destruct (history _ _ _ _ _ _ _ _ _ One) as [Exact Replay].
    exact (resume _ _ _ _ _ _ h _ _ _ _ _ Before Check At Push (All eq_refl) (Exact (proj1 Before)) Replay).
Qed.

Variable s : func -> bool.
Variable enabled : bool.
Hypothesis Checks : SelectScope.all_on (SelectFamilies.family_with true enabled) md s = true.
Hypothesis Selected : s (call_function c) = true.
Hypothesis Ready : SelectRuntime.ready w md c.
Hypothesis Sites : services route w md c.

(** A caller can itself be a child. In that case we need the root's
    log at its entry label. The local prefix always starts empty. *)
Theorem at_cut log p later r z : label_pc (code A) (call_label c) = Some p ->
  run root first log i p (call_machine c) -> why log rest i i D c ordinary ->
  walk covered true i log p (call_machine c) later r z -> cuts os md r = true ->
  run root first later i r z /\ why later rest i i D c ordinary /\ prefix r z /\
  exists l x, state c l r z /\ site os md x l r /\ SelectFamilies.fam_silent x = false.
Proof.
  intros At Past Why Path Cut. pose proof At as Line. rewrite Listing in Line.
  destruct listing_facts as (Unique & Program & Outside).
  destruct (FastRow.seed extra L w md os a ge route s enabled c p Built Unique Checks Program Ready Selected (conj Outside Sites) Line)
    as (fr & st & x & _ & _ & Start & Site & State).
  pose proof Entry as (_ & _ & _ & Honest & _).
  pose proof Named as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Free).
  destruct (ServiceOrdinary.settle extra L md ge (Free i) w os a route c _ p (call_machine c) Built
    (SelectRuntime.linked_origins _ _ Honest) (conj (ex_intro _ x Site) State)) as (next & _ & Active).
  assert (Local : prefix p (call_machine c)) by (exists []; split; [now apply begin_at|constructor]).
  assert (Begin : pending p (call_machine c)).
  { exists next. rewrite Start. apply SelectRun.leaf. split; [now split|].
    unfold SelectRouting.reaches. rewrite Policy. exact Local. }
  destruct (follow _ _ _ _ _ _ Path (conj Past (conj Why (conj Local Begin)))) as (Run & Account & Prefix & l & Tree).
  split; [exact Run|]. split; [exact Account|]. split; [exact Prefix|].
  rewrite Cut in Tree. inversion Tree as [m pc v End| | |]; subst.
  destruct End as [[_ [Paid (y & AtY & Real)]] _]. exists l,y. auto.
Qed.

(** A caller may read the signature at the comparison and the entry
    address at the indirect call. We keep the instruction position in
    the account so neither permission applies at the other instruction. *)
Definition service later r u initial (expected : Z -> Z -> option String.string) :=
  exists l x, state c l r u /\ site os md x l r /\ SelectFamilies.fam_silent x = false /\
  forall st locals lab body jump m fuel ord eb off op idx dst p sig argv size cells need results lower n,
    l = cursor (fn x) st locals [] lab body jump m fuel -> r = start os x ->
    SelectWindows.real_head body -> SelectDriver.action x = Instruction ord eb off op ->
    SelectDynamicForm.decode op = Some (idx,dst,p,sig,argv,size,cells,need,results) ->
    SelectFamilies.fam_dynamic_for true md x = true ->
    Term.lookup p (view (lo_place (layout_of md) (fn x)) st) = Some (WPtr (OpaqueService.pointer lower)) ->
    In lower (ge_opaque ge) -> read_at S64 (bytes initial) (lower + 16) <> sig ->
    ServiceStraight.check os md n x = true ->
    exists tmp tail xs key,
      let q := ServiceRequest.Ask lower tmp lab (binding_of (context x) dst) argv tail jump xs in
      expected lower 8 = Some key /\ body = Let tmp F CheckFunction [Tmp p] :: ServiceRequest.code q :: tail /\
      forall svc b, SelectImport.symbol_name b = key -> ServiceBranch.supplies extra svc L w md os a ge route lower b ->
      forall j v, ServiceImageAccess.suffix raw locate relocate V providers i j v r u ->
        run root first later i j v /\ recognised (code A) j /\ progress files locate relocate i j v /\
        ServiceImageJoin.dispatch_account raw V providers i extra svc w c os a route q b x eb idx p l r j v /\
        ServiceImageJoin.root_exit raw V providers i locate relocate extra svc D os a c q b j v.

(** At the first service guard we expose the actual store and item.
    The pointer test must hold in that store. The caller need not
    supply a second execution to justify its earlier calls. *)
Theorem first_service log pc later r u initial expected :
  label_pc (code A) (call_label c) = Some pc ->
  run root first log i pc (call_machine c) -> why log rest i i D c ordinary ->
  walk covered true i log pc (call_machine c) later r u -> cuts os md r = true ->
  OpaqueLoader.check files locate i initial expected (ge_opaque ge) = true -> OpaqueSite.runtime a w initial ->
  run root first later i r u /\ why later rest i i D c ordinary /\ (forall n, depth log n -> depth later n) /\
  service later r u initial expected.
Proof.
  intros At Past Why Path Cut Loader Runtime.
  destruct (at_cut _ _ _ _ _ At Past Why Path Cut) as (Run & Account & Prefix & l & x & Paid & Site & Active).
  split; [exact Run|]. split; [exact Account|]. split; [exact (balanced _ _ _ _ _ _ _ _ _ Path)|].
  exists l,x. split; [exact Paid|]. split; [exact Site|]. split; [exact Active|].
  intros st locals lab body jump m fuel ord eb off op idx dst p sig argv size cells need results lower n Eq Start.
  subst l r. exact (ServiceImageJoin.checked_root (arms:=arms) raw V providers i extra locate units relocate library provide
    marks root first evidence linked runtime D c initial expected os a route st locals lab body jump m fuel u x ord eb off
    op idx dst p sig argv size cells need results lower n later Named Entry Listing Loader Runtime Paid Policy Prefix Run Built Site).
Qed.
End Driver.
