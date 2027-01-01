(** A converted variadic function can call a fixed function in its own
    file. We check the bodies that these calls name so that each child
    can resume after an instruction or a library [[thunk]]. An unrelated
    function in the same file need not pass this check. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Semantics ExternalMachine.
From Nanofil Require Dominance.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64ProcedureLoop Amd64File
  Gimso SelectTerms SelectRuntime SelectCrossEdge FunctionImage ImageViews ImageExtended
  SelectDriver Located SelectFamilies SelectInv SelectRouting.
From Backend Require SelectInvoke BufferedCallRow ImageLocalBindings JointItems ConvertedChild.
From Backend Require ConvertedGetter DirectGetter ImageGet.
From Backend Require RemoteFree SelectRun BufferedBase ColdLinked ColdReply ColdRequest ColdChosen ColdCrossing
  Frozen ImageEnvironment JointPolicy ChosenCall LinkedIR OpenIR Amd64AuditCompiler.
From Backend Require RemoteCompiled RemoteExternal LiveReturn JointReceipt.
From Backend Require DirectManifest NextChoice BufferedOrigin PointerRuntime DirectGrants Ownership
  PointerPlan Joint JointFamilies JointInvariant Push SendCut FixedActivation PointerBinding SharedExit
  RemoteActual RemoteJoint RemoteVariadic MissEntry LibraryOffer RemoteDispatchMiss PortableCrossing
  RemoteWide RemoteThunk Regs Amd64Compiled BufferedInvoke PacketRoot DirectStack ConvertedInvoke.
Import ListNotations.

Section Image.
Context {extra : list Values.ptr} {count:nat} {arms : JointFamilies.tests count}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable library : id -> LibraryOffer.manifest.
Variable provide : id -> name -> bool.
Variable marks : id -> bool.
Variable start : id.
Variable first : function_call.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Let ptr := JointFamilies.ptr arms.
Let shared := SharedExit.at_label (extra:=extra) raw V providers.
Let entry := JointInvariant.entry (extra:=extra) raw locate units relocate V providers start first.
Let finish := JointInvariant.finish (extra:=extra) raw locate V providers first.
Let why := explains_extended_roots (extra:=extra) files locate units relocate V L start first.

Definition targets md (select : func -> bool) := flat_map (fun x => if select (fn x) then
  match BufferedInvoke.resolved md x with Some g => [fn_name g] | None => [] end
  else []) (items md).
Definition supported j x := variadic_func (fn x) || RemoteWide.child_with_stores x ||
  RemoteThunk.accepts raw locate units relocate V providers j library marks x ||
  (SelectInvoke.no_local_objects (fn x) && fam_call_for true (program (files j)) x &&
   BufferedCallRow.call_space (program (files j)) x && forallb (ImageLocalBindings.local_line (code (files j))) (emitted x)) ||
  ConvertedGetter.accepts (at_file V j) (rt (files j)) [[code (files j)]] (program (files j)) x ||
  RemoteFree.accepts raw locate relocate V providers j library x ||
  RemoteExternal.accepts raw locate units relocate V providers j library x.

(** The caller supplies any deeper targets. The check follows every
    resolved call out of the set, so an omitted target cannot shorten
    the proof. A cycle needs no special treatment. *)
Definition inside names f := variadic_func f || existsb (name_eqb (fn_name f)) names.
Definition closed md names x := match BufferedInvoke.resolved md x with
  | Some g => inside names g | None => true end.
Definition check_with j more := let md := program (files j) in let names := List.app (targets md variadic_func) more in
  forallb (fun x => negb (inside names (fn x)) || (closed md names x && supported j x)) (items md) ||
  forallb (supported j) (items md).

(** We index the resolved calls once. Every variadic body already
    starts a search, so only calls to fixed functions add work. *)
Definition edges md := flat_map (fun x => match BufferedInvoke.resolved md x with
  | Some g => if variadic_func g then [] else [(fn_name (fn x),fn_name g)]
  | None => [] end) (items md).
Definition outgoing (graph : nmap (list name)) n := match nm_find n graph with
  | Some ns => ns | None => [] end.
Fixpoint index_calls (es : list (name * name)) : nmap (list name) := match es with
  | [] => nm_empty
  | (n,k)::rest => let graph := index_calls rest in nm_add n (k::outgoing graph n) graph end.

(** Visiting a caller puts its callees on the work list. We mark
    the caller first so that a recursive call cannot expand it again. *)
Fixpoint visit graph fuel todo (seen : nmap unit) found := match fuel,todo with
  | S r,n::rest => if nm_mem n seen then visit graph r rest seen found else
      visit graph r (List.app (outgoing graph n) rest) (nm_add n tt seen) (n::found)
  | _,_ => found end.
Definition children md := match targets md variadic_func with
  | [] => []
  | roots => let es := edges md in
      visit (index_calls es) (List.length roots + List.length es) roots nm_empty [] end.
Definition check j := let md := program (files j) in let names := children md in
  forallb (fun x => negb (inside names (fn x)) || supported j x) (items md).

Lemma outgoing_cons n a b es : outgoing (index_calls ((a,b)::es)) n =
  if name_eqb n a then b::outgoing (index_calls es) n else outgoing (index_calls es) n.
Proof.
  cbn [index_calls]. unfold outgoing. rewrite nm_find_add. destruct (name_eqb n a) eqn:E;
    [apply Dominance.name_eqb_true in E; now subst|reflexivity].
Qed.

Lemma indexed es n k : In k (outgoing (index_calls es) n) <-> In (n,k) es.
Proof.
  induction es as [|[a b] es IH].
  - unfold outgoing. cbn [index_calls]. rewrite nm_find_empty. reflexivity.
  - rewrite outgoing_cons. destruct (name_eqb n a) eqn:E.
    + apply Dominance.name_eqb_true in E. subst a. cbn [In]. rewrite IH. intuition congruence.
    + apply Dominance.name_eqb_false in E. rewrite IH. cbn [In]. intuition congruence.
Qed.

(** Each call site pays for one addition to the work list. The
    remaining credit counts only edges whose caller has not run yet. *)
Definition credit (seen : nmap unit) (es : list (name * name)) :=
  List.length (filter (fun e => negb (nm_mem (fst e) seen)) es).
Lemma spend seen es n : nm_mem n seen = false ->
  credit seen es = (List.length (outgoing (index_calls es) n) + credit (nm_add n tt seen) es)%nat.
Proof.
  intro Fresh. induction es as [|[a b] es IH].
  - unfold outgoing. cbn [index_calls]. rewrite nm_find_empty. reflexivity.
  - rewrite outgoing_cons. unfold credit in *. cbn [filter fst]. rewrite nm_mem_add.
    destruct (name_eqb n a) eqn:E.
    + apply Dominance.name_eqb_true in E. subst a. rewrite Fresh, (proj2 (Dominance.name_eqb_true n n) eq_refl).
      cbn [negb orb List.length]. lia.
    + apply Dominance.name_eqb_false in E. rewrite (proj2 (Dominance.name_eqb_false a n) (not_eq_sym E)).
      cbn [orb]. destruct (negb (nm_mem a seen)); cbn [List.length]; lia.
Qed.

Definition follows es (ns : list name) := forall a b, In (a,b) es -> In a ns -> In b ns.

(** The search includes every pending name. Each caller it visits
    contributes every outgoing edge, and the search stays inside any
    closed set that contains the starting names. *)
Lemma visit_spec es fuel todo seen found allowed :
  (List.length todo + credit seen es <= fuel)%nat ->
  (forall n, nm_mem n seen = true <-> In n found) ->
  follows es allowed -> incl todo allowed -> incl found allowed ->
  let result := visit (index_calls es) fuel todo seen found in
  incl todo result /\ incl found result /\ incl result allowed /\
  forall a b, In (a,b) es -> In a result -> nm_mem a seen = false -> In b result.
Proof.
  revert todo seen found. induction fuel as [|r IH]; intros [|n rest] seen found Bound Mark Closed Pending Old;
    cbn [List.length] in Bound; try lia.
  1,2: cbn [visit]; split; [apply incl_nil_l|]; split; [apply incl_refl|]; split; [exact Old|];
    intros a b Edge A Fresh; apply Mark in A; congruence.
  cbn [visit]. assert (N : In n allowed) by (apply Pending; now left).
  assert (Tail : incl rest allowed) by (intros y Y; apply Pending; now right).
  destruct (nm_mem n seen) eqn:Seen.
  - destruct (IH rest seen found ltac:(lia) Mark Closed Tail Old) as (T & F & A & C).
    split; [apply incl_cons; [apply F; now apply Mark|exact T]|auto].
  - assert (Budget : (List.length (List.app (outgoing (index_calls es) n) rest) + credit (nm_add n tt seen) es <= r)%nat).
    { rewrite length_app. rewrite (spend seen es n Seen) in Bound. lia. }
    assert (Marked : forall a, nm_mem a (nm_add n tt seen) = true <-> In a (n::found)).
    { intro a. rewrite nm_mem_add,orb_true_iff,Dominance.name_eqb_true,Mark. cbn [In]. intuition congruence. }
    assert (Next : incl (List.app (outgoing (index_calls es) n) rest) allowed).
    { apply incl_app; [|exact Tail]. intros k K. apply (Closed n k); [now apply indexed|exact N]. }
    destruct (IH _ _ _ Budget Marked Closed Next (incl_cons N Old)) as (T & F & A & C).
    split.
    + apply incl_cons; [apply F; now left|]. intros y Y. apply T. apply in_or_app. now right.
    + split; [intros y Y; apply F; now right|]. split; [exact A|].
      intros a b Edge Member Fresh. destruct (name_eqb a n) eqn:E.
      * apply Dominance.name_eqb_true in E. subst a. apply T. apply in_or_app. left. now apply indexed.
      * apply (C a b Edge Member). now rewrite nm_mem_add,E,Fresh.
Qed.

Lemma discovery md allowed : follows (edges md) allowed -> incl (targets md variadic_func) allowed ->
  incl (targets md variadic_func) (children md) /\ follows (edges md) (children md) /\ incl (children md) allowed.
Proof.
  intros Closed Roots. unfold children. set (es := edges md) in *. set (todo := targets md variadic_func) in *.
  destruct todo as [|root rest].
  { split; [apply incl_nil_l|]. split; [intros a b Edge H; contradiction|apply incl_nil_l]. }
  set (todo := root::rest) in *.
  assert (Bound : (List.length todo + credit nm_empty es <= List.length todo + List.length es)%nat).
  { apply Nat.add_le_mono_l. apply filter_length_le. }
  assert (Empty : forall n, nm_mem n (@nm_empty unit) = false) by (intro n; unfold nm_mem; now rewrite nm_find_empty).
  destruct (visit_spec es _ todo _ [] allowed Bound ltac:(intro n; rewrite Empty; easy) Closed Roots (incl_nil_l _))
    as (T & _ & A & C). split; [exact T|]. split; [|exact A]. intros a b E H. exact (C a b E H (Empty a)).
Qed.

Lemma member names f : inside names f = true <-> variadic_func f = true \/ In (fn_name f) names.
Proof.
  unfold inside. rewrite orb_true_iff,existsb_exists. split.
  - intros [Var|(n & H & E)]; [now left|]. apply Dominance.name_eqb_true in E. subst n. now right.
  - intros [Var|H]; [now left|]. right. exists (fn_name f). split; [exact H|now apply Dominance.name_eqb_true].
Qed.

(** The scan cannot refuse a selected instruction because an edge
    leads beyond the names discovered in this file. *)
Theorem children_closed md x : let names := List.app (targets md variadic_func) (children md) in
  In x (items md) -> inside names (fn x) = true -> closed md names x = true.
Proof.
  intros names X Active. unfold closed. destruct (BufferedInvoke.resolved md x) as [g|] eqn:Call; [|reflexivity].
  apply member. destruct (variadic_func g) eqn:Fixed; [now left|]. right. apply in_or_app.
  apply member in Active as [Var|Named].
  - left. unfold targets. apply in_flat_map. exists x. split; [exact X|]. rewrite Var,Call. now left.
  - right. set (all := List.app (targets md variadic_func) (map snd (edges md))).
    assert (Closed : follows (edges md) all).
    { intros a b Edge _. apply in_or_app. right. exact (in_map snd _ _ Edge). }
    destruct (discovery md all Closed ltac:(apply incl_appl; apply incl_refl)) as (Roots & Next & _).
    apply (Next (fn_name (fn x))).
    + unfold edges. apply in_flat_map. exists x. split; [exact X|]. rewrite Call,Fixed. now left.
    + apply in_app_or in Named as [H|H]; [now apply Roots|exact H].
Qed.

(** Discovery already includes the first callees and closes every
    edge. The scan need only check the instructions in those bodies. *)
Theorem check_discovered j : check j = check_with j (children (program (files j))).
Proof.
  unfold check,check_with. set (md := program (files j)).
  set (names := List.app (targets md variadic_func) (children md)).
  assert (Same : forall f, inside names f = true <-> inside (children md) f = true).
  { set (all := List.app (targets md variadic_func) (map snd (edges md))).
    assert (Closed : follows (edges md) all).
    { intros a b Edge _. apply in_or_app. right. exact (in_map snd _ _ Edge). }
    destruct (discovery md all Closed ltac:(apply incl_appl; apply incl_refl)) as (Roots & _).
    intro f. rewrite !member. unfold names. rewrite in_app_iff. specialize (Roots (fn_name f)). tauto. }
  apply Bool.eq_true_iff_eq. rewrite orb_true_iff,!forallb_forall. split.
  - intros Rows. left. intros x X. destruct (inside names (fn x)) eqn:H; [|reflexivity].
    specialize (Rows x X). rewrite (proj1 (Same _) H) in Rows.
    exact (proj2 (andb_true_iff _ _) (conj (children_closed md x X H) Rows)).
  - intros [Rows|All] x X.
    + specialize (Rows x X). destruct (inside (children md) (fn x)) eqn:H; [|reflexivity].
      rewrite (proj2 (Same _) H) in Rows. exact (proj2 (proj1 (andb_true_iff _ _) Rows)).
    + rewrite (All x X). apply orb_true_r.
Qed.

(** Whenever a caller could supply a successful list, the automatic
    search also succeeds. It never adds an unrelated fixed body. *)
Theorem automatic j more : check_with j more = true -> check j = true.
Proof.
  rewrite check_discovered. unfold check_with. set (md := program (files j)).
  set (names := List.app (targets md variadic_func) more).
  intro Ok. apply orb_true_iff in Ok as [Ok|All]; apply orb_true_iff; [left|now right].
  assert (Rows : forall x, In x (items md) -> inside names (fn x) = true ->
    closed md names x = true /\ supported j x = true).
  { intros x X Active. pose proof (proj1 (forallb_forall _ _) Ok x X) as Test.
    cbn beta in Test. rewrite Active in Test. now apply andb_true_iff. }
  assert (Closed : follows (edges md) names).
  { intros a b Edge A. unfold edges in Edge. apply in_flat_map in Edge as (x & X & E).
    destruct (BufferedInvoke.resolved md x) as [g|] eqn:Call; [|contradiction].
    destruct (variadic_func g) eqn:Fixed; [contradiction|]. destruct E as [E|[]]. injection E as <- <-.
    pose proof (proj1 (Rows x X (proj2 (member _ _) (or_intror A)))) as Target.
    unfold closed in Target. rewrite Call,member,Fixed in Target. destruct Target as [Bad|H]; [discriminate|exact H]. }
  assert (Roots : incl (targets md variadic_func) names) by (apply incl_appl; apply incl_refl).
  destruct (discovery md names Closed Roots) as (_ & _ & Sub).
  apply forallb_forall. intros x X. cbn beta. destruct (inside _ _) eqn:Active; [|reflexivity].
  apply andb_true_iff. split; [exact (children_closed md x X Active)|].
  refine (proj2 (Rows x X _)). apply member. apply member in Active as [Var|H]; [now left|].
  right. apply in_app_or in H as [H|H]; [now apply Roots|now apply Sub].
Qed.

(** Checking every fixed body also suffices when the file is small. *)
Lemma all_bodies j : forallb (supported j) (items (program (files j))) = true -> check j = true.
Proof.
  intro All. rewrite check_discovered. unfold check_with. apply orb_true_iff. now right.
Qed.

Lemma covered md names c root f cs level :
  variadic_func (call_function c) = true ->
  (forall x, In x (items md) -> inside names (fn x) = true -> closed md names x = true) ->
  DirectStack.path md (ConvertedInvoke.edge md) c root f cs level -> inside names f = true.
Proof.
  intros Var Closed. revert f level. induction cs as [|[lf pd] cs IH]; intros f level Path.
  - destruct Path as [-> _]. unfold inside. now rewrite Var.
  - destruct Path as (pl & rc & top & _ & _ & _ & [_ (y & Y & Caller & Target)] & _ & Tail).
    specialize (Closed y Y). rewrite Caller in Closed. specialize (Closed (IH _ _ Tail)).
    unfold closed in Closed. now rewrite Target in Closed.
Qed.

Hypothesis Named : SendCut.named (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks start first.
Hypothesis Local : PointerPlan.named_only (JointFamilies.local arms).
Variable read : Z -> option Z.
Hypothesis Initial : FixedActivation.admission (at_file V start) (files start) first.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Let inv := RemoteJoint.inv (extra:=extra) ptr raw locate units relocate V providers start first Linked Services shared.
Hypothesis Body : forall rest i D c how p, PointerBinding.valid c how -> entry i D c how -> finish rest i D c how ->
  label_pc (code (files i)) (call_label c) = Some p ->
  RemoteJoint.body (extra:=extra) ptr raw locate units relocate V providers start first Linked Services shared rest i D c how p (call_machine c).
Hypothesis Grants : DirectGrants.guarded_grants files V first locate relocate.
Hypothesis Supply : Joint.Supply_roots (extra:=extra) raw units V providers locate relocate library provide marks start first.

(** A library owes a reply only when the linker routes an instruction
    from the converted caller's file to the library's thunk. *)
Definition replies {loader} := forall i D c ys incoming K flags words ctx,
  let how := BufferedOrigin.packet ys (call_arguments c) in
  JointInvariant.entry_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first i D c how ->
  MissEntry.entry (active_world V i D) (program (files i)) c K flags incoming ys words ctx ->
  forall x, In x (items (program (files i))) ->
  Joint.choose_route raw units V providers locate relocate library marks i x = Joint.thunk ->
  ColdReply.reply (extra:=extra) raw locate units relocate V providers library marks i D c how Joint.thunk x.

Section Loaded.
Context {loader : option ColdRequest.snapshot}.
Variable plain : id -> name -> bool.
Hypothesis Facts : SendCut.named_with (loader:=loader) (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks start first.
Hypothesis Available : Joint.Supply_with (loader:=loader) (extra:=extra) raw units V providers locate relocate library plain marks start first.
Variable E : OpenIR.effect.
Hypothesis Erase : LinkedIR.includes E (LinkedIR.E_link_roots extra L).
Hypothesis Leaf : LinkedIR.includes (ColdLinked.framed extra L) E.
Hypothesis Reply : E = LinkedIR.E_link_roots extra L \/ replies (loader:=loader).
Variable evidence : @SendCut.evidence count.
Hypothesis Returns : SendCut.ordinary_by raw V providers E evidence.
Variable chosen : bool.
Hypothesis Framed : chosen = true -> E = ColdLinked.framed extra L.
Variable policy : forall i, footprint -> JointPolicy.policy raw locate relocate V providers i.
Let route i D how := JointPolicy.mode (private:=extra) raw locate units relocate V providers i D how (policy i D) Linked (Services i).
Hypothesis Promote : forall i D how origin pc line u accept,
  JointPolicy.request (private:=extra) raw locate units relocate V providers i D how
    (ChosenCall.policy_with (extra:=extra) (loader:=loader) chosen ptr raw locate units relocate V providers start first evidence i D) origin pc line u accept ->
  SelectRun.request (policy_of (route i D how)) origin pc line u accept.
Hypothesis Receipt : JointReceipt.report_with (loader:=loader) (extra:=extra) raw locate units relocate V providers start first E.

(** The item at the current program counter belongs to the active
    function. The direct call put a fixed function in that frame, so
    the scan cannot have skipped its instructions. *)
Theorem nested_by j more os d child site ys K ro words rc :
  check_with j more = true -> Amd64Compiled.force_pieces (Regs.module_code_allocated (program (files j))) = Some os ->
  JointInvariant.entry_with (loader:=loader) (extra:=extra) raw locate units relocate V providers start first j d child (BufferedOrigin.packet ys (call_arguments child)) ->
  MissEntry.entry (active_world V j d) (program (files j)) child K ro site ys words rc ->
  let A := files j in forall (a : addresses (rt A) (Amd64AuditCompiler.output_lines os)) (m : routing a),
    A = File (program A) (Amd64AuditCompiler.output_lines os) (rt A) a (env A) (table A) ->
    policy_of m = policy_of (route j d (BufferedOrigin.packet ys (call_arguments child))) ->
    returns_outside a child /\ BufferedBase.support (active_world V j d) (program A) os a m child ->
    RemoteWide.remaining_with_stores E (active_world V j d) (program A) os a m (env A) child ys site.
Proof.
  intros Check Built Entry Miss A a m Listing Policy Support.
  pose proof Facts as (Good & _ & _ & Targets & _ & _ & All & [Pass _] & _).
  pose proof (proj1 (proj1 (andb_true_iff _ _) (proj1 (forallb_forall _ _) All j (Ownership.full _ j)))) as Inventory.
  pose proof (SendCut.named_image_with raw V providers _ _ _ _ _ _ _ _ Facts) as Image.
  refine (RemoteThunk.remaining_with (extra:=extra) (arms:=arms) raw locate units relocate V providers j d child ys site library start first
    Linked Services plain marks Inventory (policy j d) E Erase Leaf _ Image Available
    K ro words rc os a m Entry Miss Built Listing Policy _).
  { intros x X Way. destruct Reply as [Old|Fresh]; [now left|]. right. exact (Fresh j d child ys site K ro words rc Entry Miss x X Way). }
  intros x l p u Site Reach Cut Nested Other Thunk.
  pose proof Site as (X & Fn & _).
  pose proof Nested as (_ & Nonempty & _ & _ & _ & _ & _ & _ & _ & _ & base & Anchor & _ & Direct).
  destruct Anchor as (plan & addr & resume & _ & _ & _ & _ & Return & _).
  pose proof (proj1 (andb_true_iff _ _) (proj1 Return)) as [Var _].
  unfold ConvertedInvoke.direct in Direct. fold owner files in Direct.
  assert (Row : supported j x = true).
  { unfold check_with in Check. apply orb_true_iff in Check as [Check|Check].
    2: { exact (proj1 (forallb_forall _ _) Check x X). }
    set (md := program (files j)) in *. set (names := List.app (targets md variadic_func) more) in *.
    assert (Rows : forall y, In y (items md) -> inside names (fn y) = true ->
      closed md names y = true /\ supported j y = true).
    { intros y Y InSet. pose proof (proj1 (forallb_forall _ _) Check y Y) as Hit.
      cbv beta in Hit. rewrite InSet in Hit. now apply andb_true_iff. }
    pose proof (covered md names child base _ _ _ Var (fun y Y Yes => proj1 (Rows y Y Yes)) Direct) as Hit.
    rewrite Fn in Hit. exact (proj2 (Rows x X Hit)). }
  destruct (lc_callers l) as [|[lf pd] cs] in Nonempty,Direct; [contradiction|].
  destruct Direct as (pl & ctx & top & _ & _ & Fixed & _). rewrite Fn in Fixed.
  unfold supported in Row. rewrite Fixed,Other,Thunk in Row. cbn [orb] in Row.
  destruct (Good j) as (Valid & [Plain Reads] & (os' & Build & Code & Unique) & Env).
  fold owner files in Build,Code,Unique. rewrite Built in Build. injection Build as <-. rewrite Code in Unique.
  pose proof Entry as (_ & _ & _ & Honest & _).
  apply orb_true_iff in Row as [Row|Cross].
  2: { exact (RemoteCompiled.row_with (extra:=extra) (arms:=arms) raw locate units relocate V providers j d child ys site
         library start first evidence Linked Services provide marks
         (fun k _ _ _ _ _ => proj1 (forallb_forall _ _) All k (Ownership.full _ k))
         (fun k b a l s xs o t => LiveReturn.pop (extra:=extra) raw V providers k b a l s xs o t Targets)
         E Erase Returns chosen Framed (policy j d) (Promote j d _) Facts Receipt
         K ro words rc Entry Initial Miss os a m Built Listing Policy x l p u Site Nested Cross). }
  apply orb_true_iff in Row as [Row|Free].
  2: { exact (RemoteFree.row_with (extra:=extra) raw locate units relocate V providers j d child ys site library start first
         Linked marks plain E Image Available K ro words rc
         Entry Miss os a m Built Listing (f_equal SelectRun.leaves Policy) x l p u Site Nested Free). }
  apply orb_true_iff in Row as [Row|Get].
  2: { refine (ConvertedGetter.row _ _ _ a _ m child ys site K ro words rc Honest Env
         (conj Valid (conj Plain (conj Reads (environment_base _ _ _ Env)))) Built Unique Miss Support _
         x l p u Site Reach Cut Nested _).
       - intros n dst t Visible Label Bound. unfold stays. rewrite Policy. rewrite <- Code in Visible,Label,Bound.
         exact (ImageGet.here files locate units relocate j n dst false t Visible Linked Label Bound).
       - unfold ConvertedGetter.accepts,DirectGetter.accepts in Get. cbn [Amd64AuditCompiler.output_lines List.concat List.app] in Get.
         rewrite app_nil_r,Code in Get. exact Get. }
  rewrite !andb_true_iff in Row. destruct Row as [[[Empty Call] Width] Lines]. rewrite Code in Lines.
  pose proof (proj2 (JointItems.rows raw units V providers locate relocate library provide marks
    (JointFamilies.dyn arms) (JointFamilies.local arms) Pass j os Built)) as AllRows.
  pose proof (RemoteDispatchMiss.entries raw locate units relocate V providers library provide marks _ j os AllRows) as Entries.
  apply ConvertedChild.local_call.
  refine (ConvertedInvoke.push _ _ _ _ a _ child ys m x site K ro words rc l p u Honest Built Unique
    (conj Valid (conj Plain (conj Reads (environment_base _ _ _ Env)))) Miss _ Call Width Site _ (or_intror (conj Nested _))).
  - intros idx f plan0 ctx0 act Hit Kind Static. pose proof (proj1 (forallb_forall _ _) Entries _ Hit) as Ok.
    destruct Kind as [->| ->]; cbn [RemoteWide.entry fam_entry action fn lowered context] in Ok; now rewrite Static in Ok.
  - intros line InLine. apply (RemoteWide.image files locate units relocate j _ a m Linked Code ltac:(rewrite Policy; reflexivity)).
    exact (proj1 (forallb_forall _ _) Lines _ InLine).
  - rewrite Fn. unfold SelectInvoke.no_local_objects in Empty. destruct (local_objects (fn x)); [reflexivity|discriminate].
Qed.
End Loaded.

Theorem nested_with j more os d child site ys K ro words rc :
  check_with j more = true -> Amd64Compiled.force_pieces (Regs.module_code_allocated (program (files j))) = Some os ->
  entry j d child (BufferedOrigin.packet ys (call_arguments child)) ->
  MissEntry.entry (active_world V j d) (program (files j)) child K ro site ys words rc ->
  RemoteDispatchMiss.nested (extra:=extra) raw locate units relocate V providers start first arms Linked Services j d child ys site os.
Proof.
  pose (actual := RemoteActual.actual (extra:=extra) raw locate relocate V providers shared).
  exact (@nested_by None provide Named Supply _ (fun _ _ _ _ _ _ h => h) (ColdLinked.linked extra L) (or_introl eq_refl)
    actual (fun _ _ _ _ _ _ H => H eq_refl) false (fun Bad => ltac:(discriminate Bad))
    (JointInvariant.policy_by (extra:=extra) ptr raw locate units relocate V providers start first actual)
    (fun _ _ _ _ _ _ _ _ ask => ask) (JointReceipt.direct (extra:=extra) raw locate units relocate V providers start first)
    j more os d child site ys K ro words rc).
Qed.

(** The loader keeps the same snapshot across the call and its return.
    The choice of a compiled target retains the original packet path. *)
Theorem framed (T : ImageEnvironment.table) (data : list Frozen.object) (hs : list Frozen.handle)
    (storage : Frozen.store) (frames : list Frozen.frame) (gs : list Frozen.global) plain :
  let loader := Some (ColdRequest.Snapshot T data hs storage frames gs) in
  let actual := ColdCrossing.actual (extra:=extra) raw locate relocate V providers in
  let policy i D := ColdChosen.policy (extra:=extra) raw locate units relocate V providers start first T data hs storage frames gs i D ptr actual in
  SendCut.named_with (loader:=loader) (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks start first ->
  Joint.Supply_with (loader:=loader) (extra:=extra) raw units V providers locate relocate library plain marks start first ->
  replies (loader:=loader) -> forall j, (exists more, check_with j more = true) ->
  forall os d child call ys K ro words rc, let A := files j in let how := BufferedOrigin.packet ys (call_arguments child) in
    Amd64Compiled.force_pieces (Regs.module_code_allocated (program A)) = Some os ->
    JointInvariant.entry_with (loader:=loader) (extra:=extra) raw locate units relocate V providers start first j d child how ->
    MissEntry.entry (active_world V j d) (program A) child K ro call ys words rc ->
    forall (a : addresses (rt A) (Amd64AuditCompiler.output_lines os)) (m : routing a),
      A = File (program A) (Amd64AuditCompiler.output_lines os) (rt A) a (env A) (table A) ->
      policy_of m = policy_of (JointPolicy.mode (private:=extra) raw locate units relocate V providers j d how (policy j d) Linked (Services j)) ->
      returns_outside a child /\ BufferedBase.support (active_world V j d) (program A) os a m child ->
      RemoteWide.remaining_with_stores (ColdLinked.framed extra L) (active_world V j d) (program A) os a m (env A) child ys call.
Proof.
  intros loader actual policy Facts Available Reply j [more Check] os d child call ys K ro words rc.
  exact (@nested_by loader plain Facts Available _ (ColdLinked.linked extra L) (fun _ _ _ _ _ _ h => h) (or_intror Reply)
    actual (fun _ _ _ _ _ _ H => H eq_refl) true (fun _ => eq_refl) policy
    (fun i D => ColdChosen.previous (extra:=extra) raw locate units relocate V providers start first T data hs storage frames gs i D ptr actual)
    (JointReceipt.framed_with (extra:=extra) raw locate units relocate V providers start first) j more os d child call ys K ro words rc Check).
Qed.

Theorem nested j os d child site ys K ro words rc :
  check j = true -> Amd64Compiled.force_pieces (Regs.module_code_allocated (program (files j))) = Some os ->
  entry j d child (BufferedOrigin.packet ys (call_arguments child)) ->
  MissEntry.entry (active_world V j d) (program (files j)) child K ro site ys words rc ->
  RemoteDispatchMiss.nested (extra:=extra) raw locate units relocate V providers start first arms Linked Services j d child ys site os.
Proof. rewrite check_discovered. exact (nested_with j (children (program (files j))) os d child site ys K ro words rc). Qed.

(** The loader checks the crossing and the destination file checks
    its fixed bodies. Neither check needs to predict which instruction
    the child will reach. *)
Theorem scanned more log rest i p u j q v D c how :
  check_with j more = true -> PortableCrossing.loader raw locate units relocate V providers library read ptr = true ->
  (forall k, RemoteVariadic.stable V read k) ->
  PointerRuntime.reached (extra:=extra) raw locate units relocate V providers start first ->
  Push.crossing files locate relocate start first (BufferedOrigin.lender first) log i p u j q v ->
  why log rest i i D c how -> inv rest i i D c how p u ->
  Push.missed (extra:=extra) files locate relocate V L first inv i p u j q v rest D c how.
Proof.
  intros Check Load Stable Runtime Cross Why Inv.
  refine (PortableCrossing.scanned (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks start first
    Named Local read Initial Linked Services Body Grants Supply log rest i p u j q v D c how Load Stable Runtime Cross Why Inv _).
  intros os Built d child bound receive site ys K ro words rc _ -> Entry Miss.
  exact (nested_with j more os d child site ys K ro words rc Check Built Entry Miss).
Qed.
End Image.
