(** The processor follows the return address in memory. The proof
    follows all the IR calls that could have put it there. We show
    that they agree on where to resume and that each caller accepts
    the result the processor actually delivered.

    When a caller passes arguments in a buffer, we still need to prove
    that the callee can read them and the caller can accept the result.
    [safe_on_packets] asks for separate proofs at fixed and variadic
    entries. [safe_on] handles files with only fixed entries. *)
From Stdlib Require Import List String ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Syntax Semantics ExternalMachine.
From Backend Require ImageViews.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRep SelectRuntime
  SelectImport SelectCrossEdge FunctionImage FileCuts ImageHistory ImagePoint ImageSelection.
From Backend Require ImagePolicy ImageRoutes ImagePush ImageEnter ImageArms LinkedIR LinkedRows.
Import ListNotations.

Section Image.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @ImageViews.views count.
Variable L : LinkedIR.links.
Variable start : id.
Variable first : function_call.
Section Scope.
Variable scope : id -> bool.
Let holds := scoped_point files locate units relocate V L first scope.
Let live := ImageHistory.stack files locate units relocate V L start first holds.

Lemma execution : closed_scope files locate units start scope ->
  (forall i, scope i = true -> built (files i)) -> LinkedRows.environments L -> placed files locate units relocate ->
  image_linked files locate units relocate -> direct_services_on files locate V scope -> image_links_on files locate units relocate V L scope ->
  entry files locate relocate (ImageViews.at_file V start) start first -> locate (SelectReturn.caller_pc (call_machine first)) = None ->
  (forall i D c, scope i = true -> entry files locate relocate (ImageViews.active_world V i D) i c ->
    ImageEnter.called files locate units relocate V L start first i D c -> exists inv, cuts files locate units relocate V L i D c inv) ->
  forall log i p u, reaches files locate relocate start first log i p u -> live log i p u.
Proof.
  intros Closed Good Envs Place Linked Services Links Entry Outside Select log i p u Run.
  induction Run as [p Label|log i p u name Run IH Label|log i p u op suf args h j q change v Run IH At Step].
  - constructor.
    + do 4 eexists. apply initial.
    + intros rest caller D c Why. inversion Why; subst rest caller D c.
      apply (ImageEnter.begin files locate units relocate V L start first scope Select); [exact (proj1 Closed)| | | |exact Label].
      * exact Entry.
      * exists [],[],p. split; [now apply begin_at|]. split; [exact Label|apply initial].
      * intros x t o m -> _. rewrite Outside. now split.
    + intros later j q v Same All Return. destruct (All _ _ _ _ (initial _ _ _ _ _ _ _)) as (frame & tail & Eq & _). discriminate.
  - assert (Replay : replay files locate relocate i p u i (S p) u).
    { intros s a history n Reach Depth. exists history. split; [eapply skip; eassumption|exact Depth]. }
    eapply advance; [exact IH|exact Replay|]. inversion IH as [???? _ Cover _]; subst.
    intros rest caller D c Why. split; [exact (proj1 (Cover _ _ _ _ Why))|]. eapply move; [exact (proj2 (Cover _ _ _ _ Why))|exact Replay|]. left. exists name. now split.
  - pose proof IH as Before. inversion IH as [???? Seen Cover Resume]; subst.
    destruct (event_of files locate relocate _ _ _ _ _ _ _ _ _ Step) as [[Eq Evt]|[Evt|Evt]]; subst change.
    1: subst j.
    + assert (Replay : replay files locate relocate i p u i q v).
      { intros s a history n Reach Depth. exists history. split; [|exact Depth].
        exact (execute files locate relocate s a history i p u op suf args h i q None v Reach At Step). }
      eapply advance; [exact Before|exact Replay|]. intros rest caller D c Why.
      split; [exact (proj1 (Cover _ _ _ _ Why))|]. eapply move; [exact (proj2 (Cover _ _ _ _ Why))|exact Replay|]. right. now exists op,suf,args,h.
    + eapply ImageHistory.enter; [exact Before|exact At|exact Step| |].
      * exact (ImagePush.chosen files locate units relocate V L start first scope Good Place Linked Links _ _ _ _ _ _ _ _ _ Cover At Step).
      * exact (ImageEnter.every files locate units relocate V L start first scope Good Place Linked Links Envs Closed Select
          _ _ _ _ _ _ _ _ _ Cover At Step
          (execute files locate relocate start first log i p u op suf args h j q (Some (into i p u j q)) v Run At Step)).
    + apply Resume; [unfold same; intros; reflexivity| |].
      * intros rest caller D c Why.
        destruct (observe _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj2 (Cover _ _ _ _ Why))) as (_ & _ & _ & Back & _).
        exact (Back _ _ _ _ _ _ _ At Step).
      * intros s a history n Reach Depth. exists (back i j q v :: history). split.
        -- exact (execute files locate relocate s a history i p u op suf args h j q (Some (back i j q v)) v Reach At Step).
        -- now apply shallower.
Qed.

(** The proof checks only functions that the program calls. For each
    one we need a proof that its instructions access memory safely and
    return correctly. These proofs must use the same destinations that
    the linker chose for calls between files. *)
Definition rows_on := closed_scope files locate units start scope ->
  forall (Linked : image_linked files locate units relocate) (Services : direct_services_on files locate V scope),
  (forall i, scope i = true -> built (files i)) -> (forall i, scope i = true -> needs_dynamic (program (files i)) = false) ->
  LinkedRows.environments L -> placed files locate units relocate -> external_free_on files locate units relocate scope ->
  value_links_on files locate V scope -> image_links_on files locate units relocate V L scope ->
  forall i D c (InScope : scope i = true), let A := files i in let w := ImageViews.active_world V i D in entry files locate relocate w i c ->
    ImageEnter.called files locate units relocate V L start first i D c ->
    supplied (LinkedIR.E_link L) w (program A) (env A) (rt A) c (addr A)
      (mode files locate units relocate V L i D Linked (Services i InScope)).

(** The selection driver normally supplies the fixed caller. A hand-certified
    sender can instead justify its instructions directly, as the packet
    example does for a call through a compiled adapter. *)
Definition fixed_rows_on := closed_scope files locate units start scope ->
  forall (Linked : image_linked files locate units relocate) (Services : direct_services_on files locate V scope),
  (forall i, scope i = true -> built (files i)) -> (forall i, scope i = true -> needs_dynamic (program (files i)) = false) ->
  LinkedRows.environments L -> placed files locate units relocate -> external_free_on files locate units relocate scope ->
  value_links_on files locate V scope -> image_links_on files locate units relocate V L scope ->
  forall i D c (InScope : scope i = true), let A := files i in let w := ImageViews.active_world V i D in entry files locate relocate w i c ->
    ImageEnter.called files locate units relocate V L start first i D c ->
    ready w (program A) c ->
    supplied (LinkedIR.E_link L) w (program A) (env A) (rt A) c (addr A)
      (mode files locate units relocate V L i D Linked (Services i InScope)) \/ exists inv, cuts files locate units relocate V L i D c inv.

(** In [PacketSafety.pair_safe], a caller passes nine pointers to a
    function in another file. That function makes no calls of its own
    to other files. It is the only variadic function for which we have
    proved this condition so far. *)
Definition packet_rows_on := closed_scope files locate units start scope ->
  image_linked files locate units relocate -> direct_services_on files locate V scope ->
  (forall i, scope i = true -> built (files i)) -> (forall i, scope i = true -> needs_dynamic (program (files i)) = false) ->
  LinkedRows.environments L -> placed files locate units relocate -> external_free_on files locate units relocate scope ->
  value_links_on files locate V scope -> image_links_on files locate units relocate V L scope ->
  forall i D c, scope i = true -> let w := ImageViews.active_world V i D in entry files locate relocate w i c ->
    ImageEnter.called files locate units relocate V L start first i D c ->
    PacketRoot.Generic.ready w (program (files i)) c -> exists inv, cuts files locate units relocate V L i D c inv.

Theorem safe_on_packets : fixed_rows_on -> packet_rows_on -> image_safety_on files locate units relocate V L start first scope.
Proof.
  intros Rows Packets Closed Good Static Envs Place Linked Free Data Services Links Entry Outside log i p u Run A.
  assert (Select : forall j D c, scope j = true -> entry files locate relocate (ImageViews.active_world V j D) j c ->
      ImageEnter.called files locate units relocate V L start first j D c ->
      exists inv, cuts files locate units relocate V L j D c inv).
  { intros j D c InScope Start Called. destruct (proj1 (proj2 Start)) as [Ready|Generic].
    2: { exact (Packets Closed Linked Services Good Static Envs Place Free Data Links j D c InScope Start Called Generic). }
    specialize (Rows Closed Linked Services Good Static Envs Place Free Data Links j D c InScope Start Called Ready).
    destruct Rows as [Rows|Done]; [|exact Done].
    destruct Start as (Honest & Either & External & Sites). pose proof (Good j InScope) as (Valid & _ & Built & Env).
    destruct (start_file _ _ _ _ _ _ _ _ _ Rows Valid Built Env Honest Ready External
      (ImagePolicy.sites files locate relocate (ImageViews.active_world V j D) j c Sites)) as (cut & state & Seed & Restart).
    exists (ImageArms.inv files locate units relocate V L j D c cut state). split.
    - apply ImageArms.direct; [exact Restart|exact (ImageRoutes.redirect files locate units relocate j Linked)].
    - split; [now apply ImageArms.thunk|]. split; [now apply ImageArms.getter|]. split.
      + apply ImageArms.inside; [exact Restart|exact Linked|exact (Good j InScope)|exact Ready|exact Seed].
      + now apply ImageArms.transfer. }
  pose proof (execution Closed Good Envs Place Linked Services Links Entry Outside Select _ _ _ _ Run) as Stack.
  inversion Stack as [???? Seen Cover _]; subst. pose proof Seen as (r & a & d & f & Why).
  destruct (observe _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj2 (Cover _ _ _ _ Why))) as (Rec & Prog & _).
  split; [exact Rec|]. split; [exact Prog|]. split; [exact Seen|]. intros rest caller D c Account.
  pose proof (proj2 (Cover _ _ _ _ Account)) as Point.
  destruct (observe _ _ _ _ _ _ _ _ _ _ _ _ _ _ Point) as (_ & _ & Outer & Back & ir & Reach & Safe).
  split; [exact Outer|]. split; [exact Back|]. now exists ir.
Qed.
Hypothesis FixedFiles : forall i, scope i = true -> fixed_file (files i).
Theorem safe_on : rows_on -> image_safety_on files locate units relocate V L start first scope.
Proof.
  intro Rows. apply safe_on_packets.
  - intros Closed Linked Services Good Static Envs Place Free Data Links j D c InScope A w Start Called _.
    left. exact (Rows Closed Linked Services Good Static Envs Place Free Data Links j D c InScope Start Called).
  - intros Closed Linked Services Good Static Envs Place Free Data Links j D c InScope w Start Called Generic.
    destruct (PacketRoot.Generic.initial_call _ _ _ Generic) as (In0 & Adapter & _).
    unfold PacketRoot.adapter in Adapter. rewrite (FixedFiles j InScope _ In0) in Adapter. discriminate.
Qed.
End Scope.

(** Taking every file includes every possible callee. The caller then
    needs no separate proof that the set is closed. *)
Definition rows := forall (Linked : image_linked files locate units relocate) (Services : direct_services files locate V),
  (forall i, built (files i)) -> (forall i, needs_dynamic (program (files i)) = false) ->
  LinkedRows.environments L -> placed files locate units relocate -> external_free files locate units relocate ->
  value_links files locate V -> image_links files locate units relocate V L ->
  forall i D c, let A := files i in let w := ImageViews.active_world V i D in entry files locate relocate w i c ->
    ImageEnter.called files locate units relocate V L start first i D c ->
    supplied (LinkedIR.E_link L) w (program A) (env A) (rt A) c (addr A)
      (mode files locate units relocate V L i D Linked (Services i)).

Theorem safe : (forall i, fixed_file (files i)) -> rows -> image_safety files locate units relocate V L start first.
Proof.
  intros All Rows Good Static Envs Place Linked Free Data Services Links.
  refine (safe_on (fun _ => true) (fun i _ => All i) _ _ (fun i _ => Good i) (fun i _ => Static i) Envs Place Linked
    (fun i _ => Free i) (fun i _ => Data i) (fun i _ => Services i) (fun i _ => Links i)).
  - intros _ Link Service Build Fixed Env Layout Release Values Calls i D c InScope.
    exact (Rows Link (fun j => Service j InScope) (fun j => Build j InScope) (fun j => Fixed j InScope)
      Env Layout (fun j => Release j InScope) (fun j => Values j InScope) (fun j => Calls j InScope) i D c).
  - repeat split; reflexivity.
Qed.
End Image.

(** An image whose files share one table still has the original
    entry and instruction obligations. Each file sees [base] with
    just the current registration substituted for the old one. *)
Section Shared.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable base : world.
Variable L : LinkedIR.links.
Variable start : id.
Variable first : function_call.
Let V := @ImageViews.constant count base.

Lemma services_at_shared i : services_at files locate V i = services_under files locate base i.
Proof. unfold services_at,V. now rewrite ImageViews.constant_file. Qed.

Lemma links_at_shared i : links_at files locate units relocate V L i =
  links_under files locate units relocate L (fun _ => base) i.
Proof. unfold links_at,V. destruct base. reflexivity. Qed.

Corollary safe_on_shared scope :
  (forall i, scope i = true -> fixed_file (files i)) ->
  (closed_scope files locate units start scope ->
   forall (Linked : image_linked files locate units relocate) (Services : direct_services_on files locate V scope),
   (forall i, scope i = true -> built (files i)) -> (forall i, scope i = true -> needs_dynamic (program (files i)) = false) ->
   LinkedRows.environments L -> placed files locate units relocate -> external_free_on files locate units relocate scope ->
   value_links_on files locate V scope -> image_links_on files locate units relocate V L scope ->
   forall i D c (InScope : scope i = true), let A := files i in let w := rebind base D in entry files locate relocate w i c ->
     ImageEnter.called files locate units relocate V L start first i D c ->
     supplied (LinkedIR.E_link L) w (program A) (env A) (rt A) c (addr A)
       (mode files locate units relocate V L i D Linked (Services i InScope))) ->
  closed_scope files locate units start scope ->
  (forall i, scope i = true -> built (files i)) -> (forall i, scope i = true -> needs_dynamic (program (files i)) = false) ->
  LinkedRows.environments L -> placed files locate units relocate -> image_linked files locate units relocate ->
  external_free_on files locate units relocate scope -> value_links_on files locate V scope ->
  direct_services_on files locate V scope -> image_links_on files locate units relocate V L scope ->
  entry files locate relocate base start first -> locate (SelectReturn.caller_pc (call_machine first)) = None ->
  safe_execution files locate units relocate V L start first.
Proof.
  intros Fixed Rows. pose proof (safe_on files locate units relocate V L start first scope Fixed Rows) as Safe.
  unfold image_safety_on,V in Safe. rewrite ImageViews.constant_file in Safe. exact Safe.
Qed.

Corollary safe_shared :
  (forall i, fixed_file (files i)) ->
  (forall (Linked : image_linked files locate units relocate) (Services : direct_services files locate V),
   (forall i, built (files i)) -> (forall i, needs_dynamic (program (files i)) = false) ->
   LinkedRows.environments L -> placed files locate units relocate -> external_free files locate units relocate ->
   value_links files locate V -> image_links files locate units relocate V L ->
   forall i D c, let A := files i in let w := rebind base D in entry files locate relocate w i c ->
     ImageEnter.called files locate units relocate V L start first i D c ->
     supplied (LinkedIR.E_link L) w (program A) (env A) (rt A) c (addr A)
       (mode files locate units relocate V L i D Linked (Services i))) ->
  (forall i, built (files i)) -> (forall i, needs_dynamic (program (files i)) = false) ->
  LinkedRows.environments L -> placed files locate units relocate -> image_linked files locate units relocate ->
  external_free files locate units relocate -> value_links files locate V -> direct_services files locate V ->
  image_links files locate units relocate V L -> entry files locate relocate base start first ->
  locate (SelectReturn.caller_pc (call_machine first)) = None -> safe_execution files locate units relocate V L start first.
Proof.
  intros Fixed Rows. pose proof (safe files locate units relocate V L start first Fixed Rows) as Safe.
  unfold image_safety,V in Safe. rewrite ImageViews.constant_file in Safe. exact Safe.
Qed.
End Shared.
