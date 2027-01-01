(** The cursor carries the exit selected when the function started.
    If the function suspends, its continuation keeps that exit while
    checking the child's own site and binding. *)
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File
  Gimso SelectTerms SelectRep SelectRuntime SelectCrossEdge FunctionImage ImageViews ImageExtended.
From Backend Require JointPolicy JointInvariant JointAudit DirectManifest NextChoice BufferEntry ColdRequest
  RemoteActual RemoteCell PushPlan Spine Push BufferedOrigin PacketRoot SelectReturn LinkedRows
  ConvertedDelivery LinkedIR StackWindow PacketDriver SharedExit PointerBinding.
Import ListNotations.
From Stdlib Require Import List String ZArith Relations.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require PointerRuntime ColdRequest.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File
  Amd64AuditCompiler Located Gimso SelectTerms SelectRep SelectRuntime SelectCrossEdge FunctionImage
  ImageViews ImageExtended SelectDriver SelectRouting SelectImport.
From Backend Require JointPolicy JointInvariant DirectManifest NextChoice BufferEntry RemoteActivation
  RemoteActual RemoteJoint ConvertedCut ConvertedPath ConvertedDelivery RootProvider ProviderCursor
  Push BufferedOrigin PacketRoot SelectReturn LinkedRows LinkedIR MissEntry GenericMiss Eligible
  FixedActivation DirectInventory Indirect SelectCrossMap Amd64StaticUsesLines SelectRun.
Import ListNotations.
From Backend Require ColdActual ColdReceipt ColdLinked RemoteCursor OpenLocated.
Section Image.
Context {extra : list Values.ptr} {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable start : id.
Variable first : function_call.
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Let L := NextChoice.links files (DirectManifest.owner providers).
Let E := ColdLinked.framed extra L.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Variable fallback : id -> footprint -> function_call -> FileCall.exit_contract.
Let actual := ColdActual.actual (extra:=extra) raw locate relocate V providers fallback.
Let origin := RemoteActual.origin (extra:=extra) raw locate relocate V providers.
Let init := JointInvariant.initial raw V providers.
Let finish := JointInvariant.finish_by locate first actual.
Let visit := JointInvariant.visit_by (extra:=extra) raw locate relocate V providers first actual.
Section Loaded.
Context {loader : option ColdRequest.snapshot}.
Variable route : forall i, footprint -> JointPolicy.policy raw locate relocate V providers i.
Let entry := JointInvariant.entry_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first.
Definition cursor exit i D c how := JointPolicy.cursor (private:=extra) raw locate units relocate V providers i D how
  (route i D) Linked (Services i) c (fun _ => BufferEntry.owned) (fun _ => exit) (init i c).
Definition body_with rest i D c how p u := entry i D c how /\ exists exit : FileCall.exit_contract,
  (PointerBinding.valid c how -> exit = fallback i D c) /\
  (forall x v o m, exit c (Returned x) v o m -> x = SelectReturn.caller_pc (call_machine c)) /\
  finish exit rest i D c how /\ cursor exit i D c how p u.
Definition inv_with := PushPlan.invariant raw locate relocate V providers first body_with visit.
Let reason c := Returned (SelectReturn.caller_pc (call_machine c)).
Let at_label := ColdActual.at_label (extra:=extra) raw V providers fallback.
Theorem finish_with rest frame prev j d child bound site v :
  LinkedRows.environments L -> entry (owner frame) (saved frame) (parent frame) prev ->
  entry j d child bound -> origin frame prev j d child bound site -> PacketRoot.adapter child = true ->
  (forall s, origin frame prev j d child bound s -> exists o m, at_label j d child bound s child (reason child) v o m) ->
  StackWindow.full (BufferedOrigin.lender first) v ->
  locate (SelectReturn.caller_pc (call_machine child)) = Some (owner frame,resume frame) /\
  Spine.matched actual ((frame,prev)::rest) j j d child bound (owner frame) (resume frame) v.
Proof.
  intros Envs Parent Child Here Adapter All Full.
  pose proof Here as (i & p & u & q & D & c & receive & cfg & F & ys & words & pl & rc & -> & -> & Ask & _ & _ & Ready & Reply).
  destruct (All site Here) as (o & m & Out). unfold at_label,ColdActual.at_label in Out. rewrite Adapter in Out.
  pose proof (ColdReceipt.leave_with (extra:=extra) raw locate units relocate V providers start first
    i p u j q D c prev d child site cfg F ys words rc receive v o m Envs Parent Child Ask Ready Reply Out Full) as [Paid _].
  split.
  - destruct Ask as (_ & _ & _ & _ & [Pc _] & xs & f & label & tag & thread & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
      _ & _ & _ & _ & _ & _ & _ & Cont & _ & _ & [Ret _] & _). now rewrite Ret,Cont.
  - exists (Suspend i (S p) D c receive),prev,rest. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|]. split; [exact Paid|]. intro. rewrite Adapter. split; [now exists site|exact All].
Qed.
(** One cursor suffices. Each other account reads its own result from
    the same cell after proving that it started with this packet. *)
Theorem converted_with rest frame prev j d c how site p v :
  let exit := ConvertedDelivery.returned E (active_world V j d) (env (files j)) site in
  LinkedRows.environments L -> entry (owner frame) (saved frame) (parent frame) prev ->
  entry j d c how -> origin frame prev j d c how site -> PacketRoot.adapter c = true ->
  cursor exit j d c how p v -> body_with ((frame,prev)::rest) j d c how p v.
Proof.
  intros exit Envs Parent Child Here Adapter Cursor. split; [exact Child|]. exists exit.
  split.
  { intro Valid. destruct Here as (i & p0 & u & q & D & b & receive & cfg & F & ys & words & pl & rc & _ & -> & _).
    specialize (Valid ltac:(unfold BufferedOrigin.fixed_buffer; now rewrite Adapter,Bool.andb_false_r)). discriminate. }
  split; [exact (RemoteCell.returning E _ _ site c)|]. split; [|exact Cursor].
  intros t (o & m & Out). rewrite (RemoteJoint.location (extra:=extra) raw locate relocate V providers _ _ _ _ _ _ _ Here). intro Full.
  refine (proj2 (finish_with
    rest frame prev j d c how site t Envs Parent Child Here Adapter _ Full)).
  intros s Other. exists o,m.
  destruct Here as (i & r & u & q & D & parent & recv & cfg & F & ys & wa & pl & rc & _ & -> & _ & _ & _ & (_ & (_ & _ & First & _) & _) & _).
  unfold at_label,ColdActual.at_label. rewrite Adapter.
  destruct Other as (i2 & p2 & u2 & q2 & D2 & parent2 & recv2 & cfg2 & F2 & zs & wb & pl2 & rc2 & _ & Eq & _ & _ & _ & Ready & _).
  injection Eq as <-. eapply RemoteCell.reread; [exact First|exact Ready|exact Out].
Qed.
Let packet c ys := BufferedOrigin.packet ys (call_arguments c).
Definition rows_with i D c ys site rc dst := let A := files i in
  RemoteCursor.selected E (active_world V i D) (program A) (rt A) (env A) c ys site rc dst (code A) (addr A)
    (JointPolicy.mode (private:=extra) raw locate units relocate V providers i D (packet c ys) (route i D) Linked (Services i)).

(** The adapter prefix runs before the cursor gets its first IR state.
    At that point the converted packet supplies the joint entry frame. *)
Theorem enter_with i D c ys site rc dst K ro words :
  let w := active_world V i D in let A := files i in let exit := ConvertedDelivery.returned E w (env A) site in
  variadic_func (call_function c) = true -> MissEntry.entry w (program A) c K ro site ys words rc ->
  rows_with i D c ys site rc dst -> cursor exit i D c (packet c ys) dst (call_machine c).
Proof.
  intros w A exit Var Ready Rows.
  destruct (RemoteCursor.handoff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Var Ready Rows) as (cut & rep & Again & Start).
  refine (JointPolicy.enter (private:=extra) raw locate units relocate V providers i D (packet c ys) (route i D)
    Linked (Services i) c (fun _ => BufferEntry.owned) (fun _ => exit) (JointInvariant.initial raw V providers i c)
    cut rep dst (call_machine c) _ _).
  { intros l q v Reach T. apply as_tree in T. apply as_tree.
    destruct (cut q) eqn:Hit; [|exact T]. inversion T; subst.
    pose proof (Again l q v Reach) as Next. rewrite Hit in Next.
    specialize (Next ltac:(apply as_tree; now constructor)). apply as_tree in Next.
    exact (SelectRun.carry_path (addr A) E _ _ _ exit exit (env A) (layout_of (program A)) c cut rep rep
      l false l q v (ColdLinked.linked extra L _) (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h) Next (rt_refl _ _ _)). }
  refine (RemoteCursor.transport _ _ _ _ _ _ _ _ Start).
  intros p u [Reach (l & (fuel & fr & st & Neg & Frame & Load & Run) & Steps)].
  split; [exact Reach|]. exists l. split.
  - eexists. split; [exists fr,st,fuel; exact (conj Neg (conj Frame (conj Load eq_refl)))|].
    clear Steps. induction Run.
    + apply rt_step. destruct H; [now apply OpenLocated.located_core|].
      eapply OpenLocated.located_import; [eassumption|eassumption|eassumption|apply (ColdLinked.linked extra L); eassumption|eassumption..].
    + apply rt_refl.
    + eapply rt_trans; eassumption.
  - apply as_tree in Steps. apply as_tree.
    exact (SelectRun.carry_path (addr A) E _ _ _ exit exit (env A) (layout_of (program A)) c cut rep rep
      l (cut p) l p u (ColdLinked.linked extra L _) (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h) Steps (rt_refl _ _ _)).
Qed.

(** The miss handler starts the chosen body at the actual destination.
    Its caller can demand the report for this precise site after any
    number of nested calls. The image still owes the provider rows and
    the proof that restarts the private body at each cut. *)
Theorem missed_with log rest i p u j q v D c how d child bound receive :
  let frame := Suspend i (S p) D c receive in let md := program (files j) in
  let f := call_function child in let dst := active_world V j d in
  let origin := RemoteActual.origin (extra:=extra) raw locate relocate V providers frame how j d child bound in
  (forall k, built (files k)) -> (forall k, view_laws files V k) ->
  DirectInventory.check (at_file V j) md (call_machine first) = true ->
  PointerRuntime.reached_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first -> FixedActivation.admission (at_file V start) (files start) first ->
  LinkedRows.environments L ->
  Push.crossing files locate relocate start first (BufferedOrigin.lender first) log i p u j q v ->
  explains_with (extra:=extra) (loader:=loader) files locate units relocate V L start first log rest i i D c how ->
  entry i D c how -> GenericMiss.miss_roots files locate relocate V L extra i p u j q D c how d child bound receive ->
  child_account files V L first extra j child bound ->
  Eligible.eligible md f = true -> setjmp_func f = false -> variadic_link dst md (addr (files j)) (fn_name f) f ->
  (forall site ys pl rc K ro words, origin site -> bound = packet child ys ->
    entry j d child bound -> label_pc (code (files j)) (call_label child) = Some q ->
    variadic_func f = true -> PacketRoot.adapter child = true -> MissEntry.entry dst md child K ro site ys words rc ->
    Abi.lower_function (Abi.module_symbols md) f = Some pl ->
    Amd64StaticUsesLines.allocated_context (Abi.module_symbols md) f pl = Some rc ->
    rows_with j d child ys site rc q) ->
  inv_with
    ((frame,how)::rest) j j d child bound q v /\
  exists site, origin site /\ forall t, actual frame how j j d child bound t ->
    exists o m, ConvertedDelivery.returned E dst (env (files j)) site child
      (Returned (SelectReturn.caller_pc (call_machine child))) t o m.
Proof.
  intros frame md f dst Origin Good Laws Check Runtime Initial Envs Cross Parent Entry Event Account Test Plain Link Rows.
  destruct (RemoteActivation.activate_with (extra:=extra) raw locate units relocate V providers start first Good Laws Runtime Initial
    log rest i p u j q v D c how d child bound receive Check Cross Parent Entry Event Account Test Plain Link)
    as (-> & Pc & History & Child & Var & site & F & ys & words & pl & rc & Bound & Plan & Ctx & Ready & Reply & Ask).
  destruct (RemoteActual.activate (extra:=extra) raw locate relocate V providers fallback i p u j q D c how d child bound receive
    site F ys words pl rc Var Bound Plan Ctx Ready Reply Ask) as (Here & Adapter & _).
  split.
  2: { exists site. split; [exact Here|]. intros t All. specialize (All eq_refl). rewrite Bound,Adapter in All.
       rewrite Bound in Here. pose proof (proj2 All site Here) as Out. unfold ColdActual.at_label in Out. now rewrite Adapter in Out. }
  left. split; [reflexivity|]. split.
  - split; [exact (proj1 (threaded _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ History))|]. split.
    + destruct Ask as [cfg (_ & _ & _ & _ & _ & xs & g & label & tag & thread & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
        _ & _ & _ & _ & _ & _ & _ & Cont & _ & _ & [Ret _] & _)]. exact (eq_trans Ret Cont).
    + exists []. split; [now apply begin_at|constructor].
  - refine (converted_with
      rest frame how j d child bound site q (call_machine child) Envs Entry Child Here Adapter _).
    rewrite Bound. exact (enter_with j d child ys site rc q _ _ words Var Ready
      (Rows site ys pl rc _ _ words Here Bound Child Pc Var Adapter Ready Plan Ctx)).
Qed.
End Loaded.
End Image.
