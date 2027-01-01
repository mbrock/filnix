(** The public adapter and the private body use different argument
    lists. We start the cursor with the caller's packet and keep the
    originating instruction until the body returns to the adapter. *)
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File
  Amd64AuditCompiler Located Gimso SelectTerms SelectRep SelectRuntime SelectCrossEdge FunctionImage
  ImageViews ImageExtended SelectDriver SelectRouting SelectImport SelectContext.
From Backend Require JointPolicy JointInvariant DirectManifest NextChoice BufferEntry RemoteActivation
  RemoteActual RemoteJoint ConvertedCut ConvertedPath ConvertedDelivery RootProvider ProviderCursor
  Push BufferedOrigin PacketRoot SelectReturn LinkedRows LinkedIR MissEntry GenericMiss Eligible
  FixedActivation DirectEntry Ownership Indirect SelectCrossMap Amd64StaticUsesLines.
Import ListNotations.

(** The listing fixes the type of the address table. Keeping the table
    as an index lets the proof use the image's actual routing policy. *)
Inductive selected E w md rt ge c ys site rc dst : forall code (a : addresses rt code), routing a -> Prop :=
| select os (a : addresses rt (output_lines os)) (mode : routing a) x b bs im ws res address outside :
    SelectDriver.context x = rc -> RootProvider.rows w md os a mode ge c dst x b bs im ws res address outside ->
    (forall l p u, SelectRouting.reaches mode c p u -> ConvertedCut.first E w md os a ge c ys c l p u ->
      run_by mode (OutsideStep:=E) BufferEntry.owned (ConvertedDelivery.returned E w ge site) ge (layout_of md)
        (cuts os md) (ConvertedCut.initial E w md os a mode ge c ys site) c false l p u) ->
    selected E w md rt ge c ys site rc dst (output_lines os) a mode.

Lemma handoff E w md rt ge c ys site rc dst code (a : addresses rt code) (mode : routing a) K ro words :
  let run := run_by mode (OutsideStep:=E) BufferEntry.owned (ConvertedDelivery.returned E w ge site) ge (layout_of md) in
  variadic_func (call_function c) = true -> MissEntry.entry w md c K ro site ys words rc ->
  selected E w md rt ge c ys site rc dst code a mode -> exists cut rep,
    (forall l p u, SelectRouting.reaches mode c p u -> run cut rep c (cut p) l p u -> run cut rep c false l p u) /\
    ProviderCursor.cursor a mode c (fun p u => SelectRouting.reaches mode c p u /\
      exists l, ConvertedPath.path E md ge c ys (call_arguments c) l /\ run cut rep c (cut p) l p u) dst (call_machine c).
Proof.
  cbv zeta. intros Var Ready [os addr route x b bs im ws res address outside <- Rows Again].
  exists (cuts os md),(ConvertedCut.initial E w md os addr route ge c ys site). split.
  - exact (ConvertedCut.restart E w md os addr route ge c ys site Again).
  - exact (ConvertedCut.enter E w md os addr route ge c ys site dst x b bs im ws res address outside K ro words Var Ready Rows).
Qed.

Section Image.
Context {extra : list Values.ptr} {count:nat}.
Variable ptr : JointInvariant.test count.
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
Let E := LinkedIR.E_link_roots extra L.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Variable fallback : id -> footprint -> function_call -> FileCall.exit_contract.
Let actual := RemoteActual.actual (extra:=extra) raw locate relocate V providers fallback.
Let policy := JointInvariant.policy_by (extra:=extra) ptr raw locate units relocate V providers start first actual.
Let entry := JointInvariant.entry (extra:=extra) raw locate units relocate V providers start first.
Let cur := JointInvariant.cur_by (extra:=extra) ptr raw locate units relocate V providers start first Linked Services actual.
Let packet c ys := BufferedOrigin.packet ys (call_arguments c).
Definition rows i D c ys site rc dst := let A := files i in
  selected E (active_world V i D) (program A) (rt A) (env A) c ys site rc dst (code A) (addr A)
    (JointPolicy.mode (private:=extra) raw locate units relocate V providers i D (packet c ys) (policy i D) Linked (Services i)).

(** The adapter prefix runs before the cursor gets its first IR state.
    At that point the converted packet supplies the joint entry frame. *)
Theorem enter i D c ys site rc dst K ro words :
  let w := active_world V i D in let A := files i in let exit := ConvertedDelivery.returned E w (env A) site in
  variadic_func (call_function c) = true -> MissEntry.entry w (program A) c K ro site ys words rc ->
  rows i D c ys site rc dst -> cur exit i D c (packet c ys) dst (call_machine c).
Proof.
  intros w A exit Var Ready Rows.
  destruct (handoff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Var Ready Rows) as (cut & rep & Again & Start).
  refine (JointPolicy.enter (private:=extra) raw locate units relocate V providers i D (packet c ys) (policy i D)
    Linked (Services i) c (fun _ => BufferEntry.owned) (fun _ => exit) (JointInvariant.initial raw V providers i c)
    cut rep dst (call_machine c) Again _).
  revert Start. generalize (call_machine c). generalize dst. fix IH 3. intros p u Start.
  destruct Start as [p u [Reach (l & (fuel & fr & st & Neg & Frame & Load & Run) & Steps)]|p u op suf args x At Stay Access Next].
  - apply ProviderCursor.handoff. split; [exact Reach|]. exists l. split; [|exact Steps].
    eexists. split; [|exact Run]. exists fr,st,fuel. exact (conj Neg (conj Frame (conj Load eq_refl))).
  - eapply ProviderCursor.local; [exact At|exact Stay|exact Access|].
    intro h. destruct (Next h) as [(q & t & Go & More)|Stop]; [|now right].
    left. exists q,t. split; [exact Go|exact (IH q t More)].
Qed.

(** The miss handler starts the chosen body at the actual destination.
    Its caller can demand the report for this precise site after any
    number of nested calls. The image still owes the provider rows and
    the proof that restarts the private body at each cut. *)
Theorem missed log rest i p u j q v D c how d child bound receive :
  let frame := Suspend i (S p) D c receive in let md := program (files j) in
  let f := call_function child in let dst := active_world V j d in
  let origin := RemoteActual.origin (extra:=extra) raw locate relocate V providers frame how j d child bound in
  (forall k, built (files k)) -> (forall k, view_laws files V k) ->
  forallb (fun k => DirectEntry.check V first k (program (files k))) (Ownership.enumerate count) = true ->
  Indirect.child_runtime raw V providers -> FixedActivation.admission (at_file V start) (files start) first ->
  LinkedRows.environments L ->
  Push.crossing files locate relocate start first (BufferedOrigin.lender first) log i p u j q v ->
  explains_extended_roots (extra:=extra) files locate units relocate V L start first log rest i i D c how ->
  entry i D c how -> GenericMiss.miss_roots files locate relocate V L extra i p u j q D c how d child bound receive ->
  child_account files V L first extra j child bound ->
  Eligible.eligible md f = true -> setjmp_func f = false -> variadic_link dst md (addr (files j)) (fn_name f) f ->
  (forall site ys pl rc K ro words, origin site -> bound = packet child ys ->
    entry j d child bound -> label_pc (code (files j)) (call_label child) = Some q ->
    variadic_func f = true -> PacketRoot.adapter child = true -> MissEntry.entry dst md child K ro site ys words rc ->
    Abi.lower_function (Abi.module_symbols md) f = Some pl ->
    Amd64StaticUsesLines.allocated_context (Abi.module_symbols md) f pl = Some rc ->
    rows j d child ys site rc q) ->
  RemoteJoint.inv (extra:=extra) ptr raw locate units relocate V providers start first Linked Services fallback
    ((frame,how)::rest) j j d child bound q v /\
  exists site, origin site /\ forall t, actual frame how j j d child bound t ->
    exists o m, ConvertedDelivery.returned E dst (env (files j)) site child
      (Returned (SelectReturn.caller_pc (call_machine child))) t o m.
Proof.
  intros frame md f dst origin Good Laws Check Runtime Initial Envs Cross Parent Entry Event Account Test Plain Link Rows.
  destruct (RemoteActivation.activate (extra:=extra) raw locate units relocate V providers start first Good Laws Check Runtime Initial
    log rest i p u j q v D c how d child bound receive Cross Parent Entry Event Account Test Plain Link)
    as (-> & Pc & History & Child & Var & site & F & ys & words & pl & rc & Bound & Plan & Ctx & Ready & Reply & Ask).
  destruct (RemoteActual.activate (extra:=extra) raw locate relocate V providers fallback i p u j q D c how d child bound receive
    site F ys words pl rc Var Bound Plan Ctx Ready Reply Ask) as (Here & Adapter & Answer).
  split; [|now exists site]. left. split; [reflexivity|]. split.
  - split; [exact (proj1 (threaded _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ History))|]. split.
    + destruct Ask as [cfg (_ & _ & _ & _ & _ & xs & g & label & tag & thread & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
        _ & _ & _ & _ & _ & _ & _ & Cont & _ & _ & [Ret _] & _)]. exact (eq_trans Ret Cont).
    + exists []. split; [now apply begin_at|constructor].
  - refine (RemoteJoint.converted (extra:=extra) ptr raw locate units relocate V providers start first Linked Services fallback
      rest frame how j d child bound site q (call_machine child) Envs Entry Child Here Adapter _).
    rewrite Bound. exact (enter j d child ys site rc q _ _ words Var Ready
      (Rows site ys pl rc _ _ words Here Bound Child Pc Var Adapter Ready Plan Ctx)).
Qed.
End Image.
