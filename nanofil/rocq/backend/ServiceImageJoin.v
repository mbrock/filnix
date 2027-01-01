(** The image can reach a service after other calls have returned.
    The linked prefix identifies the caller. The listing then checks
    the scalar work between the service reply and the return. *)
From Stdlib Require Import List ZArith.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Emit Regs Amd64Word Amd64Memory Amd64Machine Amd64File
  Amd64Compiled Amd64AuditCompiler Located Gimso SelectTerms SelectDriver SelectRuntime
  SelectInv SelectImport SelectImportLane SelectRouting SelectCompare ImageViews ServiceRequest.
From Backend Require SelectCrossEdge SelectFamilies SelectDynamicForm SelectWindows OpaqueSite
  OpaqueService OpaqueLoader ServiceFirst ServiceBranch BufferedOrigin ServicePrefix Lift ImagePolicy
  JointFamilies JointInvariant SendCut DirectManifest NextChoice ServiceStraight ServiceLinkedGuard ServiceImageAccess
  ImageLibraryLines FunctionImage ServiceAccess ServiceLink ServiceOld SelectRep BufferEntry BufferedEvent OpaqueRoute
  ServiceCallerCuts SelectReturn Amd64Procedure ImageExtended.
Import ListNotations.
Local Open Scope Z_scope.

Section ReturnLines.
Import ImageLibraryLines.

(** The emitter accumulates the moves for a tuple in reverse order.
    Reversing them cannot introduce a call. *)
Lemma reverse xs ys : ordinary xs = true -> ordinary ys = true -> ordinary (rev_append xs ys) = true.
Proof.
  rewrite rev_append_rev,append. unfold ordinary. rewrite !forallb_forall.
  intros X Y. split; [intros x H; apply X; now apply in_rev|exact Y].
Qed.

Lemma lower rc v r : ordinary (rlower_load rc v r) = true.
Proof.
  destruct v; try reflexivity. unfold rlower_load,lower_load,slot_load,with_slot.
  destruct (slot _ _); reflexivity.
Qed.

Lemma tuple rc ws rs acc : ordinary acc = true -> ordinary (rtyped_return_loads_acc rc ws rs acc) = true.
Proof.
  revert rs acc. induction ws as [|w ws IH]; intros [|r rs] acc Ok; cbn [rtyped_return_loads_acc];
    try solve [apply reverse; [exact Ok|reflexivity]].
  apply IH. apply reverse; [|exact Ok]. destruct w,r; try reflexivity; try apply load_value; try apply lower.
  apply append. split; [apply load_value|destruct k; reflexivity].
Qed.

(** A return restores the saved registers and unlinks the frame with
    moves. Neither operation can redirect execution to another file. *)
Lemma epilogue rc p : ordinary (rframe_pop rc ++ rsuccess rc p) = true.
Proof.
  apply append. split.
  - unfold rframe_pop. destruct (rc_framed rc); [|reflexivity].
    unfold frame_pop,slot_load,with_slot. destruct (slot _ _); reflexivity.
  - destruct p; [|reflexivity]. unfold rsuccess,rleave_ret.
    induction (rc_saves rc) as [|h t IH]; [reflexivity|exact IH].
Qed.

Lemma local_return x : SelectFamilies.fam_return x = true -> ordinary (emitted x) = true.
Proof.
  intros Family. destruct (SelectFamilies.exit_spec x Family) as (n & eb & p & Act & Jump & Ok).
  unfold emitted. rewrite Act,Jump. destruct p as [|r v p| |ks vs|vs|p|]; try discriminate;
    cbn [rejump_lines rpjump_lines].
  - apply append. split; [|apply epilogue]. destruct r as [k| | |]; try reflexivity.
    destruct k; cbn [rret_value]; try reflexivity; try apply load_value;
      apply append; split; first [apply load_value|apply lower|reflexivity].
  - apply append. split; [|apply epilogue]. destruct (result_registers _ _ _); [apply tuple|]; reflexivity.
  - destruct vs as [|v [|z [|h t]]]; try reflexivity.
    apply append. split; [apply load_value|]. apply append. split; [apply load_value|apply epilogue].
  - apply epilogue.
Qed.
End ReturnLines.

Section Caller.
Context {count : nat} {arms : JointFamilies.tests count}.
Variable raw : Fin.t count -> SelectCrossEdge.file.
Variable V : @views count.
Variable providers : list (name * Fin.t count).
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Variable i : Fin.t count.
Let A := files i.
Let md := SelectCrossEdge.program A.
Let ge := SelectCrossEdge.env A.

(** The root return address lies outside the image. A return to a
    file would therefore contradict the address saved on entry. *)
Definition root_exit locate relocate extra svc D os (a : addresses (SelectCrossEdge.rt A) (output_lines os))
    c q b j v := locate (SelectReturn.caller_pc (call_machine c)) = None ->
  forall op suf args h act t, nth_error (SelectCrossEdge.code A) j = Some (Ins op suf args) ->
    FunctionImage.step files locate relocate i j h (Ins op suf args) v = Some (act,t) ->
    match act with
    | FunctionImage.done (Procedure (Amd64Procedure.Returned k)) =>
        ServiceImageAccess.delivered raw locate relocate V providers i extra svc D md os a ge c k t q b
    | FunctionImage.next _ _ (Some (FunctionImage.back _ _ _ _)) => False
    | _ => True
    end.

Lemma project_exit locate relocate extra svc D os (a : addresses (SelectCrossEdge.rt A) (output_lines os)) c q b j v :
  (forall k t, ServiceImageAccess.returning raw locate relocate V providers i j v k t ->
    ServiceImageAccess.delivered raw locate relocate V providers i extra svc D md os a ge c k t q b) ->
  root_exit locate relocate extra svc D os a c q b j v.
Proof.
  intros Deliver Outside op suf args h act t At Step. unfold FunctionImage.step in Step.
  destruct (FunctionImage.foreign _ _ _ _ _ _) as [[d r]|] eqn:Foreign.
  - destruct (enter_local _ _ _ _) as [[[|] y]|]; inversion Step. exact I.
  - destruct (file_step _ _ _ _ _) as [[[r|why] y]|] eqn:Go; try discriminate.
    + inversion Step. exact I.
    + destruct why as [[k| |]| | | | |k]; try solve [inversion Step; exact I].
      * specialize (Deliver k y (ex_intro _ op (ex_intro _ suf (ex_intro _ args (ex_intro _ h
          (conj At (conj Foreign Go))))))).
        rewrite <- (proj1 Deliver) in Outside. rewrite Outside in Step. inversion Step; subst. exact Deliver.
      * destruct (locate k); inversion Step. exact I.
Qed.

Theorem checked extra locate units relocate library provide marks root first_call evidence linked services D c initial expected
    os (a : addresses (SelectCrossEdge.rt A) (output_lines os)) (route : routing a)
    st locals lab body jump m fuel u x ord eb off op idx dst p sig argv size cells need results addr n :
  let w := active_world V i D in
  let f := fn x in let pc := start os x in let l := cursor f st locals [] lab body jump m fuel in
  SendCut.named (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks root first_call ->
  JointInvariant.entry (extra:=extra) raw locate units relocate V providers root first_call i D c BufferedOrigin.ordinary ->
  A = SelectCrossEdge.File md (output_lines os) (SelectCrossEdge.rt A) a ge (SelectCrossEdge.table A) ->
  OpaqueLoader.check files locate i initial expected (ge_opaque ge) = true -> OpaqueSite.runtime a w initial ->
  Lift.recorded (extra:=extra) w L (inv_by w md os a ge true route) c l pc u ->
  ServicePrefix.prefix extra L md ge c l ->
  policy_of route = policy_of (SendCut.mode (extra:=extra) raw V providers (JointFamilies.ptr arms)
    locate units relocate root first_call evidence linked services i D BufferedOrigin.ordinary) ->
  ImagePolicy.prefix files locate relocate i c pc u ->
  force_pieces (module_code_allocated md) = Some os -> SelectDriver.site os md x l pc ->
  SelectWindows.real_head body -> SelectDriver.action x = Instruction ord eb off op ->
  SelectDynamicForm.decode op = Some (idx,dst,p,sig,argv,size,cells,need,results) ->
  SelectFamilies.fam_dynamic_for true md x = true ->
  lookup p (view (lo_place (layout_of md) f) st) = Some (WPtr (OpaqueService.pointer addr)) ->
  In addr (ge_opaque ge) -> read_at S64 (bytes initial) (addr + 16) <> sig ->
  ServiceStraight.check os md n x = true ->
  exists tmp tail xs key,
    let q := Ask addr tmp lab (binding_of (context x) dst) argv tail jump xs in
    expected addr 8 = Some key /\ body = Let tmp F CheckFunction [Tmp p] :: code q :: tail /\
    forall svc b, symbol_name b = key -> ServiceBranch.supplies extra svc L w md os a ge route addr b ->
    ServiceImageAccess.scoped_safe raw locate relocate V providers i extra svc os a ge c
      (ServiceFirst.scoped os q x eb idx p pc (ServiceFirst.loan_at extra svc L w md os a ge route c q b x eb idx p l pc)) pc u /\
    forall j v, ServiceImageAccess.suffix raw locate relocate V providers i j v pc u ->
      root_exit locate relocate extra svc D os a c q b j v.
Proof.
  intros w f pc l Named Entry File Check Runtime Record Path Policy Prefix Built Site Head Act Dec Family Value Member Miss Test.
  destruct (ServiceLinkedGuard.joint (arms:=arms) raw V providers i extra locate units relocate root first_call
    evidence linked services D c pc u os a route Policy Prefix) as [Reach Transfer].
  destruct (ServiceLinkedGuard.first (arms:=arms) raw V providers i extra locate units relocate library provide marks
    root first_call D c initial expected os a route st locals lab body jump m fuel u x ord eb off op idx dst p sig argv
    size cells need results addr Named Entry File Check Runtime Record Path Reach Transfer Built Site Head Act Dec Family
    Value Member Miss) as (tmp & tail & xs & key & Key & Body & Guard).
  exists tmp,tail,xs,key. split; [exact Key|]. split; [exact Body|]. intros svc b Name Supply.
  destruct Record as [_ [Ready _ _ _ _ _ _ _ Program _ _]].
  destruct (Guard svc b n Name Supply (ServiceStraight.continues extra svc L w md os a ge route c Program Built
    (fun y _ Ret => ImageLibraryLines.plain route _ (local_return y Ret))
    n st locals lab body jump m fuel x ord eb off op idx dst p sig argv size cells need results addr tmp tail xs
    Site Body Act Dec Family Test)) as [Reached Segment].
  split.
  - exact (ServiceImageAccess.combined raw locate units relocate V providers i extra svc D
    (JointInvariant.policy_by (extra:=extra) (JointFamilies.ptr arms) raw locate units relocate V providers root first_call evidence i D)
    linked md os a ge route c File Policy Program (proj1 (proj1 (ready_at _ _ _ Ready)))
    n _ b x eb idx p l pc u Reached Prefix Segment).
  - intros j v Via. apply project_exit. intros k t Ret.
    exact (ServiceImageAccess.finish raw locate units relocate V providers i extra svc D
      (JointInvariant.policy_by (extra:=extra) (JointFamilies.ptr arms) raw locate units relocate V providers root first_call evidence i D)
      linked md os a ge route c File Policy Program (proj1 (proj1 (ready_at _ _ _ Ready)))
      j v k t Ret n _ b x eb idx p l pc u Ready Reached Prefix Segment Via).
Qed.

(** The machine log changes only at an image event. The instruction
    that produces the event still runs in the caller. *)
Lemma follow locate relocate root first log j v pc u :
  ServiceImageAccess.suffix raw locate relocate V providers i j v pc u ->
  FunctionImage.reaches files locate relocate root first log i pc u ->
  FunctionImage.reaches files locate relocate root first log i j v.
Proof.
  intro Via. induction Via as [|p t name At More IH|p t op suf args h r z At Step More IH]; intro Past.
  - exact Past.
  - apply IH. eapply FunctionImage.skip; eassumption.
  - apply IH. exact (FunctionImage.execute files locate relocate root first log i p t op suf args h i r None z Past At Step).
Qed.

(** An empty service trace gives the old linked execution. Otherwise
    the trace justifies each reply. The caller keeps its usual loan,
    and only the checked service can justify an additional word read. *)
Definition account extra svc c j v lower grant := exists ir,
  (BufferedOrigin.reaches_from BufferedOrigin.ordinary (LinkedIR.E_link_roots extra L) ge c ir \/
    exists fr fuel stamp history, call_frame (call_function c) (call_arguments c) = Some fr /\
      ServiceLink.path extra svc (ServiceLink.linked extra svc L) ge (stamp :: history)
        (mkConfig fr [] (call_memory c) fuel) ir /\ Forall (ServiceOld.justified extra svc) (stamp :: history)) /\
  forall access, amd64_attempts (SelectCrossEdge.addr A) j v access ->
    owns BufferEntry.owned (SelectCrossEdge.rt A) (SelectCrossEdge.code A) c ir v access \/
    capability_permits ir access \/
    (access_rights access = Read /\ access_size access = 8 /\
      (access_address access = lower + 16 \/ access_address access = lower + 8) /\
      grant c (c_mem ir) v (access_address access) (access_size access) (access_rights access)).

Definition dispatch_account extra svc w c os (a : addresses (SelectCrossEdge.rt A) (output_lines os)) (route : routing a)
    q b x eb idx p l pc j v := account extra svc c j v (base q) (fun d m t addr n r =>
      ServiceFirst.point os q x eb idx p pc j addr /\
      ServiceFirst.loan_at extra svc L w md os a ge route c q b x eb idx p l pc d m t addr n r).

Lemma project extra svc w c os (a : addresses (SelectCrossEdge.rt A) (output_lines os)) (route : routing a)
    q b x eb idx p l pc j v :
  let own := ServiceFirst.loan_at extra svc L w md os a ge route c q b x eb idx p l pc in
  A = SelectCrossEdge.File md (output_lines os) (SelectCrossEdge.rt A) a ge (SelectCrossEdge.table A) ->
  ready w md c -> ServiceAccess.audited extra svc L os a ge c (ServiceFirst.scoped os q x eb idx p pc own j) j v ->
  dispatch_account extra svc w c os a route q b x eb idx p l pc j v.
Proof.
  intros own File Ready (_ & fr & fuel & ir & Frame & [trace Run] & Safe).
  exists ir. split.
  - destruct trace as [|stamp history].
    + left. exists fr,fuel. split; [exact Frame|].
      apply (ServiceOld.empty_path extra svc _ _ (ServiceOld.empty_link extra svc L)). exact Run.
    + right. exists fr,fuel,stamp,history. split; [exact Frame|]. split; [exact Run|].
      exact (ServiceOld.events extra svc _ (ServiceOld.sound_link extra svc L) _ _ _ _ Run).
  - intros access Attempt. rewrite File in Attempt. destruct (Safe access Attempt) as [[Loan|Other]|Cap].
    + assert (Ordinary : SelectRep.FileCall.owned c (c_mem ir) v (access_address access) (access_size access) (access_rights access) ->
          BufferEntry.owned c (c_mem ir) v (access_address access) (access_size access) (access_rights access)).
      { pose proof (BufferedEvent.fixed _ _ _ Ready) as Fixed.
        apply Bool.orb_false_iff in Fixed as [_ Fast].
        intros [Stack|[TLS|[Args|Heap]]].
        - now left.
        - right. now left.
        - right. right. left. now split.
        - right. right. now right. }
      destruct Loan as [Old|[Point Special]]; [left; left; now apply Ordinary|].
      right. right. assert (Address : access_address access = base q + 16 \/ access_address access = base q + 8).
      { destruct Point as [[_ Addr]|(first & _ & _ & Addr)]; auto. }
      pose proof Special as (_ & _ & [[_ (_ & Width & ReadOnly)]|
        (first & _ & _ & _ & _ & _ & sig & tag & _ & _ & _ & _ & Width & ReadOnly)]);
        exact (conj ReadOnly (conj Width (conj Address (conj Point Special)))).
    + left. right. rewrite File. exact Other.
    + right. now left.
Qed.

(** The root execution and the invocation prefix meet at the same
    guard, with the same machine and located caller. We keep the root
    history up to and including the instruction that can change it. *)
Theorem checked_root extra locate units relocate library provide marks root first_call evidence linked services D c initial expected
    os (a : addresses (SelectCrossEdge.rt A) (output_lines os)) (route : routing a)
    st locals lab body jump m fuel u x ord eb off op idx dst p sig argv size cells need results addr n log :
  let w := active_world V i D in
  let f := fn x in let pc := start os x in let l := cursor f st locals [] lab body jump m fuel in
  SendCut.named (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks root first_call ->
  JointInvariant.entry (extra:=extra) raw locate units relocate V providers root first_call i D c BufferedOrigin.ordinary ->
  A = SelectCrossEdge.File md (output_lines os) (SelectCrossEdge.rt A) a ge (SelectCrossEdge.table A) ->
  OpaqueLoader.check files locate i initial expected (ge_opaque ge) = true -> OpaqueSite.runtime a w initial ->
  ServiceCallerCuts.cut extra L w md os a ge route [] c l pc u ->
  policy_of route = policy_of (SendCut.mode (extra:=extra) raw V providers (JointFamilies.ptr arms)
    locate units relocate root first_call evidence linked services i D BufferedOrigin.ordinary) ->
  ImagePolicy.prefix files locate relocate i c pc u ->
  FunctionImage.reaches files locate relocate root first_call log i pc u ->
  force_pieces (module_code_allocated md) = Some os -> SelectDriver.site os md x l pc ->
  SelectWindows.real_head body -> SelectDriver.action x = Instruction ord eb off op ->
  SelectDynamicForm.decode op = Some (idx,dst,p,sig,argv,size,cells,need,results) ->
  SelectFamilies.fam_dynamic_for true md x = true ->
  lookup p (view (lo_place (layout_of md) f) st) = Some (WPtr (OpaqueService.pointer addr)) ->
  In addr (ge_opaque ge) -> read_at S64 (bytes initial) (addr + 16) <> sig ->
  ServiceStraight.check os md n x = true ->
  exists tmp tail xs key,
    let q := Ask addr tmp lab (binding_of (context x) dst) argv tail jump xs in
    expected addr 8 = Some key /\ body = Let tmp F CheckFunction [Tmp p] :: code q :: tail /\
    forall svc b, symbol_name b = key -> ServiceBranch.supplies extra svc L w md os a ge route addr b ->
    forall j v, ServiceImageAccess.suffix raw locate relocate V providers i j v pc u ->
      FunctionImage.reaches files locate relocate root first_call log i j v /\
      recognised (SelectCrossEdge.code A) j /\ FunctionImage.progress files locate relocate i j v /\
      dispatch_account extra svc w c os a route q b x eb idx p l pc j v /\
      root_exit locate relocate extra svc D os a c q b j v.
Proof.
  intros w f pc l Named Entry File Check Runtime [[Trace Path] Inv] Policy Prefix Past Built Site Head Act Dec Family Value Member Miss Test.
  destruct (checked extra locate units relocate library provide marks root first_call evidence linked services D c initial expected
    os a route st locals lab body jump m fuel u x ord eb off op idx dst p sig argv size cells need results addr n
    Named Entry File Check Runtime (conj Trace Inv) Path Policy Prefix Built Site Head Act Dec Family Value Member Miss Test)
    as (tmp & tail & xs & key & Key & Body & Safe).
  exists tmp,tail,xs,key. split; [exact Key|]. split; [exact Body|]. intros svc b Name Supply j v Via.
  split; [exact (follow _ _ _ _ _ _ _ _ _ Via Past)|]. destruct (Safe svc b Name Supply) as [Audit Exit].
  clear Safe. pose proof (Audit j v Via) as Safe.
  split.
  - intros o s args At. pose proof (proj1 (proj2 (Safe o s args At))) as Known.
    rewrite File in At |- *. exact (Known o s args At).
  - split; [intros o s args At; exact (proj1 (Safe o s args At))|].
    split; [|exact (Exit j v Via)].
    destruct Inv as [Ready _ _ _ _ _ _ _ _ _ _].
    destruct (nth_error (SelectCrossEdge.code A) j) as [[| |o s args|]|] eqn:At.
    3: exact (project extra svc w c os a route (Ask addr tmp lab (binding_of (context x) dst) argv tail jump xs)
      b x eb idx p l pc j v File Ready (proj2 (Safe o s args At))).
    all: destruct Path as [(k & init & first & _ & (fr & st0 & Frame & _) & _) _];
      exists (mkConfig fr [] (call_memory c) k); split;
      [left; exists fr,k; split; [exact Frame|apply Relation_Operators.rt_refl]|
       intros access (o & s & args & effect & Here & _); congruence].
Qed.

(** The driver can check accesses before it knows whether this
    invocation will return to the image or leave it. *)
Theorem checked_run extra locate units relocate library provide marks root first_call evidence linked services D c initial expected
    os (a : addresses (SelectCrossEdge.rt A) (output_lines os)) (route : routing a)
    st locals lab body jump m fuel u x ord eb off op idx dst p sig argv size cells need results addr n log :
  let w := active_world V i D in
  let f := fn x in let pc := start os x in let l := cursor f st locals [] lab body jump m fuel in
  SendCut.named (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks root first_call ->
  JointInvariant.entry (extra:=extra) raw locate units relocate V providers root first_call i D c BufferedOrigin.ordinary ->
  A = SelectCrossEdge.File md (output_lines os) (SelectCrossEdge.rt A) a ge (SelectCrossEdge.table A) ->
  OpaqueLoader.check files locate i initial expected (ge_opaque ge) = true -> OpaqueSite.runtime a w initial ->
  ServiceCallerCuts.cut extra L w md os a ge route [] c l pc u ->
  policy_of route = policy_of (SendCut.mode (extra:=extra) raw V providers (JointFamilies.ptr arms)
    locate units relocate root first_call evidence linked services i D BufferedOrigin.ordinary) ->
  ImagePolicy.prefix files locate relocate i c pc u ->
  FunctionImage.reaches files locate relocate root first_call log i pc u ->
  force_pieces (module_code_allocated md) = Some os -> SelectDriver.site os md x l pc ->
  SelectWindows.real_head body -> SelectDriver.action x = Instruction ord eb off op ->
  SelectDynamicForm.decode op = Some (idx,dst,p,sig,argv,size,cells,need,results) ->
  SelectFamilies.fam_dynamic_for true md x = true ->
  lookup p (view (lo_place (layout_of md) f) st) = Some (WPtr (OpaqueService.pointer addr)) ->
  In addr (ge_opaque ge) -> read_at S64 (bytes initial) (addr + 16) <> sig ->
  ServiceStraight.check os md n x = true ->
  exists tmp tail xs key,
    let q := Ask addr tmp lab (binding_of (context x) dst) argv tail jump xs in
    expected addr 8 = Some key /\ body = Let tmp F CheckFunction [Tmp p] :: code q :: tail /\
    forall svc b, symbol_name b = key -> ServiceBranch.supplies extra svc L w md os a ge route addr b ->
    forall j v, ServiceImageAccess.suffix raw locate relocate V providers i j v pc u ->
      FunctionImage.reaches files locate relocate root first_call log i j v /\
      recognised (SelectCrossEdge.code A) j /\ FunctionImage.progress files locate relocate i j v /\
      account extra svc c j v addr (ServiceFirst.grant extra svc L w md os a ge route c q b x eb idx p l pc).
Proof.
  intros w f pc l Named Entry File Check Runtime Cut Policy Prefix Past Built Site Head Act Dec Family Value Member Miss Test.
  destruct (checked_root extra locate units relocate library provide marks root first_call evidence linked services D c initial expected
    os a route st locals lab body jump m fuel u x ord eb off op idx dst p sig argv size cells need results addr n log
    Named Entry File Check Runtime Cut Policy Prefix Past Built Site Head Act Dec Family Value Member Miss Test)
    as (tmp & tail & xs & key & Key & Body & Safe).
  exists tmp,tail,xs,key. split; [exact Key|]. split; [exact Body|]. intros svc b Name Supply j v Via.
  destruct (Safe svc b Name Supply j v Via) as (Run & Known & Progress & Account & _).
  split; [exact Run|]. split; [exact Known|]. split; [exact Progress|].
  destruct Account as (ir & Path & SafeAt). exists ir. split; [exact Path|]. intros access Attempt.
  destruct (SafeAt access Attempt) as [Own|[Cap|(R & N & Where & _ & Grant)]]; [now left|right; now left|].
  right. right. exact (conj R (conj N (conj Where (or_intror Grant)))).
Qed.

(** The caller prefix has its own log. The public return condition
    needs depth zero on the actual image log instead. Each explanation
    of that log then has an empty stack of suspended calls. *)
Lemma root_stack locate units first log rest caller D c :
  FunctionImage.explains files locate units V L i first log rest i caller D c ->
  FunctionImage.depth log O -> rest = [].
Proof.
  assert (Size : forall history frames file who footprint call,
    FunctionImage.explains files locate units V L i first history frames file who footprint call ->
    forall n, FunctionImage.depth history n -> length frames = n).
  { intros history frames file who footprint call Explain. induction Explain; intros level Depth;
      inversion Depth; subst; cbn; try reflexivity; try solve [f_equal; now apply IHExplain].
    match goal with H : FunctionImage.depth _ (S _) |- _ => specialize (IHExplain _ H) end.
    now injection IHExplain. }
  intros Explain Depth. apply length_zero_iff_nil. exact (Size _ _ _ _ _ _ Explain _ Depth).
Qed.

Theorem public_return locate units relocate first log rest caller saved origin extra svc D os
    (a : addresses (SelectCrossEdge.rt A) (output_lines os)) q b j v op suf args h k t :
  FunctionImage.explains files locate units V L i first log rest i caller saved origin ->
  FunctionImage.depth log O -> locate (SelectReturn.caller_pc (call_machine first)) = None ->
  root_exit locate relocate extra svc D os a first q b j v ->
  nth_error (SelectCrossEdge.code A) j = Some (Ins op suf args) ->
  FunctionImage.step files locate relocate i j h (Ins op suf args) v =
    Some (FunctionImage.done (Procedure (Amd64Procedure.Returned k)),t) ->
  rest = [] /\ k = SelectReturn.caller_pc (call_machine first) /\
    ServiceImageAccess.delivered raw locate relocate V providers i extra svc D md os a ge first k t q b.
Proof.
  intros Explain Depth Outside Exit At Step.
  pose proof (Exit Outside op suf args h _ t At Step) as Delivery.
  exact (conj (root_stack _ _ _ _ _ _ _ _ Explain Depth) (conj (proj1 Delivery) Delivery)).
Qed.

(** Each push saves the current caller and its argument binding. A
    getter can borrow that caller even in another file. Following the
    saved frames to the bottom recovers the original invocation. *)
Fixpoint bottom (stack : list (@FunctionImage.suspended count * BufferedOrigin.binding))
    (file caller : Fin.t count) D c how first : Prop :=
  match stack with
  | [] => file = i /\ caller = i /\ D = registered_frame (ImageViews.at_file V i) /\
      c = first /\ how = BufferedOrigin.ordinary
  | (frame,previous) :: rest => bottom rest (FunctionImage.owner frame) (FunctionImage.owner frame)
      (FunctionImage.saved frame) (FunctionImage.parent frame) previous first
  end.

Lemma extended_root extra loader locate units relocate first log rest file caller D c how :
  ImageExtended.explains_with (extra:=extra) (loader:=loader) files locate units relocate V L i first
    log rest file caller D c how -> FunctionImage.depth log O ->
  rest = [] /\ file = i /\ caller = i /\ D = registered_frame (ImageViews.at_file V i) /\ c = first /\ how = BufferedOrigin.ordinary.
Proof.
  intro Explain.
  assert (Origin : bottom rest file caller D c how first).
  { induction Explain; [repeat split|..]; exact IHExplain. }
  assert (Size : forall n, FunctionImage.depth log n -> length rest = n).
  { clear Origin. induction Explain; intros level Depth; inversion Depth; subst; cbn; try reflexivity;
      try solve [f_equal; now apply IHExplain].
    match goal with H : FunctionImage.depth _ (S _) |- _ => specialize (IHExplain _ H) end.
    now injection IHExplain. }
  intro Depth. apply Size,length_zero_iff_nil in Depth. subst rest. exact (conj eq_refl Origin).
Qed.

Corollary extended_return extra loader locate units relocate first log rest caller saved origin how svc D os
    (a : addresses (SelectCrossEdge.rt A) (output_lines os)) q b j v op suf args h k t :
  ImageExtended.explains_with (extra:=extra) (loader:=loader) files locate units relocate V L i first
    log rest i caller saved origin how ->
  FunctionImage.depth log O -> locate (SelectReturn.caller_pc (call_machine first)) = None ->
  root_exit locate relocate extra svc D os a first q b j v ->
  nth_error (SelectCrossEdge.code A) j = Some (Ins op suf args) ->
  FunctionImage.step files locate relocate i j h (Ins op suf args) v =
    Some (FunctionImage.done (Procedure (Amd64Procedure.Returned k)),t) ->
  rest = [] /\ k = SelectReturn.caller_pc (call_machine first) /\
    ServiceImageAccess.delivered raw locate relocate V providers i extra svc D md os a ge first k t q b.
Proof.
  intros Explain Depth Outside Exit At Step.
  pose proof (Exit Outside op suf args h _ t At Step) as Delivery.
  destruct (extended_root _ _ _ _ _ _ _ _ _ _ _ _ _ Explain Depth) as [Empty _].
  exact (conj Empty (conj (proj1 Delivery) Delivery)).
Qed.

(** The driver brings the root to its first service with a balanced
    history. That same history explains the caller at every instruction
    up to the next event. The service can change the IR memory without
    pushing a new image frame. *)
Theorem checked_history extra loader locate units relocate library provide marks first evidence linked services initial expected
    os (a : addresses (SelectCrossEdge.rt A) (output_lines os)) (route : routing a)
    st locals lab body jump m fuel u x ord eb off op idx dst p sig argv size cells need results addr n log :
  let D := registered_frame (ImageViews.at_file V i) in let w := active_world V i D in
  let f := fn x in let pc := start os x in let l := cursor f st locals [] lab body jump m fuel in
  let history := ImageExtended.explains_with (extra:=extra) (loader:=loader) files locate units relocate V L i first log in
  SendCut.named (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks i first ->
  JointInvariant.entry (extra:=extra) raw locate units relocate V providers i first i D first BufferedOrigin.ordinary ->
  A = SelectCrossEdge.File md (output_lines os) (SelectCrossEdge.rt A) a ge (SelectCrossEdge.table A) ->
  OpaqueLoader.check files locate i initial expected (ge_opaque ge) = true -> OpaqueSite.runtime a w initial ->
  ServiceCallerCuts.cut extra L w md os a ge route [] first l pc u ->
  policy_of route = policy_of (SendCut.mode (extra:=extra) raw V providers (JointFamilies.ptr arms)
    locate units relocate i first evidence linked services i D BufferedOrigin.ordinary) ->
  FunctionImage.reaches files locate relocate i first log i pc u -> FunctionImage.depth log O ->
  (exists stack caller saved origin how, history stack i caller saved origin how) ->
  locate (SelectReturn.caller_pc (call_machine first)) = None ->
  force_pieces (module_code_allocated md) = Some os -> SelectDriver.site os md x l pc ->
  SelectWindows.real_head body -> SelectDriver.action x = Instruction ord eb off op ->
  SelectDynamicForm.decode op = Some (idx,dst,p,sig,argv,size,cells,need,results) ->
  SelectFamilies.fam_dynamic_for true md x = true ->
  lookup p (view (lo_place (layout_of md) f) st) = Some (WPtr (OpaqueService.pointer addr)) ->
  In addr (ge_opaque ge) -> read_at S64 (bytes initial) (addr + 16) <> sig ->
  ServiceStraight.check os md n x = true ->
  exists tmp tail xs key,
    let q := Ask addr tmp lab (binding_of (context x) dst) argv tail jump xs in
    expected addr 8 = Some key /\ body = Let tmp F CheckFunction [Tmp p] :: code q :: tail /\
    forall svc b, symbol_name b = key -> ServiceBranch.supplies extra svc L w md os a ge route addr b ->
    forall j v, ServiceImageAccess.suffix raw locate relocate V providers i j v pc u ->
      FunctionImage.reaches files locate relocate i first log i j v /\
      recognised (SelectCrossEdge.code A) j /\ FunctionImage.progress files locate relocate i j v /\
      history [] i i D first BufferedOrigin.ordinary /\
      forall stack caller saved origin how, history stack i caller saved origin how ->
        (stack = [] /\ caller = i /\ saved = D /\ origin = first /\ how = BufferedOrigin.ordinary) /\
        (forall op suf args h k t, nth_error (SelectCrossEdge.code A) j = Some (Ins op suf args) ->
          FunctionImage.step files locate relocate i j h (Ins op suf args) v =
            Some (FunctionImage.done (Procedure (Amd64Procedure.Returned k)),t) ->
          stack = [] /\ k = SelectReturn.caller_pc (call_machine first) /\
          ServiceImageAccess.delivered raw locate relocate V providers i extra svc D md os a ge first k t q b) /\
        (forall op suf args h d r t, nth_error (SelectCrossEdge.code A) j = Some (Ins op suf args) ->
          FunctionImage.step files locate relocate i j h (Ins op suf args) v =
            Some (FunctionImage.next d r (Some (FunctionImage.back i d r t)),t) -> False) /\
        dispatch_account extra svc (active_world V i saved) origin os a route q b x eb idx p l pc j v.
Proof.
  intros D w f pc l history Named Entry File Check Runtime Cut Policy Past Depth Explained Outside Built Site Head Act Dec Family Value Member Miss Test.
  destruct (checked_root extra locate units relocate library provide marks i first evidence linked services D first initial expected
    os a route st locals lab body jump m fuel u x ord eb off op idx dst p sig argv size cells need results addr n log
    Named Entry File Check Runtime Cut Policy (ex_intro _ log (conj Past Depth)) Past Built Site Head Act Dec Family Value Member Miss Test)
    as (tmp & tail & xs & key & Key & Body & Safe).
  exists tmp,tail,xs,key. split; [exact Key|]. split; [exact Body|]. intros svc b Name Supply j v Via.
  destruct (Safe svc b Name Supply j v Via) as (Run & Known & Progress & Account & Exit).
  split; [exact Run|]. split; [exact Known|]. split; [exact Progress|].
  split.
  { destruct Explained as (stack & caller & saved & origin & how & Exists).
    destruct (extended_root _ _ _ _ _ _ _ _ _ _ _ _ _ Exists Depth) as (-> & _ & -> & -> & -> & ->).
    exact Exists. }
  intros stack caller saved origin how Explain.
  destruct (extended_root _ _ _ _ _ _ _ _ _ _ _ _ _ Explain Depth) as (Empty & _ & Who & Frame & Call & Binding).
  split; [exact (conj Empty (conj Who (conj Frame (conj Call Binding))))|].
  split.
  - intros o s args h k t At Step. pose proof (Exit Outside o s args h _ t At Step) as Done.
    exact (conj Empty (conj (proj1 Done) Done)).
  - split; [intros o s args h d r t At Step; exact (Exit Outside o s args h _ t At Step)|].
    rewrite Frame,Call. exact Account.
Qed.
End Caller.
