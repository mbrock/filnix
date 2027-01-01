(** The caller reads the generic entry from the function object and
    pushes its return address. The provider returns a packet and an
    account of the local objects it kept alive. *)
From Backend Require BufferedOrigin BufferedPaid BufferedTransmit SelectLibrarySpan SelectThunkPacket
  LinkedIR CallerCut SelectCall LiveReturn JointInvariant JointFamilies Joint DirectManifest SendCut
  BufferEntry PacketVisit SelectRun JointGetter AdapterPacket FastRoom NativeEntry SelectSignatures
  LibraryGeneric LibraryMixed ColdProduce ColdLinked JointPolicy ColdRequest.
From Stdlib Require Import List String ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRuntime SelectImport SelectRep SelectFile
  SelectCrossEdge SelectIndirectLink FunctionImage ImageViews SelectContext FileCuts NextChoice Located OpenLocated SelectDriver
  Amd64AuditDecode Amd64AuditTransfer SelectRouting.
From Stdlib Require Import Relations.
Import ListNotations.
Local Open Scope Z_scope.
From Backend Require ChosenCall.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Send.
Context {count:nat}.
Context {arms : JointFamilies.tests count}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable units : id -> nat.
Variable V : @views count.
Variable providers : list (name * id).
Variable locate : Z -> option (id * nat).
Variable relocate : id -> string -> option Z.
Let provider := DirectManifest.owner providers.
Let files := NextChoice.image raw provider V.
Let L := NextChoice.links files provider.
Let E := LinkedIR.E_link_roots extra L.
Variable i : id.
Variable D : footprint.
Let A := files i.
Let w := active_world V i D.
Variable site : call_site.
Variable sig : sigref.
Let n := site_name site.
Let args := site_args site.
Let tag := sig.
Variable entry send : nat.
Let p := (send + List.length (SelectThunkPacket.setup args))%nat.
Variable start : id.
Variable first : function_call.
Variable evidence : @SendCut.evidence count.
Hypothesis Ordinary : SendCut.ordinary (extra:=extra) raw V providers evidence.
Context (Linked : image_linked files locate units relocate) (Services : direct_services files locate V).
Variable c : function_call.
Variable how : BufferedOrigin.binding.
Variable result : FileCall.exit_contract.
Variable cut : nat -> bool.
Variable rep : function_call -> lconfig -> nat -> machine -> Prop.

Lemma access l u obj dest : let s := call_machine c in
  honest w (rt A) -> function_lower w n = Some obj -> generic_header w obj dest ->
  function_lower w n = Some (get_reg S64 RSI u) -> 8 <= stack u <= stack s -> limit s - stack_slack <= stack u-8 ->
  permitted BufferEntry.owned (addr A) (layout_of (program A)) c l u generic_line.
Proof.
  intros s Honest Lower Header Pin Range Low.
  pose proof (proj1 (linked_functions _ _ Honest _ _ Pin)) as Object.
  rewrite Lower in Pin. injection Pin as ->.
  assert (Addr : effective_address (mkAddress RSI 8) u = get_reg S64 RSI u + 8).
  { unfold effective_address. cbn [address_base address_displacement]. apply wrap_small.
    pose proof (get_reg_range S64 RSI u). destruct Header. lia. }
  exists (Extra (Indirect (mkAddress RSI 8))). split; [reflexivity|]. intros a z rights [Read|[_ Write]].
  - injection Read as <- <- <-. right. left. right. right. right. split; [reflexivity|]. split; [reflexivity|].
    exists n,(get_reg S64 RSI u-16). split; [exact Object|]. cbn [access_address]. rewrite Addr. intuition lia.
  - change (Some (wrap S64 (stack u-8),8,Syntax.Write) = Some (a,z,rights)) in Write.
    rewrite wrap_small in Write by (pose proof (get_reg_range S64 RSP u); unfold stack in *; lia).
    injection Write as <- <- <-. left. left. fold s. intuition lia.
Qed.

Section Loaded.
Context {loader : option ColdRequest.snapshot}.
Variable chosen : bool.
Variable route : JointPolicy.policy raw locate relocate V providers i.
Let policy := policy_of (JointPolicy.mode (private:=extra) raw locate units relocate V providers i D how route Linked (Services i)).
Hypothesis Promote : forall origin pc line u accept,
  JointPolicy.request (private:=extra) raw locate units relocate V providers i D how
    (ChosenCall.policy_with (extra:=extra) (loader:=loader) chosen (JointFamilies.ptr arms) raw locate units relocate V providers start first evidence i D) origin pc line u accept ->
  SelectRun.request policy origin pc line u accept.
Lemma transfer_chosen effect (Erase : LinkedIR.includes effect E) (Exit : SendCut.ordinary_by raw V providers effect evidence) library provide marks
    (G : SendCut.named_with (extra:=extra) (loader:=loader) (arms:=arms) raw V providers locate units relocate library provide marks start first)
    (Return : JointFamilies.packet_return_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first effect)
    (Pop : JointFamilies.Pop (extra:=extra) raw V providers) (B:file) l u b xs F thread childD obj dest :
  let k := address_of (addr B) (S p) in let s := call_machine c in
  JointFamilies.PacketRow_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first i D c how -> A = B -> JointInvariant.entry_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first i D c how ->
  NextChoice.check files provider locate relocate V i site sig = true ->
  label_pc (code B) (SelectLibrarySpan.symbol_for n tag) = Some entry ->
  SelectLibrarySpan.send_pc (code B) n tag args entry = Some send ->
  CallerCut.cut (extra:=extra) raw V providers i D how c l site xs ->
  ChosenCall.sent extra chosen raw V providers i how c site xs (lc_mem l) ->
  In (IFunc (lf_fn (lc_frame l))) (program A) ->
  (find_fn (env A) n = None /\ external_target (env A) n = true /\ is_free_name n = false) ->
  honest w (rt B) -> fn_ret (callee b) = Abi.result_ret (site_result site) ->
  function_lower w n = Some obj -> generic_header w obj dest ->
  BufferedOrigin.generic_ask w (program A) (addr B) (table A) c how site b xs (lc_mem l) p u F thread childD ->
  accessible S64 (stack u-8) u = true -> 8 <= stack u <= stack s -> limit s - stack_slack <= stack u-8 ->
  let run (Y:file) := SelectRun.tree (addr Y) effect policy BufferEntry.owned result (env A) (layout_of (program A)) c cut rep in
  (forall v, AdapterPacket.reply effect w (env A) c l site xs F (rebind w childD) (invoke b xs (lc_mem l) u k) k v ->
    run B (cut (S p)) l (S p) v) -> run B false l p u.
Proof.
  intros k s Child Eq Entry Check At Send Cut Sent Member Target Honest Ret Lower Header Ask Page Range Low tree Next.
  subst B. pose proof G as (Built & _ & _ & _ & Laws & _ & _ & _ & _ & Load & _).
  pose proof Ask as (_ & _ & _ & Pin & _ & _ & _ & Call & _ & _ & _ & Bound & _).
  destruct (BufferedTransmit.adapter_chosen (extra:=extra) raw units V providers locate relocate effect Erase i D how site sig entry send Built Check (Load i site sig)
    At Send start first evidence Exit chosen library provide marks G Return Pop c l u b xs F thread childD Child Cut Sent Ask (conj Bound (conj (proj1 Range) Page)))
    as (j & Owner & Remote).
  refine (JointGetter.transfer_chosen (extra:=extra) (pointer:=JointFamilies.ptr arms) raw units V providers locate relocate effect i D start first Linked Services c how
    result cut rep route chosen A l p u _ _ _ _ evidence Call _ Remote (Promote _ _ _ _ _) _).
  - exact (access l u obj dest Honest Lower Header Pin Range Low).
  - intros v [_ (o & t & Packet & Receipt)]. apply Next.
    destruct (SendCut.live_with (extra:=extra) raw V providers i locate units relocate start first D c how
      l site xs (SendCut.named_image_with _ _ _ _ _ _ _ _ _ _ _ G) Entry Cut Target) as (_ & _ & Live).
    destruct Receipt as (Accepted & Paid & More).
    destruct (LiveReturn.resume (extra:=extra) raw V providers i D c l site xs o t Live
      (conj (conj (Erase _ _ _ _ _ _ (proj1 Accepted)) (proj2 Accepted)) (conj Paid More))) as [Bank Keep].
    destruct Packet as (fr & fuel & ir & K & ro & arrays & _ & _ & _ & _ & _ & _ & _ & _ & _ & Rest & Parents & Words &
      Heap & Lock & Back & Limit & Slots & Held).
    destruct (Words (site_result site) Ret) as [Zero Payload].
    exists o,t,K,ro,arrays. split; [exact Rest|]. split; [exact Parents|]. split; [now apply SelectCall.clear_bit|].
    split; [exact (SelectLibrarySpan.compiled_reply Payload)|].
    repeat (split; [assumption|]). intros Has _.
    apply (FastRoom.pending c w _ _ Paid); [apply (proj1 (Laws i))|apply (proj2 (Laws i))]; eexists; split; eassumption.
Qed.
Lemma library_call_with effect (Project : LinkedIR.includes (ColdLinked.framed extra L) effect) library provide marks
    (G : SendCut.named_with (extra:=extra) (loader:=loader) (arms:=arms) raw V providers locate units relocate library provide marks start first)
    (Generic : JointFamilies.Generic (extra:=extra) raw locate units relocate V providers library marks start first Linked Services (JointFamilies.ptr arms))
    (B:file) x l u b xs F thread childD r obj key :
  let k := address_of (addr B) (S p) in let s := call_machine c in
  A = B -> JointInvariant.entry_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first i D c how ->
  SelectSignatures.grant (extra:=extra) raw locate units relocate V providers library marks i D c how x Joint.generic site ->
  library i n = Some r -> external_at (addr B) (LibraryMixed.destination r) = Some key ->
  CallerCut.cut (extra:=extra) raw V providers i D how c l site xs ->
  In (IFunc (lf_fn (lc_frame l))) (program A) -> L (env A) n = None ->
  (find_fn (env A) n = None /\ external_target (env A) n = true /\ is_free_name n = false) ->
  honest w (rt B) -> function_lower w n = Some obj -> generic_header w obj (LibraryMixed.destination r) ->
  BufferedOrigin.generic_ask w (program A) (addr B) (LibraryGeneric.only (env A) n r key) c how site b xs (lc_mem l) p u F thread childD ->
  8 <= stack u <= stack s -> limit s - stack_slack <= stack u-8 ->
  let run (Y:file) := SelectRun.tree (addr Y) effect policy BufferEntry.owned result (env A) (layout_of (program A)) c cut rep in
  (forall v, AdapterPacket.reply effect w (env A) c l site xs F (rebind w childD) (invoke b xs (lc_mem l) u k) k v ->
    run B (cut (S p)) l (S p) v) -> run B false l p u.
Proof.
  intros k s Eq Entry Grant Spec Ext Cut Member Miss Target Honest Lower Header Ask Range Low tree Next. subst B.
  pose proof Ask as (_ & _ & _ & Pin & _ & _ & _ & Call & _).
  pose proof (NativeEntry.binding_with (extra:=extra) _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Entry)) as Tie.
  destruct (Generic i D c how x site b xs _ p u F thread childD r obj key Grant Tie Spec Lower Ext Ask)
    as (_ & _ & Stay & Step).
  eapply SelectRun.local_step; [exact Call|left; exact (access l u obj _ Honest Lower Header Pin Range Low)|exact Stay| | |].
  - intros h j v _ Go. specialize (Step h). cbn zeta in Step. fold provider files A in Step.
    change (file_step (addr A) h p generic_line u = Some (Amd64File.Go j,v)) in Go. rewrite Go in Step.
    destruct Step as [(y & Eq & o & t & Delivery & Safe)|(why & Bad & _)]; [|discriminate]. injection Eq as -> ->.
    exists l. split; [apply rt_refl|]. apply Next.
    destruct (BufferedPaid.receive_with (extra:=extra) raw locate units relocate V providers i D c how library provide marks start first l site xs o t
      G Entry Cut Member Miss Target (proj1 (proj1 Safe))) as (_ & Paid & Keep & Bank & Pending).
    destruct (ColdProduce.accept extra L _ _ _ _ _ _ Miss Safe) as [Strong Boundary].
    assert (Accepted : LinkedIR.accepted effect (env A) site xs (lc_mem l) o t)
      by exact (conj (Project _ _ _ _ _ _ Strong) Boundary).
    destruct Delivery as (K & ro & arrays & _ & Rest & Parents & Bit & Words & Heap & Lock & Back & Limit & Slots & Held & _).
    exists o,t,K,ro,arrays. repeat (split; [assumption|]). exact Pending.
  - intros h why v _ Halt. specialize (Step h). cbn zeta in Step. fold provider files A in Step.
    change (file_step (addr A) h p generic_line u = Some (Amd64File.Halt why,v)) in Halt. rewrite Halt in Step.
    destruct Step as [(y & Bad & _)|(reason & Eq & Stop)]; [discriminate|]. injection Eq as -> ->. now left.
  - intros h _. destruct (Step h) as [(v & Go & _)|(why & Halt & _)]; eauto.
Qed.
End Loaded.
Definition transfer_with {loader} route Promote effect Erase Exit library provide marks G Return Pop B l u b xs F thread childD obj dest Child Eq Entry Check At Send Cut :=
  @transfer_chosen loader false route Promote effect Erase Exit library provide marks G Return Pop B l u b xs F thread childD obj dest Child Eq Entry Check At Send Cut ltac:(intros; discriminate).
Let route := JointInvariant.policy_by (extra:=extra) (JointFamilies.ptr arms) raw locate units relocate V providers start first evidence i D.
Definition transfer_by := @transfer_with None route (fun _ _ _ _ _ ask => ask).
Definition transfer := transfer_by E (fun _ _ _ _ _ _ h => h)
  (SendCut.ordinary_return (extra:=extra) raw V providers evidence Ordinary).
Definition framed_transfer := transfer_by (ColdLinked.framed extra L) (ColdLinked.linked extra L).
Definition library_call_by := @library_call_with None route.
Definition library_call := library_call_by E (ColdLinked.linked extra L).
Definition framed_call := library_call_by (ColdLinked.framed extra L) (fun _ _ _ _ _ _ h => h).
End Send.

(** The runtime getter uses the same pair of registers as a getter
    in another file. Its call requires an aligned stack. *)
Local Open Scope string_scope.
Lemma local_getter {rt code} (a : addresses rt code) (mode : routing a) E w ge lo c cut rep result n obj l g x :
  let s := call_machine c in let line := ins0 "call" [plt (getter_symbol (name_text n))] in
  let run := run_by mode (OutsideStep:=E) BufferEntry.owned result ge lo cut rep c in
  honest w rt -> function_lower w n = Some obj -> label_pc code (getter_symbol (name_text n)) = None ->
  stays mode line x -> nth_error code g = Some line -> cut (S g) = false -> represents_memory w x (lc_mem l) ->
  accessible S64 (stack x-8) x = true -> 8 <= stack x <= stack s -> limit s - stack_slack <= stack x-8 ->
  stack x mod 16 = 0 -> imported w n = true ->
  (forall y, PacketVisit.pair x obj y -> run false l (S g) y) -> run false l g x.
Proof.
  intros s line run Honest Pin NoGetter Stay At Quiet Mem Page Range Floor Align Import Next.
  destruct (external_get _ _ Honest n obj x _ Import Pin Mem Align (proj1 Range) Page) as (y & Call & Pair).
  eapply routed_line; [exact At|exact Stay| |].
  - exists (Basic (Invoke (getter_symbol (name_text n)))). split.
    + unfold file_decode. change (local_call _ _) with (label_pc code (getter_symbol (name_text n))). now rewrite NoGetter.
    + intros p len need Touch. rewrite file_attempted_basic in Touch. injection Touch as <- <- <-.
      left. left. fold (stack x) s. rewrite wrap_small; [lia|]. pose proof (get_reg_range S64 RSP x). unfold stack in *. lia.
  - intro h. pose proof (external_plt a h g _ x NoGetter ltac:(discriminate) ltac:(discriminate)) as Step.
    change (file_step a h g line x = helper_result rt g (getter_symbol (name_text n)) x) in Step.
    unfold line,ins0,helper_result in Step. rewrite Step,Call,Quiet. exists l. split; [apply rt_refl|now apply Next].
Qed.
End PrivateRoots.
