(** Calling a variadic function in another file takes two round trips.
    The caller first asks a [[getter]] for the function's address.
    Then it calls the function and waits for a result in the thread
    buffer. Each trip must return to the right instruction. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRuntime SelectImport SelectRep SelectFile
  SelectCrossEdge SelectIndirectLink FunctionImage ImageViews SelectContext FileCuts NextChoice Located OpenLocated SelectDriver.
From Backend Require NextBranch NextRequest BufferedOrigin SelectRun SelectLibrarySpan SelectThunkPacket
  LinkedIR LinkedRows ExitHistory Ledger SelectCrossProtect PacketRoot ImagePolicy History.
From Backend Require LinkedExact LinkedPacket NextThrough ViewTransport SelectFramedSafety.
From Backend Require Import Amd64AuditDecode Amd64AuditTransfer SelectRouting.
From Backend Require BufferedEvent SelectLibrary OpenIR.
From Backend Require PacketVisit JointInvariant JointFamilies DirectManifest PacketBridge BufferEntry SendCut PushPlan JointPolicy ColdRequest.
Import ListNotations.
Local Open Scope Z_scope.
From Backend Require ChosenCall.
From Backend Require Import ImageExtended.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Send.
Context {count:nat}.
Context {pointer : JointInvariant.test count}.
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
Variable E : OpenIR.effect.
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
Hypothesis Built : forall j, built (files j).
Hypothesis Check : NextChoice.check files provider locate relocate V i site sig = true.
Hypothesis At : label_pc (code A) (SelectLibrarySpan.symbol_for n tag) = Some entry.
Hypothesis Send : SelectLibrarySpan.send_pc (code A) n tag args entry = Some send.

Variable start : id.
Variable first : function_call.
Section Loaded.
Context {loader : option ColdRequest.snapshot}.
Variable chosen : bool.
Variable source : @SendCut.evidence count.
Definition offers_chosen := forall j D' c how k q pc line u name receive,
  getter_route files locate j k q name -> helper_form line = ins0 "call" [plt (getter_symbol (name_text name))] ->
  JointFamilies.Returns.requested raw V providers j D' c how k name line u receive ->
  ChosenCall.offer_with (extra:=extra) (loader:=loader) chosen raw locate units relocate V providers start first source j D' k q how c pc line u receive.
Hypothesis Offer : offers_chosen.
Lemma getter_chosen origin how m x obj : let g := getter_pc entry args in let s := call_machine origin in
  image_linked files locate units relocate -> outside_name (program A) n ->
  imported w n = true -> function_lower w n = Some obj ->
  limit x = limit s -> represents_memory w x m -> pushable files i g x ->
  stack x <= stack s -> limit s - stack_slack <= stack x-8 ->
  file_decode (code A) (ins0 "call" [plt (getter_symbol (name_text n))]) = Some (Basic (Invoke (getter_symbol (name_text n)))) /\
  ChosenCall.remote_with (extra:=extra) (loader:=loader) chosen pointer raw locate units relocate V providers start first source i D how origin g
    (ins0 "call" [plt (getter_symbol (name_text n))]) x (PacketVisit.pair x obj).
Proof.
  intros g s Link Outside Imported Lower Limit Mem Push High Floor.
  destruct (PacketBridge.getter_visit raw units V providers locate relocate i D site sig entry send Built Check At Send
    origin m x obj Link Outside Imported Lower Limit Mem Push High Floor) as (Decode & (j & r & Away) & Visit).
  set (key := getter_symbol (name_text n)) in *.
  set (line := ins0 "call" [plt key]) in *.
  split; [exact Decode|]. exists j,r. split; [exact Away|]. split; [exact Push|]. split.
  - split; [left; right; left; now exists key|]. split; [intros a Form dest Eq; left; eauto|intros [Bad|Bad]; discriminate].
  - destruct (PacketVisit.request _ _ _ _ _ _ _ _ _ _ _ _ _ Away Visit) as (value & G & Form & Request).
    exact (Offer i D origin how j r g line x value _ G Form (or_introl Request)).
Qed.

End Loaded.
Definition offers {loader} := @offers_chosen loader false.
Definition getter_with {loader} := @getter_chosen loader false.
Lemma give_chosen {loader} chosen source : offers_chosen (loader:=loader) chosen source.
Proof.
  intros j d c how k q pc line u name receive Route Form Request log rest v _ AtLine Why _ _.
  exists receive,j,d,c,how. split.
  - destruct Request as [Ordinary|[-> Buffered]].
    + eapply getter_call; eassumption.
    + eapply buffered_getter; eassumption.
  - apply ChosenCall.keep; [intros; left; repeat split|now intros t Reply].
Qed.
Hypothesis Offer : JointFamilies.GetOffer (extra:=extra) raw locate units relocate V providers start first.
Definition getter := @getter_with None (PushPlan.actual (extra:=extra) raw V providers) Offer.
Context (Linked : image_linked files locate units relocate) (Services : direct_services files locate V).
Variable origin : function_call.
Variable how : BufferedOrigin.binding.
Variable result : FileCall.exit_contract.
Variable cut : nat -> bool.
Variable rep : function_call -> lconfig -> nat -> machine -> Prop.
Variable evidence : @SendCut.evidence count.
Section Destination.
Variable route : JointPolicy.policy raw locate relocate V providers i.
Let policy := policy_of (JointPolicy.mode (private:=extra) raw locate units relocate V providers i D how route Linked (Services i)).
Let run (B:file) := SelectRun.tree (addr B) E policy BufferEntry.owned result (env A) (layout_of (program A)) origin cut rep.

Lemma transfer_chosen {loader} (chosen : bool) (B:file) l pc x op suf operands accept (source : @SendCut.evidence count) : let line := Ins op suf operands in
  nth_error (code B) pc = Some line -> permitted BufferEntry.owned (addr B) (layout_of (program A)) origin l x line ->
  ChosenCall.remote_with (extra:=extra) (loader:=loader) chosen pointer raw locate units relocate V providers start first source i D how origin pc line x accept ->
  (JointPolicy.request (private:=extra) raw locate units relocate V providers i D how
    (ChosenCall.policy_with (extra:=extra) (loader:=loader) chosen pointer raw locate units relocate V providers start first source i D) origin pc line x accept ->
    SelectRun.request policy origin pc line x accept) ->
  (forall y, accept y -> run B (cut (S pc)) l (S pc) y) -> run B false l pc x.
Proof.
  intros line Here Access Remote Convert Next.
  refine (SelectRun.transfer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ accept Here Access _ _ _).
  - destruct Remote as (j & r & Away & _).
    change (foreign files locate relocate i line x = Some (j,r)) in Away.
    change (ImagePolicy.leaves files locate relocate i line x = true). unfold ImagePolicy.leaves. now rewrite Away.
  - apply Convert. left. now right.
  - intros y Done _. exists l. split; [constructor 2|now apply Next].
Qed.

Lemma visit_chosen {loader} (chosen : bool) (source : @SendCut.evidence count) (Give : offers_chosen (loader:=loader) chosen source)
    (B:file) l x obj : let g := getter_pc entry args in let s := call_machine origin in
  (forall accept, let line := ins0 "call" [plt (getter_symbol (name_text n))] in
    JointPolicy.request (private:=extra) raw locate units relocate V providers i D how
      (ChosenCall.policy_with (extra:=extra) (loader:=loader) chosen pointer raw locate units relocate V providers start first source i D) origin g line x accept ->
    SelectRun.request policy origin g line x accept) ->
  A = B -> outside_name (program A) n -> imported w n = true -> function_lower w n = Some obj ->
  nth_error (code B) g = Some (ins0 "call" [plt (getter_symbol (name_text n))]) ->
  (S g < List.length (code B))%nat -> cut (S g) = false -> limit x = limit s -> represents_memory w x (lc_mem l) ->
  accessible S64 (stack x-8) x = true -> 8 <= stack x <= stack s -> limit s - stack_slack <= stack x-8 ->
  (forall y, PacketVisit.pair x obj y -> run B false l (S g) y) -> run B false l g x.
Proof.
  intros g s Convert <- Outside Imported Lower Call Bound Quiet Limit Mem Map Range Floor Resume.
  destruct (getter_chosen chosen source Give origin how _ x obj Linked Outside Imported Lower Limit Mem (conj Bound (conj (proj1 Range) Map))
    (proj2 Range) Floor) as [Decode Remote].
  eapply transfer_chosen with (chosen:=chosen) (source:=source); [exact Call| |exact Remote|apply Convert|now rewrite Quiet].
  eexists. split; [exact Decode|]. intros a len need Touch. rewrite file_attempted_basic in Touch. injection Touch as <- <- <-.
  left. left. fold (stack x) s. rewrite wrap_small; [lia|]. pose proof (get_reg_range S64 RSP x). unfold stack in *. lia.
Qed.
Definition transfer_with {loader} := @transfer_chosen loader false.
Definition visit_with {loader} := @visit_chosen loader false.
End Destination.
Let route := JointInvariant.policy_by (extra:=extra) pointer raw locate units relocate V providers start first evidence i D.
Definition transfer := @transfer_with route None.
Definition visit := @visit_with route None (PushPlan.actual (extra:=extra) raw V providers) Offer.
End Send.
End PrivateRoots.
