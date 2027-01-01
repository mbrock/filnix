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
From Backend Require PacketManifest PacketVisit PacketSend PacketAccessChange.
From Backend Require JointInvariant JointFamilies CallerCut Joint LibraryOffer.
From Backend Require BufferedTransmit SendCut.
From Backend Require PacketBridge.
Import ListNotations.
Local Open Scope Z_scope.
From Backend Require ChosenCall ColdRequest JointPolicy FixedPolicy ColdGetterVisit.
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
Variable start : id.
Variable first : function_call.
Variable Linker : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Variable evidence : @SendCut.evidence count.
Let pol := policy_of (SendCut.mode (extra:=extra) raw V providers (JointFamilies.ptr arms) locate units relocate start first evidence Linker Services i D BufferedOrigin.ordinary).
Definition getters := forall c pc name u accept, let line := ins0 "call" [plt (getter_symbol (name_text name))] in
  JointInvariant.request (extra:=extra) (JointFamilies.ptr arms) raw locate units relocate V providers start first i D BufferedOrigin.ordinary c pc line u accept ->
  SelectRun.request pol c pc line u accept.
End Send.
End PrivateRoots.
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
Variable i : id.
Variable D : footprint.
Let A := files i.
Let w := active_world V i D.
Variable start : id.
Variable first : function_call.
Variable loader : option ColdRequest.snapshot.
Variable evidence : @SendCut.evidence count.
Let E := FixedPolicy.effect loader extra L.
Variable Linker : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Let pol := policy_of (JointPolicy.mode (private:=extra) raw locate units relocate V providers i D BufferedOrigin.ordinary (FixedPolicy.policy (extra:=extra) loader raw locate units relocate V providers start first i D (JointFamilies.ptr arms) evidence) Linker (Services i)).
Variable site : call_site.
Variable sig : sigref.
Let n := site_name site.
Let args := site_args site.
Let tag := sig.
Variable entry send : nat.
Let p := (send + List.length (SelectThunkPacket.setup args))%nat.
Hypothesis Built : forall j, built (files j).
Hypothesis Check : NextChoice.check files provider locate relocate V i site sig = true.
Hypothesis Load : NextChoice.loader files provider locate relocate V i site sig.
Hypothesis At : label_pc (code A) (SelectLibrarySpan.symbol_for n tag) = Some entry.
Hypothesis Send : SelectLibrarySpan.send_pc (code A) n tag args entry = Some send.
Let static := NextBranch.static raw provider locate relocate V i site sig entry send Built Check At Send.

Variable origin : function_call.
Variable result : FileCall.exit_contract.
Variable cut : nat -> bool.
Variable rep : function_call -> lconfig -> nat -> machine -> Prop.
Let lo := layout_of (program A).
Let ge := env A.
Let run (B : file) := SelectRun.tree (addr B) E pol FileCall.owned result ge lo origin cut rep.
Lemma getter_with (B : file) l x obj : let g := getter_pc entry args in let s := call_machine origin in
  A = B -> image_linked files locate units relocate -> outside_name (program A) n ->
  imported w n = true -> function_lower w n = Some obj ->
  nth_error (code B) g = Some (ins0 "call" [plt (getter_symbol (name_text n))]) ->
  (S g < List.length (code B))%nat -> cut (S g) = false -> limit x = limit s -> represents_memory w x (lc_mem l) ->
  accessible S64 (stack x-8) x = true -> 8 <= stack x <= stack s -> limit s - stack_slack <= stack x-8 ->
  (forall y, PacketVisit.pair x obj y -> run B false l (S g) y) -> run B false l g x.
Proof.
  intros g s <- Link Outside Imported Lower Call Bound Quiet Limit Mem Map Range Floor Resume.
  destruct (PacketBridge.getter_visit raw units V providers locate relocate i D site sig entry send Built Check At Send origin _ _ _ Link Outside Imported Lower Limit Mem (conj Bound (conj (proj1 Range) Map))
    (proj2 Range) Floor) as (Decode & (j & r & Away) & Visit).
  set (key := getter_symbol (name_text n)) in *.
  set (line := ins0 "call" [plt key]) in *.
  eapply SelectRun.transfer with (accept:=PacketVisit.pair x obj); [exact Call| | | |].
  - exists (Basic (Invoke key)). split; [exact Decode|].
    + intros a len need Touch. rewrite file_attempted_basic in Touch. injection Touch as <- <- <-.
      left. left. fold (stack x) s. rewrite wrap_small; [lia|]. pose proof (get_reg_range S64 RSP x). unfold stack in *. lia.
  - change (ImagePolicy.leaves files locate relocate i line x = true). unfold ImagePolicy.leaves. fold provider files n key line in Away; now rewrite Away.
  - apply (FixedPolicy.previous (extra:=extra) loader raw locate units relocate V providers start first i D (JointFamilies.ptr arms) evidence BufferedOrigin.ordinary). left. right. exists j,r. split; [exact Away|]. split; [exact (conj Bound (conj (proj1 Range) Map))|]. split.
    + split; [left; right; left; now exists key|]. split; [intros a Form dest Eq; left; eauto|intros [Bad|Bad]; discriminate].
    + destruct (PacketVisit.request _ _ _ _ _ _ _ _ _ _ _ _ _ Away Visit) as (value & G & Form & Request).
      exact (ColdGetterVisit.chosen (extra:=extra) (loader:=loader) raw locate units relocate V providers start first (FixedPolicy.keep loader) evidence i D origin BufferedOrigin.ordinary j r g line x value _ G Form (or_introl Request)).
  - intros y Pair _. exists l. split; [constructor 2|rewrite Quiet; now apply Resume].
Qed.

Variable library : id -> LibraryOffer.manifest.
Variable provide : id -> name -> bool.
Variable marks : id -> bool.
Hypothesis Gates : SendCut.named_with (loader:=loader) (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks start first.
Hypothesis ChildRow : JointFamilies.PacketRow_with (loader:=loader) (extra:=extra) raw locate units relocate V providers start first i D origin BufferedOrigin.ordinary.
Hypothesis Exit : SendCut.ordinary_by raw V providers E evidence.
Hypothesis Return : JointFamilies.packet_return_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first E.
Hypothesis Pop : JointFamilies.Pop (extra:=extra) raw V providers.
Lemma handoff_with (B : file) l u b xs F thread childD :
  let c := invoke b xs (lc_mem l) u (address_of (addr B) (S p)) in
  let base := get_reg S64 RSI u in let s := call_machine origin in
  A = B -> honest w (rt A) -> SelectRuntime.ready w (program A) origin ->
  CallerCut.cut (extra:=extra) raw V providers i D BufferedOrigin.ordinary origin l site xs ->
  ChosenCall.sent extra (FixedPolicy.keep loader) raw V providers i BufferedOrigin.ordinary origin site xs (lc_mem l) ->
  SelectLibrary.generic_ask w (program A) (addr B) (table A) origin site b xs (lc_mem l) p u F thread childD ->
  (S p < List.length (code B))%nat -> accessible S64 (stack u-8) u = true ->
  limit (call_machine origin) - stack_slack <= stack u - 8 -> 8 <= stack u <= stack (call_machine origin) ->
  (forall j v o t, provider n = Some j ->
    PacketRoot.packet_delivery E (fun K => SelectFramedSafety.returned_slots (rebind w childD) F c v K t)
      F (rebind w childD) (env (files j)) c (address_of (addr B) (S p)) v o t ->
    Joint.receipt_by raw V providers E i D l site xs o t ->
    ImagePolicy.prefix files locate relocate i origin (S p) v ->
    exists next, open_lreachable E ge lo l next /\ run B (cut (S p)) next (S p) v) -> run B false l p u.
Proof.
  intros c base s <- Honest Ready Cut Sent Ask Len Map Low Range Resume.
  assert (Push : pushable files i p u) by exact (conj Len (conj (proj1 Range) Map)).
  apply (proj2 (BufferedOrigin.generic_ask_fixed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (BufferedEvent.fixed _ _ _ Ready))) in Ask.
  destruct (BufferedTransmit.adapter_chosen (extra:=extra) (loader:=loader) raw units V providers locate relocate E (FixedPolicy.erase loader extra L) i D BufferedOrigin.ordinary site sig entry send Built Check Load At Send start first evidence
    Exit (FixedPolicy.keep loader) library provide marks Gates Return Pop origin l u b xs F thread childD ChildRow Cut Sent Ask Push) as (j & Owner0 & Remote).
  pose proof Remote as (dst0 & q & Away & _).
  set (m:=lc_mem l) in *.
  destruct Ask as (Row & _ & Member & Pin & Mem & Access & _ & Call & Test & Room & Cont & _ & Context & Source & Cells & Reg).
  eapply SelectRun.transfer with (accept:=BufferedTransmit.answer raw V providers E i D site send origin l u b xs F childD j); [exact Call| | | |].
  - pose proof (proj1 (linked_functions _ _ Honest _ _ Pin)) as Object.
    destruct static as (dst & binding & point & r & obj & _ & _ & Lower & Owner & _ & _ & _ & _ & (_ & _ & Found & Label & Pc) & _).
    rewrite Label in Pc. destruct (Load Check dst obj (callee binding) point Owner Lower Found Pc) as [[Bound _] _].
    change (function_lower w n = Some obj) in Lower. fold n in Pin. rewrite Pin in Lower. injection Lower as <-.
    assert (Addr : effective_address (mkAddress RSI 8) u = base+8).
    { unfold effective_address. cbn [address_base address_displacement]. apply wrap_small.
      unfold base. pose proof (get_reg_range S64 RSI u). lia. }
    assert (Decode : file_decode (code A) generic_line = Some (Extra (Indirect (mkAddress RSI 8)))) by reflexivity.
    exists (Extra (Indirect (mkAddress RSI 8))). split; [exact Decode|]. intros a z rights [Read|[_ Write]].
    + injection Read as <- <- <-. right. left. right. right. right. split; [reflexivity|]. split; [reflexivity|].
      exists n,(base-16). split; [exact Object|]. cbn [access_address]. rewrite Addr. intuition lia.
    + change (Some (wrap S64 (stack u-8),8,Syntax.Write) = Some (a,z,rights)) in Write.
      rewrite wrap_small in Write by (destruct Push as [_ [P _]]; pose proof (get_reg_range S64 RSP u); unfold stack in *; lia).
      injection Write as <- <- <-. left. left. unfold s in *. intuition lia.
  - change (ImagePolicy.leaves files locate relocate i generic_line u = true). unfold ImagePolicy.leaves. fold provider files in Away. now rewrite Away.
  - apply (FixedPolicy.previous (extra:=extra) loader raw locate units relocate V providers start first i D (JointFamilies.ptr arms) evidence BufferedOrigin.ordinary). left. right. exact Remote.
  - intros v [Slots (o & t & Done & Receipt)] Prefix. exact (Resume j v o t Owner0 Done Receipt Prefix).
Qed.
End Send.
End PrivateRoots.
