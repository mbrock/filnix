(** The function header chooses the thread buffer when the fast entry
    is absent. A compiled definition and a library registration then
    differ in how the caller resolves the getter and the indirect call. *)
From Backend Require BufferedOrigin Joint JointItems OutsideCases DirectManifest LibraryOffer SelectSignatures LibraryGeneric SelectLibrarySpan
  LibraryMixed SelectLibrary NextBranch SelectOutsideForm ImageRedirect PacketChoice LibraryChoice.
From Stdlib Require Import List String Bool ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Amd64Machine Amd64Flow Amd64ProcedureLoop Amd64File Gimso
  SelectTerms SelectRuntime SelectImport SelectCrossEdge FunctionImage ImageViews NextChoice ImageLibrary.
Import ListNotations.
Local Open Scope Z_scope.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Targets.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable library : id -> LibraryOffer.manifest.
Variable marks : id -> bool.
Let provider := DirectManifest.owner providers.
Let files := NextChoice.image raw provider V.
Let L := NextChoice.links files provider.
Variable i : id.
Variable D : footprint.
Variable c : function_call.
Variable how : BufferedOrigin.binding.
Let A := files i.
Let w := active_world V i D.
Let ge := env A.
Definition choice x := exists n tag d args, PacketChoice.packet_request x = Some (n,tag,d,args) /\
  PacketChoice.route raw locate units relocate V providers library i x = true /\
  ((exists j, provider n = Some j /\ fast_object w n = None) \/
    (exists sig, tag = SigNumber sig /\ Joint.choose_route raw units V providers locate relocate library marks i x = Joint.generic /\
     Joint.grant_roots (extra:=extra) raw units V providers locate relocate library marks i D c how x /\
     provider n = None /\ LibraryMixed.runtime raw V providers locate relocate library i n sig d args = false)).
(** The buffered callers share a route decision. Only a packet sent to
    a compiled provider can use a label with two signature codes. *)
Let md := program A.
Let choose := Joint.choose_route raw units V providers locate relocate library marks i.
Let packet := PacketChoice.route raw locate units relocate V providers library i.
Let grant := Joint.grant_roots (extra:=extra) raw units V providers locate relocate library marks i D c how.
Definition named os x := SelectFamilies.thunk_with true true false false md x = true /\
  SelectDriver.resumes os md x = [] /\ grant x /\
  (choice x \/ exists n sig d args, ImageRedirect.request x = Some (n,sig,d,args) /\
    ((choose x = Joint.thunk /\ provider n = None /\ LibraryMixed.runtime raw V providers locate relocate library i n sig d args = true) \/
     (choose x = Joint.redirect /\ Redirect.extra raw locate relocate V providers library i x = true) \/
     (packet x = true /\ exists j pair, provider n = Some j /\ fast_object (shared_world V) n = Some pair))).
Lemma split_named os x (P:Prop) : In x (SelectDriver.items md) -> grant x ->
  (choose x <> Joint.internal /\ choose x <> Joint.reject /\ SelectDriver.resumes os md x = []) ->
  (SelectDriver.resumes os md x = [] -> choose x = Joint.release -> SelectFamilies.fam_free md x = true -> P) ->
  (named os x -> P) -> P.
Proof.
  intros X Grant Other Free Named.
  apply (OutsideCases.split_route raw units V providers locate relocate library marks i os x _ Other Free).
  - intros n r k d args j Resume Test Req Way Route Own Miss Edge. apply Named.
    split; [exact Test|]. split; [exact Resume|]. split; [exact Grant|]. left.
    exists n,(SigNever r k),d,args. split; [exact Req|]. split; [exact Route|]. left. now exists j.
  - intros n sig d args Resume Test Req Cases. apply Named.
    split; [exact (JointItems.extended md x X Test)|]. split; [exact Resume|]. split; [exact Grant|].
    assert (Full : PacketChoice.packet_request x = Some (n,SigNumber sig,d,args)).
    { rewrite PacketChoice.numeric in Req. destruct (PacketChoice.packet_request x) as [[[[name [|]] dst] ys]|]; inversion Req; reflexivity. }
    destruct Cases as [(_ & Route & j & Own & _)|[(Way & _ & Own & Run)|[(Way & Route & Own & Run)|(Way & _ & Extra)]]].
    + destruct (fast_object (shared_world V) n) as [pair|] eqn:Obj.
      * right. exists n,sig,d,args. split; [exact Req|]. right; right. split; [exact Route|now exists j,pair].
      * left. exists n,(SigNumber sig),d,args. split; [exact Full|]. split; [exact Route|]. left. now exists j.
    + right. exists n,sig,d,args. split; [exact Req|]. left. auto.
    + left. exists n,(SigNumber sig),d,args. split; [exact Full|]. split; [exact Route|]. right. exists sig. auto.
    + right. exists n,sig,d,args. split; [exact Req|]. right; left. auto.
Qed.
Definition resolved x site sig := let n := site_name site in let args := site_args site in
  let target := SelectLibrarySpan.symbol_for n sig in
  exists imports b obj dst, imports n = Some b /\ fast_object w n = None /\ function_lower w n = Some obj /\
    generic_header w obj dst /\ line_at (addr A) dst = None /\ fn_ret (callee b) = Abi.result_ret (site_result site) /\
    find_fn ge n = None /\ external_target ge n = true /\ is_free_name n = false /\
    SelectLibrarySpan.capable sig (site_result site) args = true /\
    (forall k r, ~ overrides files units i target k r) /\ (forall z, ~ bound_outside files locate units relocate i target z) /\
    ((imports = table A /\ NextChoice.check files provider locate relocate V i site sig = true) \/
     (exists r key g, imports = LibraryGeneric.only ge n r key /\ dst = LibraryMixed.destination r /\
       library i n = Some r /\ external_at (addr A) dst = Some key /\ L ge n = None /\
       symbol_address (rt A) (getter_symbol (name_text n)) = Some g /\ locate g = None /\
       SelectSignatures.grant (extra:=extra) raw locate units relocate V providers library marks i D c how x Joint.generic site /\
       exists z, sig = SigNumber z)).

Lemma resolve x label d name args rest jump sig entry :
  let site := mkCallSite label d name args rest jump in let target := SelectLibrarySpan.symbol_for name sig in
  (forall j, built (files j)) -> image_linked files locate units relocate -> NextChoice.loader files provider locate relocate V i site sig ->
  BufferedOrigin.buffered c = true -> choice x -> PacketChoice.packet_request x = Some (name,sig,d,args) ->
  label_pc (code A) target = Some entry -> (entry < List.length (code A))%nat -> resolved x site sig.
Proof.
  intros site target All Linker Load Test (n & other & res & params & Req & Route & Cases) Request At InRange.
  rewrite Request in Req. injection Req as <- <- <- <-.
  unfold PacketChoice.route in Route. rewrite Request in Route. fold provider files in Route.
  destruct Cases as [(owner & Own & Fast)|(z & -> & Kind & Grant & Own & Check)].
  - change (fast_object (shared_world V) name = None) in Fast. rewrite Own,Fast in Route.
    assert (Checked : NextChoice.check files provider locate relocate V i site sig = true) by exact Route.
    destruct (NextBranch.positions raw provider locate relocate V i site sig Checked) as (e & send & Label & Send).
    change (label_pc (code A) target = Some e) in Label. rewrite At in Label. injection Label as <-.
    destruct (NextBranch.static raw provider locate relocate V i site sig entry send All Checked At Send)
      as (j & binding & point & getter & obj & Row & Object & Pin & Owner & Miss & _ & _ & _ &
        (_ & _ & Found & Name & Pc) & _ & _ & _ & Shape & _ & Find & Global & Free & _ & _ & _ & Rel & Symbol).
    rewrite Name in Pc. destruct (Load Checked j obj _ point Owner Pin Found Pc) as [Header _].
    unfold NextChoice.shape,NextChoice.allowed in Shape. rewrite !andb_true_iff in Shape.
    destruct Shape as [[[[[[_ _] Pre] Eligible] _] _] _]. destruct (NextChoice.prefix_sound _ _ Pre) as [Ret _].
    assert (Capable : SelectLibrarySpan.capable sig d args = true).
    { cbn [site site_result site_args] in Symbol,Eligible.
      destruct sig; cbn [SelectLibrarySpan.capable]; unfold SelectLibrary.generic_capable,SelectLibrary.long_capable in Eligible |- *;
        rewrite Symbol in Eligible |- *; now rewrite ?orb_false_r in Eligible. }
    change (relocate i target = Some (address_of (addr A) entry)) in Rel.
    exists (table A),binding,obj,(address_of (addr (files j)) point).
    split; [exact Row|]. split; [exact Object|]. split; [exact Pin|]. split; [exact Header|]. split; [exact Miss|].
    split; [exact Ret|]. split; [exact Find|]. split; [exact Global|]. split; [exact Free|]. split; [exact Capable|].
    split.
    { intros k r Over. pose proof (proj1 Over) as Ne.
      destruct (proj1 Linker i target) as [(j' & q' & _ & [_ Apart] & Rel' & Only)|[[No _]|(z & h & key & _ & No & _)]].
      - destruct (Only k r Over) as [<- <-]. rewrite Rel in Rel'. injection Rel' as Same.
        change (address_of (addr A) entry = address_of (addr (files k)) r) in Same.
        destruct (Amd64File.covers _ _ (addr A) entry InRange) as (dst & Line & _).
        rewrite Same in Line. unfold A in Line. rewrite (Apart i (not_eq_sym Ne)) in Line. discriminate.
      - now apply (No k r).
      - now apply (No k r). }
    split; [|now left]. intros z (h & key & (_ & _ & Target') & _ & Rel' & Diff & _).
    change (label_pc (code A) target = Some h) in Target'. rewrite At in Target'. injection Target' as <-.
    change (relocate i target = Some z) in Rel'. rewrite Rel in Rel'. injection Rel' as <-. now elim Diff.
  - rename z into sig. pose proof (PacketChoice.numeric x) as Numeric. rewrite Request in Numeric.
    clear Request. rename Numeric into Request. cbn iota in Request.
    rewrite Own in Route. unfold LibraryChoice.check in Route. rewrite Request in Route. fold provider in Route. rewrite Own,Check in Route.
    assert (Evidence : SelectSignatures.grant (extra:=extra) raw locate units relocate V providers library marks i D c how x Joint.generic site)
      by (split; [exact Kind|split; [exact Grant|now exists sig]]).
    unfold Joint.grant_roots in Grant. cbn zeta in Grant. rewrite Kind,Request in Grant.
    rewrite Test in Grant. cbn in Grant.
    change (LibraryGeneric.check raw locate relocate V providers library i name sig d args = true) in Route.
    unfold LibraryGeneric.check in Route. fold provider in Route. rewrite Own in Route.
    destruct (library i name) as [r|] eqn:Spec; [|discriminate].
    destruct (fast_object _ _) eqn:Fast; [discriminate|]. destruct (function_lower _ _) as [obj|] eqn:Obj; [|discriminate].
    destruct (find_fn _ _) eqn:Find; [discriminate|]. destruct (symbol_address _ _) as [g|] eqn:Get; [|discriminate].
    destruct (locate (LibraryMixed.destination r)) eqn:Out; [discriminate|]. destruct (locate g) eqn:Gone; [discriminate|].
    destruct (line_at _ _) eqn:Line; [discriminate|]. destruct (external_at _ _) as [key|] eqn:Key; [|discriminate].
    destruct (reporter_reason _) eqn:Report; [discriminate|]. rewrite !andb_true_iff in Route.
    destruct Route as [[[[[[[[_ _] _] Types] Ext] Free] Cap] Absent] Here]. apply negb_true_iff in Free.
    destruct (Grant r obj key Spec Obj Key) as [Header _].
    unfold LibraryGeneric.compatible in Types. apply andb_true_iff in Types as [Ret _]. destruct (DirectManifest.ret_dec _ _) in Ret; [|discriminate].
    exists (LibraryGeneric.only ge name r key),(LibraryGeneric.binding_for ge name r key),obj,(LibraryMixed.destination r).
    split; [unfold LibraryGeneric.only; cbn [site site_name]; now rewrite term_eqb_refl|].
    split; [exact Fast|]. split; [exact Obj|]. split; [exact Header|]. split; [exact Line|]. split; [assumption|].
    split; [exact Find|]. split; [exact Ext|]. split; [exact Free|]. split; [exact Cap|]. split.
    { intros j q (_ & _ & _ & Public & _). pose proof (ImageLibrary.every_at _ Absent j) as H.
      apply andb_true_iff in H as [_ H]. apply negb_true_iff in H. apply Bool.not_true_iff_false in H. apply H.
      apply existsb_exists. eexists. split; [exact Public|apply String.eqb_refl]. }
    split.
    { intros z (p & k & (_ & _ & Lab) & _ & Rel & Diff & _).
      unfold ImageLibrary.local_entry in Here. change (label_pc (code (DirectManifest.image raw V providers i)) (SelectOutsideForm.target name sig) = Some p) in Lab.
      change (relocate i (SelectOutsideForm.target name sig) = Some z) in Rel. rewrite Lab,Rel in Here. now apply Z.eqb_eq in Here. }
    right. exists r,key,g. split; [reflexivity|]. split; [reflexivity|]. split; [exact Spec|]. split; [exact Key|].
    split; [|exact (conj Get (conj Gone (conj Evidence (ex_intro _ sig eq_refl))))].
    unfold L,NextChoice.links. cbn [site site_name]. rewrite Own. now destruct (find_fn _ _).
Qed.
End Targets.
End PrivateRoots.
