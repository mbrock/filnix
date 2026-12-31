(** The function header chooses the thread buffer when the fast entry
    is absent. A compiled definition and a library registration then
    differ in how the caller resolves the getter and the indirect call. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Amd64Machine Amd64Flow Amd64ProcedureLoop Amd64File Gimso
  SelectTerms SelectRuntime SelectImport SelectCrossEdge FunctionImage ImageViews NextChoice ImageLibrary.
From Backend Require BufferedOrigin SelectLibrarySpan LinkedIR Joint DirectManifest LibraryOffer SelectSignatures
  LibraryGeneric LibraryMixed SelectLibrary NextBranch SelectOutsideForm ImageRedirect PacketChoice LibraryChoice PacketRoot.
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
Let A := files i.
Let w := active_world V i D.
Let ge := env A.
Definition choice x := exists n sig d args, ImageRedirect.request x = Some (n,sig,d,args) /\
  PacketChoice.route raw locate units relocate V providers library i x = true /\
  ((exists j, provider n = Some j /\ fast_object w n = None) \/
    (Joint.choose_route raw units V providers locate relocate library marks i x = Joint.generic /\
     Joint.grant_roots (extra:=extra) raw units V providers locate relocate library marks i D c BufferedOrigin.ordinary x /\
     provider n = None /\ LibraryMixed.runtime raw V providers locate relocate library i n sig d args = false)).
Definition resolved x site sig := let n := site_name site in let args := site_args site in
  let target := SelectOutsideForm.target n sig in
  exists imports b obj dst, imports n = Some b /\ fast_object w n = None /\ function_lower w n = Some obj /\
    generic_header w obj dst /\ line_at (addr A) dst = None /\ fn_ret (callee b) = Abi.result_ret (site_result site) /\
    find_fn ge n = None /\ external_target ge n = true /\ is_free_name n = false /\
    SelectLibrary.generic_capable (site_result site) args = true /\
    (forall k r, ~ overrides files units i target k r) /\ (forall z, ~ bound_outside files locate units relocate i target z) /\
    ((imports = table A /\ NextChoice.check files provider locate relocate V i site sig = true) \/
     (exists r key g, imports = LibraryGeneric.only ge n r key /\ dst = LibraryMixed.destination r /\
       library i n = Some r /\ external_at (addr A) dst = Some key /\ L ge n = None /\
       symbol_address (rt A) (getter_symbol (name_text n)) = Some g /\ locate g = None /\
       SelectSignatures.grant (extra:=extra) raw locate units relocate V providers library marks i D c BufferedOrigin.ordinary x Joint.generic site)).

Lemma resolve x label d name args rest jump sig entry :
  let site := mkCallSite label d name args rest jump in let target := SelectOutsideForm.target name sig in
  (forall j, built (files j)) -> image_linked files locate units relocate -> NextChoice.loader files provider locate relocate V i site sig ->
  PacketRoot.adapter c = true -> choice x -> ImageRedirect.request x = Some (name,sig,d,args) ->
  label_pc (code A) target = Some entry -> (entry < List.length (code A))%nat -> resolved x site sig.
Proof.
  intros site target All Linker Load Test (n & other & res & params & Req & Route & Cases) Request At InRange.
  rewrite Request in Req. injection Req as <- <- <- <-.
  unfold PacketChoice.route in Route. rewrite Request in Route. fold provider files in Route.
  destruct Cases as [(owner & Own & Fast)|(Kind & Grant & Own & Check)].
  - change (fast_object (shared_world V) name = None) in Fast. rewrite Own,Fast in Route.
    assert (Checked : NextChoice.check files provider locate relocate V i site sig = true) by exact Route.
    destruct (NextBranch.positions raw provider locate relocate V i site sig Checked) as (e & send & Label & Send).
    change (label_pc (code A) target = Some e) in Label. rewrite At in Label. injection Label as <-.
    destruct (NextBranch.static raw provider locate relocate V i site sig entry send All Checked At Send)
      as (j & binding & point & getter & obj & Row & Object & Pin & Owner & Miss & _ & _ & _ &
        (_ & _ & Found & Name & Pc) & _ & _ & _ & Shape & _ & Find & Global & Free & _ & _ & _ & Rel & _).
    rewrite Name in Pc. destruct (Load Checked j obj _ point Owner Pin Found Pc) as [Header _].
    unfold NextChoice.shape,NextChoice.allowed in Shape. rewrite !andb_true_iff in Shape.
    destruct Shape as [[[[[[_ _] Pre] Capable] _] _] _]. destruct (NextChoice.prefix_sound _ _ Pre) as [Ret _].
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
  - rewrite Own in Route. unfold LibraryChoice.check in Route. rewrite Request in Route. fold provider in Route. rewrite Own,Check in Route.
    assert (Evidence : SelectSignatures.grant (extra:=extra) raw locate units relocate V providers library marks i D c BufferedOrigin.ordinary x Joint.generic site)
      by (split; [exact Kind|split; [exact Grant|now exists sig]]).
    unfold Joint.grant_roots in Grant. cbn zeta in Grant. rewrite Kind,Request in Grant.
    unfold BufferedOrigin.buffered in Grant. rewrite Test in Grant. cbn in Grant.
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
      cbn [site site_name] in Rel. unfold target in Rel. rewrite Lab,Rel in Here. now apply Z.eqb_eq in Here. }
    right. exists r,key,g. split; [reflexivity|]. split; [reflexivity|]. split; [exact Spec|]. split; [exact Key|].
    split; [|exact (conj Get (conj Gone Evidence))]. unfold L,NextChoice.links. cbn [site site_name]. rewrite Own. now destruct (find_fn _ _).
Qed.
End Targets.
End PrivateRoots.
