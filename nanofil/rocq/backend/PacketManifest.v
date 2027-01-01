(** A file can import both ordinary functions and functions that take
    their arguments in a thread buffer. We check the latter at their
    call sites and show that the former keep their original bindings. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Flow Amd64ProcedureLoop Amd64File Gimso SelectTerms
  SelectRuntime SelectImport SelectCrossEdge FunctionImage ImageViews SelectCrossEntry.
From Backend Require DirectPolicy DirectManifest NextBranch NextChoice LinkedIR SelectLibrarySpan.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Manifest.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable units : id -> nat.
Variable V : @views count.
Variable providers : list (name * id).
Variable locate : Z -> option (id * nat).
Variable relocate : id -> string -> option Z.
Let owner := DirectManifest.owner providers.
Let fast := fast_object (shared_world V).
Let old := DirectManifest.image raw V providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.

(** The caller's continuation does not affect which provider owns a call.
    The scan checks the actual arguments and result of every remote call. *)
Definition packet i n d args := match Abi.call_symbol_signature d args with
  | Some sig => NextChoice.check files owner locate relocate V i
      (mkCallSite n d n args [] JRetVoid) sig
  | _ => false end.
Definition provided i op := match op with
  | Call d (Global n) args => match owner n,fast n,find_direct n (program (raw i)),find_alias n (program (raw i)) with
    | Some _,None,None,None => packet i n d args
    | _,_,_,_ => DirectManifest.provided raw units V providers i op end
  | _ => true end.
Definition scan := DirectManifest.scan_by raw provided.
Lemma packet_site i site : packet i (site_name site) (site_result site) (site_args site) = true ->
  exists sig, Abi.call_symbol_signature (site_result site) (site_args site) = Some sig /\
    NextChoice.check files owner locate relocate V i site sig = true.
Proof.
  unfold packet.
  destruct (Abi.call_symbol_signature _ _) as [sig|]; try discriminate.
  intro Ok. exists sig. split; [reflexivity|exact Ok].
Qed.

(** A direct ask has a positive signature. Its binding and IR effect
    therefore agree with the old manifest even when other imports use packets. *)
Lemma same_fast i n tag x : fast n = Some (tag,x) ->
  table (files i) n = table (old i) n /\ L (env (files i)) n = DirectManifest.lookup raw V providers (env (old i)) n.
Proof.
  intro H. unfold L,files,old. cbn [NextChoice.image DirectManifest.image env table].
  unfold NextChoice.imports,NextChoice.links,DirectManifest.lookup,DirectManifest.imports_at,DirectManifest.binding_at.
  cbn [NextChoice.image env]. change (fast_object (at_file V i) n = Some (tag,x)) in H.
  rewrite H. change (fast_object (shared_world V) n = Some (tag,x)) in H. rewrite H.
  destruct (find_fn (env (raw i)) n); [now split|].
  unfold owner. destruct (DirectManifest.owner providers n) as [j|]; [|now split].
  destruct (find_fn (env (raw j)) n) as [[f|]|]; now split.
Qed.

Definition providers_ok := forallb scan (Ownership.enumerate count).
Hypothesis Pass : providers_ok = true.
Lemma Checked : DirectManifest.providers_ok raw units V providers = true.
Proof.
  unfold providers_ok,scan,DirectManifest.scan_by in Pass.
  unfold DirectManifest.providers_ok,DirectManifest.scan_by.
  apply forallb_forall. intros i I. apply forallb_forall with (x:=i) in Pass; [|exact I].
  apply forallb_forall. intros item H. apply forallb_forall with (x:=item) in Pass; [|exact H].
  destruct item as [f| | |]; try reflexivity.
  apply forallb_forall. intros b B. apply forallb_forall with (x:=b) in Pass; [|exact B].
  apply forallb_forall. intros op Op. apply forallb_forall with (x:=op) in Pass; [|exact Op].
  destruct op; try reflexivity. match goal with a : Syntax.value |- _ => destruct a end; try reflexivity.
  unfold provided in Pass. unfold DirectManifest.provided,DirectManifest.test,DirectManifest.row in *.
  unfold owner,fast in Pass.
  destruct (DirectManifest.owner providers _); [|reflexivity].
  destruct (fast_object (shared_world V) _); [exact Pass|reflexivity].
Qed.

(** A direct call still goes to the same entry after the loader adds
    packet bindings. Its positive signature rules out a packet binding. *)
Lemma owned_route : image_linked files locate units relocate -> forall i D origin,
  DirectPolicy.routes files units V L i D origin.
Proof.
  intros Linked i D origin site b xs m p u F thread childD s j q T Ask Over.
  destruct (NextBranch.table_fast raw owner V i site _ _ _ _ _ _ _ _ _ _ _ Ask) as (tag & x & Fast & _).
  destruct (same_fast i _ _ _ Fast) as [Row Effect].
  assert (Old : direct_ask (active_world V i D) (old i) origin site b xs m p u F thread childD s).
  { destruct Ask as [At Rest]. split; [now rewrite <- Row|exact Rest]. }
  destruct (DirectManifest.owned_route raw units V providers locate relocate Linked Checked i D origin
    site b xs m p u F thread childD s j q Old Over) as [[Hit More] Def].
  split; [split; [now rewrite Effect|exact More]|exact Def].
Qed.
From Backend Require BufferedOrigin SelectRun ImagePolicy SelectIndirectLink SelectThunkPacket.
From Backend Require PacketVisit.

(** A packet call can leave the file twice. The getter returns the
    function address first. The second call sends the packet and waits
    for the provider's result. *)
Definition request i D c p line u accept :=
  DirectPolicy.request files locate units relocate V L i D c p line u accept \/
  PacketVisit.visit files locate relocate V i D c p line u accept \/
  (line = SelectIndirectLink.generic_line /\ NextChoice.branch (extra:=extra) files owner locate relocate V i D c p u accept).
Definition policy i D := SelectRun.Policy (ImagePolicy.prefix files locate relocate i)
  (ImagePolicy.leaves files locate relocate i) (request i D) (fun _ _ => True).
Lemma extends i D : SelectRun.extends_here (addr (files i)) (policy i D).
Proof. exact (DirectPolicy.extends files locate units relocate V L i D). Qed.

(** The scan must locate both the start of the thunk and the point
    where it sends the arguments to the other file. *)
Lemma remote i site f block : let n := site_name site in
  owner n <> None -> fast n = None -> outside_name (program (raw i)) n ->
  In (IFunc f) (program (raw i)) -> In block (fn_blocks f) ->
  In (Call (site_result site) (Global n) (site_args site)) (b_insts block) ->
  exists sig entry send, Abi.call_symbol_signature (site_result site) (site_args site) = Some sig /\
    NextChoice.check files owner locate relocate V i site sig = true /\
    label_pc (code (files i)) (SelectLibrarySpan.symbol_for n sig) = Some entry /\
    SelectLibrarySpan.send_pc (code (files i)) n sig (site_args site) entry = Some send.
Proof.
  intros n Own Miss (_ & Direct & Alias & _) F B C.
  pose proof (DirectManifest.inspect raw provided i n f block _ _ Pass F B C) as R.
  cbn [provided] in R. rewrite Miss,Direct,Alias in R. destruct (owner n); [|contradiction].
  destruct (packet_site i site R) as (sig & Tag & Test).
  destruct (NextBranch.positions raw owner locate relocate V i site sig Test) as (e & s & At & Send).
  exists sig,e,s. now repeat split.
Qed.

Hypothesis Built : forall j, built (files j).
Hypothesis Load : forall i site sig, NextChoice.loader files owner locate relocate V i site sig.
Lemma dispatch i D origin site sig entry send u b xs m F thread childD :
  let n := site_name site in let tag := sig in
  let p := (send + List.length (SelectThunkPacket.setup (site_args site)))%nat in
  NextChoice.check files owner locate relocate V i site sig = true ->
  label_pc (code (files i)) (SelectLibrarySpan.symbol_for n tag) = Some entry ->
  SelectLibrarySpan.send_pc (code (files i)) n tag (site_args site) entry = Some send ->
  BufferedOrigin.generic_ask (active_world V i D) (program (files i)) (addr (files i)) (table (files i))
    origin BufferedOrigin.ordinary site b xs m p u F thread childD ->
  (exists d, OpenIR.open_ir_reaches (LinkedIR.E_link_roots extra L) (env (files i)) origin d /\ c_mem d = m) ->
  FileCuts.pushable files i p u ->
  exists j q accept, foreign files locate relocate i SelectIndirectLink.generic_line u = Some (j,q) /\
    request i D origin p SelectIndirectLink.generic_line u accept.
Proof.
  intros n tag p Test At Send Ask Offer Push.
  destruct (NextBranch.checked (extra:=extra) raw owner locate relocate V i site sig entry send Built Test (Load i site sig)
    At Send D origin u b xs m F thread childD Ask Offer Push) as (j & q & accept & Away & Branch).
  exists j,q,accept. split; [exact Away|]. right. right. now split.
Qed.

(** The scan fixes the exact thunk and the instruction that sends the
    packet. When execution reaches that instruction with a prepared
    packet, the indirect call enters the provider under the file policy. *)
Theorem scanned_dispatch i site f block : let n := site_name site in
  owner n <> None -> fast n = None -> outside_name (program (raw i)) n ->
  In (IFunc f) (program (raw i)) -> In block (fn_blocks f) ->
  In (Call (site_result site) (Global n) (site_args site)) (b_insts block) ->
  exists tag entry send, Abi.call_symbol_signature (site_result site) (site_args site) = Some tag /\
    label_pc (code (files i)) (SelectLibrarySpan.symbol_for n tag) = Some entry /\
    SelectLibrarySpan.send_pc (code (files i)) n tag (site_args site) entry = Some send /\
    let p := (send + List.length (SelectThunkPacket.setup (site_args site)))%nat in
    forall D origin u b xs m F thread childD,
    BufferedOrigin.generic_ask (active_world V i D) (program (files i)) (addr (files i)) (table (files i))
      origin BufferedOrigin.ordinary site b xs m p u F thread childD ->
    (exists d, OpenIR.open_ir_reaches (LinkedIR.E_link_roots extra L) (env (files i)) origin d /\ c_mem d = m) ->
    FileCuts.pushable files i p u ->
    exists j q accept, foreign files locate relocate i SelectIndirectLink.generic_line u = Some (j,q) /\
      request i D origin p SelectIndirectLink.generic_line u accept.
Proof.
  intros n Own Miss Outside Member Block Call.
  destruct (remote i site f block Own Miss Outside Member Block Call) as (tag & e & s & Sig & Test & At & Send).
  exists tag,e,s. split; [exact Sig|]. split; [exact At|]. split; [exact Send|].
  intros p D origin u b xs m F thread childD.
  exact (dispatch i D origin site tag e s u b xs m F thread childD Test At Send).
Qed.
End Manifest.
End PrivateRoots.
