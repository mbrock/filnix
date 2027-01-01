(** A named call can reach a provider that takes its arguments in a
    packet. We check that route only when the image names a provider
    and the function has no fast entry. Other calls keep their usual
    direct or library checks. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Memory Semantics ExternalMachine.
From Backend Require Import SelectTerms SelectCrossEdge FunctionImage ImageRedirect Amd64Compiled
  Amd64ProcedureLoop Amd64File Gimso SelectRep SelectDriver SelectInvoke SelectFamilies.
From Backend Require ImageViews SelectRuntime SelectScope DirectFrame DirectSelect DirectManifest
  ImageLocalBindings LibraryChoice LibraryOffer NextChoice Regs.
Import ListNotations.
Section Image.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @ImageViews.views count.
Variable providers : list (name * id).
Variable library : id -> LibraryOffer.manifest.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Variable i : id.
Let md := program (files i).
Let enabled := LibraryChoice.enabled raw locate relocate V providers library i.
Definition packet_request x := match action x with
  | Instruction _ _ _ op => match decode_named (unmark op) with
    | Some (_,d,Plan.TEntry n tag,args) => Some (n,tag,SelectImportLane.binding_of (context x) d,args)
    | _ => None end
  | _ => None end.
Lemma numeric x : request x = match packet_request x with
  | Some (n,Plan.SigNumber sig,d,args) => Some (n,sig,d,args)
  | _ => None end.
Proof.
  unfold request,packet_request. destruct (action x) as [| |ord eb off op| |]; try reflexivity.
  destruct (decode_named (unmark op)) as [[[[idx d] [|name [|]]] args]|]; reflexivity.
Qed.
Definition route x := match packet_request x with
  | Some (n,sig,d,args) => match owner n,SelectRuntime.fast_object (ImageViews.shared_world V) n with
    | Some _,None => NextChoice.check files owner locate relocate V i (mkCallSite n d n args [] JRetVoid) sig
    | _,_ => match sig with Plan.SigNumber _ => LibraryChoice.check raw locate units relocate V providers library i x
             | _ => false end end
  | None => false end.
(** A nested call may suspend a frame until the packet comes back.
    [PacketReceipt.resume_delivery] requires every such frame to have
    no local objects, even when the callee is a leaf. *)
Definition checks provide s os :=
  let t := fun f => s f && no_local_objects f in
  ((DirectFrame.flat md s && SelectScope.all_on (family_with true false) md s &&
    SelectScope.all_on (DirectSelect.selected_by enabled provide os) md s) ||
   (forallb (SelectScope.includes (fun f => negb (s f) || no_local_objects f)) md &&
    SelectScope.closed_calls md t && ImageLocalBindings.checked md (code (files i)) t &&
    SelectScope.all_on (family_with true false) md t && SelectScope.all_on (DirectSelect.mixed_by enabled provide os) md t)) &&
  SelectScope.all_on (fun prog x => negb (fam_outside prog x) || route x) md s.
From Backend Require PacketManifest.
Let L := NextChoice.links files owner.
Variable D : SelectRuntime.footprint.
Variable c : function_call.
Hypothesis Pass : PacketManifest.providers_ok raw units V providers locate relocate = true.
Definition packet_path x := exists n sig d args, packet_request x = Some (n,sig,d,args) /\
  forall label rest jump, NextChoice.check files owner locate relocate V i (mkCallSite label d n args rest jump) sig = true.
(** A packet binding can change the IR lookup only for a name with
    a provider and no fast entry. All other calls keep the route
    that the library checker proved. *)
Lemma route_sound x : route x = true -> LibraryChoice.grant raw locate relocate V providers library i D c x ->
  DirectSelect.path files locate units relocate V L i D c x \/ packet_path x.
Proof.
  unfold route. destruct (packet_request x) as [[[[n sig] d] args]|] eqn:Req; [|discriminate].
  intros Test Grant. pose proof (PacketManifest.Checked raw units V providers locate relocate Pass) as Ok.
  assert (Cases : packet_path x \/ ((match sig with Plan.SigNumber _ => LibraryChoice.check raw locate units relocate V providers library i x | _ => false end) = true /\
    L (env (files i)) n = DirectManifest.lookup raw V providers (env (files i)) n)).
  { destruct (owner n) as [j|] eqn:Own.
    - destruct (SelectRuntime.fast_object (ImageViews.shared_world V) n) as [[tag a]|] eqn:Fast.
      + right. split; [exact Test|]. exact (proj2 (PacketManifest.same_fast raw V providers i n tag a Fast)).
      + left. exists n,sig,d,args. split; [exact Req|]. intros. exact Test.
    - right. split; [exact Test|]. unfold L,NextChoice.links,DirectManifest.lookup,DirectManifest.binding_at.
      fold owner. rewrite Own. now destruct (find_fn _ _). }
  destruct Cases as [Packet|[Check Effect]]; [now right|].
  destruct sig as [sig|]; [|discriminate]. pose proof (numeric x) as Old. rewrite Req in Old.
  left. exists n,sig,d,args. split; [exact Old|].
  destruct (LibraryChoice.choose raw locate units relocate V providers library i D c x Ok Check Grant)
    as (other & tag & dst & params & R & Path). rewrite Old in R. injection R as <- <- <- <-.
  destruct Path as [(k & a & q & F & Over & Rows)|(a & g & Miss & More)].
  - left. exists k,a,q. split; [exact F|]. split; [exact Over|].
    intros f block r argv tag dst Out Member Block Call Fast.
    pose proof (proj1 (PacketManifest.same_fast raw V providers i n tag dst Fast)) as Row.
    fold owner files in Row. rewrite Row. exact (Rows f block r argv tag dst Out Member Block Call Fast).
  - right. exists a,g. split; [now rewrite Effect|exact More].
Qed.
(** Only calls in the selected functions need a route. A library call
    still needs the caller's evidence for the library contract. *)
Lemma scoped provide s os x : checks provide s os = true -> In x (items md) -> s (fn x) = true ->
  fam_outside md x = true -> LibraryChoice.grant raw locate relocate V providers library i D c x ->
  DirectSelect.path files locate units relocate V L i D c x \/ packet_path x.
Proof.
  unfold checks. intros H Member Selected Outside. apply andb_true_iff in H as [_ H].
  pose proof (SelectScope.checked_on _ _ _ _ H Member Selected) as Test.
  change (negb (fam_outside md x) || route x = true) in Test.
  rewrite Outside in Test. exact (route_sound x Test).
Qed.
End Image.
