(** A marked file must not reach a function that allocates local objects.
    Two files can have the same IR environment but different marks. We
    follow the manifest owner and transfer the remaining path to it. *)
From Stdlib Require Import List Bool ZArith String.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Flow Amd64File Gimso SelectTerms SelectRuntime SelectCrossEdge
  FunctionImage ImageViews SelectInvoke SelectDriver SelectFamilies SelectImportLane Amd64Compiled.
From Backend Require Joint ImageExtended PacketManifest DirectManifest Ownership NextChoice SelectOutsideForm
  SelectStubGetter Dispatch DirectGetter ImageLibraryLines LibraryChoice LibraryOffer PacketChoice Redirect
  ImageRedirect DirectCheck Resolution.
From Backend Require Import MarkCall.
Import ListNotations.

(** The local call rule needs a definition in this file. None of the
    other internal rules accepts the actions of a call through a pointer. *)
Lemma local_refused n op a idx i f pl rc ord eb k provide os md : actions n op a -> find_direct n md = None ->
  let x := Item i f pl rc (Instruction ord eb k (EPlain idx (PAbi a))) in
  fam_silent x || Dispatch.handles md x || (fam_return x && ImageLibraryLines.ordinary (emitted x)) ||
  DirectGetter.accepts provide os md x || fam_call_for true md x = false.
Proof.
  intros Act NoneHere x. assert (D : fam_call_for true md x = false).
  { unfold fam_call_for,x. cbn [action]. destruct (decode_scalar _) as [[[[[j dst] name] s] args]|] eqn:Dec; [|reflexivity].
    apply decode_spec in Dec. assert (E : name = n).
    { destruct Act; unfold scalar_op,named_op in Dec; try discriminate. injection Dec. intros. subst. reflexivity. }
    destruct (nth_error _ _); [|reflexivity]. unfold scalar_target. rewrite E,NoneHere. apply andb_false_r. }
  rewrite D. unfold x. destruct Act; destruct ord,k; reflexivity.
Qed.

(** The [[thunk]] check recovers the original name and excludes a local
    alias. This lets us use the provider check on the source instruction. *)
Lemma external_call n op a idx i f pl rc ord eb k builtin md : actions n op a ->
  let x := Item i f pl rc (Instruction ord eb k (EPlain idx (PAbi a))) in
  thunk_with (negb builtin) false builtin false md x = true ->
  exists d args sig r ys, op = Call d (Global n) args /\ ImageRedirect.request x = Some (n,sig,r,ys) /\
    find_alias n md = None /\ (builtin = true -> is_free_name n = true).
Proof.
  intros Act x. unfold thunk_with,ImageRedirect.request,x. cbn [action].
  destruct (decode_named _) as [[[[j dst] [m s|m tag]] xs]|] eqn:Dec; try discriminate.
  apply named_spec in Dec. assert (M : m = n /\ exists d args, op = Call d (Global n) args).
  { destruct Act; cbn [unmark invokes app] in Dec; unfold named_op in Dec; try discriminate;
      injection Dec; intros; subst; split; [reflexivity|eauto|reflexivity|eauto]. }
  destruct M as [-> (d & args & ->)]. destruct (nth_error _ _); [|discriminate].
  intro H. apply andb_true_iff in H as [_ H]. apply andb_true_iff in H as [Pre End].
  destruct tag as [sig|]; [|discriminate].
  destruct (Abi.call_signature _ _); [|discriminate]. destruct (force_pieces _); [|discriminate].
  apply andb_true_iff in End as [End _]. apply andb_true_iff in End as [_ Span].
  destruct (SelectStubGetter.external_spec _ _ _ _ (proj1 (SelectOutsideForm.thunk_spec _ _ _ _ _ Span))) as (_ & _ & _ & Alias & _).
  exists d,args,sig,(binding_of rc dst),xs. split; [reflexivity|]. split; [reflexivity|]. split; [exact Alias|].
  intros ->. repeat apply andb_true_iff in Pre as [Pre _].
  destruct dst as [[[]|]| |],xs as [|[k' v] [|]]; try discriminate; destruct k'; try discriminate.
  apply andb_true_iff in Pre as [Name _]. unfold is_free_name. rewrite Name. reflexivity.
Qed.

Section Image.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable library : id -> LibraryOffer.manifest.
Variable provide : id -> name -> bool.
Variable mark : id -> bool.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Let fast := fast_object (shared_world V).
Definition routed (test : id -> list (list (list line)) -> plan_item -> bool) :=
  forall i os n op a idx p f pl rc ord eb off k, actions n op a ->
  test i os (Item p f pl rc (Instruction ord eb off (EPlain idx (PAbi a)))) = true ->
  owner n = Some k -> find_fn (env (files i)) n = None -> Joint.edge raw V providers mark i k = true.
Lemma combine left right : routed left -> routed right -> routed (fun i os x => left i os x || right i os x).
Proof.
  intros Lhs Rhs i os n op a idx p f pl rc ord eb off k Act H O M.
  apply orb_true_iff in H as [H|H]; [eapply Lhs|eapply Rhs]; eassumption.
Qed.
Variables dyn local : id -> list (list (list line)) -> plan_item -> bool.
Hypothesis Routed : routed dyn.
Hypothesis Pass : Joint.checked_with raw units V providers locate relocate library provide mark dyn local = true.
Hypothesis Scan : PacketManifest.providers_ok raw units V providers locate relocate = true.
Hypothesis Built : forall i, built (files i).

Lemma packet_not_free i site sig : NextChoice.check files owner locate relocate V i site sig = true ->
  is_free_name (site_name site) = false.
Proof.
  unfold NextChoice.check. cbv zeta. intro H.
  repeat match type of H with (match ?v with _ => _ end) = _ => destruct v; try discriminate end.
  repeat match type of H with
  | _ && negb (is_free_name _) = true => apply andb_true_iff in H as [_ H]; now apply negb_true_iff in H
  | _ && _ = true => apply andb_true_iff in H as [H _] end.
Qed.

(** Both kinds of provider reject the built-in deallocator. A fast
    provider must also export the symbol that the caller uses. *)
Lemma provided i j n f b d args : owner n = Some j -> find_direct n (program (files i)) = None ->
  find_alias n (program (files i)) = None -> In (IFunc f) (program (files i)) -> In b (fn_blocks f) ->
  In (Call d (Global n) args) (b_insts b) -> is_free_name n = false /\
  forall tag dst, fast n = Some (tag,dst) -> DirectManifest.export raw units i j tag n = true.
Proof.
  intros Owner Direct Alias F B I.
  pose proof (DirectManifest.inspect raw (PacketManifest.provided raw units V providers locate relocate) i n f b d args Scan F B I) as H.
  change (find_direct n (program (raw i)) = None) in Direct. change (find_alias n (program (raw i)) = None) in Alias.
  unfold PacketManifest.provided,DirectManifest.provided,DirectManifest.test,DirectManifest.row in H.
  fold owner fast in H. rewrite Owner,Direct,Alias in H. destruct (fast n) as [[s x]|].
  - destruct (DirectManifest.imports_at _ _ _ _ _) in H; [|discriminate].
    rewrite !andb_true_iff in H. destruct H as [[[[ _ Free] _] _] Ex]. split; [now apply negb_true_iff in Free|].
    intros tag dst E. injection E as <- <-. exact Ex.
  - split; [|discriminate]. unfold PacketManifest.packet in H.
    destruct (Abi.call_symbol_signature _ _) as [sig|]; try discriminate.
    exact (packet_not_free i (mkCallSite n d n args [] JRetVoid) sig H).
Qed.

(** A packet call checks the owner directly. For a fast call the export
    supplies the strong alias that puts the owner among the checked files. *)
Lemma propagated i j n sig x d args : owner n = Some j -> ImageRedirect.request x = Some (n,sig,d,args) ->
  PacketChoice.route raw locate units relocate V providers library i x = true ->
  (forall tag dst, fast n = Some (tag,dst) -> DirectManifest.export raw units i j tag n = true) ->
  Joint.edges raw units V providers mark i n sig j = true -> Joint.edge raw V providers mark i j = true.
Proof.
  intros Owner Req Route Ex Edges.
  { unfold Joint.edges in Edges. fold fast in Edges. destruct (fast n) as [[tag dst]|] eqn:Fast; [|exact Edges].
    specialize (Ex tag dst eq_refl). unfold PacketChoice.route,LibraryChoice.check,DirectCheck.route in Route.
    pose proof (PacketChoice.numeric x) as Num. rewrite Req in Num.
    destruct (PacketChoice.packet_request x) as [[[[name [s|]] res] ys]|]; try discriminate.
    injection Num as <- <- <- <-.
    rewrite Req in Route. fold owner fast in Route. rewrite Owner,Fast in Route.
    apply andb_true_iff in Route as [_ Route]. change (fast_object (at_file V i) n = Some (tag,dst)) in Fast.
    rewrite Fast in Route. rewrite !andb_true_iff in Route. destruct Route as [[Tag _] _].
    apply Z.eqb_eq in Tag. subst tag. apply forallb_forall with (x:=j) in Edges; [|apply Ownership.full].
    unfold DirectManifest.export in Ex. rewrite !andb_true_iff in Ex. destruct Ex as [[[[Ne Unit] G] S] Label].
    apply Resolution.has_spec in G. apply Resolution.has_spec in S.
    apply orb_true_iff in Edges as [Bad|Ok]; [|exact Ok]. apply negb_true_iff in Bad.
    exfalso. apply Bool.diff_true_false. rewrite <- Bad. symmetry. rewrite !andb_true_iff. split; [split; [now split|]|].
    - apply existsb_exists. eexists. split; [exact G|]. apply String.eqb_refl.
    - apply existsb_exists. eexists. split; [exact S|]. apply andb_true_iff. split; [apply String.eqb_refl|exact Label]. }
Qed.

Lemma module_eq i : ge_module (env (files i)) = program (files i).
Proof. exact (proj1 (environment_base _ _ _ (proj2 (proj2 (proj2 (Built i)))))). Qed.

(** An [[external-call|external call]] with a compiled provider cannot
    take the library route. The checker tests the provider it chose,
    which need not be the file index that witnesses the source edge. *)
Lemma checked_edge i j : ImageExtended.body_edge files L i j ->
  exists k, env (files j) = env (files k) /\ Joint.edge raw V providers mark i k = true.
Proof.
  intros (f & b & n & g & F & B & (d & args & Call) & Link).
  unfold L,NextChoice.links in Link. destruct (find_fn _ _) eqn:Miss; [discriminate|].
  destruct (owner n) as [k|] eqn:Owner; [|discriminate].
  cbv zeta in Link. destruct (find_fn (env (files k)) n) as [[h|]|]; try discriminate.
  injection Link as Eq _. exists k. split; [now symmetry|].
  pose proof Miss as Absent. unfold find_fn in Miss. rewrite module_eq in Miss. destruct (find_direct _ _) eqn:Direct; [discriminate|].
  assert (C : exists op, In op (b_insts b) /\ source_call n op).
  { destruct Call as [I|[[x I]|[x I]]]; eexists; (split; [exact I|constructor]). }
  destruct C as (op & I & C).
  pose proof (proj1 (forallb_forall _ _) Pass i (Ownership.full _ i)) as H.
  unfold Joint.file_check_with in H. apply andb_true_iff in H as [_ H].
  destruct (force_pieces _) as [os|]; [|discriminate]. apply andb_true_iff in H as [_ H].
  destruct (checked_call _ _ _ _ _ _ H F B I C) as (p & pl & rc & ord & eb & off & idx & a & Act & S).
  set (x := Item p f pl rc (Instruction ord eb off (EPlain idx (PAbi a)))) in *.
  unfold Joint.selected_by in S. apply andb_true_iff in S as [_ S]. unfold Joint.choose_route in S.
  fold files owner in S. destruct (_ && fam_free _ x) eqn:Free.
  - apply andb_true_iff in Free as [_ Free].
    destruct (external_call _ _ _ idx p f pl rc ord eb off true _ Act Free) as (r & ys & sig & dest & zs & E & _ & Alias & Yes).
    rewrite E in I. pose proof (proj1 (provided _ _ _ _ _ _ _ Owner Direct Alias F B I)) as No.
    rewrite (Yes eq_refl) in No. discriminate.
  - destruct (Joint.outside _ x) eqn:Out.
    + destruct (external_call _ _ _ idx p f pl rc ord eb off false _ Act Out) as (r & ys & sig & dest & zs & E & Req & Alias & _).
      rewrite E in I. pose proof (proj2 (provided _ _ _ _ _ _ _ Owner Direct Alias F B I)) as Ex.
      change (ImageRedirect.request x = Some (n,sig,dest,zs)) in Req. rewrite Req,Owner in S.
      destruct (PacketChoice.route _ _ _ _ _ _ _ _ _) eqn:R.
      * destruct (Joint.edges _ _ _ _ _ _ _ _ _) eqn:Edges; [|discriminate].
        exact (propagated _ _ _ _ _ _ _ Owner Req R Ex Edges).
      * unfold Redirect.extra,Redirect.additional in S. rewrite Req in S. fold owner in S. rewrite Owner in S. discriminate.
    + destruct (PacketChoice.packet_request x) as [[[[m [z|r a0]] dst] ys]|] eqn:Req in S.
      2: { assert (Same : m = n).
           { unfold PacketChoice.packet_request,x in Req. cbn [action] in Req.
             destruct (decode_named _) as [[[[pos d'] [|name tag]] xs]|] eqn:Dec; try discriminate.
             injection Req as <- _ _ _. apply named_spec in Dec.
             destruct Act; cbn [unmark invokes app] in Dec; unfold named_op in Dec; try discriminate;
               injection Dec; intros; subst; reflexivity. }
           subst m. rewrite Owner in S. destruct (fast_object _ _) in S; [discriminate|].
           destruct (_ && _) eqn:Ok in S; [|discriminate].
           apply andb_true_iff in Ok as [Ok _]. now apply andb_true_iff in Ok as [_ Ok]. }
      all: destruct (dyn i os x) eqn:Dynamic; [exact (Routed i os n op a idx p f pl rc ord eb off k Act Dynamic Owner Absent)|].
      all: rewrite orb_false_l in S; pose proof (local_refused _ _ _ idx p f pl rc ord eb off (provide i) os _ Act Direct) as Refused.
      all: exfalso; apply Bool.diff_true_false; rewrite <- Refused; symmetry; apply orb_true_iff.
      all: apply orb_true_iff in S as [Other|Local]; [now left|right; now apply andb_true_iff in Local as [Local _]].
Qed.

(** The induction excludes a mark on every copy of the current environment.
    The next step can then use whichever copy the manifest names. *)
Lemma copies i : ImageExtended.needs files L i -> forall k, env (files i) = env (files k) -> mark k = false.
Proof.
  intro Need.
  induction Need as [i f F Has|i j Edge _ IH]; intros k Eq;
    assert (M : program (files i) = program (files k)) by (now rewrite <- !module_eq,Eq);
    destruct (mark k) eqn:Mark; try reflexivity.
  - rewrite M in F. pose proof (proj1 (forallb_forall _ _) Pass k (Ownership.full _ k)) as H.
    unfold Joint.file_check_with in H. apply andb_true_iff in H as [H _].
    assert (T : Joint.has raw V providers k = true).
    { unfold Joint.has. apply existsb_exists. exists (IFunc f). split; [exact F|].
      unfold no_local_objects. destruct (local_objects f); [contradiction|reflexivity]. }
    rewrite Mark,T in H. discriminate.
  - unfold ImageExtended.body_edge in Edge. rewrite M,Eq in Edge.
    destruct (checked_edge k j Edge) as (q & E & T). unfold Joint.edge in T.
    rewrite Mark,orb_true_r,(IH q E) in T. discriminate.
Qed.

Lemma protected i : ImageExtended.needs files L i -> mark i = false.
Proof. intro Need. exact (copies i Need i eq_refl). Qed.

(** The checker would mark the destination if any function in the
    caller's file allocated a local object. *)
Lemma edge_empty i j : Joint.edge raw V providers mark i j = true -> mark j = false ->
  forall f, In (IFunc f) (program (files i)) -> local_objects f = [].
Proof.
  intros T Clear f F. unfold Joint.edge in T. rewrite Clear,orb_false_r in T.
  apply negb_true_iff in T. apply orb_false_iff in T as [No _].
  destruct (local_objects f) eqn:Obj; [reflexivity|].
  assert (H : Joint.has raw V providers i = true).
  { unfold Joint.has. apply existsb_exists. exists (IFunc f). split; [exact F|].
    unfold no_local_objects. rewrite Obj. reflexivity. }
  rewrite No in H. discriminate.
Qed.

(** A source edge may name another copy of the checked destination.
    Both copies can reach the allocation, so neither carries a mark. *)
Lemma predecessor i j : ImageExtended.body_edge files L i j -> ImageExtended.needs files L j ->
  forall f, In (IFunc f) (program (files i)) -> local_objects f = [].
Proof.
  intros Edge Need. destruct (checked_edge i j Edge) as (k & Eq & T).
  exact (edge_empty i k T (copies j Need k Eq)).
Qed.
End Image.
