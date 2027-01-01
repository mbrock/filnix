(** A call through a pointer must respect the same restrictions on
    local storage as a named call. We use the inventory to check which
    files each accepted site can reach. *)
From Stdlib Require Import List Bool ZArith String.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Flow Amd64File Gimso SelectTerms SelectRuntime SelectCrossEdge
  FunctionImage ImageViews SelectDriver.
From Backend Require Joint ImageExtended PacketManifest DirectManifest NextChoice LibraryOffer ImageEnvironment.
From Backend Require Sites MarkRoute MarkCall JointFamilies.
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
Variable T : ImageEnvironment.table.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Let dyn := Sites.full raw V providers locate mark T.
Lemma named abort : JointFamilies.restrictions (JointFamilies.Tests count Joint.disabled dyn abort) raw V providers.
Proof.
  unfold JointFamilies.restrictions. intros i os n d args a idx p f pl rc ord eb off Act Absent.
  unfold JointFamilies.dyn, dyn, Sites.full, Sites.check, Sites.site_ok.
  cbn [JointFamilies.local JointFamilies.ptr Joint.disabled orb].
  rewrite !andb_false_iff. left. left. right. inversion Act; subst; cbn [SelectDriver.action];
    unfold MarkCall.invokes; destruct r; reflexivity.
Qed.
Lemma edges i : forallb (Sites.edge_ok raw V providers mark i) providers = true -> forall n k,
  owner n = Some k -> find_fn (env (files i)) n = None -> Joint.edge raw V providers mark i k = true.
Proof.
  intros Edges n k O Absent.
  assert (InRow : In (n,k) providers).
  { unfold owner,DirectManifest.owner in O. destruct (find _ _) as [[m j]|] eqn:Found; [|discriminate].
    apply find_some in Found as [Member Eq]. cbn in Eq,O. apply term_eqb_eq in Eq. injection O as <-. now subst. }
  apply forallb_forall with (x:=(n,k)) in Edges; [|exact InRow].
  unfold Sites.edge_ok in Edges. fold owner files in Edges. rewrite O,Absent in Edges.
  destruct (Fin.eq_dec k k); [exact Edges|contradiction].
Qed.
Lemma routed i os x : dyn i os x = true -> forall n k,
  owner n = Some k -> find_fn (env (files i)) n = None -> Joint.edge raw V providers mark i k = true.
Proof.
  intro H. apply edges. unfold dyn,Sites.full,Sites.check,Sites.site_ok in H.
  do 4 apply andb_true_iff in H as [H _]. now apply andb_true_iff in H as [_ Edges].
Qed.
Theorem protected : Joint.checked_with raw units V providers locate relocate library provide mark dyn Joint.disabled = true ->
  PacketManifest.providers_ok raw units V providers locate relocate = true ->
  (forall i, built (files i)) -> forall i, ImageExtended.needs files L i -> mark i = false.
Proof.
  apply (MarkRoute.protected raw locate units relocate V providers library provide mark dyn Joint.disabled).
  intros i os n op a idx p f pl rc ord eb off k Act H O M. exact (routed _ _ _ H _ _ O M).
Qed.
End Image.
