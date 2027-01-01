(** A call that leaves the file may reach compiled code or a library.
    We recover the destination and the checks that allowed the caller
    to select it. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Syntax.
From Backend Require Import SelectDriver SelectFamilies SelectCrossEdge ImageViews.
From Backend Require DirectManifest NextChoice LibraryOffer Joint LibraryChoice PacketChoice LibraryMixed Redirect ImageRedirect.
Import ListNotations.
Section Routes.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable units : id -> nat.
Variable V : @views count.
Variable providers : list (name * id).
Variable locate : Z -> option (id * nat).
Variable relocate : id -> string -> option Z.
Variable library : id -> LibraryOffer.manifest.
Variable marks : id -> bool.
Variable i : id.
Let owner := DirectManifest.owner providers.
Let md := program (NextChoice.image raw owner V i).
Let choose := Joint.choose_route raw units V providers locate relocate library marks i.
Let packet := PacketChoice.route raw locate units relocate V providers library i.
Let runtime := LibraryMixed.runtime raw V providers locate relocate library i.

(** The release primitive needs no provider. For every other route we
    recover the name, signature, destination and arguments together. *)
Lemma split_route os x (P:Prop) :
  (choose x <> Joint.internal /\ choose x <> Joint.reject /\ resumes os md x = []) ->
  (resumes os md x = [] -> choose x = Joint.release -> fam_free md x = true -> P) ->
  (forall n r k d args j, resumes os md x = [] -> thunk_with true true false false md x = true ->
    PacketChoice.packet_request x = Some (n,Plan.SigNever r k,d,args) ->
    choose x = Joint.compiled -> packet x = true -> owner n = Some j ->
    SelectRuntime.fast_object (shared_world V) n = None -> Joint.edge raw V providers marks i j = true -> P) ->
  (forall n sig d args, resumes os md x = [] -> Joint.outside md x = true ->
    ImageRedirect.request x = Some (n,sig,d,args) ->
    ((choose x = Joint.compiled /\ packet x = true /\ exists j, owner n = Some j /\ Joint.edges raw units V providers marks i n sig j = true) \/
     (choose x = Joint.thunk /\ packet x = true /\ owner n = None /\ runtime n sig d args = true) \/
     (choose x = Joint.generic /\ packet x = true /\ owner n = None /\ runtime n sig d args = false) \/
     (choose x = Joint.redirect /\ packet x = false /\ Redirect.extra raw locate relocate V providers library i x = true)) -> P) -> P.
Proof.
  intros (Other & Good & Resume) Release Long Named.
  assert (Eq : choose x = choose x) by reflexivity.
  unfold choose,Joint.choose_route at 2 in Eq. fold owner md packet runtime in Eq.
  destruct (_ && _) eqn:Free in Eq.
  { exact (Release Resume Eq (proj2 (andb_prop _ _ Free))). }
  destruct (Joint.outside md x) eqn:Out in Eq.
  2: { destruct (PacketChoice.packet_request x) as [[[[n [|r k]] d] args]|] eqn:Req in Eq; try contradiction.
       destruct (owner n) as [j|] eqn:Own in Eq; [|contradiction].
       destruct (SelectRuntime.fast_object _ _) eqn:Fast in Eq; [contradiction|].
       destruct (_ && _) eqn:Ok in Eq; [|contradiction].
       rewrite !andb_true_iff in Ok. destruct Ok as [[Span Edge] Route].
       unfold Joint.long_outside in Span. rewrite Req in Span.
       exact (Long n r k d args j Resume Span Req Eq Route Own Fast Edge). }
  destruct (ImageRedirect.request x) as [[[[n sig] d] args]|] eqn:Req in Eq; [|contradiction].
  apply (Named n sig d args Resume Out Req).
  destruct (packet x) eqn:Send in Eq.
  - destruct (owner n) as [j|] eqn:Own in Eq.
    + destruct (Joint.edges _ _ _ _ _ _ _ _ _) eqn:Edge in Eq; [|contradiction].
      left. exact (conj Eq (conj Send (ex_intro _ j (conj Own Edge)))).
    + destruct (runtime n sig d args) eqn:Run in Eq.
      * right; left. exact (conj Eq (conj Send (conj Own Run))).
      * right; right; left. exact (conj Eq (conj Send (conj Own Run))).
  - destruct (Redirect.extra _ _ _ _ _ _ _ _) eqn:Extra in Eq; [|contradiction].
    right; right; right. exact (conj Eq (conj Send Extra)).
Qed.
End Routes.
