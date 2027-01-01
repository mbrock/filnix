(** A program can call the same library function from many places.
    We collect the names and calling conventions from the compiled plan
    so the library can prove one contract for each service a file uses.
    The image checker still decides which calls may leave the file. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term.
From Backend Require Import SelectTerms SelectRuntime SelectCrossEdge ImageViews SelectDriver.
From Backend Require Joint BufferedOrigin DirectManifest NextChoice ImageRedirect Redirect
  DeliveryDesign DeliveryGrant LibraryChoice LibraryOffer LibraryGeneric SelectFree.
Import ListNotations.

(** A call through a [[thunk]] and a redirected call ask for the same
    fast entry. A packet call needs the generic entry instead. *)
Inductive service := Free | Fast (n : name) | Generic (n : name).

Definition service_dec (a b : service) : {a = b} + {a <> b}.
Proof.
  assert (Names : forall n m : name, {n = m} + {n <> m}).
  { intros n m. destruct (term_eqb n m) eqn:E; [left; now apply term_eqb_eq|].
    right. intros ->. rewrite term_eqb_refl in E. discriminate. }
  decide equality; apply Names.
Defined.

Section File.
Context {count : nat} {extra : list Values.ptr}.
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
Let A := NextChoice.image raw (DirectManifest.owner providers) V i.

(** The scan only collects library obligations. A rejected instruction
    has none because it cannot pass the separate image check. *)
Definition request x :=
  match Joint.choose_route raw units V providers locate relocate library marks i x with
  | Joint.release => Some Free
  | Joint.thunk => match ImageRedirect.request x with Some (n,_,_,_) => Some (Fast n) | None => None end
  | Joint.generic => match ImageRedirect.request x with Some (n,_,_,_) => Some (Generic n) | None => None end
  | Joint.redirect => match ImageRedirect.request x with
      | Some (n,sig,d,args) => if Redirect.additional raw locate relocate V providers library i n sig d args
                              then Some (Fast n) else None
      | None => None end
  | _ => None end.

(** Two calls to the same name share a contract only if they use the
    same calling convention. *)
Definition required := nodup service_dec (flat_map (fun x => match request x with Some r => [r] | None => [] end)
  (items (program A))).

Variable D : footprint.
Variable c : function_call.
Variable how : BufferedOrigin.binding.
Let w := active_world V i D.

(** An ordinary caller passes its own arguments. A buffered caller must
    keep the original packet as well as the converted arguments. *)
Definition contract r := match r with
  | Free => SelectFree.free_links w (addr A) (program A) (env A)
  | Fast n => DeliveryDesign.per_entry (extra:=extra) w (addr A) (env A)
      (LibraryChoice.named library i n) (program A) c how
  | Generic n => Joint.buffered_generic_roots (extra:=extra) raw V providers library i D c
      (if BufferedOrigin.buffered c then how else BufferedOrigin.ordinary) n
  end.

Lemma ordinary n : BufferedOrigin.buffered c = false ->
  LibraryGeneric.grant (extra:=extra) raw V providers library i D c n <-> contract (Generic n).
Proof.
  intro B. cbn [contract]. rewrite B. split; intros Grant r obj key R L K;
    destruct (Grant r obj key R L K) as [Header Answer]; split; [exact Header| |exact Header|];
    intros site b xs m p u F thread delta Ask; apply Answer with (thread:=thread).
  - now apply BufferedOrigin.generic_ask_fixed in Ask.
  - now apply (proj2 (BufferedOrigin.generic_ask_fixed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B)).
Qed.

Let grant := Joint.grant_roots (extra:=extra) raw units V providers locate relocate library marks i D c how.
Lemma item x : grant x <-> match request x with Some r => contract r | None => True end.
Proof.
  unfold grant,Joint.grant_roots,request. cbn zeta.
  destruct (Joint.choose_route _ _ _ _ _ _ _ _ _ _); try reflexivity.
  - destruct (ImageRedirect.request x) as [[[[n sig] d] args]|]; reflexivity.
  - destruct (ImageRedirect.request x) as [[[[n sig] d] args]|]; [|reflexivity].
    destruct (BufferedOrigin.buffered c) eqn:B; [cbn [contract]; now rewrite B|now apply ordinary].
  - unfold DeliveryGrant.grant. destruct (ImageRedirect.request x) as [[[[n sig] d] args]|].
    + destruct (Redirect.additional _ _ _ _ _ _ _ n sig d args) eqn:Test.
      * split; [intro Law; exact (Law n sig d args eq_refl Test)|].
        intros Answer a b e ys Eq _. now injection Eq as <- <- <- <-.
      * split; [auto|]. intros _ a b e ys Eq More. injection Eq as <- <- <- <-. congruence.
    + split; [auto|]. intros _ a b e ys Eq. discriminate.
Qed.

(** The list asks for exactly the contracts that the per-instruction
    proof needs, including calls that happen to lie in dead code. *)
Theorem exact_requests : (forall x, In x (items (program A)) -> grant x) <->
  (forall r, In r required -> contract r).
Proof.
  split.
  - intros All r InList. apply nodup_In,in_flat_map in InList as (x & X & R).
    pose proof (proj1 (item x) (All x X)) as G. destruct (request x); [|contradiction].
    destruct R as [<-|[]]. exact G.
  - intros All x X. apply item. destruct (request x) as [r|] eqn:R; [|exact I].
    apply All,nodup_In,in_flat_map. exists x. split; [exact X|rewrite R; now left].
Qed.
End File.
