(** A weak entry in one file can name a strong definition in another.
    We check the directives on both sides before using the instruction
    proof for a call that skips its [[thunk]]. The provider check in
    [DirectManifest] separately connects that definition to the IR. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Syntax.
From Backend Require Import Asm Amd64ProcedureLoop SelectCrossEdge SelectFamilies SelectDriver ImageRedirect.
From Backend Require ImageViews SelectRuntime SelectOutsideForm SelectScope DirectSelect DirectFrame Ownership SelectInvoke ImageLocalBindings.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Definition has_label ls n := match label_pc ls n with Some _ => true | None => false end.
Definition weak n l := match l with Dir (DWeak (LSym a)) => String.eqb a n | _ => false end.
Definition hidden n l := match l with Dir (DHidden (LSym a)) => String.eqb a n | _ => false end.
Definition strong n l := match l with Dir (DGlobl (LSym a)) => String.eqb a n | _ => false end.
Definition alias ls n l := match l with Dir (DSet (LSym a) (ELit (LSym b))) => String.eqb a n && has_label ls b | _ => false end.
Ltac expose H := repeat match type of H with context [match ?x with _ => _ end] => destruct x; try discriminate H end.
Lemma directives ls n : existsb (weak n) ls && existsb (hidden n) ls && has_label ls n = true ->
  exists p, In (Dir (DWeak (LSym n))) ls /\ In (Dir (DHidden (LSym n))) ls /\ label_pc ls n = Some p.
Proof.
  unfold has_label. rewrite !andb_true_iff,!existsb_exists. intros [[(x & X & W) (y & Y & H)] P].
  destruct (label_pc ls n); [|discriminate]. eexists. split; [|split; [|reflexivity]].
  - unfold weak in W. expose W. apply String.eqb_eq in W. now subst.
  - unfold hidden in H. expose H. apply String.eqb_eq in H. now subst.
Qed.
Lemma definition ls n : existsb (strong n) ls && existsb (alias ls n) ls = true ->
  In (Dir (DGlobl (LSym n))) ls /\ exists q target, In (Dir (DSet (LSym n) (ELit (LSym target)))) ls /\ label_pc ls target = Some q.
Proof.
  rewrite andb_true_iff,!existsb_exists. intros [(x & X & G) (y & Y & H)]. split.
  - unfold strong in G. expose G. apply String.eqb_eq in G. now subst.
  - unfold alias in H. expose H. apply andb_true_iff in H as [N P]. apply String.eqb_eq in N. subst.
    unfold has_label in P. destruct (label_pc _ _) eqn:At; [|discriminate]. eauto.
Qed.
Section Image.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable units : id -> nat.
Variable V : @ImageViews.views count.
Variable i : id.
Variable D : SelectRuntime.footprint.
Let A := files i.
Let md := program A.
Definition route x := match request x with
 | Some (n,sig,_,_) => match SelectRuntime.fast_object (ImageViews.at_file V i) n with
   | Some (tag,_) => let t := SelectOutsideForm.target n sig in let ls := code A in
     Z.eqb tag sig && (existsb (weak t) ls && existsb (hidden t) ls && has_label ls t) &&
     existsb (fun k => let dst := code (files k) in
       (if Fin.eq_dec i k then false else true) && Nat.eqb (units i) (units k) &&
       (existsb (strong t) dst && existsb (alias dst t) dst)) (Ownership.enumerate count)
   | None => false end
 | None => false end.
Lemma sound x : route x = true -> DirectSelect.resolved files units V i D x.
Proof.
  unfold route. destruct (request x) as [[[[n sig] r] args]|] eqn:Req; [|discriminate].
  destruct (SelectRuntime.fast_object _ _) as [[tag dst]|] eqn:Obj; [|discriminate].
  intros Test. apply andb_true_iff in Test as [Head List]. apply andb_true_iff in Head as [Tag Weak].
  apply Z.eqb_eq in Tag. subst tag. apply existsb_exists in List as (k & _ & Found).
  apply andb_true_iff in Found as [Pair Strong]. apply andb_true_iff in Pair as [Ne Same]. apply Nat.eqb_eq in Same.
  destruct (Fin.eq_dec i k); [discriminate|]. destruct (definition _ _ Strong) as [G (q & End)].
  exists k,n,sig,r,args,dst,q. split; [exact Req|]. split; [exact Obj|].
  split; [assumption|]. split; [exact Same|]. exact (conj (directives _ _ Weak) (conj G End)).
Qed.
Definition routes s := SelectScope.all_on (fun prog x => negb (fam_outside prog x) || route x) md s.
Lemma routed s : routes s = true -> forall x, In x (items md) -> s (fn x) = true ->
    fam_outside md x = true -> DirectSelect.resolved files units V i D x.
Proof.
  intros Routes x X Here Call. unfold routes in Routes.
  pose proof (SelectScope.checked_on _ _ _ _ Routes X Here) as H. cbn beta in H. rewrite Call in H. now apply sound.
Qed.

Let provide := DirectGetter.library files V i.
Definition check s os := DirectFrame.flat md s && SelectScope.all_on (family_with true false) md s &&
  SelectScope.all_on (DirectSelect.selected provide os) md s && routes s.
Lemma checked s os : check s os = true -> DirectSelect.checks files units V i D s os.
Proof.
  unfold check. rewrite !andb_true_iff. intros [[[Flat Family] Cases] Routes].
  exact (conj Family (conj (or_introl (conj Flat Cases)) (routed s Routes))).
Qed.

(** A weak symbol can send a local call to another file. The mixed
    check requires a strong local target for every such call. Imports
    still need the linker's override and the provider's definition. *)
Let scope := SelectInvoke.no_local_objects.
Definition mixed os := forallb (SelectScope.includes scope) md && SelectScope.closed_calls md scope &&
  ImageLocalBindings.checked md (code A) scope && SelectScope.all_on (family_with true false) md scope &&
  SelectScope.all_on (DirectSelect.mixed provide os) md scope && routes scope.

Lemma admitted os f : In (IFunc f) md -> check (fun _ => true) os || mixed os = true ->
  exists s, DirectSelect.checks files units V i D s os /\ s f = true.
Proof.
  intros Member Test. apply orb_true_iff in Test as [Flat|Test].
  - exists (fun _ => true). exact (conj (checked _ _ Flat) eq_refl).
  - unfold mixed in Test. rewrite !andb_true_iff in Test.
    destruct Test as [[[[[All Closed] Bind] Family] Cases] Routes].
    exists scope. split; [|exact (proj1 (forallb_forall _ _) All _ Member)].
    split; [exact Family|]. split; [right|exact (routed scope Routes)].
    split; [exact Closed|]. split; [|now split].
    intros g. unfold scope,SelectInvoke.no_local_objects. destruct (local_objects g); congruence.
Qed.
End Image.
