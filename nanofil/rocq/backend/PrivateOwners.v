(** A file can publish a pointer to a private function without exporting
    its name. We use the qualified object key to recover the file and
    check its label against the address in the inventory. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics.
From Backend Require Import Asm Layout Amd64Flow Amd64ProcedureLoop ImageEnvironment.
From Backend Require ImageBuild ImagePrivate DirectManifest Ownership NextChoice Emit.
Import ListNotations.
Local Open Scope list_scope.
Section Owners.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable T : table.
Variable source : nat -> Syntax.module.
Variable listing : nat -> list line.

(** The label points to the header, sixteen bytes before the address
    that the program passes as a function pointer. *)
Definition located j s b := let l := function_object_symbol s in
  match label_pc (listing j) l, symbol T j l with
  | Some _,Some x => Z.eqb x (b-16) | _,_ => false end.
(** A pointer can cross a file boundary even though no other file can
    import the name. Only the defining file may name the object. *)
Definition add (r:row) : list (name * id) :=
  match provider r, readers r, value r, key r with
  | Some j, [], Function b, TAtom s =>
    match Emit.decode_private s, find (fun i => Nat.eqb (Ownership.number count i) j) (Ownership.enumerate count),
          find_direct (key r) (source j) with
    | Some (k,_),Some i,Some (Defined f) =>
      if Z.eqb k (Z.of_nat j) && ImagePrivate.private f && fits T j r && located j s b
      then [(key r,i)] else []
    | _,_,_ => [] end
  | _,_,_,_ => [] end.
(** After [ImagePrivate] qualifies the names, append the private owners
    to the public manifest. The usual inventory check still rejects a
    missing owner or a definition in the wrong file. *)
Definition extend (public:list (name * id)) := public ++ flat_map add (functions T).

Lemma accepted r n i : In (n,i) (add r) ->
  let j := Ownership.number count i in
  ImagePrivate.original n = false /\ key r = n /\ provider r = Some j /\ readers r = [] /\
  exists f b, find_direct n (source j) = Some (Defined f) /\ ImagePrivate.private f = true /\
    value r = Function b /\ located j (name_text n) b = true.
Proof.
  unfold add. destruct (provider r) as [j|], (readers r), (value r) as [g ro|b], (key r) as [|s| |];
    try contradiction.
  destruct (Emit.decode_private s) as [[k t]|] eqn:E; [|contradiction].
  destruct (find _ _) as [u|] eqn:Index; [|contradiction].
  destruct (find_direct (TAtom s) (source j)) as [[f|]|] eqn:Body; try contradiction.
  destruct (_ && _) eqn:C; [|contradiction]. intros [H|[]]. inversion H; subst.
  apply find_some in Index as [_ I]. apply Nat.eqb_eq in I. subst j.
  rewrite !andb_true_iff in C. cbn [ImagePrivate.original]. rewrite E.
  repeat split. exists f,b. intuition.
Qed.

(** A table entry alone cannot establish the address. The checked
    listing must contain the label at the recorded offset. *)
Theorem address_checked base points r n i :
  ImageBuild.check T base source listing points count = true -> In (n,i) (add r) ->
  let j := Ownership.number count i in
  exists p b, value r = Function b /\ label_pc (listing j) (function_object_symbol (name_text n)) = Some p /\
    (b-16 = base + ImageLines.offset (points j) p)%Z.
Proof.
  intros Check InRow. destruct (accepted _ _ _ InRow) as (_ & _ & _ & _ & f & b & _ & _ & B & L).
  unfold located,Ownership.number in L. destruct (label_pc _ _) as [p|] eqn:P; [|discriminate].
  rewrite (ImageBuild.linked _ _ _ _ _ _ Check i _ _ P) in L.
  apply Z.eqb_eq in L. exists p,b. auto.
Qed.

(** An external reference uses the original spelling. A pointer can
    select a private body only through its qualified key. *)
Lemma public_owner public n : ImagePrivate.original n = true ->
  DirectManifest.owner (extend public) n = DirectManifest.owner public n.
Proof.
  intros O. unfold DirectManifest.owner,extend. induction public as [|[p j] ps IH].
  2: { cbn [app find fst]. destruct (name_eqb n p); [reflexivity|exact IH]. }
  cbn [app]. destruct (find (fun r => name_eqb n (fst r)) (flat_map add (functions T))) as [[m i]|] eqn:E; [|reflexivity].
  apply find_some in E as [H Same]. apply term_eqb_eq in Same. cbn in Same. subst m.
  apply in_flat_map in H as [r [_ Hin]]. rewrite (proj1 (accepted _ _ _ Hin)) in O. discriminate.
Qed.
Theorem public_links files public ge n : ImagePrivate.original n = true ->
  NextChoice.links files (DirectManifest.owner (extend public)) ge n =
  NextChoice.links files (DirectManifest.owner public) ge n.
Proof. intros O. unfold NextChoice.links. now rewrite public_owner. Qed.
Corollary public_imports files public V i n : ImagePrivate.original n = true ->
  NextChoice.imports files (DirectManifest.owner (extend public)) V i n =
  NextChoice.imports files (DirectManifest.owner public) V i n.
Proof. intros O. unfold NextChoice.imports. now rewrite public_links. Qed.
End Owners.
