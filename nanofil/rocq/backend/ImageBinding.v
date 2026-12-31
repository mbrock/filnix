(** The linker can send a direct call to a library function outside the
    image. We show that this rule leaves the instruction alone when it
    calls a compiled function or a local [[thunk]]. *)
From Stdlib Require Import List String ZArith.
From Stdlib Require Fin.
From Backend Require Import Asm Layout Amd64Flow Amd64ProcedureLoop Amd64File SelectCrossEdge FunctionImage.
Import ListNotations.
Local Open Scope string_scope.

Section Binding.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.

Definition original i name :=
  (exists j q, overrides files units i name j q /\ unique_line files locate j q /\
    relocate i name = Some (address_of (addr (files j)) q) /\
    forall k r, overrides files units i name k r -> k = j /\ r = q) \/
  ((forall j q, ~ overrides files units i name j q) /\
    relocate i name = symbol_address (rt (files i)) name).
Definition old_linked := forall i name, original i name.

Lemma symbolic i l : (forall s, relocate i s = symbol_address (rt (files i)) s) ->
  routed_line files locate relocate i l = l.
Proof.
  intro Link. unfold routed_line,outside_call.
  destruct (helper_form l) as [| |op suf args|]; try reflexivity.
  repeat first [reflexivity | match goal with
    | |- context [label_pc _ ?name] => destruct (label_pc (code (files i)) name) as [p|] eqn:Label;
        [rewrite Link, (@linked _ _ (addr (files i)) name p Label), Z.eqb_refl; reflexivity|reflexivity]
    | |- match (match ?x with _ => _ end) with _ => _ end = _ => destruct x
    end].
Qed.

Lemma unchanged i name : original i name ->
  outside_call files locate relocate i (ins0 "call" [sym name]) = None.
Proof.
  unfold outside_call. cbn [helper_form ins0 sym plt].
  destruct (label_pc (code (files i)) name) as [p|] eqn:Label; [|reflexivity].
  intros [(j & q & _ & [At _] & Link & _)|[_ Link]].
  - rewrite Link. destruct (Z.eqb _ _); [reflexivity|]. unfold lookup.
    rewrite At. now destruct (line_at _ _).
  - rewrite Link, (@linked _ _ (addr (files i)) name p Label), Z.eqb_refl. reflexivity.
Qed.

Lemma silent i l : old_linked -> outside_call files locate relocate i l = None.
Proof.
  intro Old. unfold outside_call.
  destruct (helper_form l) as [| |op suf args|]; try reflexivity.
  repeat lazymatch goal with
  | |- match label_pc _ ?name with _ => _ end = None => exact (unchanged i name (Old i name))
  | |- match ?x with _ => _ end = None => destruct x; try reflexivity
  end.
Qed.

Lemma conservative i l : old_linked -> routed_line files locate relocate i l = l.
Proof. intro Old. unfold routed_line. now rewrite (silent i l Old). Qed.

Lemma agree i name key : image_linked files locate units relocate ->
  outside_call files locate relocate i (ins0 "call" [sym name]) = Some key ->
  exists x, bound_outside files locate units relocate i name x.
Proof.
  intros Linked Call. destruct (proj1 Linked i name) as [Over|[Here|Bound]]; [| |exact Bound].
  - rewrite (unchanged _ _ (or_introl Over)) in Call. discriminate.
  - rewrite (unchanged _ _ (or_intror Here)) in Call. discriminate.
Qed.

Lemma reroutes i name x : bound_outside files locate units relocate i name x ->
  exists key, outside_call files locate relocate i (ins0 "call" [sym name]) = Some key /\
    external_at (addr (files i)) x = Some key /\ key <> "_setjmp"%string.
Proof.
  intros (p & key & (_ & _ & Label) & _ & Link & Apart & Out & Miss & Key & Native).
  exists key. split; [|now split]. unfold outside_call,lookup. cbn [helper_form ins0 sym plt].
  rewrite Label,Link,Miss,Out, (proj2 (Z.eqb_neq _ _) Apart). exact Key.
Qed.

Lemma plt_call i name : outside_call files locate relocate i (ins0 "call" [plt name]) =
  outside_call files locate relocate i (ins0 "call" [sym name]).
Proof. reflexivity. Qed.

Lemma missed i name x u : bound_outside files locate units relocate i name x ->
  foreign files locate relocate i (ins0 "call" [sym name]) u = None.
Proof.
  intros (p & key & (_ & _ & Label) & _ & Link & _ & Out & Miss & _).
  unfold foreign,destination,file_decode,local_call,lookup. cbn [helper_form ins0 sym plt].
  now rewrite Label,Link,Miss,Out.
Qed.

(** A link that already satisfied the two original cases cannot bypass
    a thunk. Its weak entries still agree wherever neither file exports
    the implementation. *)
Lemma preserve : old_linked ->
  (forall i j name p q, units i = units j -> weak_entry files i name p -> weak_entry files j name q ->
    (forall k r, ~ overrides files units i name k r) -> (forall k r, ~ overrides files units j name k r) ->
    address_of (addr (files i)) p = address_of (addr (files j)) q) ->
  image_linked files locate units relocate.
Proof.
  intros Old Same. split.
  - intros i name. destruct (Old i name) as [Over|Here].
    + exact (or_introl Over).
    + exact (or_intror (or_introl Here)).
  - split.
    + intros i j name p q Unit P Q I J _ _. exact (Same i j name p q Unit P Q I J).
    + intros i j name x q _ Bound. destruct (reroutes _ _ _ Bound) as [key [Call _]].
      rewrite (silent _ _ Old) in Call. discriminate.
Qed.
End Binding.
