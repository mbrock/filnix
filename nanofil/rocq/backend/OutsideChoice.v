(** A compiled owner takes precedence over any library binding. Without
    an owner, a signature mismatch sends the caller to the adapter.
    A match needs a separate proof about the named fast entry. *)
From Stdlib Require Import String ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import SelectRuntime SelectCrossEdge SelectRep.
From Backend Require NextChoice OutsideRow OutsideFast OutsideEntry Hit SelectMixedWire SelectReservation.
Local Open Scope Z_scope.

Section Choice.
Context {count:nat} (owner:name -> option (Fin.t count)).

Inductive branch := compiled (j:Fin.t count) | adapter | matching.
Definition choose n sig tag := match owner n with
  | Some j => compiled j
  | None => match OutsideRow.route sig tag with Some _ => adapter | None => matching end end.

Lemma split n sig tag :
  (exists j, owner n = Some j /\ choose n sig tag = compiled j) \/
  (owner n = None /\ ((tag <> sig /\ choose n sig tag = adapter) \/
                      (tag = sig /\ choose n sig tag = matching))).
Proof.
  unfold choose,OutsideRow.route. destruct (owner n) as [j|]; [left; now exists j|].
  right. split; [reflexivity|]. destruct (Z.eqb_spec sig tag); [right|left]; auto.
Qed.

Context (files : Fin.t count -> file) (locate : Z -> option (Fin.t count * nat))
  (i : Fin.t count) (w : world) (shared : Z -> option string).

(** A matching tag alone never supplies permission to call the library.
    The caller must resolve the same key as the shared service map. *)
Definition selected s sig g x key :=
  choose (site_name s) sig (OutsideRow.object_tag w (site_name s)) = matching /\
  OutsideFast.bind files locate i w s = Some (g,sig,(x,key)) /\
  OutsideEntry.restrict files locate shared i x = Some key /\ Hit.good s g.

(** The binding supplies the tag match. The caller still checks the
    result channel and stack space, without demanding identical types. *)
Lemma select s sig g x key : owner (site_name s) = None ->
  OutsideFast.bind files locate i w s = Some (g,sig,(x,key)) ->
  OutsideEntry.restrict files locate shared i x = Some key ->
  Hit.shape false (site_name s) (site_result s) (site_args s) g = true -> selected s sig g x key.
Proof.
  intros Own Bind Key Shape.
  destruct (OutsideFast.binding _ _ _ _ _ _ _ _ Bind) as (_ & _ & Match & Resolved).
  destruct (OutsideFast.resolved _ _ _ _ _ _ _ _ Resolved) as (_ & _ & Obj & _).
  split.
  - unfold choose,OutsideRow.object_tag,OutsideRow.route. now rewrite Own,Obj,Z.eqb_refl.
  - exact (conj Bind (conj Key (Hit.of_shape false s g Match Shape))).
Qed.

Lemma facts s sig g x key : selected s sig g x key ->
  NextChoice.links files owner (env (files i)) (site_name s) = None /\ fast_object w (site_name s) = Some (sig,x) /\
  0 <= SelectReservation.reservation (Abi.fast_args (site_args s)) <= stack_slack - 16.
Proof.
  intros (Choice & Bind & _ & Good). split.
  - unfold choose in Choice. unfold NextChoice.links. destruct (owner (site_name s)); [discriminate|].
    now destruct (find_fn _ _).
  - destruct (OutsideFast.binding _ _ _ _ _ _ _ _ Bind) as (_ & _ & _ & R).
    destruct (OutsideFast.resolved _ _ _ _ _ _ _ _ R) as (_ & _ & Obj & _).
    destruct (SelectMixedWire.wire_layout (Abi.fast_args (site_args s))) as (_ & _ & _ & Low & _).
    exact (conj Obj (conj Low (Hit.room _ _ Good))).
Qed.
End Choice.
