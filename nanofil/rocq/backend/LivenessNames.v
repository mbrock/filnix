(** We prove that the [[frame]] allocator's
    liveness equation preserves sorted sets and
    is monotone for each name separately. The
    proof includes values that [[phi]] nodes
    read on individual edges. *)

From Stdlib Require Import List Bool ZArith Lia Sorting.Sorted.
From Nanofil Require Import Term Maps Syntax Cfg.
From Backend Require Import Order Plan Fuse Liveness OrderNames OrderOperations
  LivenessRounds LivenessSweep LivenessCells.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition valid_map {A} (P : A -> Prop) (m : nmap A) :=
  forall l x, nm_find l m = Some x -> P x.

Lemma map_empty {A} (P : A -> Prop) : valid_map P nm_empty.
Proof. intros l x Hit. rewrite nm_find_empty in Hit. discriminate. Qed.

Lemma map_add {A} (P : A -> Prop) l x m :
  valid_map P m -> P x -> valid_map P (nm_add l x m).
Proof.
  intros Old New k y Found. rewrite nm_find_add in Found.
  destruct (name_eqb k l); [now injection Found as <- |exact (Old _ _ Found)].
Qed.

Lemma map_sets (m : nmap (list name)) : valid_map canonical m -> ready names_at canonical m.
Proof.
  intros Good l. unfold names_at. destruct (nm_find l m) eqn:Found; [exact (Good _ _ Found)|].
  constructor.
Qed.

Definition inputs bs := nm_of_list (map (fun b => (fb_label b, block_gen_kill b)) bs).
Definition valid_pair (p : list name * list name) := canonical (fst p) /\ canonical (snd p).

Lemma inputs_valid bs : valid_map valid_pair (inputs bs).
Proof.
  unfold inputs, nm_of_list.
  enough (forall m, valid_map valid_pair m ->
    valid_map valid_pair (fold_left (fun m p => nm_add (fst p) (snd p) m)
      (map (fun b => (fb_label b, block_gen_kill b)) bs) m))
    as All by (apply All, map_empty).
  induction bs as [|b bs IH]; intros m Good; [exact Good|].
  apply IH, map_add; [exact Good|]. unfold valid_pair. split; apply names_sorted.
Qed.

Lemma block_edges_valid b : valid_map canonical (block_edge_uses b).
Proof.
  unfold block_edge_uses.
  match goal with
  | |- valid_map _ (fold_left ?step ?ls _) =>
      enough (forall m, valid_map canonical m -> valid_map canonical (fold_left step ls m))
        as All by (apply All, map_empty);
      induction ls as [|l rest IH]; intros m Good; [exact Good|]
  end.
  apply IH, map_add; [exact Good|apply names_sorted].
Qed.

Lemma edges_valid bs : valid_map (valid_map canonical) (phi_edge_uses bs).
Proof.
  unfold phi_edge_uses.
  match goal with
  | |- valid_map _ (fold_left ?step _ _) =>
      enough (forall m, valid_map (valid_map canonical) m ->
        valid_map (valid_map canonical) (fold_left step bs m))
        as All by (apply All, map_empty)
  end.
  induction bs as [|b bs IH]; intros m Good; [exact Good|].
  cbn [fold_left]. apply IH. destruct (fb_phis b); [exact Good|].
  apply map_add; [exact Good|apply block_edges_valid].
Qed.


(** ## The demand from successors

    The live-out set includes every successor's live
    inputs. An edge contributes its phi operands
    whether or not those operands are live at the
    successor's own entry. *)

Definition edge_set (eu : nmap (nmap (list name))) s l :=
  match nm_find s eu with
  | Some m => names_at m l
  | None => []
  end.

Definition gather eu (m : nmap (list name)) l out s :=
  let out1 := nunion out (names_at m s) in
  match nm_find s eu with
  | Some more => nunion out1 (names_at more l)
  | None => out1
  end.

Definition coming eu m l ss t :=
  exists s, In s ss /\ (In t (names_at m s) \/ In t (edge_set eu s l)).

Lemma gather_spec (eu : nmap (nmap (list name))) m l (out : list name) s :
  valid_map (valid_map canonical) eu -> ready names_at canonical m ->
  canonical out ->
  canonical (gather eu m l out s) /\
  forall t, In t (gather eu m l out s) <->
    In t out \/ In t (names_at m s) \/ In t (edge_set eu s l).
Proof.
  intros Valid Good Sorted. destruct (name_union _ _ Sorted (Good s)) as [Ready Both].
  unfold gather, edge_set. destruct (nm_find s eu) as [more|] eqn:Found.
  - destruct (name_union _ _ Ready (map_sets _ (Valid _ _ Found) l)) as [Final All].
    split; [exact Final|]. intro t. rewrite All, Both. tauto.
  - split; [exact Ready|]. intro t. rewrite Both. cbn [In]. tauto.
Qed.

Lemma gather_all (eu : nmap (nmap (list name))) m l ss (out : list name) :
  valid_map (valid_map canonical) eu -> ready names_at canonical m ->
  canonical out ->
  canonical (fold_left (gather eu m l) ss out) /\
  forall t, In t (fold_left (gather eu m l) ss out) <-> In t out \/ coming eu m l ss t.
Proof.
  intros Valid Good. revert out. induction ss as [|s ss IH]; intros out Sorted.
  - split; [exact Sorted|]. intro t. split; [intro Here; now left|].
    intros [Here|[i [[] _]]]. exact Here.
  - destruct (gather_spec eu m l out s Valid Good Sorted) as [Next Add].
    destruct (IH _ Next) as [Final All]. split; [exact Final|]. intro t.
    cbn [fold_left]. rewrite All, Add. unfold coming. split.
    + intros [[Here|Read]|(i & Later & Use)].
      * now left.
      * right. exists s. split; [now left|exact Read].
      * right. exists i. split; [now right|exact Use].
    + intros [Here|(i & [<-|Later] & Read)].
      * left. now left.
      * left. now right.
      * right. now exists i.
Qed.

Lemma names_out (eu : nmap (nmap (list name))) m l ss :
  valid_map (valid_map canonical) eu -> ready names_at canonical m ->
  canonical (live_out eu m l ss) /\
  forall t, In t (live_out eu m l ss) <-> coming eu m l ss t.
Proof.
  intros Valid Good. destruct (gather_all _ _ l ss [] Valid Good ltac:(constructor)) as [Sorted All].
  split; [exact Sorted|]. intro t. specialize (All t). cbn [In] in All. unfold live_out, gather in *. tauto.
Qed.


(** ## One name at a time

    The generated and killed sets do not depend
    on the liveness table. The membership of a
    temporary in the new set therefore depends
    only on that temporary's old memberships. *)

Definition successors (succs : nmap (list name)) l :=
  match nm_find l succs with Some ss => ss | None => [] end.

Definition equation bs succs l m :=
  match nm_find l (inputs bs) with
  | Some (gen,kill) =>
      let out := live_out (phi_edge_uses bs) m l (successors succs l) in
      nunion gen (nsubtract out kill)
  | None => names_at m l
  end.

Definition demand bs succs l m t :=
  match nm_find l (inputs bs) with
  | Some (gen,kill) =>
      In t gen \/ (coming (phi_edge_uses bs) m l (successors succs l) t /\ ~ In t kill)
  | None => In t (names_at m l)
  end.

Lemma equation_spec bs succs l m :
  ready names_at canonical m ->
  canonical (equation bs succs l m) /\
  forall t, In t (equation bs succs l m) <-> demand bs succs l m t.
Proof.
  intro Good. unfold equation, demand.
  destruct (nm_find l (inputs bs)) as [[gen kill]|] eqn:Found; [|split; [exact (Good _)|now intros]].
  destruct (inputs_valid _ _ _ Found) as [Gen Kill].
  destruct (names_out _ _ l (successors succs l) (edges_valid bs) Good) as [Out AtExit].
  destruct (name_subtract _ _ Out Kill) as [Mid Sub].
  destruct (name_union _ _ Gen Mid) as [Ready Add]. split; [exact Ready|].
  intro t. cbn [fst snd] in Add,Sub. rewrite Add, Sub, AtExit. reflexivity.
Qed.

Lemma equation_grows bs succs l m u t :
  ready names_at canonical m -> ready names_at canonical u ->
  (forall i, In t (names_at m i) -> In t (names_at u i)) ->
  In t (equation bs succs l m) -> In t (equation bs succs l u).
Proof.
  intros Good Ready More. rewrite (proj2 (equation_spec bs succs l _ Good) t),
    (proj2 (equation_spec bs succs l _ Ready) t).
  unfold demand. destruct (nm_find l (inputs bs)) as [[gen kill]|]; [|now apply More].
  intros [Here|[(s & Target & Use) Kept]]; [now left|]. right. split; [|exact Kept].
  exists s. split; [exact Target|]. destruct Use as [Read|Phi]; [left; now apply More|now right].
Qed.
