(** A call through the linkage table can reach a compiled [[getter]]
    instead of leaving the image. We check the destination and binding
    of each such call in all four files. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow Amd64ProcedureLoop Amd64File Amd64Checks Amd64Aux Gimso SelectRep SelectFootprint SelectRuntime SelectLocalSpace SelectTerms ImageViews SelectCrossEdge FunctionImage SelectImport.
From Backend Require ImageGraft ImageEnvironment DirectBuild ImageExtended InitialCaps SelectGetterExample DirectManifest NextChoice Ownership Amd64GetterCold.
From Backend Require Import JointFiles JointWorld JointBase.
From Backend Require JointLinks.
Import ListNotations PublishedData.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Definition known (i:Fin.t 4) := if Fin.eqb i root then ["pizlonated_v";"pizlonated_w"] else if Fin.eqb i wi then ["pizlonated_leaf"] else [].
Lemma scan (available : bool) i : let A := (files available) i in forallb (fun x => match local_call (code A) x,helper_form x with
    | None, Ins "call" None [OPlt (LSym k)] => match symbol_address (SelectCrossEdge.rt A) k with
      | Some y => match locate y with None => true | Some _ => existsb (String.eqb k) (known i) end
      | None => true end
    | _,_ => true end) (code A) = true.
Proof. destruct (indices i) as [->|[->|[->| ->]]]; vm_compute; reflexivity. Qed.
Lemma names (available : bool) i n : In n (known i) -> exists j q k, n = getter_symbol (name_text k) /\ getter_route (files available) locate i j q k /\ getter_binding (files available) (at_file V i) i j k.
Proof.
  intro Found.
  destruct (indices i) as [->|[->|[->| ->]]]; vm_compute in Found; try contradiction;
    repeat (destruct Found as [<-|Found]; [idtac|]); try contradiction.
  all: first [exists vi,34%nat,(TAtom "v"); split; [reflexivity|] | exists wi,52%nat,(TAtom "w"); split; [reflexivity|] | exists li,26%nat,(TAtom "leaf"); split; [reflexivity|]].
  all: split; [split; [discriminate|split; [reflexivity|first [exists 33248; split; reflexivity|exists 49920; split; reflexivity|exists 65888; split; reflexivity]]]|left].
  1: exists 33968. 2: exists 50352. 3: exists 66320.
  all: split; [left|repeat split; reflexivity].
  all: split; [do 4 eexists; split; [now left|split; [now left|repeat first [left; reflexivity|right]]]|].
  all: do 3 (split; [reflexivity|]); split; [intros lk a items [Bad|Rest]; try discriminate; first [contradiction|destruct Rest as [Bad|[]]; discriminate]|reflexivity].
Qed.
Lemma classified (fs : Fin.t 4 -> file) loc (view : @views 4) :
  (forall i, let A := fs i in forallb (fun x => match local_call (code A) x,helper_form x with
    | None, Ins "call" None [OPlt (LSym k)] => match symbol_address (SelectCrossEdge.rt A) k with
      | Some y => match loc y with None => true | Some _ => existsb (String.eqb k) (known i) end
      | None => true end
    | _,_ => true end) (code A) = true) ->
  (forall i n, In n (known i) -> exists j q k, n = getter_symbol (name_text k) /\ getter_route fs loc i j q k /\ getter_binding fs (at_file view i) i j k) ->
  direct_services fs loc view.
Proof.
  intros Scan Names i l name A Member Local Form. pose proof (Scan i) as Check. cbn zeta in Check. fold A in Check.
  apply forallb_forall with (x:=l) in Check; [|exact Member]. rewrite Local,Form in Check.
  cbn [ins0 plt] in Check. destruct (symbol_address _ name) as [y|] eqn:E; [|left; intros x Bad; discriminate].
  destruct (loc y) as [hit|] eqn:At; [|left; intros x Eq; injection Eq as <-; exact At].
  apply existsb_exists in Check as (n & Found & Eq). apply String.eqb_eq in Eq. subst name. right. exact (Names i n Found).
Qed.
Lemma services (available : bool) : direct_services (files available) locate V.
Proof. exact (classified (files available) locate V (scan available) (names available)). Qed.
