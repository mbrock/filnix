(** A call through the linkage table can reach another file in the program.
    We scan both listings and check that the only such call fetches the
    function object for the worker from the file that defines it. *)

From Stdlib Require Import List String ZArith Lia Bool.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow Amd64ProcedureLoop Amd64File Amd64Checks Gimso SelectRep SelectRuntime SelectTerms ImageViews SelectCrossEdge FunctionImage SelectImport SelectDriver.
From Backend Require ImageGraft ImageEnvironment DirectBuild ImageExtended DirectManifest NextChoice Ownership DirectGrants BufferedOrigin Joint ResolutionControl.
From Backend Require Import MainFiles MainReplay MainSpace MainTables.
From Backend Require Import MainGrants.
From Backend Require Import SelectFootprint Amd64Aux Amd64Poll.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Definition known (i:Fin.t 2) := if Fin.eqb i root then ["pizlonated_worker"] else [].
Lemma scan i : let A := files i in forallb (fun x => match local_call (code A) x,helper_form x with
    | None, Ins "call" None [OPlt (LSym k)] => match symbol_address (SelectCrossEdge.rt A) k with
      | Some y => match locate y with None => true | Some _ => existsb (String.eqb k) (known i) end
      | None => true end
    | _,_ => true end) (code A) = true.
Proof. destruct (indices i) as [->| ->]; vm_compute; reflexivity. Qed.
Lemma names i n : In n (known i) -> exists j q k, n = getter_symbol (name_text k) /\ getter_route files locate i j q k /\ getter_binding files (at_file V i) i j k.
Proof.
  intro Found.
  destruct (indices i) as [->| ->]; vm_compute in Found; try contradiction;
    repeat (destruct Found as [<-|Found]; [idtac|]); try contradiction.
  exists other,26%nat,(TAtom "worker"). split; [reflexivity|].
  split; [split; [discriminate|split; [reflexivity|exists 33136; split; reflexivity]]|left].
  exists 33568.
  all: split; [left|repeat split; reflexivity].
  all: split; [do 4 eexists; split; [now left|split; [now left|repeat first [left; reflexivity|right]]]|].
  all: do 3 (split; [reflexivity|]); split; [intros lk a items [Bad|Rest]; try discriminate; first [contradiction|destruct Rest as [Bad|[]]; discriminate]|reflexivity].
Qed.
Lemma classified (fs : Fin.t 2 -> file) loc (view : @views 2) :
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
Lemma services : direct_services files locate V.
Proof. exact (classified files locate V scan names). Qed.
Ltac cases n b Row :=
  change (ImageEnvironment.lower T n = Some b) in Row;
  unfold ImageEnvironment.lower,ImageEnvironment.named in Row;
  cbn [ImageEnvironment.functions T ImageEnvironment.Table ImageEnvironment.inventory filter ImageEnvironment.value ImageEnvironment.key] in Row;
  repeat match type of Row with context [if ?k then _ else _] => destruct k eqn:? end; try discriminate;
  match goal with H : name_eqb n _ = true |- _ => apply term_eqb_eq in H; subst n end; injection Row as <-.
Local Abbreviation WW := (active_world V root).
Lemma functions D i : forall n x, function_lower (WW D) n = Some x ->
  symbol_address (rt (files i)) (function_object_symbol (name_text n)) = Some (x-16) /\
  forall v m, represents_memory (WW D) v m -> function_header v x.
Proof.
  intros n x Row. split; [cases n x Row; reflexivity|]. intros v m Hist.
  pose proof (MainTables.pin n x Row) as R.
  destruct (word v m (x-16) Hist ltac:(unfold fixed; intros; lia)) as [M E],(word v m (x-8) Hist ltac:(unfold fixed; intros; lia)) as [N F].
  unfold function_header. unfold word_at in E,F. rewrite E,F,M,N. destruct R as [->|[->| ->]]; vm_compute; easy.
Qed.
