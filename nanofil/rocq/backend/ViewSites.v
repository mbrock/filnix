(** The consumer enters with no permission to invoke the provider as
    a runtime helper. We follow every choice of undefined flags until
    the caller returns, including its visit to the other file. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Backend Require Import Asm Amd64Flow Amd64Machine Amd64ProcedureLoop Amd64File
  Gimso SelectRuntime FunctionImage SelectImportedExample ViewFiles ViewHonest ViewReady ViewRun.
Import ListNotations PublishedData.
Local Open Scope string_scope.

Definition internal i l u := match local_call (listing i) l, helper_form l, foreign files locate reloc i l u with
  | None, Ins "call" None [OPlt _], None => false | _,_,_ => true end.

Fixpoint safe_path (fuel : nat) i p u : Prop := match fuel with
  | O => False
  | S n => match nth_error (listing i) p with
    | Some (Label (LSym _)) => safe_path n i (S p) u
    | Some (Ins op suf args as l) => internal i l u = true /\ forall h,
      match step files locate reloc i p h l u with
      | Some (next j q _ ,v) => safe_path n j q v
      | _ => True end
    | _ => False end end.

Lemma no_helper log i p u : reached log i p u -> exists n, safe_path (S n) i p u.
Proof.
  intro Run. induction Run as [p At|log i p u name Run [n Tail] At|log i p u op suf args h j q e v Run [n Tail] At Step].
  - change (Some 5%nat = Some p) in At. injection At as <-. exists 50%nat. vm_compute. repeat constructor.
  - cbn [safe_path] in Tail. cbn [files SelectCrossEdge.code] in At. rewrite At in Tail. destruct n; [contradiction|now exists n].
  - cbn [safe_path] in Tail. cbn [files SelectCrossEdge.code] in At. rewrite At in Tail. specialize (proj2 Tail h) as Rest. rewrite Step in Rest.
    destruct n; [contradiction|now exists n].
Qed.

Theorem consumer_entry : FunctionImage.entry files locate reloc (w src) src (entry src).
Proof.
  split; [apply honest_views|]. split; [left; apply hit_ready|]. split; [vm_compute; reflexivity|].
  intros log j p l name u m A _ _ _ Run [-> _] At [[Local [Form Here]]|(a & _ & _ & _ & Target)].
  - destruct (no_helper _ _ _ _ Run) as [n Tail]. cbn [safe_path] in Tail.
    change (nth_error (listing src) p = Some l) in At. rewrite At in Tail.
    destruct l as [| |op suf args|]; try discriminate; try contradiction.
    destruct Tail as [Safe _]. unfold internal in Safe.
    change (local_call (listing src) (Ins op suf args) = None) in Local. rewrite Local,Form,Here in Safe. discriminate.
  - discriminate Target.
Qed.
