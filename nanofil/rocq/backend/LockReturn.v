(** We follow the provider up to its first return. The general visit
    theorem then gives the caller its roots and the newly published
    object at line 23 of the actual execution. *)
From Stdlib Require Import List String ZArith.
From Backend Require Import Asm Amd64Machine Amd64Step Amd64Flow Amd64File SelectRep SelectRuntime
  SelectCrossEdge FunctionImage ImageViews SelectImportedExample ViewFiles ViewCold
  LockHeap LockReady LockRoots LockRequest.
From Backend Require ImageCold ColdVisit.
Import ListNotations PublishedData.
Section Return.
Variable image : Stdlib.Vectors.Fin.t 2 -> file.
Variable find_line : Z -> option (Stdlib.Vectors.Fin.t 2 * nat).
Variable resolve : Stdlib.Vectors.Fin.t 2 -> string -> option Z.
Fixpoint returning (fuel : nat) p v := match fuel with
  | O => false
  | S n => match nth_error (code (image dst)) p with
    | Some (Label (LSym _)) => returning n (S p) v
    | Some (Ins op suf args as l) => match step image find_line resolve dst p quiet l v with
      | Some (next _ q None,t) => returning n q t
      | Some (next _ _ (Some _),_) => Nat.eqb n 0
      | _ => false end
    | _ => false end end.
Lemma follow V D c line u result state : ImageCold.visits image find_line resolve V D src c dst line u result state ->
  forall n p v log, state p v -> returning n p v = true ->
  match replay image find_line resolve n log dst p v with Some (_,_,_,t) => result t | _ => False end.
Proof.
  intro Visit. induction n as [|n IH]; intros p v log State; [discriminate|].
  destruct (Visit _ _ State) as (_ & _ & Line & _ & _ & Next).
  cbn [replay returning]. destruct Line as [(op & suf & args & At)|(name & At & Later)]; rewrite At.
  - destruct (step _ _ _ _ _ _ _ _) as [[a t]|] eqn:Step; [|discriminate].
    destruct (Next op suf args quiet a t At Step) as [(k & -> & More)|[(-> & Result)|(s & why & _ & -> & _)]]; [now apply IH| |discriminate].
    destruct n; [exact (fun _ => Result)|discriminate].
  - now apply IH.
Qed.
End Return.
Lemma push n : run (S n) [] src 22 before = run n [into src 22 before dst 153] dst 153
    (push_address before (ViewFiles.addr src 23)).
Proof.
  cbn [replay files SelectCrossEdge.code]. rewrite (proj1 (crosses before)).
  assert (Call : step files locate reloc src 22 quiet (Ins "call"%string None [OPlt (LSym getter)]) before =
    Some (next dst 153 (Some (into src 22 before dst 153)),push_address before (ViewFiles.addr src 23))) by reflexivity.
  now rewrite Call.
Qed.
Theorem returned : reached events src 23 after /\ receive after.
Proof.
  split; [exact (proj1 (proj2 (proj2 crossed)))|].
  destruct (ColdVisit.visit files locate reloc views2 empty_frame src origin dst 22 before 153 key
    point none (fun _ => false) (arrays_of cold) pair false receive offer) as (state & Visit & Start).
  set (v := push_address before (ViewFiles.addr src 23)) in *.
  pose proof (follow _ _ _ _ _ _ _ _ _ state Visit 18 153 v [into src 22 before dst 153] Start ltac:(vm_compute; reflexivity)) as Result.
  unfold after. rewrite push. fold v.
  destruct (run _ _ _ _ _) as [[[[log i] p] u]|]; [exact Result|contradiction].
Qed.
