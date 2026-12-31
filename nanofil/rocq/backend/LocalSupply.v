(** Both functions live in one file. The only helper that needs to
    borrow the caller's stack copies the arguments to the heap. The
    physical caller supplies that space even at a buffered entry. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Semantics ExternalMachine.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Flow Amd64Step Amd64File Amd64Machine
  Amd64Word Amd64Memory Amd64Procedure Amd64AuditInterface Amd64ProcedureLoop SelectFootprint
  Gimso SelectTerms SelectRuntime SelectRep SelectContext SelectImport SelectCrossEdge SelectCrossLinks
  FunctionImage PacketFixture PacketImage PacketHeap PacketRuntime PacketPlacement PacketSpace PacketLinks.
From Backend Require PacketRoot SelectReturn.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
From Backend Require Import ImageViews LocalImage LocalTable LocalBad SelectDriver.
From Backend Require NextChoice DirectManifest Joint DirectGrants BufferedOrigin DirectBuild ImageEnvironment.
Definition fs data := NextChoice.image raw (DirectManifest.owner []) (view_at data).
Definition route data := Joint.choose_route raw units (view_at data) [] where_at bind (fun _ _ => None) (fun _ => false).
Lemma unique_file (i:Fin.t 1) : i = root.
Proof. refine (Fin.caseS' i (fun j => j = root) eq_refl _); apply Fin.case0. Qed.
Lemma library_ok : ImageEnvironment.library_sound T LocalTable.runtime.
Proof.
  intros r i b f [<-|[]] _ P; discriminate.
Qed.
Section Control.
Variable data : Z -> Z.
Lemma maps : DirectBuild.stack_contract T LocalTable.runtime (call_at data).
Proof.
  intros n u t _ E. change (helper n u = Some t) in E. unfold helper in E.
  repeat match type of E with context [if ?k then _ else _] => destruct k end;
    try discriminate; injection E as <-; auto.
Qed.
Definition clear (loc : Z -> option (Fin.t 1 * nat)) (A : file) := forallb (fun x => match local_call (code A) x,helper_form x with
    | None, Ins "call" None [OPlt (LSym k)] => match symbol_address (SelectCrossEdge.rt A) k with
      | Some y => match loc y with None => true | Some _ => false end
      | None => true end
    | _,_ => true end) (code A).
Lemma classified files loc : (forall i, clear loc (files i) = true) -> direct_services files loc (view_at data).
Proof.
  intros S i l name A Member Local Form. pose proof (S i) as Scan. unfold clear in Scan. fold A in Scan.
  apply forallb_forall with (x:=l) in Scan; [|exact Member]. rewrite Local,Form in Scan.
  cbn [ins0 plt] in Scan. left. intros y E. rewrite E in Scan. destruct (loc y); [discriminate|reflexivity].
Qed.
Lemma services : direct_services (fs data) where_at (view_at data).
Proof. apply classified. intro i. rewrite (unique_file i). vm_compute. reflexivity. Qed.
Hypothesis Lim : limit (call_machine (call_at data)) = 131072.
Lemma budget s : DirectGrants.frame (call_at data) s -> above s.
Proof.
  intros [->|(L & Tls & S & _)].
  - unfold above. rewrite Lim. change (128 + 32768 <= 131072 /\ 96 <= 128 /\ 128 <= 132424). lia.
  - rewrite Lim in L,S. change (tls s = 128) in Tls.
    change (131072-32768+8 <= stack s < 132424) in S. unfold above,stack_slack. lia.
Qed.
Lemma names i D : DirectGrants.names (fs data i) (active_world (view_at data) i D) = [promote_name].
Proof. rewrite (unique_file i). vm_compute. reflexivity. Qed.
Lemma loans : DirectGrants.guarded_grants (fs data) (view_at data) (call_at data) where_at bind.
Proof.
  intros i c n v mem w s _ _ N Frame _ _ _ _ _.
  change (In n (DirectGrants.names (fs data i) (active_world (view_at data) i empty_frame))) in N.
  rewrite names in N. destruct N as [<-|[]]. split; [now left|now apply budget].
Qed.
Lemma routes i : forallb (fun x => match route data i x with Joint.internal => true | _ => false end) (items together) = true.
Proof. rewrite (unique_file i). vm_compute. reflexivity. Qed.
Lemma supply : Joint.Supply raw units (view_at data) [] where_at bind (fun _ _ => None) (fun _ _ => false) (fun _ => false) root (call_at data).
Proof.
  intros i D c how A _ Frame _. split; [intros n Bad; discriminate|]. split.
  - intros B n v mem N _ _ _ _ _ _.
    change (In n (DirectGrants.names (fs data i) (active_world (view_at data) i D))) in N.
    rewrite names in N. destruct N as [<-|[]].
    split; [now left|]. change (above (call_machine (BufferedOrigin.lender c))).
    unfold BufferedOrigin.lender. rewrite B. exact (budget _ Frame).
  - intros x Member. rewrite (unique_file i) in *. pose proof (proj1 (forallb_forall _ _) (routes root) x Member) as Good.
    change (match route data root x with Joint.internal => true | _ => false end = true) in Good.
    assert (Hit : route data root x = Joint.internal).
    { destruct (route data root x); first [reflexivity|discriminate Good]. }
    unfold route in Hit. unfold Joint.grant_roots. cbn zeta. rewrite Hit. exact I.
Qed.
End Control.
