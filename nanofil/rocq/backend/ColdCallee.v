(** A direct call enters the file that reads the imported address.
    Its cache is still empty, so the callee calls back into the first
    file for the [[getter]]. We check the two transfers and the return
    against the instructions that the compiler emitted. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Compiled Amd64AuditCompiler Regs Amd64Procedure Amd64ProcedureLoop Amd64File Amd64Checks Gimso SelectTerms SelectRep SelectRuntime
  SelectCrossEdge FunctionImage ImageViews SelectImportedExample ViewFiles ViewReady ViewCold
  LockHeap LockHelpers LockSites LockLinks LockReady.
From Backend Require ResolutionControl ImageEnvironment ImageLines ImageBuild DirectManifest DirectGrants
  Resolution Placement Ownership DirectSafety DirectGetter DirectProvider DirectNoLocals LibraryEmpty LibrarySafety.
Import ListNotations PublishedData.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
From Nanofil Require IRNotation.
Module Body.
Import IRNotation.
Definition outer := ir_fn{ "export" "outer"() -> (RClass P) {
  @"start": call %"p":P = $"address"() => ret %"p" } }.
End Body.
Definition source i := if Nat.eqb i 0 then [IFunc address_of_g] else [IData key LExport 16 [Zero 16];IFunc Body.outer].
Definition text i := match force_pieces (module_code_allocated (source i)) with Some xs => output_lines xs | _ => [] end.
Definition listings := Eval vm_compute in (text O,text 1%nat).
Definition lines i := if Nat.eqb i 0 then fst listings else snd listings.
From Backend Require ColdPair MachineReplay.
Definition points i := map (fun r => (Z.to_pos (ColdPair.position (Z.pos (fst r))),xorb (Pos.eqb (fst r) 1055) (snd r))) (ResolutionControl.points lines i).
Definition labels i := map (fun r => (fst r,ColdPair.position (snd r))) (ResolutionControl.names lines i) ++
  [("filc_free_singleton",2048);("filc_current_marking_state",32)] ++
  if Nat.eqb i 0 then [(getter,51039)] else [("pizlonatedFIP9_address",50005);("pizlonated_address",50045);("pizlonatedFO_address",50071)].
Definition symbols := ImageEnvironment.Table labels [ImageEnvironment.Row key (Some 1%nat) [O] (ImageEnvironment.Data pair false)]
  (fun _ _ n => n) (fun _ => None) (fun _ => false) (fun _ => []) 2064.
Definition patch (i:nat) := if Nat.eqb i 0 then [] else [("pizlonatedFI9_address",50005)].
Definition helpers := ColdPair.helpers.
Lemma accepted : ImageBuild.check symbols 0 source lines points 2 = true.
Proof. vm_compute. reflexivity. Qed.
Definition files := ImageBuild.files symbols 0 source lines points 2 accepted (fun _ _ => None) helpers (fun _ _ => None).
Definition locate := Ownership.locate 2 points 0.
Definition relocate i := Resolution.resolve symbols patch (Ownership.number 2 i).
Definition run := MachineReplay.replay files locate relocate.
Definition request := mkFunctionCall "pizlonatedFIP9_outer" Body.outer [] memory cold.
Example resolved : Resolution.check symbols 0 lines points 2 ResolutionControl.same patch (fun _ _ => None) = true /\
  Placement.check symbols 0 source lines points 2 ResolutionControl.same (Resolution.resolve symbols patch) [] = true.
Proof. vm_compute. split; reflexivity. Qed.

(** The log lists the last transfer first. The middle entry records
    both cache words just before the getter starts. *)
Definition trace (go : nat -> list (@event 2) -> Fin.t 2 -> nat -> machine -> option (list (@event 2) * Fin.t 2 * nat * machine)) :=
  match go 54%nat [] dst 44%nat cold with
  | Some ([back a b k _; into x r u y q; into d p _ e h],j,s,v) =>
    a = dst /\ b = src /\ k = 23%nat /\ x = src /\ r = 22%nat /\ y = dst /\ q = 17%nat /\
    d = dst /\ p = 61%nat /\ e = src /\ h = 5%nat /\ j = src /\ s = 23%nat /\
    cache_pair u pair 0 /\ published v pair /\ reg64_at v RAX = 64 /\ reg64_at v RDX = 64
  | _ => False end.
Lemma replayed : trace run.
Proof. match goal with |- ?G => let T := eval vm_compute in G in
    assert (Checked : T) by (repeat constructor; discriminate); exact (Checked <: G) end. Qed.
Definition result := exists u v z t, reaches files locate relocate dst request
  [back dst src 23 z;into src 22 u dst 17;into dst 61 t src 5] src 23 v /\
  cache_pair u pair 0 /\ published v pair /\ reg64_at v RAX = 64 /\ reg64_at v RDX = 64.
Lemma recorded go : trace go -> (forall n log i p u out j q v, reaches files locate relocate dst request log i p u ->
  go n log i p u = Some (out,j,q,v) -> reaches files locate relocate dst request out j q v) -> result.
Proof.
  unfold trace. intros Test Sound. destruct (go 54%nat [] dst 44%nat cold) as [[[[log j] s] v]|] eqn:F; [|contradiction].
  destruct log as [|[|a b k z] [|[x r u y q|] [|[d p t e h|] [|ev es]]]]; try contradiction.
  destruct Test as (-> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & Test).
  exists u,v,z,t. split; [eapply Sound; [apply begin_at; reflexivity|exact F]|exact Test].
Qed.
Example cold_callee : result.
Proof. apply (recorded run replayed). intros n log i p u out j q v H. exact (MachineReplay.sound files locate relocate dst request n log i p u H out j q v). Qed.
