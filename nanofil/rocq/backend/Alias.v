(** An alias calls a function in its own file. A synthetic loader
    table also lists that function's name as imported data. The old
    scan demanded a runtime loan for the local call, even though the
    runtime could not honor it. The inventory now rejects the table,
    and the routed grant independently excludes the local call. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Compiled Amd64AuditCompiler Regs Amd64Procedure Amd64ProcedureLoop Amd64File Amd64Checks Gimso SelectTerms SelectRep SelectRuntime
  SelectCrossEdge FunctionImage ImageViews SelectImportedExample ViewFiles ViewReady ViewCold
  LockHeap LockHelpers LockSites LockLinks LockReady.
From Backend Require ResolutionControl ImageEnvironment ImageLines ImageBuild DirectManifest DirectGrants
  Resolution Placement Ownership DirectSafety DirectInventory DirectNarrow LibraryEmpty LibrarySafety.
Import ListNotations PublishedData.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
From Backend Require Import Amd64AuditTransfer Amd64AuditRegisters.
From Nanofil Require IRNotation.
Module Root.
Import IRNotation.
Definition f := ir_fn{ "export" "g"() -> (RClass L) { @"start": => ret #2 } }.
End Root.
Definition source i := if Nat.eqb i 0 then [IFunc Root.f; IAlias (TAtom "alias") (TAtom "export") key]
  else [IData key LExport 16 [Zero 16]].
Definition text i := match force_pieces (module_code_allocated (source i)) with Some xs => output_lines xs | _ => [] end.
Definition listings := Eval vm_compute in (text O,text 1%nat).
Definition lines i := if Nat.eqb i 0 then fst listings else snd listings.
Definition origins : origin_rows := [(Some ("g","c"),896,1024);(Some ("g","n"),960,1280)].
Section Any.
Variable valid : Fin.t 2 -> string -> machine -> Prop.
Definition view := @Views 2 (shared_world views2) valid (fun _ _ _ _ => True)
  (fun _ => PublishedData.table) (fun i => if consumer i then [key] else []) (fun _ => origins)
  (fun _ _ _ => iff_refl _) (fun _ _ _ _ => iff_refl _).
Definition request := mkFunctionCall "pizlonatedFIP2_g" Root.f [] memory cold.
Definition position a := match a with
  | 60 => 1024 | 70 => 896 | 73 => 1280 | 83 => 960
  | 1028 => 48 | 1034 => 16 | _ => 50000+a end.
Definition points i := map (fun r => (Z.to_pos (position (Z.pos (fst r))),xorb (Pos.eqb (fst r) 1055) (snd r))) (ResolutionControl.points lines i).
Definition labels i := map (fun r => (fst r,position (snd r))) (ResolutionControl.names lines i) ++
  [("filc_free_singleton",2048);("filc_current_marking_state",32)].
Definition symbols := ImageEnvironment.Table labels [ImageEnvironment.Row key (Some 1%nat) [O] (ImageEnvironment.Data pair false)]
  (fun _ _ n => n) (fun _ => None) (fun _ => false) (fun _ => origins) 2064.
Definition patch (_:nat) : list (string * Z) := [].
Definition helpers := ImageBuild.inert.
Lemma accepted : ImageBuild.check symbols 0 source lines points 2 = true.
Proof. vm_compute. reflexivity. Qed.
Definition raw := ImageBuild.files symbols 0 source lines points 2 accepted (fun _ _ => None) helpers (fun _ _ => None).
Definition files := DirectManifest.image raw view [].
Definition units (_ : Fin.t 2) := O.
Definition locate := Ownership.locate 2 points 0.
Definition relocate i := Resolution.resolve symbols patch (Ownership.number 2 i).

(** Only the inventory check rejects the image. The emitted call still
    names the [[getter]] and still resolves to a local label. *)
Lemma checks : (Resolution.check symbols 0 lines points 2 ResolutionControl.same patch (fun _ _ => None),
  Placement.check symbols 0 source lines points 2 ResolutionControl.same (Resolution.resolve symbols patch) [],
  DirectManifest.providers_ok raw units view [], DirectSafety.inventory raw view [] request,
  DirectNarrow.checked raw view [],DirectManifest.check raw units view [], DirectSafety.checked files units view,
  LibrarySafety.checked raw units view [] locate relocate LibraryEmpty.empty (fun _ _ => true),
  DirectGrants.names (files src) (at_file view src),local_call (code (files src)) (ins0 "call" [plt getter])) =
  (true,true,true,false,true,true,true,true,[getter],Some 27%nat).
Proof. vm_compute. reflexivity. Qed.

Example alias_name : DirectInventory.item_ok (at_file view src) (source O) cold
  (IAlias key (TAtom "export") (TAtom "other")) = false.
Proof. reflexivity. Qed.

(** The placeholder for a compiled getter returns zero in the stack
    register. An honest runtime must preserve that register. *)
Lemma compiled_rsp T H i w n g flag r j v :
  ImageEnvironment.route T (getter_symbol (name_text n)) = Some r ->
  ImageEnvironment.provider r = Some j -> ImageEnvironment.value r = ImageEnvironment.Data g flag ->
  imported_data w n = Some (g,flag) ->
  honest w (ImageEnvironment.runtime T (ImageEnvironment.graft T H) i) ->
  valid_call w (getter_symbol (name_text n)) v -> stack v = 0.
Proof.
  intros Route Provider Data Row Honest Valid.
  assert (Answer : call_helper (ImageEnvironment.runtime T (ImageEnvironment.graft T H) i)
    (getter_symbol (name_text n)) v = Some (ImageEnvironment.witness (payload_base g) flag)).
  { cbn [ImageEnvironment.runtime ImageEnvironment.graft call_helper ImageEnvironment.answer].
    rewrite Route,Provider. unfold ImageEnvironment.fake. now rewrite Data. }
  destruct (external_data_get _ _ Honest _ _ _ Row _ _ Valid Answer) as [[Conv _] _].
  symmetry. exact (registers_kept _ _ _ _ Conv RSP ltac:(cbn; intuition discriminate)).
Qed.
Lemma conflict D : honest (active_world view src D) (SelectCrossEdge.rt (files src)) ->
  ~ DirectGrants.grants files view request.
Proof.
  intros Honest Law. set (v := set_reg S64 RSP 131392 cold).
  assert (Hist : history v memory) by exact LockReady.initial.
  assert (Input : data_getter_site (at_file view src) request getter v) by (vm_compute; easy).
  destruct (Law src request getter v memory (or_introl eq_refl) (or_introl eq_refl) (or_introl eq_refl)
    Hist (or_intror Input) (clean v)) as [Valid _].
  pose proof (compiled_rsp symbols helpers O (active_world view src D) key pair false
    (ImageEnvironment.Row key (Some 1%nat) [O] (ImageEnvironment.Data pair false))
    1%nat v eq_refl eq_refl eq_refl eq_refl Honest Valid) as Bad. discriminate.
Qed.
Lemma stays v : foreign files locate relocate src (ins0 "call" [plt getter]) v = None.
Proof. reflexivity. Qed.
Lemma services : direct_services files locate view.
Proof.
  intros i l name A Member Local Form. left.
  assert (Check : forallb (fun x => match local_call (code A) x,helper_form x with
    | None, Ins "call" None [OPlt (LSym k)] => match symbol_address (SelectCrossEdge.rt A) k with
      | Some y => match locate y with None => true | Some _ => false end
      | None => true end
    | _,_ => true end) (code A) = true) by (unfold A; both i; vm_compute; reflexivity).
  apply forallb_forall with (x:=l) in Check; [|exact Member]. rewrite Local,Form in Check.
  cbn [ins0 plt] in Check. intros x E. rewrite E in Check. destruct (locate x); easy.
Qed.
Lemma root_conflict : honest (at_file view src) (SelectCrossEdge.rt (files src)) ->
  ~ DirectGrants.grants files view request.
Proof. exact (conflict (registered_frame (at_file view src))). Qed.
Lemma repaired : DirectGrants.routed_grants files view request locate relocate.
Proof.
  intros i c n v m w s Local Stay Names Frame Member. unfold w in Names. both i.
  - change (In n [getter]) in Names. destruct Names as [<-|[]]. discriminate Local.
  - destruct Member as [Bad|[]]. discriminate.
Qed.
End Any.

(** The narrow check also treats a copy of the address of free and
    a call in a raw function specially. Neither route can introduce
    a compiled data getter into a checked image. The loader refuses
    the external copy, and the emitter refuses every raw function. *)
Lemma free_copy md i rs n s : is_free_name n = true ->
  Abi.getter_target (Abi.module_symbols md) n = Plan.GetExternal s ->
  ImageEnvironment.copy_ok md i rs n = false.
Proof.
  intros Free Target. unfold ImageEnvironment.copy_ok. destruct (ImageEnvironment.named rs n); [|reflexivity].
  rewrite Target. destruct (find_direct n md), (find_alias n md); try reflexivity.
  rewrite Free. cbn [negb]. now rewrite andb_false_r.
Qed.

Lemma no_raw md ls n t : In (IOutside n t) md -> ImageBuild.replay md ls = false.
Proof.
  intro Inside. unfold ImageBuild.replay. destruct (ValidFast.valid_fast md) as [[|]|]; try reflexivity.
  assert (Fail : force_pieces (module_code_allocated md) = None).
  { unfold module_code_allocated,force_pieces. match goal with |- context [List.app _ ?xs] => generalize xs end.
    generalize (Abi.module_symbols md). intros sy tail. induction md as [|it rest IH]; [contradiction|].
    destruct Inside as [->|InRest]; [reflexivity|]. cbn [map List.app Plan.all_some]. rewrite (IH InRest).
    destruct (item_piece_allocated sy it tt); reflexivity. }
  rewrite Fail. apply andb_false_r.
Qed.
