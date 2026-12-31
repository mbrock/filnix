(** One file copies a global address while both cache words are zero.
    A second file defines the data and compiles its [[getter]]. We
    place both listings in the memory that the lock proofs use and
    check the loader and runtime contracts for that placement. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Compiled Amd64AuditCompiler Regs Amd64Procedure Amd64ProcedureLoop Amd64File Amd64Checks Gimso SelectTerms SelectRep SelectRuntime
  SelectCrossEdge FunctionImage ImageViews SelectImportedExample ViewFiles ViewReady ViewCold
  LockHeap LockHelpers LockSites LockLinks LockReady ViewHonest.
From Backend Require ImageServices ImageExtended DirectBuild DirectNarrow.
From Backend Require ResolutionControl ImageEnvironment ImageLines ImageBuild DirectManifest DirectGrants
  Resolution Placement Ownership DirectSafety DirectGetter DirectProvider DirectNoLocals LibraryEmpty LibrarySafety.
Import ListNotations PublishedData.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Definition source i := if Nat.eqb i 0 then [IFunc address_of_g] else [IData key LExport 16 [Zero 16]].
Definition text i := match force_pieces (module_code_allocated (source i)) with Some xs => output_lines xs | _ => [] end.
Definition listings := Eval vm_compute in (text O,text 1%nat).
Definition lines i := if Nat.eqb i 0 then fst listings else snd listings.
Definition position a := match a with
  | 81 => 32256 | 91 => 35072 | 94 => 36096 | 104 => 38912
  | 1028 => 48 | 1034 => 16 | 22 => 50184 | _ => 50000+a end.
Definition points i := map (fun r => (Z.to_pos (position (Z.pos (fst r))),xorb (Pos.eqb (fst r) 1055) (snd r))) (ResolutionControl.points lines i).
Definition labels i := map (fun r => (fst r,position (snd r))) (ResolutionControl.names lines i) ++
  [("filc_free_singleton",2048);("filc_current_marking_state",32);
   (".LpizlonatedGP_stderr",800);("pizlonatedDO_stderr",80)] ++
  if Nat.eqb i 0 then [(getter,51039);(".LpizlonatedGP_hidden",832);("pizlonatedDO_hidden",2240);
    (".LpizlonatedGP_str.54",816);("pizlonatedDO_str.54",2176)]
  else [(".LpizlonatedGP_hidden",816);("pizlonatedDO_hidden",2176);(".LpizlonatedGP_str.54",832);("pizlonatedDO_str.54",2240);
   (".Lf..forigin_c",1024);(".Lf..origin_c",896);(".Lf..forigin_n",1280);(".Lf..origin_n",960)].
Definition symbols := ImageEnvironment.Table labels [ImageEnvironment.Row key (Some 1%nat) [O] (ImageEnvironment.Data pair false)]
  (fun _ _ n => n) (fun _ => None) (fun _ => false) (fun _ => []) 2064.
Definition patch (_:nat) : list (string * Z) := [].
Definition helpers := ImageEnvironment.Helpers (call_helper (ViewCold.rt src)) (helper_stop (ViewCold.rt src)).
Lemma accepted : ImageBuild.check symbols 0 source lines points 2 = true.
Proof. vm_compute. reflexivity. Qed.
Definition raw := ImageBuild.files symbols 0 source lines points 2 accepted (fun _ _ => None) helpers (fun _ _ => None).
Definition files := DirectManifest.image raw views2 [].
Definition units (_ : Fin.t 2) := O.
Definition locate := Ownership.locate 2 points 0.
Definition relocate i := Resolution.resolve symbols patch (Ownership.number 2 i).
Definition provide (i:Fin.t 2) n := consumer i && name_eqb n key.

Example needs_live_import : DirectNarrow.checked raw views2 [] = false /\
  DirectNoLocals.checked raw views2 [] = true.
Proof. vm_compute. split; reflexivity. Qed.

Lemma only n : copies_global (source O) n -> n = key.
Proof. intros (f & b & d & [F|[]] & B & I). injection F as <-. destruct B as [<-|[]], I as [E|[]]. now injection E. Qed.
Lemma fixed : ready caller_world (source O) origin.
Proof.
  pose proof (initial_call _ _ _ LockReady.admitted) as initial_call0.
  pose proof (initial_data _ _ _ LockReady.admitted) as initial_data0.
  pose proof LockReady.admitted as R. destruct R. constructor; try assumption.
  - destruct initial_call0 as [[_ (spec & u & E & Label & Mem & State & (Place & (K & Heap & Space & Stack & Roots & Packet & Cache & [Tbl Info] & Rest) & Back) & Args)] [Typed Bound]].
    split; [|split; [exact Typed|intros g a [F|[]]; injection F as <-; exact (Bound _ a (or_introl eq_refl))]].
    split; [now left|]. exists spec,u. refine (conj E (conj Label (conj Mem (conj State (conj _ Args))))).
    split; [exact Place|]. split; [|exact Back]. exists K. refine (conj Heap (conj Space (conj Stack (conj Roots (conj Packet (conj Cache (conj _ Rest))))))).
    split; [intros f [F|[]]; injection F as <-; exact (Tbl _ (or_introl eq_refl))|exact Info].
  - split; [intros n lk a items tag flags [Bad|[]]; discriminate|exact (proj2 initial_data0)].
  - intros n [Copy [Bad _]]. apply only in Copy. subst. discriminate.
  - intros n g sig [[Copy [Bad _]] _]. apply only in Copy. subst. discriminate.
  - intros n [(f & b & d & args & [F|[]] & B & I) _]. injection F as <-. destruct B as [<-|[]], I as [Bad|[]]. discriminate.
  - intros n [Copy _]. apply only in Copy. subst. left. exists pair,false,obj. repeat split.
  - apply flat_locals; [reflexivity|intros f [F|[]]; injection F as <-; reflexivity].
Qed.
Definition plain i := mkLinkage (ImageEnvironment.symbol symbols (Ownership.number 2 i))
  (call_helper (ViewCold.rt i)) (helper_stop (ViewCold.rt i)).
Lemma honest_plain i D : high_frame D -> honest (W i D) (plain i).
Proof.
  intro High. pose proof (LockHelpers.runtime i D High) as Old. pose proof (linked_data _ _ Old) as linked_data0. destruct Old.
  constructor; try assumption; try solve [intros; discriminate].
  - intros n g flag E. change (data_cache (w i) n = Some (g,flag)) in E.
    pose proof (linked_data0 n g flag E) as Link. destruct (keys _ _ _ E) as [->|[->|[->| ->]]]; both i;
      vm_compute in E; injection E as <- <-; first [exact Link|vm_compute; easy].
  - intros n which o info E. both i; destruct E as [E|[E|[E|[E|[]]]]]; try discriminate;
      injection E as A B C D1; subst; vm_compute; easy.
  - both i; vm_compute; reflexivity.
  - intros v m [Map _]. exists 32. split; [both i; vm_compute; reflexivity|]. split; [vm_compute; easy|].
    apply all_mapped_spec. intros k I. change (0 <= k < 4) in I. apply Map. lia.
Qed.
Lemma linked i D : high_frame D -> honest (W i D) (SelectCrossEdge.rt (files i)).
Proof.
  intro High. refine (ImageServices.extend _ _ _ _ _ _ (honest_plain i D High) _ _).
  - intros s v [[-> _]|[-> _]]; reflexivity.
  - intros n g ro Row. unfold imported_data in Row. destruct (existsb _ _) eqn:Listed; [|discriminate].
    destruct (keys i n _ Row) as [->|[->|[->| ->]]]; both i; try discriminate; vm_compute in Row; injection Row as <- <-.
    + exists warm,(ImageEnvironment.witness 64 false),(mkRegion (global_id 64) 0 GlobalData Live).
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [constructor; vm_compute; easy|easy].
    + exists ViewFiles.answer,ViewFiles.answer,(mkRegion (global_id 96) 112 GlobalData Live).
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [constructor; vm_compute; easy|easy].
  - intros n b v m Bad. discriminate.
Qed.
Lemma binding : data_binding files (at_file views2 src) src dst key pair.
Proof.
  split.
  - split; [|repeat split]. exists address_of_g. eexists. eexists. split; [now left|]. split; [now left|now left].
  - exists false. split.
    + exists LExport,16,[Zero 16]. eexists. split; [now left|]. split; reflexivity.
    + split; [reflexivity|]. vm_compute. easy.
Qed.
Lemma services : direct_services files locate views2.
Proof.
  intros i l name A Member Local Form.
  assert (Check : forallb (fun x => match local_call (code A) x,helper_form x with
    | None, Ins "call" None [OPlt (LSym k)] => match symbol_address (SelectCrossEdge.rt A) k with
      | Some y => match locate y with None => true | Some _ => consumer i && String.eqb k getter end
      | None => true end
    | _,_ => true end) (code A) = true) by (unfold A; both i; vm_compute; reflexivity).
  apply forallb_forall with (x:=l) in Check; [|exact Member]. rewrite Local,Form in Check.
  cbn [ins0 plt] in Check. destruct (symbol_address _ name) as [y|] eqn:E; [|left; congruence].
  destruct (locate y) as [hit|] eqn:At; [|left; congruence].
  apply andb_true_iff in Check as [Src Name]. apply String.eqb_eq in Name. subst name. both i; [|discriminate].
  right. exists dst,17%nat,key. split; [reflexivity|]. split; [|right; exists pair; exact binding].
  split; [discriminate|]. split; [reflexivity|exists 51039; vm_compute; easy].
Qed.

(** The call enters the provider's code. The runtime grants loans to
    the lock helpers there, but refuses the getter name itself. *)
Lemma routed : DirectGrants.routed_grants files views2 origin locate relocate.
Proof.
  intros i c n v m w s Local Stay Names Frame Member. unfold w in Names. both i.
  - change (In n [getter]) in Names. destruct Names as [<-|[]]. discriminate Stay.
  - destruct Member as [Bad|[]]. discriminate.
Qed.
Lemma old_impossible : ~ DirectGrants.grants files views2 origin.
Proof.
  intro Law. set (v := set_reg S64 RSP 131392 cold).
  assert (Hist : history v memory) by exact LockReady.initial.
  assert (Input : data_getter_site (at_file views2 src) origin getter v) by (vm_compute; easy).
  destruct (Law src origin getter v memory (or_introl eq_refl) (or_introl eq_refl) (or_introl eq_refl)
    Hist (or_intror Input) (clean v)) as [[[Bad _]|[Bad _]] _]; discriminate.
Qed.
Lemma globals : ImageExtended.globals files views2 memory.
Proof.
  intros i n g flag w [Copy _] _ Row. unfold w in Row. both i.
  - apply only in Copy. subst n. change (Some (pair,false) = Some (g,flag)) in Row. injection Row as <- <-.
    exists obj. repeat split.
  - destruct Copy as (f & b & d & [Bad|[]] & _). discriminate.
Qed.
Lemma maps : DirectBuild.stack_contract symbols helpers origin.
Proof.
  intros n u v _ Call. change (call_helper (ViewCold.rt src) n u = Some v) in Call.
  unfold ViewCold.rt,ViewFiles.rt in Call. cbn [call_helper] in Call.
  repeat match type of Call with context [if ?b then _ else _] => destruct b in Call end;
    try discriminate; injection Call as <-; intros M x A; first [exact (M x A)|reflexivity].
Qed.
