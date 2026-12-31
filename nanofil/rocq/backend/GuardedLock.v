(** The root function takes the address of a local data definition.
    Its [[getter]] acquires the lock and publishes the cache. We follow
    those steps and apply the finite builder to every execution from
    the same entry. The second file is empty. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Compiled Amd64AuditCompiler Regs Amd64Procedure Amd64ProcedureLoop Amd64File Amd64Checks Gimso SelectTerms SelectRep SelectRuntime
  SelectCrossEdge FunctionImage ImageViews SelectImportedExample ViewFiles ViewReady ViewCold
  LockHeap LockHelpers LockSites LockLinks LockReady ViewHonest.
From Backend Require ImageServices ImageExtended DirectBuild PlainHandles.
From Backend Require ResolutionControl ImageEnvironment ImageLines ImageBuild DirectManifest DirectGrants
  Resolution Ownership End ColdPair DirectNoLocalsBuild.
Import ListNotations PublishedData.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
From Backend Require Import Amd64GetterCold.

(** The cache occupies bytes 16 through 31. The line immediately after
    the release call shares its address with the completion label. *)
Definition source i := if Nat.eqb i 0 then [IFunc address_of_g; IData key LLocal 16 [Zero 16]] else [].
Definition text i := match force_pieces (module_code_allocated (source i)) with Some xs => output_lines xs | _ => [] end.
Definition listings := Eval vm_compute in (text O,text 1%nat).
Definition lines i := if Nat.eqb i 0 then fst listings else snd listings.
Definition world := world_for false (fun _ => [lib]) src empty_frame.
Definition views := @ImageViews.constant 2 world.
Definition position x := match x with 110 => 48 | 116 => 16 | _ => ColdPair.position x end.
Definition points i := map (fun r => (Z.to_pos (position (Z.pos (fst r))),xorb (Pos.eqb (fst r) 136) (snd r))) (ResolutionControl.points lines i).
Definition labels i := map (fun r => (fst r,position (snd r))) (ResolutionControl.names lines i) ++
  [("filc_free_singleton",2048);("filc_current_marking_state",32);
   (".LpizlonatedGP_stderr",800);("pizlonatedDO_stderr",80);
   (".LpizlonatedGP_hidden",832);("pizlonatedDO_hidden",2240);
   (".LpizlonatedGP_str.54",816);("pizlonatedDO_str.54",2176)].
Definition symbols := ImageEnvironment.Table labels [ImageEnvironment.Row key (Some O) [] (ImageEnvironment.Data pair false)]
  (fun _ _ n => n) (fun _ => None) (fun _ => false) (fun _ => []) 2064.
Lemma accepted : ImageBuild.check symbols 0 source lines points 2 = true.
Proof. vm_compute. reflexivity. Qed.
Definition raw := ImageBuild.files symbols 0 source lines points 2 accepted (fun _ _ => None) ColdPair.helpers (fun _ _ => None).
Definition files := DirectManifest.image raw views [].
Definition units (_ : Fin.t 2) := O.
Definition locate := Ownership.locate 2 points 0.
Definition relocate i := Resolution.resolve symbols ColdPair.patch (Ownership.number 2 i).
Lemma only n : copies_global (source O) n -> n = key.
Proof. intros (f & b & d & [F|[F|[]]] & B & I); [injection F as <-|discriminate]. destruct B as [<-|[]], I as [E|[]]. now injection E. Qed.
(** The original caller imported the data. The same machine can enter
    a file that defines it, with no objects retained at entry. *)
Lemma fixed : ready world (source O) origin.
Proof.
  pose proof (initial_call _ _ _ LockReady.admitted) as Entry.
  pose proof (initial_data _ _ _ LockReady.admitted) as Data.
  pose proof LockReady.admitted as R. destruct R. constructor; try assumption.
  - destruct Entry as [[_ (spec & u & E & Label & Mem & State & (Place & (K & Heap & Space & Stack & Roots & Packet & Cache & [Tbl Info] & Rest) & Back) & Args)] [Typed Bound]].
    split; [|split; [exact Typed|intros g a [F|[F|[]]]; [injection F as <-; exact (Bound _ a (or_introl eq_refl))|discriminate]]].
    split; [now left|]. exists spec,u. refine (conj E (conj Label (conj Mem (conj State (conj _ Args))))).
    split; [exact Place|]. split; [|exact Back]. exists none.
    split; [apply local_heap; [rewrite <- State; exact above|rewrite <- State, <- Mem; exact initial|intros Bad; contradiction|exact none_unissued]|].
    split; [intros x R b r Bad; contradiction|]. split; [intros a b Bad; contradiction|].
    split; [apply PlainHandles.empty_callers; reflexivity|].
    split; [intros n; exact I|]. split.
    + intros n g flag Row. destruct (empty_cache _ _ _ Row) as (A & B & C).
      split; [exact A|]. split; [exact B|]. intros X Y. destruct (C X Y) as (_ & _ & Bad & _). contradiction.
    + split.
      * split; [|exact Info]. intros f [F|[F|[]]] which Kind; [injection F as <-|discriminate].
        destruct Kind as [<-|[<-|[]]]; eexists; eexists; (split;
          [first [left; reflexivity|right; left; reflexivity]|intros pl Lower; vm_compute in Lower; injection Lower as Eq; subst pl; repeat split]).
      * split; [apply (rules _ _ _ _ _ (fun _ => false)); [exact initial|intros Bad; contradiction|exact none_unissued]|].
        split; [apply (apart_by false (fun _ => [lib]) src empty_frame _ _ _ _ (fun _ => false)); [exact above|exact initial|intros Bad; contradiction]|apply empty_registration].
  - split; [|exact (proj2 Data)]. intros n lk a items l flags [Bad|[E|[]]] F; [discriminate|].
    injection E as <- <- <- <-. injection F as <- <-. exists pair. split; reflexivity.
  - intros n [Copy [_ [g Bad]]]. apply only in Copy. subst. discriminate.
  - intros n g sig [[Copy [_ [f Bad]]] _]. apply only in Copy. subst. discriminate.
  - intros n [(f & b & d & args & [F|[F|[]]] & B & I) _]; [injection F as <-|discriminate]. destruct B as [<-|[]], I as [Bad|[]]. discriminate.
  - intros n [Copy [Bad _]]. apply only in Copy. subst. discriminate.
  - apply flat_locals; [reflexivity|intros f [F|[F|[]]]; [injection F as <-; reflexivity|discriminate]].
Qed.
Definition plain := mkLinkage (ImageEnvironment.symbol symbols O) (call_helper (ViewCold.rt src)) (helper_stop (ViewCold.rt src)).
Lemma runtime : honest world plain.
Proof.
  refine (runtime_for false (fun _ => [lib]) src empty_frame (ImageEnvironment.symbol symbols O) _ _ _ _ _ _).
  - intros x Bad. contradiction.
  - intros n g flag E. change (data_cache (w src) n = Some (g,flag)) in E.
    pose proof (links src n g flag E) as L. destruct (keys _ _ _ E) as [->|[->|[->| ->]]];
      vm_compute in E; injection E as <- <-; first [exact L|vm_compute; easy].
  - intros n which o info E. destruct E as [E|[E|[E|[E|[]]]]]; try discriminate;
      injection E as A B C; subst; vm_compute; easy.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - discriminate.
Qed.
Lemma linked : honest world (SelectCrossEdge.rt (files src)).
Proof.
  refine (ImageServices.extend _ _ _ _ _ _ runtime _ _).
  - intros s v [[-> _]|[-> _]]; reflexivity.
  - intros n g ro Row. unfold imported_data in Row. destruct (existsb _ _) eqn:Listed; [|discriminate].
    change (data_cache (w src) n = Some (g,ro)) in Row.
    destruct (keys src n _ Row) as [->|[->|[->| ->]]]; try discriminate. vm_compute in Row. injection Row as <- <-.
    exists ViewFiles.answer,ViewFiles.answer,(mkRegion (global_id 96) 112 GlobalData Live).
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [constructor; vm_compute; easy|easy].
  - intros n b v m Bad. discriminate.
Qed.
Lemma services : direct_services files locate views.
Proof.
  intros i l name A Member Local Form. left.
  assert (Check : forallb (fun x => match local_call (code A) x,helper_form x with
    | None, Ins "call" None [OPlt (LSym k)] => match symbol_address (SelectCrossEdge.rt A) k with
      | Some y => match locate y with None => true | Some _ => false end
      | None => true end
    | _,_ => true end) (code A) = true) by (unfold A; both i; vm_compute; reflexivity).
  apply forallb_forall with (x:=l) in Check; [|exact Member]. rewrite Local,Form in Check.
  cbn [ins0 plt] in Check. destruct (symbol_address _ name) as [y|] eqn:E; [|congruence].
  destruct (locate y) as [hit|] eqn:At; congruence.
Qed.
(** The old scan asks for a release at entry, before the lock is held.
    Removing the acquisition from the listing fails compiler replay. *)
Lemma contrast : ~ DirectGrants.routed_grants files views origin locate relocate.
Proof.
  assert (At : nth_error (code (files src)) 151 = Some End.finish) by reflexivity.
  refine (End.released_end files views origin locate relocate src (nth_error_In _ _ At) eq_refl (fun _ => eq_refl) _ fixed linked).
  vm_compute. easy.
Qed.
Definition missing i := firstn 147 (lines i) ++ skipn 148 (lines i).
Example rejects_missing_begin : nth_error (lines O) 147 = Some (ins0 "call" [plt begin_name]) /\
  ImageBuild.check symbols 0 source missing points 2 = false.
Proof. vm_compute. easy. Qed.

(** We observe the owner result immediately after acquisition and the
    two result registers when the getter returns to its caller. *)
Definition observed p (test : machine -> Prop) := exists log v,
  reaches files locate relocate src origin log src p v /\ test v.
Lemma replay_at k p test :
  match replay files locate relocate k [] src 5 cold with
  | Some (_,i,q,v) => i = src /\ q = p /\ test v
  | None => False end -> observed p test.
Proof.
  unfold observed. destruct (replay _ _ _ _ _ _ _ _) as [[[[log i] q] v]|] eqn:Run; [|contradiction].
  intros [-> [-> Pass]]. exists log,v. split; [|exact Pass]. eapply replay_steps; [apply begin_at; reflexivity|exact Run].
Qed.
Example owner : observed 148 (fun v => reg64_at v RAX = 1 /\ bytes v 40 = 1 /\ cache_pair v pair 0).
Proof. apply (replay_at 27). vm_compute. easy. Qed.
Example returns : observed 23 (fun v => published v pair /\ bytes v 40 = 0 /\ reg64_at v RAX = 64 /\ reg64_at v RDX = 64).
Proof. apply (replay_at 36). vm_compute. easy. Qed.
(** A nonempty active list identifies the lock byte. Coherence then
    supplies both empty words of the cache that the helper will fill. *)
Lemma loans : DirectGrants.guarded_grants files views origin locate relocate.
Proof.
  intros i c n v m w s _ Stay Names Frame _ Hist Site Clean Input.
  assert (High : high s).
  { destruct Frame as [->|(Lim & Thread & Bound & _)].
    - exact above.
    - unfold high. rewrite Lim,Thread. destruct above as (Low & Id & _).
      change (limit cold - stack_slack + 8 <= stack s < stack cold) in Bound.
      change (80 <= limit cold - stack_slack /\ tls cold = 128 /\ 80 <= stack s). lia. }
  split; [|exact High]. change (permit n v).
  assert (Kind : n = begin_name \/ n = end_name).
  { unfold w in Names. both i; [|contradiction].
    change (In n [begin_name;end_name]) in Names. destruct Names as [<-|[<-|[]]]; auto. }
  destruct Kind as [->| ->].
  - left. split; [reflexivity|]. split; apply (low_map v m Hist); lia.
  - destruct High as (Low & Id & _).
    destruct Site as [(Range & _ & Thread & _)|[Bad _]]; [|discriminate].
    assert (Arg : reg64_at v RDI = tls s).
    { destruct Thread as [E|[Bad|Bad]]; [exact E| |]; unfold reporter in *; simpl in Bad; intuition discriminate. }
    right. split; [reflexivity|]. split; [now rewrite Arg|]. split.
    + change (limit s - 32 <= stack v <= stack s) in Range. unfold stack_slack in Low. lia.
    + specialize (Input eq_refl). destruct Input as [Input _]. rewrite Arg,Id in Input. rewrite Id in Clean.
      change (active (lock (bytes v) 128) <> []) in Input.
      change (coherent v (lock (bytes v) 128)) in Clean.
      unfold lock in Input,Clean. destruct (bytes v 40 =? 1) eqn:E; [|contradiction].
      split; [now apply Z.eqb_eq|]. destruct Clean as (_ & _ & _ & Pairs).
      inversion Pairs; subst. tauto.
Qed.

(** The loader uses the same stack and the same two helpers as the
    two-file example. The link map now resolves the getter locally. *)
Theorem witness : ImageExtended.safe_extended files locate units relocate views
    (DirectManifest.lookup raw views []) src origin.
Proof.
  refine (DirectNoLocalsBuild.finite symbols 0 source lines points 2 accepted (fun _ _ => None) ColdPair.helpers
    ResolutionControl.same ColdPair.patch [] views [] src origin _ _ _ _ _ _ services linked fixed _ _ _
    (proj1 (stack_laws src empty_frame origin LockReady.admitted above)) _ loans _).
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - intros r i b flag [<-|[]] _ Bad. discriminate.
  - vm_compute. reflexivity.
  - intros i n g flag w [Copy [Bad _]]. both i.
    + apply only in Copy. subst. discriminate.
    + destruct Copy as (f & b & d & Bad' & _). contradiction.
  - vm_compute. reflexivity.
  - intros n u v _ Call. change (call_helper (ViewCold.rt src) n u = Some v) in Call.
    unfold ViewCold.rt,ViewFiles.rt in Call. cbn [call_helper] in Call.
    repeat match type of Call with context [if ?b then _ else _] => destruct b in Call end;
      try discriminate; injection Call as <-; intros M x A; first [exact (M x A)|reflexivity].
  - intros i D o site b xs m p u F thread d name j q _ [Bad _].
    change (DirectManifest.imports_at raw views [] i (ExternalMachine.site_name site) = Some b) in Bad.
    unfold DirectManifest.imports_at in Bad. destruct (find_fn _ _); discriminate.
Qed.
