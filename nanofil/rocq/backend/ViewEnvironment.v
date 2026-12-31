(** Two files give different strings the same private name. The
    collector must protect both strings when one file calls the other.
    We check that each file can find both strings and that the caller
    can also find a shared global and a library function. *)
From Stdlib Require Import List String ZArith Bool Lia Permutation.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64Labels Amd64File Amd64Checks Amd64Step
  Gimso SelectTerms SelectRep SelectRuntime SelectCrossEdge FunctionImage ImageViews
  SelectImportedExample ViewFiles ViewHonest ViewReady ViewRun ImageEnvironment ImageRows ImageGraft ImageCalls
  ImageInventory ImageSymbols.
From Backend Require SelectFunctionArgument SelectImportExample.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition unit_id j := if consumer j then 0%nat else 1%nat.
Definition file_labels j := map (fun s => (s, match symbols j s with Some a => a | None => 0 end))
  (symbolic_labels (listing j)) ++
  [("filc_free_singleton",2048);("filc_current_marking_state",32);
   (".LpizlonatedGP_hidden",if consumer j then 832 else 816);
   ("pizlonatedDO_hidden",if consumer j then 2240 else 2176)] ++
  if consumer j then [(SelectImportedExample.getter,ViewFiles.addr dst 153);
    (".LpizlonatedGP_g",16);("pizlonatedDO_g",48)] else [].
Definition image := Table (fun i => file_labels (if Nat.eqb i 0 then src else dst))
  [Row PublishedData.key (Some 1%nat) [0%nat] (Data (Cache 16 64) false);
   Row lib None [0%nat] (Data (Cache 800 96) false);
   Row str (Some 0%nat) [] (Data (Cache 816 2192) true);
   Row str (Some 1%nat) [] (Data (Cache 832 2256) true);
   Row (TAtom "inner") None [0%nat] (Function 4096)]
  (fun _ provider n => match provider with None => n | Some _ => spare end) (fun _ => None)
  (fun _ => false) (fun i => ViewFiles.origins (if Nat.eqb i 0 then src else dst)) 2064.
Definition service := graft image (Helpers (fun s v =>
  if String.eqb s "pizlonated_inner" then
    if word_at v 4088 =? 4096 + 131 * 2^48 then Some (pair_result 4096 v) else None
  else
  if (String.eqb s ViewFiles.library && (word_at v 800 =? 96) && (word_at v 808 =? 96))%bool
  then Some ViewFiles.answer else None) (helper_stop (ViewFiles.rt src))).
Definition link j := runtime image service (unit_id j).
Definition seed j := World (valid_call (w j)) (borrows (w j))
  (SelectFunctionArgument.Argument.history_for false) (lock_state (w j)) (getter_pair (w j))
  (data_cache (w j)) (origin_table (w j)) (singleton (w j)) (function_lower (w j)) (issued (w j))
  (fast_object (w j)) (imported (w j)) (imported_data_names (w j)) (registered_frame (w j)) (local_space (w j)).
Definition model j := view_of image (unit_id j) (seed j).
Definition environment j := image_env image (unit_id j) (md j).

Lemma constructed j : candidate image service (unit_id j) (md j) = Some (environment j,link j).
Proof.
  unfold candidate. destruct (_ && _)%bool eqn:Ok; [reflexivity|]. both j; vm_compute in Ok; discriminate.
Qed.

Example all_labels j : symbols_ok image (unit_id j) = true.
Proof. both j; vm_compute; reflexivity. Qed.

(** The two files list their own records first. Removing the local
    names leaves the same two pairs of records in opposite orders. *)
Lemma shared_records i j : Permutation (records (ImageEnvironment.origins image (unit_id i)))
    (records (ImageEnvironment.origins image (unit_id j))).
Proof.
  both i; both j; try reflexivity.
  - exact (Permutation_app_comm [(sample_address 121,sample_address 110);(sample_address 136,sample_address 125)]
      [(896,1024);(960,1280)]).
  - exact (Permutation_app_comm [(896,1024);(960,1280)]
      [(sample_address 121,sample_address 110);(sample_address 136,sample_address 125)]).
Qed.

Definition files := views_of image unit_id (seed src) (fun j => valid_call (w j)) (fun j => borrows (w j))
  (fun j => checked_caches image service (unit_id j) (md j) ltac:(rewrite constructed; discriminate)) shared_records.
Example file_world j : at_file files j = model j.
Proof. both j; reflexivity. Qed.

Lemma accurate : getter_sound image service.
Proof.
  intros r i b flag [<-|[<-|[<-|[<-|[<-|[]]]]]] Read (u & t & o & Call & Base & _ & Header & _);
    try contradiction.
  - change (Some (witness 64 false) = Some t) in Call. injection Call as <-.
    change (64 = b) in Base. subst b. split; [reflexivity|].
    symmetry. exact (readonly_flag _ _ _ _ Header).
  - change ((if (true && (word_at u 800 =? 96) && (word_at u 808 =? 96))%bool
      then Some ViewFiles.answer else None) = Some t) in Call.
    destruct (_ && _)%bool in Call; [|discriminate]. injection Call as <-.
    change (96 = b) in Base. subst b. split; [reflexivity|].
    symmetry. exact (readonly_flag _ _ _ _ Header).
  - change ((if word_at u 4088 =? 4096 + 131 * 2^48 then Some (pair_result 4096 u) else None) = Some t) in Call.
    destruct (_ =? _) eqn:E in Call; [|discriminate]. injection Call as <-. apply Z.eqb_eq in E.
    change (4096 = b) in Base. subst b. exact (function_tag 4096 u o flag ltac:(lia) E Header).
Qed.

Lemma cached j n p : data_cache (model j) n = Some p ->
  n = PublishedData.key \/ n = lib \/ n = str \/ n = spare.
Proof.
  intro Hit. change (cache_at image (unit_id j) n = Some p) in Hit. unfold cache_at in Hit.
  destruct (filter _ _) as [|[k q] [|x xs]] eqn:E; try discriminate.
  assert (In (k,q) (filter (fun p => name_eqb n (fst p)) (caches image (unit_id j)))) by (rewrite E; now left).
  apply filter_In in H as [Here Key]. apply term_eqb_eq in Key. subst n.
  both j; destruct Here as [Here|[Here|[Here|[Here|[]]]]]; injection Here as <- <-; auto.
Qed.

Lemma links j : data_links (model j) (link j).
Proof.
  intros n g flag E. destruct (cached _ _ _ E) as [->|[->|[->| ->]]]; both j;
    vm_compute in E; injection E as <- <-.
  2,4,5,6,7,8: vm_compute; easy.
  - split; [vm_compute; easy|]. split; [reflexivity|]. split; [reflexivity|].
    exists warm,(witness 64 false),(mkRegion (global_id 64) 0 GlobalData Live).
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [constructor; vm_compute; easy|easy].
  - split; [vm_compute; easy|]. split; [reflexivity|]. split; [reflexivity|].
    exists ViewFiles.answer,ViewFiles.answer,(mkRegion (global_id 96) 112 GlobalData Live).
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [constructor; vm_compute; easy|easy].
Qed.
Lemma view_honest i : honest (model i) (link i).
Proof.
  constructor; try (unfold contract; intros; discriminate); try (intros ? ? _; reflexivity).
  - apply links.
  - intros n which o info E. both i; destruct E as [E|[E|[E|[E|[]]]]]; try discriminate;
      injection E as A B C D; subst; vm_compute; easy.
  - both i; vm_compute; reflexivity.
  - intros n b Row. change (lower image n = Some b) in Row. unfold lower,named in Row.
    cbn [functions image Table inventory filter value ImageEnvironment.key] in Row. destruct (name_eqb n (TAtom "inner")) eqn:N; [|discriminate].
    apply term_eqb_eq in N. subst n. injection Row as <-. split; [both i; reflexivity|exact SelectFunctionArgument.fixed_header].
  - intros n b v m Import Row History _ _ _. change (foreign_function image n = true) in Import.
    unfold foreign_function,named in Import. cbn [functions image Table inventory filter value ImageEnvironment.key] in Import.
    destruct (name_eqb n (TAtom "inner")) eqn:N; [|discriminate]. apply term_eqb_eq in N. subst n.
    change (Some 4096 = Some b) in Row. injection Row as <-.
    destruct (SelectFunctionArgument.fixed_header v m History) as (_ & _ & _ & _ & _ & Word).
    exists (pair_result 4096 v). split.
    + change ((if word_at v (4096-8) =? 4096 + 131 * 2^48 then Some (pair_result 4096 v) else None) = Some (pair_result 4096 v)).
      unfold word_at. now rewrite Word,Z.eqb_refl.
    + split; [reflexivity|]. split; [reflexivity|]. split; [|apply pair_regs; lia].
      intros x Other. unfold pair_result. rewrite !get_set_reg_other; [reflexivity| |]; intros ->; apply Other; cbn; tauto.
  - intros n g flag Found name v t [_ [_ [-> ->]]]. both i; discriminate.
  - intros v m [_ Keep]. exists 32. split; [both i; vm_compute; reflexivity|]. split; [vm_compute; easy|].
    apply all_mapped_spec. intros k K. change (0 <= k < 4) in K. apply Keep. unfold SelectFunctionArgument.Argument.fixed. lia.
  - intros name Report v t [_ [_ [-> _]]]. unfold reporter in Report. repeat destruct Report as [Bad|Report]; try discriminate. contradiction.
  - intros name Partial v t [_ [_ [-> _]]]. unfold partial in Partial. repeat destruct Partial as [Bad|Partial]; try discriminate. contradiction.
  - intros c name v t Input _ Call. apply checked_valid in Input as [_ [_ [-> ->]]]. discriminate.
  - intros c name v t Input _ Call. apply checked_valid in Input as [_ [_ [-> ->]]]. discriminate.
  - intros name v Input _ _. apply checked_valid in Input as [_ [_ [-> _]]]. exists Exhausted. reflexivity.
  - intros name v why Input _ Stop. apply checked_valid in Input as [_ [H [-> _]]]. injection Stop as <-. both i; [now right|discriminate].
  - unfold atomic_update. intros c v K m ro arrays b p Input. apply checked_valid in Input as [_ [_ [Bad _]]]. discriminate.
  - unfold atomic_update. intros c v K m ro arrays b p Input. apply checked_valid in Input as [_ [_ [Bad _]]]. discriminate.
  - intros name c v K m ro arrays [_ [_ [Bad _]]]. discriminate.
Qed.

(** The generated symbol table must place every instruction label
    at the same address as the original two-file listing. *)
Lemma listed code s pc : label_pc code s = Some pc -> In s (symbolic_labels code).
Proof.
  revert pc. induction code as [|l code IH]; [discriminate|].
  destruct l as [[|n]| | |]; cbn [label_pc seek symbolic_labels];
    try (destruct (label_pc code s) eqn:E; [intros; eapply IH; reflexivity|discriminate]).
  destruct (String.eqb n s) eqn:Eq; [intros; left; now apply String.eqb_eq|].
  destruct (label_pc code s); [intros; right; eapply IH; reflexivity|discriminate].
Qed.

Definition placement j : addresses (link j) (listing j).
Proof.
  refine (Build_addresses _ _ (ViewFiles.addr j) (index j) (address_word _ _ (ViewRun.layout j))
    (located _ _ (ViewRun.layout j)) (covers _ _ (ViewRun.layout j))
    (Amd64File.returns_to _ _ (ViewRun.layout j)) (enters_at _ _ (ViewRun.layout j)) (fun _ => None) _ _); [discriminate|].
  intros n p At.
  assert (All : forallb (fun s => match label_pc (listing j) s, symbol_address (link j) s with
    | Some k, Some a => ViewFiles.addr j k =? a | _,_ => false end) (symbolic_labels (listing j)) = true)
    by (both j; vm_compute; reflexivity).
  apply forallb_forall with (x:=n) in All; [|eapply listed; exact At]. rewrite At in All.
  destruct (symbol_address (link j) n); [apply Z.eqb_eq in All; now subst|discriminate].
Defined.

Definition units j := File (md j) (listing j) (link j) (placement j) (environment j) (fun _ => None).

(** The extra caller names inner only in a call. It must still find
    the library's function object in the caller's environment. *)
Definition calling := SelectImportExample.program ++ md src.
Definition inner := TAtom "inner".
Lemma direct_call : imports_ok image calling = true /\ outside_name calling inner /\
    candidate image service 0 calling = Some (image_env image 0 calling,link src) /\
    Term.lookup inner (globals image 0) = Some (mkPtr 4096 (Fn inner)) /\
    imported (model src) inner = true /\ function_lower (model src) inner = Some 4096.
Proof.
  split; [reflexivity|]. split; [|repeat split].
  split.
  - exists SelectImportExample.Source.caller. eexists. eexists. eexists.
    split; [now left|]. split; [now left|now left].
  - repeat split. intros lk a items [Bad|[Bad|[Bad|[]]]]; discriminate.
Qed.

Theorem two_files : (forall j, candidate image service (unit_id j) (md j) = Some (environment j,link j) /\
    honest (model j) (link j) /\ environment_of (md j) (link j) (environment j)) /\
  data_cache (model src) str = Some private1 /\ data_cache (model dst) spare = Some private1 /\
  data_cache (model dst) str = Some private2 /\ data_cache (model src) spare = Some private2 /\
  (forall D, data_binding units (rebind (model src) D) src dst PublishedData.key (Cache 16 64)) /\
  (forall D, provider_row units (rebind (model src) D) (model dst) src dst PublishedData.key) /\
  outside_name calling inner /\ Term.lookup inner (globals image 0) = Some (mkPtr 4096 (Fn inner)).
Proof.
  split.
  - intro j. split; [apply constructed|]. split; [apply view_honest|].
    exact (claim _ _ _ _ _ _ accurate (constructed j)).
  - do 4 (split; [reflexivity|]). split.
    + intro D. split.
      * split; [|repeat split]. exists address_of_g. eexists. eexists. split; [now left|]. split; [now left|now left].
      * exists false. split.
        { exists LExport,16,[Zero 16]. eexists. split; [right; right; now left|]. split; reflexivity. }
        repeat split.
    + split; [|destruct direct_call as (_ & Name & _ & Row & _); auto].
      intros D g flag _ Row. change (Some (Cache 16 64,false) = Some (g,flag)) in Row.
      injection Row as <- <-. split; reflexivity.
Qed.
