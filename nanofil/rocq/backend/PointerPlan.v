(** The linked history names a raw call in the source function. We
    find its dispatch in the allocated code and recover the signature
    and arguments that the image checker used. *)
From Backend Require Sites Hit Indirect BufferEntry PacketRoot ImageEnvironment SelectDynamicForm.
From Backend Require Import Asm SelectTerms SelectRuntime SelectImport.
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Syntax Values Semantics ExternalMachine.
From Backend Require Import Plan Layout Regs Amd64Survives SelectDriver SelectCrossEdge Amd64StaticUsesLines FunctionImage ImageViews ImageExtended.
From Backend Require SelectScope Joint DirectManifest NextChoice LibraryOffer Ownership BufferedOrigin NativeEntry GenericMiss.
From Backend Require Import RawPlan.
Import ListNotations.
Section Image.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable units : id -> nat.
Variable V : @views count.
Variable providers : list (name * id).
Variable locate : Z -> option (id * nat).
Variable relocate : id -> string -> option Z.
Variable library : id -> LibraryOffer.manifest.
Variable provide : id -> name -> bool.
Variable protected_leaf : id -> bool.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Variable ptr local : id -> list (list (list line)) -> plan_item -> bool.
Variable abort : Indirect.decoder.
Let dyn := fun i os x => local i os x || ptr i os x.
Let select := Joint.selected_by raw units V providers locate relocate library provide protected_leaf dyn.
Definition named_only := forall i os k f pl rc ord eb off idx p sig rt ws ch size cells need out,
  local i os (Item k f pl rc (Instruction ord eb off (EPlain idx (dispatch p sig rt ws ch size cells need out)))) = false.
Hypothesis Local : named_only.
Hypothesis Pass : Joint.checked_with raw units V providers locate relocate library provide protected_leaf dyn local = true.
From Backend Require Import Abi Amd64Lowering Amd64ProofPrefix Amd64ReusedPlan.
Lemma reject i os md k f pl rc ord eb off idx p sig rt ws ch size cells need out :
  select i os md (Item k f pl rc (Instruction ord eb off (EPlain idx (dispatch p sig rt ws ch size cells need out)))) = true ->
  ptr i os (Item k f pl rc (Instruction ord eb off (EPlain idx (dispatch p sig rt ws ch size cells need out)))) = true.
Proof.
  unfold select, Joint.selected_by. intro H. apply andb_true_iff in H as [_ H].
  unfold Joint.choose_route,dyn in H. rewrite Local in H. destruct (ptr i os _) eqn:Test; [eauto|].
  destruct (LibraryChoice.enabled _ _ _ _ _ _ _),rt,ord; discriminate H.
Qed.
Lemma checked i f b r n args : In (IFunc f) (program (files i)) -> In b (fn_blocks f) ->
  In (RawCall r (Tmp n) args) (b_insts b) -> exists os x ord eb off idx p sig rt ch size cells need out,
    ptr i os x = true /\ Amd64Compiled.force_pieces (module_code_allocated (program (files i))) = Some os /\
    In x (items (program (files i))) /\ call_signature r args = Some sig /\
    SelectDriver.action x = Instruction ord eb off (EPlain idx (dispatch p sig rt (fast_args args) ch size cells need out)).
Proof.
  intros Member Block Raw. pose proof (proj1 (forallb_forall _ _) Pass i (Ownership.full _ i)) as T.
  unfold Joint.file_check_with in T. apply andb_true_iff in T as [_ T].
  destruct (Amd64Compiled.force_pieces _) as [os|]; [|discriminate]. apply andb_true_iff in T as [_ T].
  apply In_nth_error in Member as [k At]. rewrite <- SelectScope.all_functions in T.
  destruct (SelectScope.selected_piece _ _ _ _ _ T At eq_refl) as [xs [Part All]].
  cbn [items_of] in Part. destruct (setjmp_func _) eqn:Jump; [discriminate|].
  destruct (Abi.lower_function _ _) as [pl|] eqn:Lower; [|discriminate].
  destruct (allocated_context _ _ _) as [rc|] eqn:Ctx; [|discriminate]. injection Part as <-.
  destruct (lowered _ _ _ _ _ _ _ Lower Block Raw)
    as (pb & p & sig & rt & ch & size & cells & need & out & Sig & Pb & Pi).
  set (ws := fast_args args) in *.
  set (reads := plan_read_counts_acc (pl_blocks pl) nm_empty).
  destruct (kept_block_instruction reads pb (dispatch p sig rt ws ch size cells need out) eq_refl Pi) as (idx & _ & Op).
  pose proof (selected_block_in pl pb Pb) as Eb.
  apply In_nth_error in Eb as [ord Eb]. apply In_nth_error in Op as [off Op].
  set (x := Item k f pl rc (Instruction ord (build_eblock reads pb) off (EPlain idx (dispatch p sig rt ws ch size cells need out)))).
  assert (Here : In x (function_items k f pl rc)).
  { right. apply in_or_app. right. apply numbered_in.
    exists ord,(build_eblock reads pb). split; [exact Eb|]. apply in_or_app. right. apply in_or_app. left.
    apply numbered_in. eexists off,_. split; [exact Op|now left]. }
  exists os,x,ord,(build_eblock reads pb),off,idx,p,sig,rt,ch,size,cells,need,out.
  split; [apply (reject i os (program (files i)) k f pl rc ord (build_eblock reads pb) off idx p sig rt ws ch size cells need out);
    exact (proj1 (forallb_forall _ _) All x Here)|].
  split; [reflexivity|]. split; [apply item_origin; exists k,f,pl,rc; auto 6|now split].
Qed.
Lemma injective args args' : fast_args args = fast_args args' -> args = args'.
Proof.
  revert args'. induction args as [|[k v] rest IH]; intros [|[k' v'] rest']; try reflexivity;
    try destruct k; try destruct k'; cbn [fast_args flat_map app]; try discriminate; injection 1; intros; subst; f_equal; now apply IH.
Qed.
Lemma source T i g b r tmp args : In (IFunc g) (program (files i)) -> In b (fn_blocks g) ->
  In (RawCall r (Tmp tmp) args) (b_insts b) ->
  (forall i os x, ptr i os x = true -> Sites.full raw V providers locate protected_leaf T i os x = true) ->
  exists d sig, call_signature r args = Some sig /\ sig <> never_signature /\
    forallb (Sites.row raw V providers locate protected_leaf i d args sig) (map ImageEnvironment.key (ImageEnvironment.functions T)) = true.
Proof.
  intros Member Block Raw Test. destruct (checked _ _ _ _ _ _ Member Block Raw) as
    (os & x & ord & eb & off & idx & p & sig & rt & ch & size & cells & need & out & Ok & _ & _ & Sig & Act).
  specialize (Test i os x Ok). unfold Sites.full,Sites.check,Sites.site_ok in Test.
  do 2 apply andb_true_iff in Test as [Test _]. apply andb_true_iff in Test as [_ Test]. rewrite Act in Test.
  match type of Test with context [SelectDynamicForm.decode ?op] =>
    destruct (SelectDynamicForm.decode op) as [[[[[[[[[idx' dest] p'] tag] args'] size'] cells'] need'] out']|] eqn:Dec end; [|discriminate].
  apply SelectDynamicForm.decode_spec in Dec as [Eq [Ne _]]. unfold dispatch,SelectDynamicForm.dispatch in Eq.
  injection Eq. intros; subst. apply Z.eqb_neq in Ne.
  match goal with E : fast_args _ = fast_args _ |- _ => apply injective in E; subst end.
  destruct (call_signature _ _) eqn:Call; [|discriminate]. apply andb_true_iff in Test as [_ Rows].
  do 2 eexists. split; [exact Sig|]. split; [exact Ne|exact Rows].
Qed.
End Image.
