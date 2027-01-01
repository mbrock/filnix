(** A short packet reaches the argument reporter before it enters
    the body. We recover the signature from each explanation of the
    call, since two explanations may use different source sites. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64StaticUsesLines Amd64Word Amd64Machine Amd64Step Amd64ProcedureLoop Amd64File
  Gimso SelectTerms SelectRuntime SelectDriver SelectImport SelectCrossEdge FunctionImage ImageViews.
From Backend Require DirectManifest NextChoice Sites PointerPlan RawPlan Joint JointFamilies
  LibraryOffer RemoteTransfer RemoteSite RemoteVariadic CallerTag PointerClass ImageEnvironment
  SelectDynamicForm SelectFunctionGet GenericMiss SelectImportLane Amd64Compiled Push BufferedOrigin
  JointInvariant RemoteJoint SharedExit FixedActivation SendCut.
Local Open Scope Z_scope.
Section Image.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable V : @views count.
Variable providers : list (name * id).
Variable locate : Z -> option (id * nat).
Variable marks : id -> bool.
Variable read : Z -> option Z.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Definition site i os x := exists T outside,
  (forall n, function_lower (shared_world V) n = ImageEnvironment.lower T n) /\
  RemoteSite.check_by raw V providers locate marks T i (CallerTag.mixed raw locate V providers marks read i) outside os x = true.

Lemma direct j f n tag args result : built (files j) ->
  find_fn (env (files j)) n = Some (Semantics.Defined f) -> fn_name f = n ->
  SelectDynamicForm.local_path (program (files j)) tag args result (IFunc f) = true ->
  (forall t need ws res, Abi.public_object f = Some (FastAndGeneric t need ws res) -> t <> tag) ->
  find_direct n (program (files j)) = Some (Semantics.Defined f).
Proof.
  intros (_ & _ & _ & Env) Found Name Path Miss.
  assert (Ok : SelectFunctionGet.function_ok (program (files j)) n = true).
  { unfold SelectDynamicForm.local_path in Path. rewrite Name in Path.
    destruct (Abi.public_object f) as [[t need ws res|]|] eqn:Obj; try discriminate;
      destruct (Abi.lower_function _ _) as [pl|]; try discriminate.
    - rewrite (proj2 (Z.eqb_neq _ _) (Miss _ _ _ _ eq_refl)) in Path.
      destruct (allocated_context _ _ _); [|discriminate]. rewrite !andb_true_iff in Path. tauto.
    - apply andb_true_iff in Path as [Path _]. exact (proj2 (proj1 (andb_true_iff _ _) Path)). }
  unfold find_fn in Found. rewrite (proj1 (environment_base _ _ _ Env)) in Found.
  unfold SelectFunctionGet.function_ok in Ok. destruct (Abi.getter_target _ _); try discriminate.
  destruct (find_direct _ _); [exact Found|discriminate].
Qed.

Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable library : id -> LibraryOffer.manifest.
Variable provide : id -> name -> bool.
Variable ptr local : JointFamilies.test count.
Hypothesis Local : PointerPlan.named_only local.
Hypothesis Pass : Joint.checked_with raw units V providers locate relocate library provide marks
  (fun i os x => local i os x || ptr i os x) local = true.
Definition sites := forall i os x,
  Amd64Compiled.force_pieces (module_code_allocated (program (files i))) = Some os ->
  In x (items (program (files i))) -> ptr i os x = true -> site i os x.
Hypothesis Test : sites.

Lemma source i g b r tmp args n base : In (IFunc g) (program (files i)) -> In b (fn_blocks g) ->
  In (RawCall r (Tmp tmp) args) (b_insts b) -> function_lower (at_file V i) n = Some base ->
  exists d sig, Abi.call_signature r args = Some sig /\ sig <> Abi.never_signature /\
    CallerTag.mixed raw locate V providers marks read i d args sig n = true.
Proof.
  intros Member Block Raw Pin.
  destruct (PointerPlan.checked raw units V providers locate relocate library provide marks ptr local Local Pass
    _ _ _ _ _ _ Member Block Raw) as (os & x & ord & eb & off & idx & p & sig & rt & ch & size & cells & need & out & On & Built & Item & Sig & Act).
  destruct (Test i os x Built Item On) as (T & outside & Low & Check).
  pose proof (PointerClass.complete V T i Low n base Pin) as InNames.
  unfold RemoteSite.check_by in Check. do 2 apply andb_true_iff in Check as [Check _].
  apply andb_true_iff in Check as [_ Check]. rewrite Act in Check.
  match type of Check with context [SelectDynamicForm.decode ?op] =>
    destruct (SelectDynamicForm.decode op) as [[[[[[[[[idx' dest] p'] tag] args'] size'] cells'] need'] out']|] eqn:Dec end; [|discriminate].
  apply SelectDynamicForm.decode_spec in Dec as [Eq [Ne _]]. unfold RawPlan.dispatch,SelectDynamicForm.dispatch in Eq.
  injection Eq. intros; subst. apply Z.eqb_neq in Ne.
  match goal with E : Abi.fast_args _ = Abi.fast_args _ |- _ => apply PointerPlan.injective in E; subst end.
  destruct (Abi.call_signature (SelectImportLane.binding_of (context x) dest) args'); [|discriminate]. apply andb_true_iff in Check as [_ Rows].
  do 2 eexists. split; [exact Sig|]. split; [exact Ne|exact (proj1 (forallb_forall _ _) Rows n InNames)].
Qed.

Lemma checked {extra} i p u j q D c how d a s cfg F :
  (forall k, built (files k)) -> RemoteVariadic.stable V read i -> honest (active_world V i D) (rt (files i)) ->
  GenericMiss.generic_entry_roots files locate relocate V L extra i p u j q D c how d a s cfg F ->
  RemoteTransfer.checked raw V providers j a s.
Proof.
  intros Good Stable Honest (_ & _ & _ & _ & _ & xs & f & label & sig & thread & _ & _ & _ &
    (g & b & tmp & Member & Block & Raw) & _ & Lower & Rep & Signature & Mismatch & _ & _ & _ &
    Link & Found & Name & _ & _ & _ & Child & _).
  destruct (source _ _ _ _ _ _ _ _ Member Block Raw Lower) as (dest & tag & Sig & Ne & Row).
  rewrite Signature in Sig. injection Sig as <-. destruct Mismatch as [Bad|[_ Miss]]; [contradiction|].
  set (n := site_name s) in *. unfold L,NextChoice.links in Link.
  destruct (find_fn (env (files i)) n) eqn:Absent; [discriminate|].
  destruct (owner n) as [k|] eqn:Own; [|discriminate].
  destruct (find_fn (env (files k)) n) as [[h|]|] eqn:Find; try discriminate. injection Link as Env Eq. subst h.
  assert (Same : program (files k) = program (files j)).
  { transitivity (ge_module (env (files k))); [symmetry; exact (proj1 (environment_base _ _ _ (proj2 (proj2 (proj2 (Good k))))))|].
    change (env (files k) = env (files j)) in Env. rewrite Env. exact (proj1 (environment_base _ _ _ (proj2 (proj2 (proj2 (Good j)))))). }
  assert (Diff : i <> k) by (intro E; subst k; congruence).
  assert (Both : SelectDynamicForm.local_path (program (files k)) sig (site_args s) (Abi.result_ret dest) (IFunc f) = true /\
    (forall t need ws res, Abi.public_object f = Some (FastAndGeneric t need ws res) -> t <> sig)).
  { unfold CallerTag.mixed in Row. fold owner files in Row. rewrite Own in Row.
    destruct (fast_object (at_file V i) n) as [[t addr0]|] eqn:Obj.
    - unfold Sites.row in Row. fold owner files in Row. rewrite Own,Find in Row. destruct (Fin.eq_dec i k); [contradiction|].
      rewrite !andb_true_iff in Row. destruct Row as [[[_ Path] Nested] [_ Dest]]. split; [exact Nested|].
      destruct (linked_fast _ _ Honest n t addr0 Obj) as (lo & gen & Pin & _ & _ & Read).
      change (function_lower (active_world V i D) n = Some lo) in Pin. rewrite Lower in Pin. injection Pin as <-.
      destruct (Read u _ Rep) as (_ & _ & _ & Word & _). rewrite Word in Miss.
      unfold Sites.destination in Dest. rewrite Obj,(proj2 (Z.eqb_neq _ _) (not_eq_sym Miss)),andb_false_r in Dest.
      apply andb_true_iff in Dest as [Dest _]. apply andb_true_iff in Dest as [_ Impl].
      intros t' need ws res Public. unfold Sites.implementation in Impl. rewrite Public,Name,Obj in Impl.
      match type of Impl with context [label_pc ?ls ?key] => destruct (label_pc ls key) end; try discriminate.
      match type of Impl with context [line_at ?addr ?v] => destruct (line_at addr v) end; try discriminate. rewrite !andb_true_iff in Impl.
      destruct Impl as [[SameTag _] _]. apply Z.eqb_eq in SameTag. congruence.
    - destruct (Fin.eq_dec i k); [contradiction|]. rewrite Find in Row. rewrite !andb_true_iff in Row.
      destruct Row as [[[[_ _] Path] _] Test0]. split; [exact Path|].
      destruct (RemoteVariadic.inspected raw owner V locate read i k n f _ d Stable Test0)
        as (_ & _ & _ & _ & _ & _ & base & pc & _ & (need & ws & res & Public) & _). intros. congruence. }
  rewrite Same in Both. destruct Both as [Path Bad]. rewrite Child. cbn [call_function].
  exists sig,(Abi.result_ret dest). split; [exact Bad|].
  exact (SelectDynamicForm.path_spec _ _ _ _ _ _ Path (direct j f n _ _ _ (Good j) Found Name Path Bad)).
Qed.
End Image.

(** A refusal leaves the caller suspended. Every explanation of the
    crossing must follow the reporter path, even if several files
    use the same environment. *)
Section Visit.
Context {extra : list Values.ptr} {count:nat} {arms:JointFamilies.tests count}.
Local Abbreviation id := (Fin.t count).
Context (raw:id -> file) (locate:Z -> option (id * nat)) (units:id -> nat) (relocate:id -> string -> option Z)
  (V : @views count) (providers:list (name * id)) (library:id -> LibraryOffer.manifest) (provide:id -> name -> bool)
  (marks:id -> bool) (root:id) (first:function_call).
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Let L := NextChoice.links files (DirectManifest.owner providers).
Let ptr := JointFamilies.ptr arms.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Let inv := RemoteJoint.inv (extra:=extra) ptr raw locate units relocate V providers root first Linked Services
  (SharedExit.at_label (extra:=extra) raw V providers).
Theorem refused read log rest i p u j q v D c how :
  SendCut.named (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks root first ->
  PointerPlan.named_only (JointFamilies.local arms) -> FixedActivation.admission (at_file V root) (files root) first ->
  sites raw V providers locate marks read ptr -> RemoteVariadic.stable V read i ->
  Push.crossing files locate relocate root first (BufferedOrigin.lender first) log i p u j q v ->
  JointInvariant.entry (extra:=extra) raw locate units relocate V providers root first i D c how ->
  Push.refused (extra:=extra) files locate relocate V L inv i p u j q v rest D c how.
Proof.
  intros (Good & _ & _ & _ & _ & _ & _ & [Pass _] & _) Local Initial Test Stable Cross Entry.
  pose proof Entry as (_ & _ & _ & Honest & _).
  refine (RemoteTransfer.refused (extra:=extra) (arms:=arms) raw locate units relocate V providers root first Linked Services
    Good Initial i D c how log rest p u j q v Cross Entry _).
  intros d a s cfg F Ask _. exact (checked raw V providers locate marks read units relocate library provide ptr
    (JointFamilies.local arms) Local Pass Test _ _ _ _ _ _ _ _ _ _ _ _ _ Good Stable Honest Ask).
Qed.
End Visit.
