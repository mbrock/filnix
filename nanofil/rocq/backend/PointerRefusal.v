(** A short packet cannot start the callee's body. We locate the
    adapter in the compiled file and use its size check to follow
    the machine to the argument reporter. *)
From Backend Require Sites Hit Indirect BufferEntry PacketRoot ImageEnvironment SelectDynamicForm.
From Backend Require Import Asm SelectTerms SelectRuntime SelectImport.
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Syntax Values Semantics ExternalMachine.
From Backend Require Import Plan Layout Regs Amd64Survives SelectDriver SelectCrossEdge Amd64StaticUsesLines FunctionImage ImageViews ImageExtended.
From Backend Require SelectScope Joint DirectManifest NextChoice LibraryOffer Ownership BufferedOrigin NativeEntry GenericMiss.
From Backend Require Import RawPlan.
Import ListNotations.
Section Image.
Context {extra : list Values.ptr}.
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
From Backend Require PointerPlan.
Hypothesis Local : PointerPlan.named_only local.
Hypothesis Pass : Joint.checked_with raw units V providers locate relocate library provide protected_leaf dyn local = true.
Hypothesis Need : Indirect.requires_roots raw locate V providers extra protected_leaf abort ptr.
From Backend Require Import Amd64Word Amd64Machine Amd64Step Amd64File Amd64ProcedureLoop SelectIndirectLink.
From Backend Require PointerPlan PointerMiss UniqueCheck FixedActivation Room.
From Stdlib Require Import Lia.
Local Open Scope Z_scope.
From Backend Require Import Amd64Memory SelectRep Amd64Flow Amd64Procedure SelectVariadicDepth.
From Backend Require PointerDestination PointerStop PointerPath Refusal SelectGenericPosition SelectExternal
  SelectFunctionGet ImageRoutes ImagePolicy FixedSender ColdOrigin BackingStep FromMiss.
Local Open Scope string_scope.
Hypothesis Good : forall j, built (files j).
Hypothesis Linked : image_linked files locate units relocate.
Hypothesis Services : direct_services files locate V.
Lemma short i p u j q D c how d a s cfg F :
  GenericMiss.generic_entry_roots files locate relocate V L extra i p u j q D c how d a s cfg F ->
  honest (active_world V i D) (rt (files i)) -> FixedSender.ready (active_world V i D) (program (files i)) c how ->
  (List.length (site_args s) < List.length (fn_params (call_function a)))%nat ->
  PointerPath.path files locate relocate j c q (call_machine a).
Proof.
  intros Ask Honest Ready Short.
  destruct (PointerDestination.evidence raw units V providers locate relocate library provide protected_leaf ptr local abort Local Pass Need
    _ _ _ _ _ _ _ _ _ _ _ _ _ Ask Honest) as (Fixed & _ & Header & sig & result & Signature & Ne & Path).
  destruct Ask as (_ & _ & _ & (_ & Push & _) & _ & xs & f & label & sig0 & thread & _ & _ & _ & _ & _ & Lower & Rep & Sig & Mismatch & _ & _ & _ &
    _ & Found & Name & _ & Label & Pc & Raw & _ & _ & Generic & Enter & Floor).
  rewrite Signature in Sig. injection Sig as <-. destruct Mismatch as [Bad|[_ Miss]]; [contradiction|].
  assert (Fn : call_function a = f) by now rewrite Raw. rewrite Fn in Fixed,Short,Header,Path.
  destruct (proj2 Header Fixed) as (tag & need & ws & res & pc & Obj & _ & Fast & _).
  destruct (linked_fast _ _ Honest _ _ _ Fast) as (base & gen & Pin & _ & _ & Read).
  rewrite Name in Pin. change (function_lower (active_world V i D) (site_name s) = Some base) in Pin. rewrite Lower in Pin. injection Pin as <-.
  destruct (Read u _ Rep) as (_ & _ & _ & Word & _).
  unfold SelectDynamicForm.local_path in Path. rewrite Obj in Path.
  destruct (Abi.lower_function _ _) as [pl|]; [|discriminate].
  destruct (tag =? sig)%Z eqn:E; [apply Z.eqb_eq in E;congruence|].
  destruct (allocated_context _ _ _) as [rc|]; [|discriminate].
  rewrite !andb_true_iff in Path. destruct Path as [[[[[_ Ok] _] _] Fits] _].
  assert (Size : need = 8 * Z.of_nat (List.length (fn_params f))).
  { unfold Abi.public_object in Obj. rewrite Fixed in Obj. destruct (Abi.adapter_return _); [|discriminate].
    destruct (Abi.signature _ _) as [sg|]; [|discriminate]. destruct (Z.eqb sg Abi.never_signature); [discriminate|]. injection Obj as _ <- _ _. now rewrite Zlength_correct,length_map. }
  assert (Small : 0 <= need < 2147483648).
  { apply orb_true_iff in Fits as [H|H]; [apply andb_true_iff in H as [_ H];apply Z.ltb_lt in H|do 2 apply andb_true_iff in H as [H _]; apply Nat.leb_le in H];lia. }
  pose proof (Good j) as (_ & _ & Built & Env).
  assert (Outside : label_pc (code (files j)) "filc_cc_args_check_failure" = None) by (eapply SelectExternal.compiled_external; [exact Built|reflexivity]).
  destruct Built as (os & Emit & Eq & Unique).
  assert (Direct : find_direct (fn_name f) (program (files j)) = Some (Semantics.Defined f)).
  { unfold find_fn in Found. rewrite (proj1 (Gimso.environment_base _ _ _ Env)),<-Name in Found.
    unfold SelectFunctionGet.function_ok in Ok. destruct (Abi.getter_target _ _); try discriminate.
    destruct (find_direct _ _); [exact Found|discriminate]. }
  pose proof Unique as Uniq. rewrite Eq in Uniq.
  destruct (SelectGenericPosition.position os _ _ _ _ _ _ _ Emit Uniq Ok Direct Obj) as (_ & pos & At & Lines & _).
  unfold BufferEntry.label in Label. rewrite Obj in Label. injection Label as <-. rewrite <- Eq in At,Lines.
  assert (pos = q) by (injection (eq_trans (eq_sym At) Pc); auto). subst pos.
  assert (Backing : BackingStep.stack_backed c).
  { destruct (FixedSender.cases _ _ _ _ Ready) as [[Src _]|(_ & z & zs & (_ & _ & _ & _ & _ & _ & _ & _ & _ & z0 & K & ro & fr & _ & _ & Back & _) & _)]; [|exact Back].
    apply ColdOrigin.source_entry in Src as [R|R]; [exact (BackingStep.initial _ _ _ R)|exact (BackingStep.initial_generic _ _ _ R)]. }
  destruct (BackingStep.push _ _ _ _ _ _ _ Backing Generic Enter) as (Low & Sep & Map).
  destruct Generic as [(_ & _ & Base & _ & Less & _) _].
  destruct Enter as (_ & Above & _ & _ & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Len & Rdx & _).
  rewrite Base in Lim. unfold buffer_args in Len,Rdx. rewrite length_map in Len,Rdx.
  pose proof (proj2 (proj2 (mixed_depth _ Len))) as Depth.
  assert (Same : limit (call_machine a) = limit u).
  { rewrite Raw in Above,Sep |- *. exact (proj2 (FromMiss.pushed _ _ Push Above Sep)). }
  change (0 <= limit (call_machine a) - stack_slack) in Low.
  assert (Bottom : limit (call_machine c) - stack_slack <= stack (call_machine a) - 16) by (unfold stack_slack;lia).
  refine (PointerStop.short files locate relocate j c q (call_machine a) _ need ws res Lines Unique Small _ _ Bottom _ Outside _).
  - lia.
  - lia.
  - apply all_mapped_spec. intros z Z. change (0 <= z < 8) in Z. apply Map. left.
    change (limit (call_machine a) - stack_slack <= stack (call_machine a) - 8 + z < stack (call_machine a) + 8). lia.
  - intros r v Call. pose proof (ImageRoutes.runtime files locate units relocate V j Linked (Services j) r _ v Call Outside eq_refl) as Stay.
    unfold ImagePolicy.leaves in Stay. unfold Refusal.reporter. destruct (foreign _ _ _ _ _ _); [discriminate|reflexivity].
Qed.
End Image.
