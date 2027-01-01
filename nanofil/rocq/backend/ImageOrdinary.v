(** A linked program needs an instruction proof only for the functions
    that its caller can reach. We combine those proofs for one file,
    leaving calls to other files and calls to free to [ImageOutside].
    Each image instance proves which labels its selected calls and
    [[getter|Getters]] resolve to. Fast calls need no label proof. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Syntax Semantics.
From Backend Require Import SelectTerms SelectCrossEdge FunctionImage Amd64File
  Amd64AuditCompiler Amd64Compiled SelectRouting SelectDriver SelectFamilies.
From Backend Require ImageViews ImagePolicy SelectScope SelectRuntime Regs LinkedIR SelectTyped
  SelectLiveness LocatedTyped SelectFileExit SelectInv Gimso ImageOutside
  ImageGet ImageGetterRow SelectGetterForm SelectWeak.
Import ListNotations.

Lemma select_rows {B} (test : B -> bool) (P : B -> Prop) xs :
  Forall P (filter test xs) <-> Forall (fun x => test x = true -> P x) xs.
Proof.
  rewrite !Forall_forall. split.
  - intros All x Member Pass. apply All. now apply filter_In.
  - intros All x H. apply filter_In in H as [Member Pass]. now apply All.
Qed.

Section Listing.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @ImageViews.views count.
Variable L : LinkedIR.links.
Variable i : id.
Variable D : SelectRuntime.footprint.
Variable c : function_call.
Variable s : func -> bool.
Let A := files i.
Let md := program A.
Let w := ImageViews.active_world V i D.
Let E := LinkedIR.E_link L.

(** A file needs a binding only for a call that its selected functions
    can make. It needs a getter table only if they use a getter.
    [ImageOutside.fixed_inputs] handles returns separately. *)
Theorem ordinary :
  built A -> image_linked files locate units relocate -> services_at files locate V i ->
  links_at files locate units relocate V L i -> entry files locate relocate w i c ->
  SelectRuntime.ready w md c -> s (call_function c) = true -> SelectScope.covered_on family md s ->
  forall os (a : addresses (rt A) (output_lines os)) (mode : routing a),
    force_pieces (Regs.module_code_allocated md) = Some os ->
    A = File md (output_lines os) (rt A) a (env A) (table A) ->
    policy_of mode = ImagePolicy.policy files locate units relocate w L i ->
    let task := row (OutsideStep:=E) w md os a (env A) false mode (fun d => d = c) in
    (forall x, In x (items md) -> s (fn x) && fam_call md x = true ->
      ImageOutside.direct_binding files locate units relocate i x) ->
    (forall x, In x (items md) -> s (fn x) && fam_variadic md x = true ->
      ImageOutside.named_binding files locate units relocate V i D x) ->
    (existsb (fun x => s (fn x) && SelectGetterForm.fam_get md x) (items md) = true ->
      SelectWeak.weak_links w md (env A) /\ ImageGet.visible (code A) = true /\
      forall n, Gimso.copies_global md n -> SelectGetterForm.imported_ok md n = true ->
        ImageGetterRow.resolution files locate relocate V i D n) ->
    task (fam_outside md) -> task (fam_free md) -> Forall task (present_for md false false s).
Proof.
  intros Good Linked _ Links Entry Ready Active Covered
    os a mode Built Listing Policy task Direct Named Getter Outside Free.
  pose proof (ImageOutside.local_calls files locate units relocate V L i D c s
    (fun x => s (fn x) && fam_call md x) Good Linked Entry Ready Covered Active Direct
    os a mode Built Listing Policy) as Calls.
  pose proof (ImageOutside.named_calls files locate units relocate V L i D c s
    (fun x => s (fn x) && fam_variadic md x) Good Linked Entry Ready Covered Active Named
    os a mode Built Listing Policy) as Variadic.
  assert (Get : existsb (fun x => s (fn x) && SelectGetterForm.fam_get md x) (items md) = true ->
    task (SelectGetterForm.fam_get md)).
  { intro Has. destruct (Getter Has) as (Weak & Visible & Resolve).
    refine (ImageGet.getter_row files locate units relocate V L i D c false Good Linked Links Entry Ready
      Weak Visible Resolve os a mode Built _ Policy).
    exact (f_equal code Listing). }
  destruct Good as (Valid & [Plain Keep] & (parts & Build & Code & Unique) & Env).
  pose proof (proj1 Entry) as Honest.
  assert (Scope : SelectScope.confined E md (env A) (fun d => d = c) s).
  { apply SelectScope.reached_inside; [exact (proj1 (Gimso.environment_base _ _ _ Env))|exact (proj1 (proj2 (proj2 Covered)))|].
    intros d ->. exact (conj (proj1 (proj1 (SelectRuntime.ready_at _ _ _ Ready))) Active). }
  fold md in Valid,Plain,Keep,Build,Env. rewrite Built in Build. injection Build as <-. rewrite Code in Unique.
  pose proof (SelectRuntime.linked_origins _ _ Honest) as Origins.
  set (ge := env A) in *.
  assert (Typed : forall d l, SelectRuntime.ready w md d -> SelectLiveness.reached md ge d l ->
    LocatedTyped.located_operands (layout_of md) l).
  { intros d here Ok (fuel & init & first & Neg & Start & Reach). destruct Env as [Base _].
    exact (SelectTyped.open_operands md ge _ _ _ _ _ _ Valid Plain Keep (proj1 Base)
      (proj1 (proj1 (SelectRuntime.ready_at _ _ _ Ok))) Start
      (SelectTyped.typed_call w md Valid ge d fuel init first Base Ok Neg Start) here Reach). }
  pose proof (Gimso.environment_base _ _ _ Env) as Environment.
  unfold present_for,ordinary_tests. apply select_rows. repeat apply Forall_cons; [..|apply Forall_nil].
  all: try exact Get.
  all: intros Occurs; try assumption.
  all: intros x d l pc u Allowed Path H Site Cut Machine Inv.
  - apply (SelectInv.forget_regions mode). exact (entry_run_by (OutsideStep:=E) w md os a ge (fun _ _ _ => false) false false Built (SelectFileExit.local_result E w ge) mode Honest x d l pc u H Site Cut Machine Inv).
  - apply (SelectInv.forget_regions mode). exact (body_run_by (OutsideStep:=E) w md os a ge (fun _ _ _ => false) false false Built (SelectFileExit.local_result E w ge) mode Honest x d l pc u H Site Cut Machine Inv).
  - apply (SelectInv.forget_regions mode). exact (flight_run_by w md os a ge false false Built Typed Valid mode Origins x d l pc u H Site Cut Machine Inv).
  - apply (SelectInv.forget_regions mode). exact (SelectAdjust.run_adjust_by w md os a ge mode Valid Built Typed Origins x d l pc u H Site Cut Machine Inv).
  - apply (SelectInv.forget_regions mode). exact (copy_run_by w md os a ge false false Built Typed Valid mode Origins x d l pc u H Site Cut Machine Inv).
  - apply (SelectInv.forget_regions mode). exact (SelectAddress.run_address_by w md os a ge mode Valid Plain Keep Built Typed Origins x d l pc u H Site Cut Machine Inv).
  - apply (SelectInv.forget_regions mode). exact (jump_run_by w md os a ge false Built Unique Valid Plain Keep Environment mode Origins x d l pc u H Site Cut Machine Inv).
  - apply (SelectInv.forget_regions mode). exact (branch_run_by w md os a ge false Built Unique Typed Valid Plain Keep Environment mode Honest x d l pc u H Site Cut Machine Inv).
  - apply (SelectInv.forget_regions mode). exact (phi_run_by w md os a ge false Built Unique Valid mode Origins Plain Keep Environment x d l pc u H Site Cut Machine Inv).
  - apply (SelectInv.forget_regions mode). exact (SelectConstPhi.run_goto_phi_by w md os a ge mode (jump_start_by w md os a ge false Built mode)
      (goto_local md ge) Valid Plain Keep Environment Unique Built Origins x d l pc u H Site Cut Machine Inv).
  - apply (SelectInv.forget_regions mode). exact (SelectCompare.run_compare_by w md os a ge mode Valid Plain Keep Built Typed Origins x d l pc u H Site Cut Machine Inv).
  - apply (SelectInv.forget_regions mode). exact (SelectPredicate.run_predicate_by w md os a ge mode Valid Plain Keep Built Typed Origins x d l pc u H Site Cut Machine Inv).
  - apply (SelectInv.forget_regions mode). exact (SelectExtend.run_extend_by w md os a ge mode Valid Plain Keep Built Typed Origins x d l pc u H Site Cut Machine Inv).
  - apply (SelectInv.forget_regions mode). exact (SelectWiden.run_widen_by w md os a ge mode Valid Plain Keep Built Typed Origins x d l pc u H Site Cut Machine Inv).
  - apply (SelectInv.forget_regions mode). exact (SelectArith.run_add_by w md os a ge mode Valid Plain Keep Built Typed Origins x d l pc u H Site Cut Machine Inv).
  - apply (SelectInv.forget_regions mode). exact (SelectALU.run_alu_by w md os a ge mode Valid Plain Keep Built Typed Origins x d l pc u H Site Cut Machine Inv).
  - apply (SelectInv.forget_regions mode). exact (SelectCount.run_shift_by w md os a ge mode Valid Plain Keep Built Typed Origins x d l pc u H Site Cut Machine Inv).
  - apply (SelectInv.forget_regions mode). exact (SelectMemoryALU.run_spill_by w md os a ge mode Valid Plain Keep Built Typed Origins x d l pc u H Site Cut Machine Inv).
  - apply (SelectInv.forget_regions mode). exact (SelectThree.run_three_by w md os a ge mode Valid Plain Keep Built Typed Origins x d l pc u H Site Cut Machine Inv).
  - apply (SelectInv.forget_regions mode). exact (SelectStaged.run_staged_by w md os a ge mode Valid Plain Keep Built Typed Origins x d l pc u H Site Cut Machine Inv).
  - apply (SelectInv.forget_regions mode). exact (SelectShortcut.run_shortcut_by w md os a ge mode Valid Plain Keep Built Typed Origins x d l pc u H Site Cut Machine Inv).
  - apply (SelectInv.forget_regions mode). exact (SelectDivide.run_divide_by w md os a ge mode Valid Plain Keep Built Typed Origins x d l pc u H Site Cut Machine Inv).
  - apply (SelectInv.forget_regions mode). exact (SelectChoice.run_by w md os a ge mode Valid Plain Keep Built Typed Origins x d l pc u H Site Cut Machine Inv).
  - apply (SelectInv.forget_regions mode). exact (SelectFloat.run_float_by w md os a ge mode Valid Plain Keep Built Typed Origins x d l pc u H Site Cut Machine Inv).
  - apply (SelectInv.forget_regions mode). exact (SelectBinaryFloat.run_binary_float_by w md os a ge mode Valid Plain Keep Built Typed Origins x d l pc u H Site Cut Machine Inv).
  - apply (SelectInv.forget_regions mode). exact (SelectSign.run_sign_by w md os a ge mode Valid Plain Keep Built Typed Origins x d l pc u H Site Cut Machine Inv).
  - apply (SelectInv.forget_regions mode). exact (SelectParity.run_parity_by w md os a ge mode Valid Plain Keep Built Typed Origins x d l pc u H Site Cut Machine Inv).
  - apply (SelectInv.forget_regions mode). exact (SelectTruncate.run_truncate_by w md os a ge mode Valid Plain Keep Built Typed Origins x d l pc u H Site Cut Machine Inv).
  - apply (SelectInv.forget_regions mode). exact (SelectSpan.run_span_by w md os a ge mode Honest Valid Plain Keep Built Unique Typed x d l pc u H Site Cut Machine Inv).
  - apply (SelectInv.forget_regions mode). exact (SelectUnsigned.run_unsigned_by w md os a ge mode Valid Plain Keep Built Unique Typed Origins x d l pc u H Site Cut Machine Inv).
  - apply (SelectInv.forget_regions mode). exact (SelectRestore.run_restore_by w md os a ge mode Valid Plain Keep Built Unique Typed Origins x d l pc u H Site Cut Machine Inv).
  - apply (SelectInv.forget_regions mode). exact (SelectFence.run_fence_by w md os a ge mode Built Origins x d l pc u H Site Cut Machine Inv).
  - apply (SelectInv.forget_regions mode). exact (SelectUnreachable.run_unreachable w md os a ge mode Built Unique x d l pc u H Site Cut Machine Inv).
  - apply (SelectInv.forget_regions mode). exact (fused_run_by w md os a ge false Built Unique Typed Valid Plain Keep Environment mode Honest x d l pc u H Site Cut Machine Inv).
  - apply (SelectInv.forget_regions mode). exact (pair_run_by w md os a ge false Built Unique Typed Valid Plain Keep Environment mode Honest x d l pc u H Site Cut Machine Inv).
  - apply (SelectInv.forget_regions mode). exact (SelectLoad.load_run_by w md os a ge mode (SelectFileExit.failure E w ge) Honest Valid Built Unique Typed x d l pc u H Site Cut Machine Inv).
  - apply (SelectInv.forget_regions mode). exact (SelectPointerLoad.pointer_load_run_by w md os a ge (fun _ _ _ => false) mode (SelectFileExit.failure E w ge) Honest Valid Built Unique Typed
      (fun y Y => origin_address md os a Built y "c"%string Y (or_introl eq_refl)) x d l pc u H Site Cut Machine Inv).
  - apply (SelectInv.forget_regions mode). exact (SelectStore.store_run_by w md os a ge mode (SelectFileExit.failure E w ge) Honest Valid Built Unique Typed x d l pc u H Site Cut Machine Inv).
  - apply (SelectInv.forget_regions mode). exact (SelectCas.cas_run_by w md os a ge mode (SelectFileExit.failure E w ge) Honest Valid Built Unique Typed x d l pc u H Site Cut Machine Inv).
  - apply (SelectInv.forget_regions mode). exact (SelectNullLoad.run_null_load_by (SelectFileExit.failure E w ge) w md os a ge mode Built Unique Typed x d l pc u H Site Cut Machine Inv).
  - apply (SelectInv.forget_regions mode). exact (SelectTouch.run_touch_by (SelectFileExit.failure E w ge) w md os a ge mode Honest Built Unique Typed x d l pc u H Site Cut Machine Inv).
  - exact (SelectLocalRun.run_local_by w md os a ge mode Built Origins x d l pc u H Site Cut Machine Inv).
  - apply (SelectInv.forget_regions mode). exact (SelectLocalAccessRun.run_local_access_by w md os a ge mode Built Unique Typed Origins x d l pc u H Site Cut Machine Inv).
  - apply (SelectInv.forget_regions mode). exact (SelectClear.clear_run_by w md os a ge mode (SelectFileExit.failure E w ge) Honest Valid Built Unique Typed x d l pc u H Site Cut Machine Inv).
  - apply (SelectInv.forget_regions mode). exact (SelectClear.variable_run_by w md os a ge mode (SelectFileExit.failure E w ge) Honest Valid Built Unique Typed x d l pc u H Site Cut Machine Inv).
  - apply (SelectInv.forget_regions mode). exact (SelectClear.atomic_store_run_by w md os a ge mode (SelectFileExit.failure E w ge) Honest Valid Built Unique Typed x d l pc u H Site Cut Machine Inv).
  - apply (SelectInv.forget_regions mode). exact (SelectForward.forward_run_by w md os a ge (fun _ _ _ => false) mode Valid Built Unique Typed Origins x d l pc u H Site Cut Machine Inv).
  - apply (SelectInv.forget_regions mode). exact (polling_by w md os a ge false Built Unique mode Plain Keep Environment Honest x d l pc u H Site Cut Machine Inv).
  - refine (Calls x d l pc u Allowed Path _ Site Cut Machine Inv).
    rewrite fam_call_false in H. destruct Site as [_ [<- _]].
    pose proof (proj1 (Scope d l Allowed Path)) as Pick.
    apply orb_true_iff. right. fold A md. now rewrite Pick,H.
  - refine (Variadic x d l pc u Allowed Path _ Site Cut Machine Inv).
    change (fam_variadic md x = true) in H. destruct Site as [_ [<- _]].
    pose proof (proj1 (Scope d l Allowed Path)) as Pick.
    fold A md. now rewrite Pick,H.
  - refine (Calls x d l pc u Allowed Path _ Site Cut Machine Inv). apply orb_true_iff. now left.
  - exact (SelectAllocRun.alloc_run w md os a ge mode Honest Valid Built Unique x d l pc u H Site Cut Machine Inv).
  - apply (SelectInv.forget_regions mode). exact (SelectSnapshot.snapshot_run_by w md os a ge mode Honest Built x d l pc u H Site Cut Machine Inv).
  - apply (SelectInv.forget_regions mode). exact (SelectConsume.consume_run w md os a ge mode Honest Built Unique x d l pc u H Site Cut Machine Inv).
  - exact (data_run_by w md os a ge (fun _ _ _ => false) false false Built Unique Typed mode Honest x d l pc u Path H Site Machine Inv).
Qed.
End Listing.
