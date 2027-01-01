(** An integer literal can supply the address of a variadic list, but
    it carries no [[capability]]. The helper must stop before the caller
    executes the load, even when the address names mapped memory. *)
From Stdlib Require Import List String ZArith Bool Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics.
From Backend Require Import SelectRuntime SelectRouting Text Asm Plan Layout Regs Fuse Amd64Word Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64File Amd64AllocatedHome
  Located LocatedAllocation SelectRep SelectFile Gimso EmitInst SelectRetained SelectFragment Emit
  Amd64Compiled Amd64Labels Amd64StaticUsesLines Amd64EmitListing SelectLayout SelectDriver Amd64AuditCompiler
  Amd64Survives SelectMoves SelectRoutes SelectWindows SelectLet SelectCompare SelectInv SelectTerms
  SelectStack SelectALU SelectExternal SelectCursorForm SelectCursorSite SelectCursorHeap
  SelectCursorMoves SelectReturn SelectHelper SelectSpill SelectRootedReload.
From Backend Require SelectPair SelectFootprint SelectPollLayout EmitOps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition literal z := mkPtr (wrap S64 z) CNone.

Lemma refused ge lo f st locals cs b d k z rest j m fuel :
  lfinal ge lo (cursor f st locals cs b (Let d k VaArg [Const z] :: rest) j m fuel) (Trap NullCapability).
Proof.
  exists st. split; [apply loses_same|]. unfold final. destruct k; reflexivity.
Qed.

(** The contract rules out a return and ties a refusal to the same
    check that failed in the IR. Neither fact needs a destination home. *)
Lemma no_return w K m ro arrays v z k t :
  cursor_input w K m ro arrays v (literal z) k -> advance_cursor w v t -> False.
Proof.
  intros Input [_ Effect]. destruct (Effect _ _ _ _ _ _ Input) as (_ & base & _ & _ & _ & _ & x & next & Get & _).
  discriminate.
Qed.

Lemma reported w K m ro arrays v z k why :
  cursor_input w K m ro arrays v (literal z) k -> cursor_failure w v why ->
  helper_trap helper m v why NullCapability.
Proof.
  intros Input (lw & diag & -> & Failure).
  destruct (Failure _ _ _ _ _ _ Input) as (reason & Get & Diagnosis).
  cbn [va_arg_res access_res cap_access_res ptr_cap literal] in Get.
  injection Get as <-. destruct Diagnosis as [(cap & _ & Match)|Special].
  - left. now exists ro,cap.
  - right. left. split; [reflexivity|]. exists K,ro,arrays,CNone.
    destruct Input as (_ & _ & Heap & _ & Lower & _). exact (conj Heap (conj Lower Special)).
Qed.

Lemma uninterrupted_lines rc b idx k z n d :
  forallb (uninterrupted runtime_name)
    (reinst_lines rc b (EPlain idx (PAbi [AOrigin; AConsumeVa k (Const z) n d]))) = true.
Proof.
  cbn [reinst_lines rpinst_lines flat_map raction_lines app]. unfold rflight_load.
  rewrite !forallb_app. assert (Load : forallb (uninterrupted runtime_name) (rload rc (Const z) L "a") = true).
  { cbn [rload class_half]. unfold load_const_reg. repeat match goal with |- context [if ?t then _ else _] => destruct t end; reflexivity. }
  rewrite Load. destruct k; cbn [rva_arg_load]; unfold rflight_store,rstore_key,EmitOps.x87_pop,slot_store,with_slot;
    repeat match goal with |- context [match ?t with Some _ => _ | None => _ end] => destruct t end; reflexivity.
Qed.

(** The emitter passes the address and a zero [[lower]] before it
    passes the width twice. Only the helper can reach the load. *)
Theorem run {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract}
    w md os {rt} (a : addresses rt (output_lines os)) ge (mode : routing a) owned rep c inner phys x l pc u :
  let lo := layout_of md in let cut := cuts os md in
  let execute := run_by mode (OutsideStep:=OutsideStep) owned result ge lo cut rep c in
  honest w rt -> force_pieces (module_code_allocated md) = Some os ->
  literal_consume x = true -> SelectDriver.site os md x l pc -> reaches mode c pc u ->
  (pc = start os x -> phase w md os a inner l pc u) ->
  (forall s, within inner s -> within c s) -> preservation w md c -> retained w md c l u ->
  (forall lines post, stays_on mode lines -> trace a phys lo l lines u post -> placed_at (output_lines os) pc lines ->
    (forall j, (pc < j <= pc + List.length lines)%nat -> cut j = false) ->
    (forall v, post v -> (reaches mode c pc u -> reaches mode c (pc + List.length lines)%nat v) ->
      execute false l (pc + List.length lines)%nat v) -> execute false l pc u) ->
  (forall p v, reaches mode c p v -> nth_error (output_lines os) p = Some (ins0 "call" [plt helper]) ->
    runtime_name helper = true -> helper <> "filc_prepare_to_return_with_data" -> ~ reporter helper ->
    SelectRuntime.site (call_machine c) helper v -> represents_memory w v (lc_mem l) ->
    coherent v (lock_state w (bytes v) (tls (call_machine c))) -> helper_input w (call_machine c) helper v ->
    (forall why, allowed_stop w helper v why -> finished result ge lo c l (RuntimeStop helper why) v) ->
    (forall t, valid_call w helper v -> borrows w phys helper v -> call_helper rt helper v = Some t ->
      borrowed_storage w phys helper v t -> reaches mode c (S p) t ->
      exists next, lreachable ge lo l next /\ execute (cut (S p)) next (S p) t) -> execute false l p v) ->
  execute false l pc u.
Proof.
  intros lo cut execute Honest Built Ok Site Machine AtStart Bounds Preserve (K & ro & arr & Heap) MovesRun Line.
  assert (Shape : exists ord eb pos idx k z n d,
    action x = Instruction ord eb pos (EPlain idx (PAbi [AOrigin; AConsumeVa k (Const z) n d])) /\
    literal_size k n = true).
  { unfold literal_consume in Ok. repeat match type of Ok with (match ?v with _ => _ end) = _ => destruct v eqn:? end; try discriminate.
    do 8 eexists. split; [reflexivity|exact Ok]. }
  destruct Shape as (ord & eb & pos & idx & k & z & n & d & Act & Size).
  destruct (item_facts _ _ (proj1 Site)) as (_ & _ & Plan & Ctx & _).
  pose proof (SelectPollLayout.aligned _ _ _ _ Ctx) as Depth.
  assert (No : forallb (uninterrupted runtime_name) (emitted x) = true).
  { unfold emitted. rewrite Act. apply uninterrupted_lines. }
  assert (Phase : phase w md os a inner l pc u).
  { apply AtStart. destruct Site as (_ & _ & _ & Match). unfold matches in Match. rewrite Act in Match.
    destruct (lf_at _) as [|name [pred|]|]; try contradiction. destruct Match as [[Start _]|[Resume _]]; [exact Start|].
    assert (Empty : resumes os md x = []).
    { apply no_resumes. apply Forall_forall. intros line Here. apply forallb_forall with (x:=line) in No; [|exact Here].
      exact (uninterrupted_outside _ _ _ (fun name => runtime_external _ _ name Built) No). }
    rewrite Empty in Resume. contradiction. }
  refine (cursor_window w md os a x inner l pc u ord eb pos idx _ (Let d k VaArg [Const z]) _ Built Act eq_refl No Site Phase _).
  intros s st locals cs b lead trail rest j m fuel Eq Lead Trail Control Frame Here Open Exit NextCut. subst l.
  set (f := fn x). set (rc := context x).
  set (seq := Let d k VaArg [Const z] :: trail ++ rest) in *.
  set (l := cursor f st locals cs b (lead ++ seq) j m fuel) in *.
  set (cur := cursor f st locals cs b seq j m fuel).
  assert (Skip : lreachable ge lo l cur).
  { exact (local_run _ _ _ _ _ (local_locations ge lo [] f st locals cs b lead seq j m fuel Lead)). }
  assert (Cell : va_cell k = Some (n,Z.max 8 n) /\ 0 <= n < two32).
  { destruct k; cbn [literal_size] in Size; try discriminate; apply Z.eqb_eq in Size; subst n; vm_compute; easy. }
  destruct Cell as [Cell Fit].
  set (addr := wrap S64 z). assert (Range : wrap S64 addr = addr) by apply wrap_wrap.
  set (prefix := rflight_load rc (Const z) ++ setup n).
  assert (Code : emitted x = prefix ++ ins0 "call" [plt helper] :: rva_arg_load rc (eb_label eb) (decimal idx) k d).
  { unfold emitted,prefix,rc. rewrite Act. cbn [reinst_lines rpinst_lines flat_map raction_lines].
    rewrite app_nil_r,<- !app_assoc. reflexivity. }
  rewrite Code in Here,Open. rewrite length_app in Open. cbn [List.length] in Open.
  destruct (placed_split _ _ _ _ Here) as [First Tail]. destruct (placed_cons _ _ _ _ Tail) as [Call Lines].
  assert (Moves : trace a phys lo l prefix u (eq (arguments u addr 0 n))).
  { unfold prefix,rflight_load. rewrite <- app_assoc.
    eapply trace_prefix; [exact (constant a phys lo l u z false "rax" "eax" RAX eq_refl eq_refl)|].
    eapply trace_prefix; [exact (immediate a phys lo l _ "mov" "q" "rcx" false 0 RCX (or_introl eq_refl) eq_refl)|].
    exact (pass a phys lo l u addr 0 n Range eq_refl Fit). }
  refine (MovesRun prefix _ _ Moves First ltac:(intros; apply Open; lia) _).
  { intros line InLine machine0. unfold prefix,rflight_load in InLine. rewrite !in_app_iff in InLine.
    destruct InLine as [[Load|Lower]|Setup].
    - cbn [rload class_half] in Load. unfold load_const_reg in Load. cbn zeta in Load.
      repeat match type of Load with context [if ?t then _ else _] => destruct t end;
        destruct Load as [<-|[]]; apply ordinary_here; discriminate.
    - destruct Lower as [<-|[]]; apply ordinary_here; discriminate.
    - destruct Setup as [<-|[<-|[<-|[<-|[]]]]]; apply ordinary_here; discriminate. }
  intros t <- Next. set (v := arguments u addr 0 n).
  pose proof (retained_change_by _ _ _ _ _ v _ _ _ Preserve Heap eq_refl ltac:(intros; now split)) as Actual.
  assert (Input : cursor_input w K m ro arr v (literal z) k).
  { split; [exact (history_at _ _ _ _ _ _ _ _ Actual)|].
    split; [exact (proj1 (proj2 (proj2 (proj2 (shadows_at _ _ _ _ _ _ _ _ Actual)))))|]. split; [exact (retained_heap _ _ _ _ _ _ _ _ Actual)|].
    split; [change (addr = wrap S64 (wrap S64 addr)); now rewrite !Range|]. split.
    - left. left. split; [constructor|now left].
    - assert (Len : wrap S64 n = n) by (apply wrap_small; change (0 <= n < 2^64); unfold two32 in Fit; lia).
      change (va_cell k = Some (wrap S64 (wrap S64 n),Z.max 8 (wrap S64 (wrap S64 n)))). now rewrite !Len. }
  eapply (Line _ v); [exact (Next Machine)|exact Call|
    |discriminate| | |exact (proj1 Input)|exact (locks_at _ _ _ _ _ _ _ _ Actual)|intros Bad; discriminate| |].
  - reflexivity.
  - unfold helper,reporter; simpl; intuition discriminate.
  - destruct (Bounds s (bounds_at _ _ _ _ _ _ _ _ Frame)) as [High Limit].
    pose proof (area _ _ _ _ _ _ _ _ Frame _ _ Plan Ctx) as Area.
    destruct (here _ _ _ _ _ _ _ _ Frame) as (pl & rc' & P0 & C0 & Body).
    change (Abi.lower_function (Abi.module_symbols md) (fn x) = Some pl) in P0. rewrite Plan in P0. injection P0 as <-.
    change (allocated_context (Abi.module_symbols md) (fn x) (lowered x) = Some rc') in C0. rewrite Ctx in C0. injection C0 as <-.
    pose proof (proj1 (proj2 (body_frame _ _ _ _ _ Body))) as SP.
    pose proof (entry_aligned _ _ _ _ _ _ _ _ Frame) as Aligned.
    pose proof (exit_limit _ _ _ Area) as Low. pose proof (exit_nonneg _ _ _ Area) as Pos.
    split; [change (limit (call_machine c) <= stack u <= stack (call_machine c)); rewrite SP; unfold at_slot in *; lia|].
    split; [change (stack u mod 16 = 0); rewrite SP; unfold at_slot;
      rewrite Zminus_mod,(Zminus_mod (stack s) 8 16),Aligned,Depth; reflexivity|].
    split; [right; right; now left|]. right. right. unfold helper,site_helpers. simpl. tauto.
  - intros why Stop. right. exists cur,NullCapability. split; [exact Skip|]. split; [apply refused|exact (reported _ _ _ _ _ _ _ _ _ Input Stop)].
  - intros t Valid Loan CallResult Storage At. exfalso. eapply no_return; [exact Input|exact (cursor_ok _ _ Honest v t Valid CallResult)].
Qed.
