(** A [[getter]] can run while the compiler prepares a call, or it
    can supply the entire result of a copy. Only the second case
    lets us advance to the next instruction after saving the pair. *)

From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Nanofil Require Validate.
From Backend Require Abi Gimso SelectRuntime SelectTotal.
From Backend Require Import Asm Plan Layout Regs EmitInst Fuse Amd64Word Amd64Machine
  Amd64Asm Amd64Flow Amd64File Amd64FlightAdd Amd64AuditEffect Amd64Guarded
  Amd64AllocatedHome Amd64AuditCompiler Located LocatedAllocation SelectDriver SelectAccessSource
  SelectLayout SelectWindows Emit Amd64Survives SelectLoadForm SelectCold SelectGetter Amd64GetterLayout
  Amd64StaticUsesLines Amd64Labels Amd64Compiled Amd64ProcedureLoop SelectFunctionGet.
From Backend Require SelectPollFrame SelectAllocForm SelectWeak.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition copy_at b eb off d n :=
  match nth_error (filter unlocated (b_insts b)) (preceding (firstn off (eb_insts eb))) with
  | Some (Let x P Copy [Global y]) => name_eqb x d && name_eqb y n
  | _ => false end.

Definition fam_function_get md x := match action x with
  | Instruction _ _ _ (EPlain _ (PAbi [AOrigin; AGetter (GetLocal n) _])) => function_ok md n
  | _ => false end.

Definition imported_ok md n :=
  match Abi.getter_target (Abi.module_symbols md) n, find_direct n md, find_alias n md with
  | GetExternal y,None,None => name_eqb n y && negb (Validate.data_named md n) && negb (is_free_name n) &&
      match force_pieces (module_code_allocated md) with
      | Some os => outside_code (output_lines os) (getter_symbol (name_text n))
      | None => false end
  | _,_,_ => false end.

(** A weak declaration does not define data. The compiler records it
    separately so that a missing definition can return a null pointer. *)
Lemma weak_declared md n al : In (IData n LExternWeak al []) md ->
  nm_mem n (Abi.sy_weak (Abi.module_symbols md)) = true.
Proof.
  unfold Abi.module_symbols.
  match goal with |- context [fold_left ?step md _] =>
    enough (Strong : forall xs sy, In (IData n LExternWeak al []) xs \/ nm_mem n (Abi.sy_weak sy) = true ->
      nm_mem n (Abi.sy_weak (fold_left step xs sy)) = true) by (intros; apply Strong; now left)
  end.
  induction xs as [|it xs IH]; intros sy H; [destruct H; [contradiction|assumption]|]. apply IH.
  destruct H as [[->|InTail]|Old]; [right; cbn [Abi.sy_weak]; rewrite nm_mem_add,term_eqb_refl; reflexivity|now left|right].
  destruct it as [f| |x lk a items|]; cbn beta iota zeta;
    repeat match goal with |- context [match ?v with _ => _ end] => destruct v end;
    cbn [Abi.sy_weak]; try exact Old; rewrite nm_mem_add,Old; apply orb_true_r.
Qed.

Lemma imported_copy md os n : Gimso.validated md -> force_pieces (module_code_allocated md) = Some os ->
  imported_ok md n = true -> (Gimso.copies_global md n -> Gimso.value_only_import md n \/ SelectRuntime.outside_name md n) /\
  label_pc (output_lines os) (getter_symbol (name_text n)) = None.
Proof.
  intros Valid Built Test. unfold imported_ok in Test.
  destruct (Abi.getter_target (Abi.module_symbols md) n) eqn:Get; try discriminate.
  destruct (find_direct n md) eqn:Direct; [discriminate|]. destruct (find_alias n md) eqn:Alias; [discriminate|].
  rewrite Built,!andb_true_iff,!negb_true_iff in Test. destruct Test as [[[Eq Data] Free] Target].
  apply term_eqb_eq in Eq. rewrite <- Eq in Get. split.
  - intro Copy. destruct (existsb (fun it => Validate.calls_global it n) md) eqn:Calls.
    2: { left. unfold Gimso.value_only_import. auto 8. }
    right. split.
    + apply existsb_exists in Calls as (it & Member & Call).
      pose proof (SelectTotal.inside_module _ _ Valid Member) as Core.
      destruct it as [f| | |]; try contradiction; try discriminate.
      apply existsb_exists in Call as (b & Block & Call). apply existsb_exists in Call as (i & Site & Call).
      destruct i; try discriminate. match type of Call with context [match ?v with Global _ => _ | _ => _ end] => destruct v end;
        try discriminate. apply term_eqb_eq in Call. subst. do 4 eexists. eauto.
    + repeat split; try assumption. intros lk al items Member.
      assert (Weak : lk = LExternWeak \/ lk = LExternVariadic).
      { unfold Validate.data_named in Data. clear -Data Member. induction md as [|it md IH]; [contradiction|].
        destruct Member as [->|Tail].
        - destruct lk; try (left; reflexivity); try (right; reflexivity);
            cbn [Validate.first_data_linkage] in Data; rewrite term_eqb_refl in Data; discriminate.
        - apply IH; [|exact Tail]. destruct it as [| |x k a ds|]; try exact Data.
          destruct k; cbn [Validate.first_data_linkage] in Data; try exact Data;
            destruct (name_eqb x n); try discriminate; exact Data. }
      destruct Weak as [Weak|Hint]; [exfalso|exact Hint].
      subst lk. unfold Gimso.validated,Validate.valid,Validate.valid_items in Valid. destruct (existsb _ _); [discriminate|].
      injection Valid as Valid. apply andb_true_iff in Valid as [_ All]. rewrite forallb_forall in All.
      specialize (All _ Member). cbn [Validate.valid_data] in All. unfold Validate.valid_data in All.
      rewrite !andb_true_iff in All. destruct All as [[[[_ Good] _] _] _]. destruct items; [|discriminate].
      unfold Abi.getter_target in Get. rewrite (weak_declared _ _ _ Member) in Get. destruct (_ && _); discriminate.
  - unfold outside_code in Target. destruct (label_pc _ _); [discriminate|reflexivity].
Qed.

Definition get_kind (remote : bool) := if remote then GetExternal else GetLocal.
Definition get_operand (remote : bool) n := (if remote then plt else sym) (getter_symbol (name_text n)).

Definition plt_ok md n := imported_ok md n || SelectWeak.weak_ok md n.

(** A getter can publish globals while the caller has local objects.
    Publication leaves the caller's [[frame]] separate from the retained heap. *)
Definition fam_get md x := match action x with
  | Instruction ord eb off (EPlain _ (PAbi [AOrigin; AGetter kind d])) =>
      let check := fun n => SelectAllocForm.call_result_ok x d && match nth_error (fn_blocks (fn x)) ord with
        | Some b => copy_at b eb off d n
        | None => false end in
      match kind with
      | GetLocal n => (getter_family md x || fam_function_get md x) && check n
      | GetExternal n => plt_ok md n && check n
      | GetWeak _ => false end
  | _ => false end.

Lemma getter_shape md x : fam_get md x = true -> exists ord eb off idx n d remote,
  action x = Instruction ord eb off (EPlain idx (PAbi [AOrigin; AGetter (get_kind remote n) d])) /\
  (if remote then plt_ok md n = true else getter_ok md n = true \/ function_ok md n = true) /\
  SelectAllocForm.call_result_ok x d = true /\
  forall b, nth_error (fn_blocks (fn x)) ord = Some b -> copy_at b eb off d n = true.
Proof.
  unfold fam_get,getter_family,fam_function_get. cbv zeta. intro T.
  repeat match type of T with (match ?v with _ => _ end) = _ => destruct v; try discriminate end.
  all: rewrite !andb_true_iff in T; destruct T as [H [Dest Source]]; do 6 eexists.
  - exists false. split; [reflexivity|]. split; [now apply orb_true_iff|]. split; [exact Dest|]. intros b At. now rewrite At in Source.
  - exists true. split; [reflexivity|]. split; [exact H|]. split; [exact Dest|]. intros b At. now rewrite At in Source.
Qed.

(** The call returns inside the copy. A local getter lies outside the
    function body. An imported getter has no label in this file. *)
Lemma getter_window os md x ord eb off idx n d dest remote :
  Gimso.validated md -> force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  action x = Instruction ord eb off (EPlain idx (PAbi [AOrigin; AGetter (get_kind remote n) d])) ->
  (if remote then plt_ok md n = true else getter_ok md n = true \/ function_ok md n = true) -> let rc := context x in
  SelectAllocForm.address_ok rc d dest = true -> temp_is_w rc d = false -> slot (rc_cx rc) (KLower (KTmp d)) = Some dest ->
  SelectPollFrame.check (allocated_placement (fn x) (lowered x) rc) rc = true ->
  emitted x = rgetter_call rc (get_operand remote n) d /\
  List.length (emitted x) = 6%nat /\ resumes os md x = [].
Proof.
  intros Valid Built Labels Act Test rc Reg Wide Slot Check.
  assert (Call : plan_call os md (ins0 "call" [get_operand remote n]) = false).
  { assert (TargetCase : label_pc (output_lines os) (getter_symbol (name_text n)) = None \/
      (exists dst, label_pc (output_lines os) (getter_symbol (name_text n)) = Some dst /\ cuts os md dst = false) \/
      SelectWeak.object_ok md n = true).
    { destruct remote.
      - apply orb_true_iff in Test as [Import|Weak]; [left; exact (proj2 (imported_copy _ _ _ Valid Built Import))|].
        right. unfold SelectWeak.weak_ok in Weak. destruct (find_alias n md) as [target|]; apply andb_true_iff in Weak as [_ Weak]; [|now right].
        rewrite Built in Weak. destruct (find_alias target md); [discriminate|]. apply andb_true_iff in Weak as [_ Span].
        destruct (label_pc _ _) as [dst|] eqn:Label; [|discriminate]. left. exists dst. split; [reflexivity|].
        apply (proj2 (SelectOutsideForm.span_spec _ _ _ _ Span)). cbn [SelectWeak.alias_body List.length]. lia.
      - right. right. apply orb_true_iff. destruct Test as [Data|Fn]; [now left|right; now apply local_definition]. }
  assert (Resolve : local_call (output_lines os) (ins0 "call" [get_operand remote n]) =
    label_pc (output_lines os) (getter_symbol (name_text n))) by now destruct remote.
  unfold plan_call. rewrite Resolve.
  destruct TargetCase as [Missing|Cases]; [now rewrite Missing|].
  assert (Target : exists dst, label_pc (output_lines os) (getter_symbol (name_text n)) = Some dst /\ cuts os md dst = false).
  { destruct Cases as [Alias|Obj]; [exact Alias|]. apply orb_true_iff in Obj as [Data|Function].
    - destruct (checked_getter _ _ Data) as (lk & align & data & link & flags & Member & Flags & _).
      destruct (In_nth_error _ _ Member) as [i At].
      destruct (getter_position _ _ _ _ _ _ _ _ _ Built Labels At Flags) as (dst & Label & _ & _ & Inside & _).
      exists dst. split; [exact Label|apply Inside; lia].
    - destruct (function_position _ _ _ Built Labels Function) as (dst & Label & _ & Inside).
      exists dst. split; [exact Label|apply Inside; lia]. }
  destruct Target as (dst & Label & Inside).
  assert (NotEntry : entry_at os md dst = false).
  { destruct (entry_at os md dst) eqn:E; [|reflexivity]. apply existsb_exists in E as (y & Y & Eq).
    destruct (action y); try discriminate; apply Nat.eqb_eq in Eq; subst dst;
      pose proof (cut_member os md y _ Y (or_introl eq_refl)); congruence. }
  rewrite Label,NotEntry. now destruct remote. }
  assert (Lines : emitted x = rgetter_call rc (get_operand remote n) d).
  { unfold emitted. rewrite Act. destruct remote; cbn [get_kind get_operand reinst_lines rpinst_lines flat_map raction_lines app]; now rewrite app_nil_r. }
  split; [exact Lines|]. unfold SelectPollFrame.check in Check. rewrite !andb_true_iff in Check.
  destruct Check as [[[_ Thread] _] _]. destruct (slot (rc_cx rc) KThread) eqn:T; [|discriminate].
  assert (Save : exists args, rstore_key rc "rax" (KTmp d) = [ins "mov" "q" args]).
  { unfold SelectAllocForm.address_ok in Reg. unfold rstore_key,slot_store,with_slot.
    destruct (nm_find d _); [rewrite Wide; eauto|]. destruct (slot _ _); [eauto|discriminate]. }
  destruct Save as [args Save]. unfold resumes. rewrite Lines. unfold rgetter_call,rflight_store,slot_load,slot_store,with_slot.
  rewrite Save,Slot,T. split; [reflexivity|].
  cbn [app numbered]. rewrite Call. reflexivity.
Qed.

Lemma copy_source pl b eb pre g post off idx n d kind :
  aligned pl b eb (pre ++ g :: post) -> flat_map chosen pre = firstn off (eb_insts eb) ->
  chosen g = [EPlain idx (PAbi [AOrigin; AGetter kind d])] -> copy_at b eb off d n = true ->
  exists lead trail, source g = lead ++ Let d P Copy [Global n] :: trail /\
    prepared_insts lead = [] /\ prepared_insts trail = [].
Proof.
  intros (_ & _ & Body & _ & _ & _ & Groups) Prefix One All.
  apply Forall_app in Groups as [Earlier Groups]. apply Forall_cons_iff in Groups as [Pick _].
  assert (Len : List.length (filter unlocated (source g)) = 1%nat).
  { unfold interval in Pick. rewrite One in Pick. inversion Pick as [|xs y rest ys C Tail Eq]; subst.
    inversion Tail; subst. rewrite app_nil_r in Eq. rewrite source_length,<- Eq,(selected_length _ _ C). reflexivity. }
  unfold copy_at in All. rewrite <- Prefix,(preceding_length _ Earlier),Body,flat_map_app,<- app_assoc,filter_app,
    nth_error_app2,Nat.sub_diag in All by lia. cbn [flat_map] in All. rewrite <- app_assoc,filter_app in All.
  destruct (split_locations (source g)) as (lead & rest & Eq & Empty & Head).
  rewrite Eq,filter_app in All,Len. assert (Skip : filter unlocated lead = []).
  { apply length_zero_iff_nil. now rewrite source_length,Empty. }
  rewrite Skip in All,Len. destruct rest as [|i trail]; [discriminate|].
  assert (U : unlocated i = true) by (destruct i; try contradiction; reflexivity).
  cbn [filter] in All,Len. rewrite U in All,Len. cbn [app nth_error] in All.
  assert (Last : prepared_insts trail = []).
  { apply length_zero_iff_nil. rewrite <- source_length. now injection Len. }
  exists lead,trail. split; [|now split]. rewrite Eq.
  repeat match type of All with (match ?v with _ => _ end) = _ => destruct v; try discriminate end.
  apply andb_true_iff in All as [A B]. apply name_eqb_true in A,B. now subst.
Qed.
