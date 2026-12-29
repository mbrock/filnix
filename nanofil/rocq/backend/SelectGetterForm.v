(** A [[getter]] can run while the compiler prepares a call, or it
    can supply the entire result of a copy. Only the second case
    lets us advance to the next instruction after saving the pair. *)

From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Nanofil Require Validate.
From Backend Require Abi Gimso.
From Backend Require Import Asm Plan Layout Regs EmitInst Fuse Amd64Word Amd64Machine
  Amd64Asm Amd64Flow Amd64File Amd64FlightAdd Amd64AuditEffect Amd64Guarded
  Amd64AllocatedHome Amd64AuditCompiler Located LocatedAllocation SelectDriver SelectAccessSource
  SelectLayout SelectWindows Emit Amd64Survives SelectLoadForm SelectCold SelectGetter Amd64GetterLayout
  Amd64StaticUsesLines Amd64Labels Amd64Compiled Amd64ProcedureLoop SelectFunctionGet.
From Backend Require SelectPollFrame SelectAllocForm.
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
      negb (existsb (fun it => Validate.calls_global it n) md) &&
      match force_pieces (module_code_allocated md) with
      | Some os => outside_code (output_lines os) (getter_symbol (name_text n))
      | None => false end
  | _,_,_ => false end.

Lemma imported_copy md os n : force_pieces (module_code_allocated md) = Some os ->
  imported_ok md n = true -> (Gimso.copies_global md n -> Gimso.value_only_import md n) /\
  label_pc (output_lines os) (getter_symbol (name_text n)) = None.
Proof.
  intros Built Test. unfold imported_ok in Test.
  destruct (Abi.getter_target (Abi.module_symbols md) n) eqn:Get; try discriminate.
  destruct (find_direct n md) eqn:Direct; [discriminate|]. destruct (find_alias n md) eqn:Alias; [discriminate|].
  rewrite Built,!andb_true_iff,!negb_true_iff in Test. destruct Test as [[[[Eq Data] Free] Calls] Target].
  apply term_eqb_eq in Eq. rewrite <- Eq in Get. split.
  - intro Copy. unfold Gimso.value_only_import. auto 8.
  - unfold outside_code in Target. destruct (label_pc _ _); [discriminate|reflexivity].
Qed.

Definition get_kind (remote : bool) := if remote then GetExternal else GetLocal.
Definition get_operand (remote : bool) n := (if remote then plt else sym) (getter_symbol (name_text n)).

(** A getter can publish a new retained set. Its contract does not
    exclude the IR bases of objects in the caller's [[frame]]. *)
Definition fam_get md x := match action x with
  | Instruction ord eb off (EPlain _ (PAbi [AOrigin; AGetter kind d])) =>
      let check := fun n => SelectAllocForm.result_ok x d && match nth_error (fn_blocks (fn x)) ord with
        | Some b => copy_at b eb off d n
        | None => false end in
      match kind with
      | GetLocal n => (getter_family md x || fam_function_get md x) && check n
      | GetExternal n => imported_ok md n && check n
      | GetWeak _ => false end
  | _ => false end && match local_objects (fn x) with [] => true | _ => false end.

Lemma getter_shape md x : fam_get md x = true -> exists ord eb off idx n d remote,
  action x = Instruction ord eb off (EPlain idx (PAbi [AOrigin; AGetter (get_kind remote n) d])) /\
  (if remote then imported_ok md n = true else getter_ok md n = true \/ function_ok md n = true) /\
  SelectAllocForm.result_ok x d = true /\
  forall b, nth_error (fn_blocks (fn x)) ord = Some b -> copy_at b eb off d n = true.
Proof.
  unfold fam_get,getter_family,fam_function_get. cbv zeta. intro T. apply andb_true_iff in T as [T _].
  repeat match type of T with (match ?v with _ => _ end) = _ => destruct v; try discriminate end.
  all: rewrite !andb_true_iff in T; destruct T as [H [Dest Source]]; do 6 eexists.
  - exists false. split; [reflexivity|]. split; [now apply orb_true_iff|]. split; [exact Dest|]. intros b At. now rewrite At in Source.
  - exists true. split; [reflexivity|]. split; [exact H|]. split; [exact Dest|]. intros b At. now rewrite At in Source.
Qed.

(** The call returns inside the copy. A local getter lies outside the
    function body. An imported getter has no label in this file. *)
Lemma getter_window os md x ord eb off idx n d dest remote :
  force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  action x = Instruction ord eb off (EPlain idx (PAbi [AOrigin; AGetter (get_kind remote n) d])) ->
  (if remote then imported_ok md n = true else getter_ok md n = true \/ function_ok md n = true) -> let rc := context x in
  SelectAllocForm.address_ok rc d dest = true -> temp_is_w rc d = false -> slot (rc_cx rc) (KLower (KTmp d)) = Some dest ->
  SelectPollFrame.check (allocated_placement (fn x) (lowered x) rc) rc = true ->
  emitted x = rgetter_call rc (get_operand remote n) d /\
  List.length (emitted x) = 6%nat /\ resumes os md x = [].
Proof.
  intros Built Labels Act Test rc Reg Wide Slot Check.
  assert (Call : plan_call os md (ins0 "call" [get_operand remote n]) = false).
  { destruct remote.
    { unfold plan_call. change (local_call _ _) with (label_pc (output_lines os) (getter_symbol (name_text n))).
      now rewrite (proj2 (imported_copy _ _ _ Built Test)). }
  assert (Target : exists dst, label_pc (output_lines os) (getter_symbol (name_text n)) = Some dst /\ cuts os md dst = false).
  { destruct Test as [Data|Function].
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
  unfold plan_call. change (local_call _ _) with (label_pc (output_lines os) (getter_symbol (name_text n))).
  now rewrite Label. }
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
