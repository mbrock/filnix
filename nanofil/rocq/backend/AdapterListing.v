(** A variadic adapter enters the function before its argument moves.
    The first block starts after those moves and the prologue. We
    recover both positions from the emitted file, including the case
    where the private shim moves words from the stack. *)
From Stdlib Require Import String List Bool ZArith Lia.
From Nanofil Require Import Term Syntax Validate.
From Backend Require Import Asm Plan Layout Regs EmitObject Amd64File Amd64ProcedureLoop
  Amd64Labels Amd64Compiled Amd64AuditCompiler Amd64Survives Amd64StaticUsesLines Amd64EmitListing
  SelectDriver SelectLayout SelectWindows SelectReport SelectEntryLabels SelectCallee SelectFamilies.
From Backend Require Joint ResultRow Amd64WordFile SelectPollStep SelectVariadicSave SelectVariadicRoute
  SelectNamedTarget SelectInvoke SelectBodyEntry ImageFold LocatedAllocation Amd64AllocatedClasses.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Lemma body md os x : valid md = Some true -> force_pieces (module_code_allocated md) = Some os ->
  unique_labels (output_lines os) = true -> In x (items md) -> action x = Entry ->
  let f := fn x in let pl := lowered x in let rc := context x in
  let dest := impl_symbol (pl_sig pl) (name_text (fn_name f)) in
  let next := start os x + length (shim f pl rc) + length (rentry_lines rc (entry_plan f pl)) + 1 in
  label_pc (output_lines os) dest = Some (start os x) /\ start os x < length (output_lines os) /\
  entry_label (output_lines os) dest = true /\
  existsb (fun y => Nat.eqb next (start os y)) (items md) = true.
Proof.
  destruct x as [i f pl rc act]. cbn [action fn lowered context]. intros V Built U M ->.
  destruct (item_facts _ _ M) as (At & Plain & L & C & _). cbn [index fn lowered context] in At,Plain,L,C.
  destruct (emitted_listing _ _ _ _ Built At Plain) as (p & r & P & R & File).
  rewrite L in P. injection P as <-. rewrite C in R. injection R as <-.
  pose proof (SelectPollStep.context_name _ _ _ _ L C) as Name. rewrite <- Name.
  split; [exact (public_target _ _ _ _ _ File U)|].
  assert (Pos : length (head os i f pl rc) = start os (Item i f pl rc Entry) +
    length (shim f pl rc) + length (rentry_lines rc (entry_plan f pl))).
  { unfold head. change (allocated_head f pl rc) with
      (symbol_lines (entry_plan f pl) (rc_cx rc) ++ shim f pl rc ++ rentry_lines rc (entry_plan f pl)).
    cbn [start index fn lowered context action]. rewrite !length_app. lia. }
  split.
  - destruct File as [tail Eq]. rewrite Eq,!length_app,Pos.
    assert (0 < length (rentry_lines rc (entry_plan f pl))) by apply Nat.lt_0_succ. lia.
  - split.
    + pose proof (implementation_entry _ _ _ _ _ File) as E. unfold entry_plan,share_param_lowers in E.
      destruct (shared_flights f); exact E.
    + pose proof (ResultRow.valid_member _ _ V (nth_error_In _ _ At)) as Good.
      unfold valid_func in Good. destruct (fn_blocks f) as [|b bs] eqn:B; [discriminate|].
      destruct (proj1 (first_site _ _ _ _ _ _ _ _ M File B)) as (_ & y & Y & Eq).
      apply existsb_exists. exists y. split; [exact Y|]. apply Nat.eqb_eq. rewrite <- Eq,Pos. lia.
Qed.

(** The adapter follows every block of the same function. Its entire
    instruction sequence therefore lies outside the driver's cuts,
    even when other functions precede or follow this one. *)
Lemma adapter md os x need ws res : force_pieces (module_code_allocated md) = Some os ->
  unique_labels (output_lines os) = true -> In x (items md) -> action x = Entry ->
  Abi.public_object (fn x) = Some (GenericOnly need ws res) ->
  let key := impl_symbol 0 (name_text (fn_name (fn x))) in
  let rows := tl (tl (tl (variadic_adapter key (key ++ ".body") need ws res))) in
  exists dst, label_pc (output_lines os) key = Some dst /\ start os x < dst /\
    firstn (length rows) (skipn dst (output_lines os)) = rows /\
    forall j, dst <= j < dst + length rows -> cuts os md j = false.
Proof.
  intros Built U M Act Obj key rows.
  destruct (item_facts _ _ M) as (_ & _ & L & C & _).
  pose proof (proj2 (Amd64WordFile.lowered_public _ _ _ L)) as Public. rewrite Obj in Public. injection Public as Public.
  set (prefix := head os (index x) (fn x) (lowered x) (context x) ++
    reblocks_lines_acc (context x) (allocated_blocks (lowered x)) []).
  set (suffix := allocated_tail (fn x) (lowered x) (context x)).
  destruct (proj1 (tail_listing os md x Built M)) as [post File].
  change (output_lines os = prefix ++ suffix ++ post) in File.
  assert (Split : exists pre rest, suffix = pre ++ label key :: rows ++ rest).
  { unfold suffix,allocated_tail,function_object_lines. cbn zeta.
    rewrite (SelectPollStep.context_name _ _ _ _ L C),<- Public. unfold variadic_object. cbn zeta. fold key.
    assert (Shape : variadic_adapter key (key ++ ".body") need ws res =
      Dir (DSection SText) :: Dir (DType (LSym key) (LSym "function")) :: label key :: rows).
    { unfold rows,variadic_adapter. now destruct (typed_locations _ _) as [[ls ns] nx]. }
    rewrite Shape. repeat rewrite app_assoc.
    match goal with |- context [?a ++ (Dir (DSection SText) :: ?ty :: label key :: rows)] =>
      exists (a ++ [Dir (DSection SText);ty]) end.
    eexists. repeat first [rewrite <- app_assoc | progress cbn [app]]. reflexivity. }
  destruct Split as (pre & rest & Split). rewrite Split,<- !app_assoc,(app_assoc prefix pre) in File.
  exists (S (length (prefix ++ pre))). split; [exact (label_pc_at _ _ _ _ U File)|]. split.
  - unfold prefix,head,allocated_head,start. rewrite Act. rewrite !length_app. lia.
  - split.
    + rewrite File,skipn_app,skipn_all2 by lia. rewrite Nat.sub_succ_l by lia. rewrite Nat.sub_diag.
      cbn [skipn app]. rewrite <- app_assoc,firstn_app,firstn_all,Nat.sub_diag,firstn_O,app_nil_r. reflexivity.
    + intros j Range. apply (tail_interior os md x Built M).
      change (length prefix < j < length prefix + length suffix). rewrite Split,length_app.
      rewrite length_app in Range. cbn [length]. rewrite length_app. lia.
Qed.

(** Validation reserves the name of the hidden [[snapshot]]. Adding
    that parameter to the body preserves uniqueness, so two parameters
    with the same name cannot disagree about whether they are pointers. *)
Lemma separate md f : valid md = Some true -> In (IFunc f) md -> SelectNamedTarget.separate f = true.
Proof.
  intros V F. unfold SelectNamedTarget.separate. rewrite andb_true_iff,!forallb_forall. split.
  - intros [k n] I. apply negb_true_iff. cbn [snd].
    destruct (name_eqb Semantics.va_snapshot n) eqn:E; [|reflexivity].
    apply term_eqb_eq in E. subst n.
    assert (Def : In (Semantics.va_snapshot,k) (temp_defs f)).
    { unfold temp_defs. apply in_or_app. left. apply in_map_iff. now exists (k,Semantics.va_snapshot). }
    discriminate (Amd64AllocatedClasses.validated_name _ _ _ _ V F Def).
  - pose proof (LocatedAllocation.valid_function_temps _ _ V F) as Names.
    unfold LocatedAllocation.function_temps in Names. rewrite map_app,map_map in Names.
    apply NoDup_app_remove_r in Names. change (NoDup (map snd (Abi.body_params f))) in Names.
    intros [k n] I. apply forallb_forall. intros [j m] J. cbn [fst snd].
    destruct (name_eqb n m) eqn:E; [|reflexivity]. apply term_eqb_eq in E. subst m.
    assert (Same : k = j).
    { clear -Names I J. induction (Abi.body_params f) as [|[h t] ps IH]; [contradiction|].
      inversion Names as [|? ? Fresh Rest]. destruct I as [A|I], J as [B|J].
      - congruence.
      - exfalso. apply Fresh. apply in_map_iff. exists (j,n). split; [cbn [snd]; congruence|exact J].
      - exfalso. apply Fresh. apply in_map_iff. exists (k,n). split; [cbn [snd]; congruence|exact I].
      - now apply IH. }
    subst j. now destruct k.
Qed.

(** Selection checks the variadic prologue. Only the restriction on
    local objects remains in the listing check. *)
Theorem selected md os x borrowed enabled :
  valid md = Some true -> force_pieces (module_code_allocated md) = Some os ->
  unique_labels (output_lines os) = true -> In x (items md) -> action x = Entry ->
  variadic_func (fn x) = true -> family_with borrowed enabled md x = true ->
  Joint.adapter_listing md (output_lines os) os x = SelectInvoke.no_local_objects (fn x).
Proof.
  intros V Built U M Act Var Family.
  assert (Body : SelectBodyEntry.body_ok (fn x) (lowered x) (context x) = true).
  { destruct x as [i f pl rc a]. cbn [action] in Act. subst a.
    destruct (entry_forms _ _ _ _ _ _ _ _ Family (or_introl eq_refl)) as [Fixed|Ok]; [|exact Ok].
    destruct (entry_spec _ _ _ Fixed) as (b & bs & im & _ & _ & _ & _ & _ & Bad & _).
    cbn [fn] in Var. congruence. }
  destruct (item_facts _ _ M) as (At & _ & L & _).
  destruct (Amd64WordFile.lowered_public _ _ _ L) as [_ Obj].
  destruct (pl_object _) as [tag need ws res|need ws res].
  { unfold Abi.public_object in Obj. destruct (Abi.adapter_return _); [|discriminate]. now rewrite Var in Obj. }
  destruct (body _ _ _ V Built U M Act) as (Dest & Bound & EntryPoint & Next).
  destruct (adapter _ _ _ _ _ _ Built U M Act Obj) as (dst & Key & After & Rows & Open).
  set (key := impl_symbol 0 (name_text (fn_name (fn x)))) in *.
  set (p := dst + length (SelectVariadicSave.check (key ++ ".short") need) + 1).
  assert (Apart : Nat.leb (S (start os x)) p = true) by (apply Nat.leb_le; unfold p; lia).
  assert (Free : forallb (fun q => negb (cuts os md q))
      (seq p (length (SelectVariadicRoute.rest key need ws res))) = true).
  { apply forallb_forall. intros j J. apply in_seq in J. apply negb_true_iff,Open.
    rewrite (proj1 (SelectVariadicRoute.split_adapter _ _ _ _)),length_app. cbn [length]. unfold p in J. lia. }
  unfold Joint.adapter_listing. cbv zeta. fold key. rewrite Obj,Key,Dest,Body,Nat.eqb_refl,
    (proj2 (Nat.ltb_lt _ _) Bound),EntryPoint,Next,Rows. fold p. rewrite Apart,Free.
  rewrite (separate _ _ V (nth_error_In _ _ At)).
  destruct (list_eq_dec _ _ _); [now rewrite !andb_true_r|contradiction].
Qed.
