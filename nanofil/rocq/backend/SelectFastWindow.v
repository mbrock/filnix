(** The return address of a fast call points at the exception test.
    A jump after the result moves skips the generic adapter, including
    any calls the adapter contains. *)

From Stdlib Require Import String List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Semantics.
From Backend Require Import Asm Text Plan Layout EmitInst Emit Fuse Regs Amd64ProcedureLoop Amd64Labels
  Amd64StaticUsesLines Amd64Survives Amd64AuditCompiler Amd64Compiled Amd64LoopGuard Located SelectLayout
  SelectDriver SelectWindows SelectAccessSource SelectDirect SelectRoutes SelectFastGuard SelectFastSetup
  SelectFastForm SelectFastCall.
From Backend Require SelectResult.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition prefix rc b idx p sig := guard_lines rc p ++ compare_lines sig (local_label (rc_cx rc) b (decimal idx) "generic").
Definition invoke rc b idx p sig args := prefix rc b idx p sig ++ rfast_call rc Registers (Abi.fast_args args) None.
Definition single_resume lines result := match rev lines with
  | Ins "call" (Some "q") [OInd (OMem (LInt off) "rsi")] :: earlier =>
      Z.eqb off function_object_fast_entry && forallb (uninterrupted (fun _ => false)) (earlier ++ result)
  | _ => false end.

Lemma resume_points os md x lines result extra :
  let resume := start os x + length lines in
  emitted x = lines ++ result ++ extra -> single_resume lines result = true ->
  In resume (resumes os md x) /\ forall j, In j (resumes os md x) -> j = resume \/ resume + length result < j.
Proof.
  intros resume Code One.
  assert (Parts : exists earlier, lines = rev earlier ++ [indirect_line] /\
    forallb (uninterrupted (fun _ => false)) (earlier ++ result) = true).
  { unfold single_resume in One. destruct (rev lines) as [|line earlier] eqn:Rev; [discriminate|].
    repeat match type of One with match ?v with _ => _ end = true => destruct v; try discriminate end.
    apply andb_true_iff in One as [Eq Free]. apply Z.eqb_eq in Eq. subst.
    exists earlier. split; [rewrite <- (rev_involutive lines),Rev; reflexivity|exact Free]. }
  destruct Parts as (earlier & Eq & Free). rewrite forallb_app,andb_true_iff in Free.
  assert (Skip : forall ls, forallb (uninterrupted (fun _ => false)) ls = true -> forall pc tail,
    numbered (fun i line => if plan_call os md line then [S i] else []) pc (ls ++ tail) =
    numbered (fun i line => if plan_call os md line then [S i] else []) (pc + length ls) tail).
  { intros ls. induction ls as [|h ls IH]; intros Ok pc tail; [now rewrite Nat.add_0_r|].
    apply andb_true_iff in Ok as [H T]. cbn [numbered app length].
    rewrite (uninterrupted_line _ md _ (uninterrupted_outside os (fun _ => false) h ltac:(intros; discriminate) H)),Nat.add_succ_r. now apply IH. }
  unfold resumes. rewrite Code,Eq,<- app_assoc,Skip.
  2: { apply forallb_forall. intros h InH. rewrite <- in_rev in InH. exact (proj1 (forallb_forall _ _) (proj1 Free) h InH). }
  assert (Call : plan_call os md indirect_line = true) by reflexivity.
  cbn [numbered app]. rewrite Call,Skip by exact (proj2 Free).
  replace resume with (S (start os x + length (rev earlier))) by (unfold resume; rewrite Eq,length_app; cbn [length]; lia).
  split; [now left|]. intros j [<-|More]; [now left|]. right.
  apply numbered_in in More as (i & line & _ & Here). destruct (plan_call _ _ _) in Here; [|contradiction].
  destruct Here as [<-|[]]. lia.
Qed.

Lemma emitted_fast x ord eb off idx ch p sig args size cells need results :
  let rc := context x in let b := eb_label eb in let done := local_label (rc_cx rc) b (decimal idx) "done" in
  action x = Instruction ord eb off (EPlain idx (PAbi [AOrigin; AReserveResult Registers;
    ADispatch (Tmp p) sig Registers (Abi.fast_args args) ch size cells need results; AReleaseResult Registers])) ->
  Z.eqb sig Abi.never_signature = false ->
  exists middle, emitted x = invoke rc b idx p sig args ++ rfast_result rc Registers ch ++
    ins0 "jmp" [sym done] :: middle ++ [label done].
Proof.
  intros rc b done Act Fast. unfold emitted. rewrite Act. unfold invoke,prefix,guard_lines,compare_lines,signature_test.
  cbn [reinst_lines rpinst_lines flat_map raction_lines app]. rewrite app_nil_r. unfold rindirect_call.
  rewrite Fast.
  rewrite <- !app_assoc. eexists. rewrite <- app_assoc, <- app_assoc, <- app_assoc, <- app_assoc.
  do 6 f_equal. rewrite !app_assoc. reflexivity.
Qed.

Lemma trailing_label os md x pc pre name : force_pieces (module_code_allocated md) = Some os ->
  In x (items md) -> item_start os md pc -> emitted x = pre ++ [label name] -> ~ In pc (resumes os md x).
Proof.
  intros Built X [y [Y ->]] Code Resume. pose proof (resume_bound os md _ _ Resume) as Range.
  assert (Last : start os y = finish os x).
  { destruct (file_apart os md x y Built X Y) as [->|[Apart|Apart]]; unfold finish in *; lia. }
  unfold finish in Last. rewrite Code,length_app in Last. cbn [length] in Last.
  replace (start os y) with (S (start os x + length pre)) in Resume by lia.
  eapply (no_resume os md x (length pre)); [rewrite Code,nth_error_app2,Nat.sub_diag by lia; reflexivity|reflexivity|exact Resume].
Qed.

Lemma jump_label code pc lines result name middle :
  let extra := ins0 "jmp" [sym name] :: middle ++ [label name] in
  unique_labels code = true -> placed_at code pc (lines ++ result ++ extra) ->
  label_pc code name = Some (pc + length lines + length result + length extra).
Proof.
  intros extra Unique Here. destruct (placed_split _ _ _ _ Here) as [_ Rest]. destruct (placed_split _ _ _ _ Rest) as [_ Tail].
  unfold extra in *. cbn [length]. rewrite length_app. cbn [length].
  replace (pc + length lines + length result + S (length middle + 1)) with
    (S (pc + length lines + length result + S (length middle))) by lia.
  apply local_target; [exact Unique|]. apply Tail. cbn [nth_error]. now rewrite nth_error_app2,Nat.sub_diag by lia.
Qed.

(** The emitter combines the check and the raw call. The source
    count lets us recover both instructions after any locations. *)
Lemma fast_source pl b eb pre g post off op q p res args rest :
  aligned pl b eb (pre ++ g :: post) -> flat_map chosen pre = firstn off (eb_insts eb) ->
  chosen g = [op] -> source_count op = 2 -> real_head rest ->
  call_suffix b eb off = Let q F CheckFunction [Tmp p] :: RawCall res (Tmp q) args :: rest ->
  exists lead, source g = lead ++ [Let q F CheckFunction [Tmp p]; RawCall res (Tmp q) args] /\
    prepared_insts lead = [] /\ rest = flat_map source post ++ residual b (pre ++ g :: post).
Proof.
  intros (_ & _ & Body & _ & _ & _ & Groups) Prefix Pick Count Real Tail.
  apply Forall_app in Groups as [Earlier Groups]. pose proof (Forall_inv Groups) as Cover.
  unfold interval in Cover. rewrite Pick in Cover. inversion Cover as [|xs y other ys C More Eq]; subst.
  inversion More; subst. rewrite app_nil_r in Eq.
  destruct (split_locations (source g)) as (lead & xs' & Src & Skip & Head).
  rewrite Src in Eq. unfold prepared_insts in Eq,Skip. rewrite flat_map_app,Skip in Eq.
  pose proof (selected_length _ _ C) as Size. rewrite Count,Eq in Size.
  unfold call_suffix in Tail. rewrite <- Prefix,(preceding_length _ Earlier),Body,flat_map_app,<- app_assoc,seek_app in Tail.
  cbn [flat_map] in Tail. rewrite Src, <- !app_assoc in Tail.
  assert (Zero : length (filter unlocated lead) = 0) by (rewrite source_length; unfold prepared_insts; now rewrite Skip).
  rewrite <- Zero,seek_app in Tail. destruct xs' as [|i trail]; [discriminate|].
  assert (First : seek 0 (i :: trail ++ flat_map source post ++ residual b (pre ++ g :: post)) =
    i :: trail ++ flat_map source post ++ residual b (pre ++ g :: post)) by (destruct i; try contradiction; reflexivity).
  cbn [app] in Tail. rewrite First in Tail. injection Tail as -> Tail. destruct trail as [|a trail]; [discriminate|].
  injection Tail as -> Tail. change (S (S (length (prepared_insts trail))) = 2) in Size.
  rewrite <- Tail in Real. apply no_prefix in Real; [subst trail|apply length_zero_iff_nil; lia].
  exists lead. split; [exact Src|]. split; [exact Skip|now symmetry].
Qed.
