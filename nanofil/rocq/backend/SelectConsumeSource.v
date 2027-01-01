(** A variadic read needs a pointer, but the validator lets a literal
    stand for a pointer. We recover the argument before applying the
    cursor rule, which already assumes that the argument is a temporary. *)
From Stdlib Require Import List Bool ZArith.
From Nanofil Require Import Term Maps Syntax Semantics Validate Dominance.
From Backend Require Import Plan Fuse Abi Layout Regs Amd64Survives LocatedAllocation
  Amd64Lowering Amd64StaticUsesLines SelectDriver SelectLayout SelectWindows SelectCursorItems.
From Backend Require LocatedBindings SelectCursorForm SelectOrigin SelectGetterConverse SelectInvoke
  SelectFamilies SelectObligations.
Import ListNotations.
Local Open Scope Z_scope.

Definition width k := match k with W | Single => 4 | Extended => 16 | _ => 8 end.

Lemma chunk xs idx k v sz d : selected_chunk xs (consume idx k v sz d) ->
  xs = [Let d k VaArg [v]] /\ sz = width k.
Proof.
  intro C. inversion C as [ys j pi Plan|a b reads j p q e A B Flight]; subst.
  - destruct Plan as (fi & sy & payload & reads & F & L).
    unfold lower_inst in L. repeat match type of L with
    | (match ?u with _ => _ end) = _ => destruct u
    end; try discriminate.
    all: try match type of L with context [small_copy ?s ?n ?r ?args] =>
      destruct (small_copy s n r args) as [filter|]; [destruct filter|]; discriminate end.
    all: inversion L; subst; split; [now apply SelectCursorForm.plain|reflexivity].
  - unfold try_fuse_flight in Flight. repeat match type of Flight with
    | (match ?u with _ => _ end) = _ => destruct u
    end; discriminate.
Qed.

Lemma origin sy f pl eb idx k v sz d : lower_function sy f = Some pl ->
  In eb (allocated_blocks pl) -> In (consume idx k v sz d) (eb_insts eb) ->
  sz = width k /\ exists b, In b (fn_blocks f) /\ In (Let d k VaArg [v]) (b_insts b).
Proof.
  intros L B I. destruct (SelectOrigin.block_source _ _ _ _ L B)
    as (b & gs & Member & _ & _ & Src & Code & _ & _ & Groups).
  rewrite Code in I. pose proof (intervals_cover gs Groups) as Cover.
  assert (Here : sz = width k /\ In (Let d k VaArg [v]) (prepared_insts (flat_map source gs))).
  { clear -Cover I. induction Cover as [|xs y rest ys Pick More IH]; [contradiction|].
    destruct I as [->|H].
    - destruct (chunk _ _ _ _ _ _ Pick) as [-> Size]. split; [exact Size|now left].
    - destruct (IH H) as [Size Found]. split; [exact Size|apply in_or_app; now right]. }
  destruct Here as [Size Here]. split; [exact Size|].
  apply in_flat_map in Here as (raw & MemberRaw & Prepared).
  exists b. split; [exact Member|]. rewrite Src. apply in_or_app. left.
  assert (Eq : prepared_check raw = Let d k VaArg [v])
    by (destruct raw; try contradiction; destruct Prepared as [E|[]]; exact E).
  unfold prepared_check in Eq. repeat match type of Eq with
  | (match ?u with _ => _ end) = _ => destruct u
  end; discriminate || now rewrite <- Eq.
Qed.

(** Validation excludes global names here. For a temporary it supplies
    the pointer class, and the allocator keeps the value for the call.
    Neither step gives a literal a temporary home. *)
Theorem argument md x eb idx k v sz d : valid md = Some true -> In (IFunc (fn x)) md ->
  lower_function (module_symbols md) (fn x) = Some (lowered x) ->
  In eb (allocated_blocks (lowered x)) -> In (consume idx k v sz d) (eb_insts eb) ->
  sz = width k /\ ((exists z, v = Const z) \/
    exists q, v = Tmp q /\ In (q,P) (function_temps (fn x)) /\
      In q (materialized (fn x) (allocated_blocks (lowered x)))).
Proof.
  intros V M L B I. destruct (origin _ _ _ _ _ _ _ _ _ L B I) as (Size & b & Here & Src).
  destruct (LocatedBindings.let_checks md (fn x) d k VaArg [v] [P]
    (validated_inst _ _ _ _ V M Here Src) eq_refl) as [_ [[_ [Bad _]]|Use]]; [discriminate|].
  cbn [combine forallb fst snd] in Use. rewrite andb_true_r in Use.
  split; [exact Size|]. destruct v as [q|z|g]; [|left; now exists z|discriminate].
  assert (Def : In (q,P) (function_temps (fn x))).
  { unfold valid_use in Use. destruct (lookup _ _) as [h|] eqn:E; [|discriminate].
    destruct (lookup_some_in _ _ _ _ E) as (a & Eq & D). apply name_eqb_true in Eq. subst a.
    apply LocatedBindings.inventory_in. destruct h; discriminate || exact D. }
  right. exists q. split; [reflexivity|]. split; [exact Def|].
  exact (proj2 (consumed md x L eb idx k q sz d B I Def)).
Qed.

(** We can ask all three questions about the IR before the allocator
    chooses any homes. A function without a variadic read need not
    meet the restriction on local objects. *)
Definition ready f := forall b d k v, In b (fn_blocks f) -> In (Let d k VaArg [v]) (b_insts b) ->
  (forall z, v <> Const z) /\ k <> Single /\ SelectInvoke.no_local_objects f = true.

Lemma sufficient md borrowed enabled i f pl rc n eb pos idx k v sz d :
  valid md = Some true -> In (IFunc f) md -> lower_function (module_symbols md) f = Some pl ->
  allocated_context (module_symbols md) f pl = Some rc ->
  SelectFamilies.family_with borrowed enabled md (Item i f pl rc Entry) = true ->
  In eb (allocated_blocks pl) -> In (consume idx k v sz d) (eb_insts eb) -> ready f ->
  SelectFamilies.family_with borrowed enabled md (Item i f pl rc (Instruction n eb pos (consume idx k v sz d))) = true.
Proof.
  intros V M L C EntryOK B I Ready. apply (family md borrowed enabled i f pl rc n eb pos idx k v sz d V M L C EntryOK B I).
  destruct (origin _ _ _ _ _ _ _ _ _ L B I) as (_ & b & Here & Src).
  destruct (Ready _ _ _ _ Here Src) as [NotLiteral Rest]. split; [|exact Rest].
  destruct (argument md (Item i f pl rc Entry) _ _ _ _ _ _ V M L B I) as [_ [[z E]|(q & E & _)]];
    [now destruct (NotLiteral z E)|now exists q].
Qed.

(** A variadic read cannot be the access that follows a bounds check.
    The compiler therefore gives it a separate group of ABI actions. *)
Local Lemma planned_read d k v xs p : planned xs p -> In (Let d k VaArg [v]) xs ->
  exists acts, p = PAbi acts /\ acts = [AOrigin; AConsumeVa k v (width k) d].
Proof.
  intros (fi & sy & payload & reads & Fusion & Low).
  destruct Fusion as [single pr i rest fi take Step]. intros [Eq|Next].
  - subst i. destruct k; try discriminate; injection Step as <- <-; try discriminate; injection Low as <-; eexists; now split.
  - destruct take; [|contradiction]. destruct rest as [|j rest]; [contradiction|].
    destruct Next as [Eq|[]]. subst j. unfold fused_step in Step.
    match type of Step with (match ?u with _ => _ end) = _ => destruct u as [[[q off] a]|] end.
    + destruct (_ && _)%bool in Step; [|discriminate]. destruct (proven_access _ _ _ _) in Step; discriminate.
    + unfold fused_inst in Step. destruct k; repeat match type of Step with
      | (match proven_access ?st ?j ?q ?p with _ => _ end) = _ =>
          destruct (proven_access st j q p) eqn:Access
      | (match ?u with _ => _ end) = _ => destruct u
      end; discriminate.
Qed.

(** In the other direction, each source read reaches the checker in
    the same block. A successful check settles the three questions
    even if the caller discards the value it read. *)
Theorem necessary md borrowed enabled i f pl rc :
  valid md = Some true -> In (IFunc f) md -> lower_function (module_symbols md) f = Some pl ->
  allocated_context (module_symbols md) f pl = Some rc ->
  forallb (SelectFamilies.family_with borrowed enabled md) (function_items i f pl rc) = true -> ready f.
Proof.
  intros V M L C All b d k v B Read. apply In_nth_error in B as [j At].
  destruct (block_groups _ _ _ _ (lower_aligned _ _ _ L) At) as (eb & gs & Block & Al).
  assert (Prep : In (Let d k VaArg [v]) (prepared_insts (b_insts b))).
  { apply in_flat_map. exists (Let d k VaArg [v]). split; [exact Read|destruct k; now left]. }
  destruct (SelectGetterConverse.abi_block _ (fun acts => acts = [AOrigin; AConsumeVa k v (width k) d])
    (planned_read d k v) _ _ _ _ Al Prep) as (idx & acts & -> & Here).
  destruct (In_nth_error _ _ Here) as [pos Op]. rewrite forallb_forall in All.
  pose proof (All _ (or_introl eq_refl)) as EntryOK.
  assert (Pass : SelectFamilies.family_with borrowed enabled md
    (Item i f pl rc (Instruction j eb pos (consume idx k v (width k) d))) = true).
  { apply All, SelectObligations.actions. eexists. split; [reflexivity|]. right. right.
    exists j,eb. split; [exact Block|]. right. left. eexists; eexists. split; [exact Op|reflexivity]. }
  apply (family md borrowed enabled i f pl rc j eb pos idx k v (width k) d V M L C EntryOK
    (nth_error_In _ _ Block) Here) in Pass. destruct Pass as [[q ->] R]. split; [discriminate|exact R].
Qed.
