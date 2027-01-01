(** A successful selection check must account for every copy of a
    global address. We follow the IR name through the compiler so that
    two names with the same assembly spelling cannot stand in for one
    another. *)
From Stdlib Require Import List Bool ZArith.
From Nanofil Require Import Term Syntax Validate.
From Backend Require Import Plan Fuse Abi Regs Amd64Compiled Amd64AuditCompiler
  LocatedBranch SelectLayout SelectDriver SelectWindows SelectGetterItems.
From Backend Require Encode SelectGetterSymbols SelectGetterSource SelectObligations
  SelectFamilies SelectGetterForm.
Import ListNotations.
Local Open Scope list_scope.

(** Fusion can consume the next instruction only when it is an access
    or an indirect call. The ABI therefore sees the original copy. *)
Local Lemma planned_copy xs p d n : planned xs p -> In (Let d P Copy [Global n]) xs ->
  exists acts, p = PAbi acts /\ exists k, acts = [AOrigin; AGetter k d] /\ global k = n.
Proof.
  intros (fi & sy & payload & reads & Fusion & Low).
  destruct Fusion as [single pr i rest fi take Step]. intros [Eq|Next].
  - subst i. injection Step as <- <-. injection Low as <-. eexists. split; [reflexivity|].
    exists (getter_target sy n). split; [reflexivity|].
    unfold getter_target; destruct (_ && _)%bool, (Maps.nm_mem n (sy_weak sy)); reflexivity.
  - destruct take; [|contradiction]. destruct rest as [|j rest]; [contradiction|].
    destruct Next as [Eq|[]]. subst j. unfold fused_step in Step.
    match type of Step with (match ?v with _ => _ end) = _ => destruct v as [[[q off] a]|] end.
    + destruct (_ && _)%bool in Step; [|discriminate]. destruct (proven_access _ _ _ _) in Step; discriminate.
    + unfold fused_inst in Step. repeat match type of Step with
      | (match proven_access ?st ?j ?q ?p with _ => _ end) = _ =>
          destruct (proven_access st j q p) eqn:Access
      | (match ?v with _ => _ end) = _ => destruct v
      end; discriminate.
Qed.

(** Both a global copy and a variadic read produce ABI actions.
    Once we know which actions an instruction produces, neither
    flight fusion nor a branch can hide them from the checker. *)
Section Actions.
Variable src : inst.
Variable accepts : list Plan.action -> Prop.
Hypothesis emits : forall xs p, planned xs p -> In src xs ->
  exists acts, p = PAbi acts /\ accepts acts.

Local Lemma selected xs es : covers selected_chunk xs es -> In src xs ->
  exists idx acts, accepts acts /\ In (EPlain idx (PAbi acts)) es.
Proof.
  intro C. induction C as [|ys e rest tail Pick More IH]; [contradiction|].
  rewrite in_app_iff. intros [Here|Later].
  - destruct Pick as [ys idx p Plan|a b reads idx p q e A B Flight].
    + destruct (emits _ _ Plan Here) as (acts & -> & Ok). exists idx,acts. split; [exact Ok|now left].
    + apply in_app_iff in Here as [First|Second].
      * destruct (emits _ _ A First) as (acts & -> & _). discriminate.
      * destruct (emits _ _ B Second) as (acts & -> & _). unfold try_fuse_flight in Flight.
        repeat match type of Flight with (match ?v with _ => _ end) = _ => destruct v end; discriminate.
  - destruct (IH Later) as (idx & k & Eq & Member). exists idx,k. split; [exact Eq|now right].
Qed.

(** The branch can take a comparison and its input from the end of
    the block. It leaves every ABI action in the instruction list. *)
Local Lemma retained full j body ej idx acts : branch_form full j body ej ->
  In (EPlain idx (PAbi acts)) full -> In (EPlain idx (PAbi acts)) body.
Proof. destruct 1; cbn [In]; intuition discriminate. Qed.

Lemma abi_block pl b eb gs : aligned pl b eb gs -> In src (prepared_insts (b_insts b)) ->
  exists idx acts, accepts acts /\ In (EPlain idx (PAbi acts)) (eb_insts eb).
Proof.
  intros (_ & _ & Src & Code & _ & End & Groups) Prep.
  rewrite Src in Prep. unfold prepared_insts in Prep. rewrite flat_map_app in Prep.
  apply in_app_iff in Prep as [Body|Tail].
  - rewrite Code. exact (selected _ _ (intervals_cover _ Groups) Body).
  - unfold ending in End. destruct (eb_jump eb).
    { destruct End as [_ Empty]. unfold prepared_insts in Empty. rewrite Empty in Tail. contradiction. }
    all: destruct End as (hidden & Cover & Branch);
      destruct (selected _ _ Cover Tail) as (idx & k & Eq & Here);
      exists idx,k; split; [exact Eq|]; apply (proj2 (in_rev _ _));
      eapply retained; [exact Branch|]; apply (proj1 (in_rev _ _)),in_or_app; now right.
Qed.
End Actions.

Local Lemma block pl b eb gs d n : aligned pl b eb gs -> In (Let d P Copy [Global n]) (b_insts b) ->
  exists idx k, global k = n /\ In (get idx k d) (eb_insts eb).
Proof.
  intros Al CopyAt. set (src := Let d P Copy [Global n]).
  assert (Prep : In src (prepared_insts (b_insts b))) by (apply in_flat_map; exists src; split; [exact CopyAt|now left]).
  destruct (abi_block src (fun acts => exists k, acts = [AOrigin; AGetter k d] /\ global k = n)
    (fun xs p => planned_copy xs p d n) _ _ _ _ Al Prep) as (idx & acts & (k & -> & Eq) & Here).
  now exists idx,k.
Qed.

Local Lemma only_getter borrowed enabled md x j eb pos idx k d :
  action x = Instruction j eb pos (get idx k d) ->
  SelectFamilies.family_with borrowed enabled md x = true -> SelectGetterForm.fam_get md x = true.
Proof.
  destruct x as [i f pl rc a]. cbn [action]. intro Eq. subst a.
  pose (x := Item i f pl rc (Instruction j eb pos (get idx k d))).
  destruct j; change (SelectGetterForm.fam_get md x || false || false || false || false || false = true ->
    SelectGetterForm.fam_get md x = true);
    now rewrite !orb_false_r.
Qed.

(** The item belongs to the same function and block as the copy.
    Its getter uses the module's own symbol table and writes the
    original destination. *)
Theorem copy_item md os i f j b d n : force_pieces (module_code_allocated md) = Some os ->
  nth_error md i = Some (IFunc f) -> setjmp_func f = false -> nth_error (fn_blocks f) j = Some b ->
  In (Let d P Copy [Global n]) (b_insts b) ->
  exists pl rc eb pos idx, In (Item i f pl rc (Instruction j eb pos
    (get idx (getter_target (module_symbols md) n) d))) (items md).
Proof.
  intros Built At Plain B CopyAt.
  destruct (SelectObligations.function_at Built i f At) as (pl & rc & code & Low & C & _ & _ & Al & _).
  destruct (block_groups _ _ _ _ Al B) as (eb & gs & Block & Match).
  destruct (block _ _ _ _ _ _ Match CopyAt) as (idx & k & Name & Here).
  rewrite <- Name,(SelectGetterSymbols.decision _ _ _ _ _ _ _ Low (nth_error_In _ _ Block) Here).
  apply In_nth_error in Here as [pos Op]. exists pl,rc,eb,pos,idx.
  apply item_origin. exists i,f,pl,rc. split; [exact At|]. split; [exact Plain|].
  split; [exact Low|]. split; [exact C|]. apply SelectObligations.actions.
  eexists. split; [reflexivity|]. right. right. exists j,eb. split; [exact Block|].
  right. left. exists pos,(get idx k d). now split.
Qed.

(** The source scan skips functions that use setjmp. Every other
    copy contributes an item that only the getter rule can accept. *)
Theorem covered borrowed enabled md os pad obj : valid md = Some true ->
  force_pieces (module_code_allocated md) = Some os -> Encode.encode_lines pad (output_lines os) = inl obj ->
  all_in_family (SelectFamilies.family_with borrowed enabled) md = true -> SelectGetterSource.covered md = true.
Proof.
  intros V Built Enc All. apply forallb_forall. intros it M. destruct it as [f| | |]; try reflexivity.
  cbn beta iota. destruct (setjmp_func f) eqn:Plain; [reflexivity|]. rewrite orb_false_l.
  apply forallb_forall. intros b B. apply forallb_forall. intros op I.
  destruct op as [d k o args| | | | | | | | | |]; try reflexivity.
  destruct k; try reflexivity. destruct o; try reflexivity.
  destruct args as [|[| |n] [|v rest]]; try reflexivity.
  apply In_nth_error in M as [i At]. apply In_nth_error in B as [j Block].
  destruct (copy_item _ _ _ _ _ _ _ _ Built At Plain Block I) as (pl & rc & eb & pos & idx & Member).
  apply (proj1 (SelectGetterSource.site Built Enc V _ _ _ _ _ _ _ Member eq_refl)).
  eapply only_getter; [reflexivity|]. exact (SelectDriver.checked _ _ _ All Member).
Qed.
