(** The compiler can drop an unused limit or span test. It leaves an
    empty action list at that position, which selection rejects. The
    compiler can also replace a guarded check with a full check. For
    those accesses selection consults the original source instructions.
    We follow both tests through fusion, including the instructions
    that the allocator folds into a branch. *)
From Stdlib Require Import List Bool ZArith.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Plan Fuse Abi Regs LocatedAllocation LocatedBranch
  Amd64StaticUsesLines Amd64Survives Amd64EmitAllocation
  SelectLayout SelectDriver SelectAccessSource SelectFamilies.
From Backend Require SelectReads SelectObligations SelectLoadForm SelectStoreForm
  SelectPointerForm SelectCasForm SelectTouch SelectNullLoad SelectForwardForm SelectClearForm.
Import ListNotations.

Definition guard p := match p with PInst (FFused (Check _ _ _ _) _) => true | _ => false end.
Definition inspect e := match e with EPlain _ p => guard p | _ => true end.

(** A rule for an access inspects the original check even when it
    accepts ordinary renewals. Both policies reject guarded renewals
    and checks against a hoisted limit. *)
Lemma accepted md borrowed enabled i f pl rc n b eb k e :
  nth_error (fn_blocks f) n = Some b ->
  family_with borrowed enabled md (Item i f pl rc (Instruction n eb k e)) = true ->
  (forall idx, e <> EPlain idx (PAbi [])) /\
  (inspect e = true -> exists allow, original_at allow b eb k e = true).
Proof.
  intros B Good. split.
  - intros idx ->. destruct n; discriminate Good.
  - intro Inspect. destruct (original_at true b eb k e) eqn:T; [now exists true|].
    destruct (original_at false b eb k e) eqn:F; [now exists false|]. exfalso.
    set (x := Item i f pl rc (Instruction n eb k e)) in *.
    assert (Access : forall allow test, SelectLoadForm.access_family allow test x = false).
    { intros allow test. unfold SelectLoadForm.access_family. cbn [x action fn].
      rewrite B. destruct allow; rewrite ?T,?F; now rewrite andb_false_r. }
    assert (Pointer : SelectPointerForm.fam_pointer_load x = false).
    { unfold SelectPointerForm.fam_pointer_load. cbn [x action fn]. rewrite B,T. now rewrite andb_false_r. }
    assert (Store : forall atomic test, SelectClearForm.pointer_store_form atomic test x = false).
    { clear -B T. intros atomic test. unfold SelectClearForm.pointer_store_form. cbn [x action fn].
      repeat match goal with |- (match ?v with _ => _ end) = _ => destruct v; try reflexivity end.
      all: rewrite B,T; now rewrite andb_false_r. }
    unfold family_with,SelectLoadForm.fam_load,SelectStoreForm.fam_store,SelectCasForm.fam_cas,
      SelectTouch.fam_touch,SelectNullLoad.fam_null_load,SelectForwardForm.fam_forward,
      SelectClearForm.fam_clear,SelectClearForm.fam_variable,SelectClearForm.fam_atomic_store in Good.
    rewrite !Access,Pointer,!Store in Good. unfold x in Good.
    destruct e as [idx [[raw|c ac| |]|]|]; try discriminate Inspect; [destruct c|];
      try discriminate Inspect; destruct n; discriminate Good.
Qed.

(** In a pair only the first instruction can introduce a check or a
    span calculation. The second must be a raw access or a raw call. *)
Lemma second single pr j i rest fi reads :
  fused_step single pr j (prepared_check i :: rest) = Some (fi,true) -> retained_reads reads i.
Proof.
  intro Step. destruct (SelectReads.retains reads i) as [Keep|Bad]; [exact Keep|].
  assert (Raw : forall st q ptr, proven_access st (prepared_check i) q ptr = None).
  { intros st q ptr. unfold retained_reads in Bad.
    repeat match type of Bad with
    | ~ True => now exfalso; apply Bad
    | ~ (match ?v with _ => _ end) => destruct v
    end; reflexivity. }
  assert (Call : forall r v args, prepared_check i <> RawCall r v args).
  { intros r v args E. unfold retained_reads in Bad.
    repeat match type of Bad with
    | ~ True => now exfalso; apply Bad
    | ~ (match ?v with _ => _ end) => destruct v
    end; discriminate. }
  unfold fused_step in Step.
  match type of Step with (match ?found with _ => _ end) = _ => destruct found as [[[q off] p]|] end.
  - destruct (_ && _) in Step; [|discriminate]. destruct (proven_access _ _ _ _) in Step; discriminate.
  - unfold fused_inst in Step. remember (prepared_check i) as raw in *.
    repeat match type of Step with
    | (match proven_access ?s raw ?q ?p with _ => _ end) = _ => rewrite Raw in Step
    | (match raw with _ => _ end) = _ => destruct raw; try discriminate; exfalso; eapply Call; reflexivity
    | (match ?v with _ => _ end) = _ => destruct v
    end; discriminate.
Qed.

Lemma first single pr i rest fi take sy payload reads p :
  fused_step single pr (prepared_check i) rest = Some (fi,take) ->
  lower_inst sy payload reads fi = Some p -> p <> PAbi [] ->
  (guard p = true -> exists allow, source_check allow i = true) -> retained_reads reads i.
Proof.
  intros Step Low Nonempty Checked. unfold retained_reads.
  repeat match goal with
  | |- True => exact I
  | |- match ?v with _ => _ end => destruct v
  end.
  all: try solve [intro Missing; injection Step as <- <-; cbn [lower_inst] in Low;
    rewrite Missing in Low; injection Low as <-; contradiction].
  all: cbn [prepared_check fused_step reusable fused_inst] in Step;
    destruct rest; [discriminate|]; destruct (proven_access _ _ _ _) in Step; [|discriminate];
    destruct (_ && _) in Step; [|discriminate]; injection Step as <- <-; injection Low as <-;
    destruct (Checked eq_refl) as [allow H]; discriminate.
Qed.

Definition keeps reads xs p := length xs = planned_count p /\
  (p <> PAbi [] -> (guard p = true -> exists allow, forallb (source_check allow) xs = true) ->
   Forall (retained_reads reads) xs).

Lemma planning sy payload reads xs fi p : fusion (map prepared_check xs) fi ->
  lower_inst sy payload reads fi = Some p -> keeps reads xs p.
Proof.
  intros F Low. split.
  - rewrite <- (length_map prepared_check xs). apply planned_length. exists fi,sy,payload,reads. now split.
  - intros Nonempty Checked. apply Forall_forall. intros i I.
    pose proof (in_map prepared_check _ _ I) as Here.
    assert (Check : guard p = true -> exists allow, source_check allow i = true).
    { intro G. destruct (Checked G) as [allow All]. exists allow. now apply forallb_forall with (x:=i) in All. }
    clear Checked I. remember (map prepared_check xs) as ins in F,Here. clear Heqins.
    destruct F as [single pr j rest op take Step]. destruct Here as [->|Here].
    + eapply first; eassumption.
    + destruct take,rest; try contradiction. destruct Here as [->|[]]. eapply second; exact Step.
Qed.

Lemma plan_chunks sy payload reads xs fis pis : covers fusion (map prepared_check xs) fis ->
  all_some (lower_inst sy payload reads) fis = Some pis -> covers (keeps reads) xs pis.
Proof.
  intros C. remember (map prepared_check xs) as ins. revert xs Heqins pis.
  induction C as [|ys fi rest fs F C IH]; intros xs Eq pis Low.
  - destruct xs; [injection Low as <-; constructor|discriminate].
  - destruct (map_eq_app _ _ _ _ (eq_sym Eq)) as (a & b & -> & <- & <-).
    cbn [all_some] in Low. destruct (lower_inst _ _ _ _) eqn:One; [|discriminate].
    destruct (all_some _ _) eqn:More; [|discriminate]. injection Low as <-.
    constructor; [eapply planning; eassumption|eapply IH; reflexivity || eassumption].
Qed.

Definition allowed xs e := (forall idx, e <> EPlain idx (PAbi [])) /\
  (inspect e = true -> exists allow, forallb (source_check allow) xs = true).
Definition selected reads xs e := length xs = source_count e /\
  (allowed xs e -> Forall (retained_reads reads) xs).

Lemma single reads xs p idx : keeps reads xs p -> selected reads xs (EPlain idx p).
Proof.
  intros [Len Keep]. split; [exact Len|]. intros [Nonempty Check]. apply Keep; [|exact Check].
  intros ->. now apply (Nonempty idx).
Qed.

(** A fused flight covers three source instructions. The selector
    checks the whole interval, including the check in the middle. *)
Lemma joined reads xs ys counts idx p q e : keeps reads xs p -> keeps reads ys q ->
  try_fuse_flight counts idx p (idx+1) q = Some e -> selected reads (xs ++ ys) e.
Proof.
  intros [X P] [Y Q] Step. unfold try_fuse_flight in Step.
  repeat match type of Step with (match ?v with _ => _ end) = _ => destruct v end;
    try discriminate; injection Step as <-. split; [now rewrite length_app,X,Y|].
  intros [_ Test]. destruct (Test eq_refl) as [allow All]. rewrite forallb_app in All.
  apply andb_prop in All as [A B]. apply Forall_app. split.
  - apply P; discriminate.
  - apply Q; [discriminate|]. intro. now exists allow.
Qed.

Lemma selection reads counts xs pis idx acc : covers (keeps reads) xs pis ->
  exists es, build_einsts_rev counts idx pis acc = rev es ++ acc /\ covers (selected reads) xs es.
Proof.
  revert xs pis idx acc. fix IH 5. intros xs pis idx acc C.
  destruct C as [|chunk p rest ps P C].
  - exists []. split; [reflexivity|constructor].
  - pose proof (IH _ _ (idx+1)%Z (EPlain idx p::acc) C) as Keep.
    destruct C as [|next q tail qs Q T].
    + exists [EPlain idx p]. split; [reflexivity|]. constructor; [now apply single|constructor].
    + cbn [build_einsts_rev]. destruct (try_fuse_flight _ _ _ _ _) as [e|] eqn:Fuse.
      * destruct (IH _ _ (idx+2)%Z (e::acc) T) as (es & E & S).
        exists (e::es). split; [rewrite E; cbn [rev]; now rewrite <- app_assoc|].
        rewrite app_assoc. constructor; [eapply joined; eassumption|exact S].
      * destruct Keep as (es & E & S).
        exists (EPlain idx p::es). split; [cbn [rev]; rewrite <- app_assoc; exact E|].
        constructor; [now apply single|exact S].
Qed.

(** Selection counts the preceding source instructions after removing
    locations. Each interval consumes exactly the prefix it checks. *)
Definition tested xs es := forall k e, nth_error es k = Some e ->
  allowed (firstn (source_count e) (skipn (preceding (firstn k es)) xs)) e.

Lemma consume reads xs es : covers (selected reads) xs es -> tested xs es ->
  Forall (retained_reads reads) xs.
Proof.
  intro C. induction C as [|ys e rest tail [Len Keep] C IH]; intro Test; [constructor|].
  apply Forall_app. split.
  - apply Keep. specialize (Test 0%nat e eq_refl). cbn [firstn preceding fold_right skipn] in Test.
    now rewrite <- Len,firstn_app,firstn_all,Nat.sub_diag,firstn_O,app_nil_r in Test.
  - apply IH. intros k y At. specialize (Test (S k) y At).
    cbn [firstn preceding fold_right] in Test. rewrite <- Len,skipn_app,skipn_all2,Nat.add_sub_swap in Test.
    + now rewrite Nat.sub_diag,Nat.add_0_l in Test.
    + apply Nat.le_refl.
    + apply Nat.le_add_r.
Qed.

(** The branch can take a comparison and its arithmetic input. Neither
    is an empty action list or an access that needs a source check. *)
Lemma branch xs es j body ej : branch_form (rev es) j (rev body) ej ->
  tested xs body -> tested xs es.
Proof.
  intro Form. remember (rev es) as full. remember (rev body) as prefix.
  destruct Form; rewrite Heqprefix in Heqfull; rename Heqfull into Full;
    apply (f_equal (@rev einst)) in Full; cbn [rev] in Full; rewrite !rev_involutive in Full; rewrite <- Full; try easy.
  all: rewrite <- ?app_assoc; intros Test off e At; destruct (Nat.lt_ge_cases off (length body)) as [Lt|Ge].
  all: try solve [rewrite nth_error_app1 in At by exact Lt; rewrite firstn_app;
    rewrite (proj2 (Nat.sub_0_le _ _) (Nat.lt_le_incl _ _ Lt));
    rewrite firstn_O,app_nil_r; now apply Test].
  all: rewrite nth_error_app2 in At by exact Ge; apply nth_error_In in At;
    repeat destruct At as [<-|At]; try contradiction; split; discriminate.
Qed.

Lemma block sy f ret payload reads b pb counts : block_lowered sy f ret payload reads b pb ->
  tested (filter unlocated (b_insts b)) (eb_insts (build_eblock counts pb)) ->
  Forall (retained_reads reads) (b_insts b).
Proof.
  intros (_ & _ & _ & fis & Run & Low) Test.
  destruct (fusion_chunks _ _ _ _ _ Run) as (code & -> & C).
  assert (Prep : forall xs, prepared_insts xs = map prepared_check (filter unlocated xs)).
  { intros xs. induction xs as [|i xs IH]; [reflexivity|]. unfold prepared_insts in *.
    destruct i; cbn [flat_map filter unlocated app map]; now rewrite IH. }
  rewrite Prep in C. pose proof (plan_chunks _ _ _ _ _ _ C Low) as Plan.
  destruct (selection _ counts _ _ 0%Z [] Plan) as (es & Eq & Cover).
  pose proof (branch_choice counts pb) as Form. rewrite Eq,app_nil_r in Form.
  pose proof (consume _ _ _ Cover (branch _ _ _ _ _ Form Test)) as All.
  apply Forall_forall. intros i I. destruct (unlocated i) eqn:U.
  - apply Forall_forall with (x:=i) in All; [exact All|now apply filter_In].
  - destruct i; try discriminate; exact Logic.I.
Qed.

(** The driver checks the plan for every function and every block.
    This test alone guarantees that the allocator retains the reads.
    We need neither validation nor the final object encoder. *)
Theorem retained borrowed enabled md :
  all_in_family (family_with borrowed enabled) md = true -> no_dropped_reads md.
Proof.
  intros All f pl rc bs b i M Low C F B I.
  destruct (In_nth_error _ _ M) as [idx At]. destruct (In_nth_error _ _ B) as [n Pos].
  pose proof (proj1 (forallb_forall _ _) All _ (nth_error_In _ _ (SelectObligations.slot _ _ _ At))) as Slot.
  cbn [items_of] in Slot. rewrite Low,C in Slot. destruct (setjmp_func f); [discriminate|].
  destruct (lowering_source _ _ _ Low) as (payload & fs & Eq & _ & Blocks).
  rewrite F in Eq. injection Eq as <-.
  assert (Found : exists pb, nth_error (pl_blocks pl) n = Some pb /\
    block_lowered (module_symbols md) f (pl_return pl) payload (auxiliary_reads bs) b pb).
  { clear -Blocks Pos. revert n Pos. induction Blocks as [|a p xs ps H T IH]; intros [|n] Pos; try discriminate.
    - injection Pos as <-. exists p. now split.
    - exact (IH n Pos). }
  destruct Found as (pb & P & Lower).
  set (counts := plan_read_counts_acc (pl_blocks pl) nm_empty).
  assert (Test : tested (filter unlocated (b_insts b)) (eb_insts (build_eblock counts pb))).
  { intros k e Op. apply (accepted md borrowed enabled idx f pl rc n b (build_eblock counts pb) k e Pos).
    apply (proj1 (forallb_forall _ _) Slot). apply SelectObligations.actions.
    eexists. split; [reflexivity|]. right. right. exists n,(build_eblock counts pb). split.
    - rewrite allocated_blocks_map,nth_error_map,P. reflexivity.
    - right. left. exists k,e. now split. }
  exact (proj1 (Forall_forall _ _) (block _ _ _ _ _ _ _ _ Lower Test) i I).
Qed.
