(** The scheduler can widen a bounds [[check]] when every forward path
    reaches a later access. A later check can then renew the earlier
    proof, provided its pointer and byte range agree with the source. *)

From Stdlib Require Import List Bool ZArith Lia Sorting.Permutation.
From Nanofil Require Import Term Maps Syntax Cfg Values Memory Runtime Ops Semantics Machine
  Validate ValidFast Transport Walk Dominance Coverage Evidence Sites Invariant Soundness.
From Nanofil Require Doomed.
From Backend Require Import Order CheckReuse CheckRenew Schedule PizlonateSoundness.
From Backend Require Pizlonate PizlonateEvidenceProof PizlonateProof HalfCheckProof
  CheckReuseProof CheckRenewProof IrTerm.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Arguments near_offset : simpl never.
Local Arguments guard_chain : simpl never.
Local Arguments offset_interval : simpl never.
Local Arguments pointer_distance : simpl never.
Local Arguments lower_chain : simpl never.
Local Arguments guard_covers : simpl never.
Local Arguments limit_covers : simpl never.
Local Arguments hull_covered : simpl never.
Local Arguments hull_renewable : simpl never.

(** ## Instruction refinement

    Widening preserves the pointer, lower bound, rights, and alignment.
    The renewal pass may replace that widened check, and the final walk
    may restore it if a reader still needs its original source. *)

Local Definition widening (i t : inst) :=
  i = t \/ exists q lo hi r al p h,
    i = Let q A (Check lo hi r al) [p] /\
    t = Let q A (CheckAhead lo h r al hi) [p] /\ hi < h /\ h - lo <= 2147483647.

(** Corresponding blocks have the same label, phis, and terminator. Their
    instructions match in order. *)
Local Definition paired_block (rel : inst -> inst -> Prop) b c :=
  b_label b = b_label c /\ b_phis b = b_phis c /\ b_jump b = b_jump c /\
  Forall2 rel (b_insts b) (b_insts c).

(** Corresponding functions have the same signature and one block at each
    original position. *)
Local Definition paired_func rel f g :=
  fn_name f = fn_name g /\ fn_linkage f = fn_linkage g /\ fn_ret f = fn_ret g /\
  fn_params f = fn_params g /\ Forall2 (paired_block rel) (fn_blocks f) (fn_blocks g).

(** The widening test records the old upper bound as the bound of the
    immediate access. *)
Local Lemma widened_point once next acc i : widening i (widened_inst once next acc i).
Proof.
  destruct i as [q k o args| | | | | | | | | |]; try (left; reflexivity).
  destruct k; try (left; reflexivity). destruct o; try (left; reflexivity).
  destruct args as [|p [|]], next as [fs|], acc as [|a acc]; try (left; reflexivity).
  cbn [widened_inst]. destruct (crossable a); [|now left].
  destruct (max_z_list _) as [h|]; [|now left].
  destruct ((hi <? h) && (h-lo <=? 2147483647)) eqn:B; [|now left].
  apply andb_true_iff in B as [Up Bound]. apply Z.ltb_lt in Up. apply Z.leb_le in Bound.
  right. eauto 12.
Qed.

(** The backward walk prepends its rewritten instructions in their original
    order. *)
Local Lemma walk_widens once proven ris : forall after next acc orig,
  Forall2 widening orig acc ->
  Forall2 widening (rev ris ++ orig) (snd (need_walk once proven ris after next acc)).
Proof.
  induction ris as [|i ris IH]; intros after next acc orig H; [exact H|].
  cbn [need_walk rev]. rewrite <- app_assoc. apply IH. constructor; auto using widened_point.
Qed.

(** Updating the entry needs of one block also returns a matching block. *)
Local Lemma block_widens once proven pos b st :
  exists c, snd (widened_block once proven pos st b) = c :: snd st /\ paired_block widening b c.
Proof.
  destruct st as [entries done]. unfold widened_block.
  destruct (need_walk once proven (rev (b_insts b)) _ None []) as [fs ins] eqn:W.
  eexists. split; [reflexivity|]. repeat split.
  match type of W with need_walk _ _ _ ?after _ _ = _ =>
    pose proof (walk_widens once proven (rev (b_insts b)) after None [] [] (Forall2_nil _)) as H end.
  rewrite W, rev_involutive, app_nil_r in H. exact H.
Qed.

(** Widening keeps every original instruction position, including positions
    in blocks that the pass skips. *)
Local Lemma widened_layout f : paired_func widening f (widened_func f).
Proof.
  unfold widened_func. destruct (_ || negb _) eqn:Skip.
  - repeat split. apply HalfCheckProof.Forall2_refl. intro b. repeat split.
    apply HalfCheckProof.Forall2_refl. intro i; now left.
  - set (step := widened_block _ _ _). set (start := (nm_empty, @nil block) : nmap facts * list block).
    assert (Walk : forall ris st orig, Forall2 (paired_block widening) orig (snd st) ->
      Forall2 (paired_block widening) (rev ris ++ orig) (snd (fold_left step ris st))).
    { induction ris as [|b ris IH]; intros st orig Bs; [exact Bs|].
      cbn [fold_left rev]. rewrite <- app_assoc. apply IH.
      unfold step. match goal with |- context[widened_block ?o ?p ?ix st b] =>
        destruct (block_widens o p ix b st) as (c & -> & P) end. now constructor. }
    specialize (Walk (rev (fn_blocks f)) start [] (Forall2_nil _)).
    rewrite rev_involutive, app_nil_r in Walk. unfold start in *.
    destruct (fold_left step _ _) as [entries bs]. repeat split; exact Walk.
Qed.

(** A single-source renewal names the proof from which it borrows bounds. *)
Local Definition single_renewal i t :=
  i = t \/ exists q o p lo hi r al src,
    i = Let q A o [p] /\ renewal_check o = Some (lo,hi,r,al) /\
    t = Let q A (Renew lo hi r al) [Tmp src;p].

(** Both single-source modes preserve the old check's full span when they
    replace it. *)
Local Lemma renewal_layout dist f : dist <> RNHull ->
  paired_func single_renewal f (renew_checks_func dist f).
Proof.
  intro Mode. destruct (CheckRenewProof.function_edits dist f) as [->|(doms & _ & _ & Nm & Lk & Rt & Ps & Bs)].
  - repeat split. apply HalfCheckProof.Forall2_refl. intro b. repeat split.
    apply HalfCheckProof.Forall2_refl. intro i; now left.
  - repeat split; auto. induction Bs as [|b c bs cs (L & P & J & Len & Points) _ IH]; constructor; auto.
    repeat split; auto. apply CheckRenewProof.pair_nth; auto. intros n i t I0 T.
    destruct (Points n i t I0 T) as [E|(q & _ & o & p & lo & hi & r & al & a & -> & Op & -> & Sup & _)].
    + now left.
    + destruct a as [src d|src src' d d']; [|exact (False_rect _ (Mode (proj1 Sup)))].
      right. exists q,o,p,lo,hi,r,al,(rs_q src). auto.
Qed.

(** A failed reader can cause the scheduler to restore the check at this
    position. *)
Local Definition restored_point (bad : nmap unit) fuel moved i t :=
  match i,t with
  | Let a A o _, Let b A (Renew _ _ _ _) _ =>
    match o with
    | Renew _ _ _ _ => repointed_inst fuel moved t
    | _ => if name_eqb a b && nm_mem b bad then i else repointed_inst fuel moved t
    end
  | _, _ => repointed_inst fuel moved t
  end.

(** Each output instruction comes from the original position or from
    repointing its renewal. *)
Local Lemma restored_choice bad fuel moved i t :
  restored_point bad fuel moved i t = i \/
  restored_point bad fuel moved i t = repointed_inst fuel moved t.
Proof.
  unfold restored_point. destruct i; try (right; reflexivity). destruct k; try (right; reflexivity).
  destruct t; try (right; reflexivity). destruct k; try (right; reflexivity).
  destruct o0; try (right; reflexivity). destruct o; try (right; reflexivity);
    destruct (_ && _); auto.
Qed.

(** The executable comparison accepts an unchanged instruction. *)
Local Lemma refinement_refl i : schedule_refines_inst_b i i = true.
Proof. unfold schedule_refines_inst_b. now rewrite term_eqb_refl. Qed.

(** The comparison checks the old upper bound against the new check's
    immediate bound. *)
Local Lemma widening_refines i t : widening i t -> schedule_refines_inst_b i t = true.
Proof.
  intros [<-|(q & lo & hi & r & al & p & h & -> & -> & Up & _)].
  - apply refinement_refl.
  - unfold schedule_refines_inst_b. apply orb_true_iff; right. apply Z.ltb_lt in Up.
    rewrite name_eqb_refl, !Z.eqb_refl, Up. destruct r,p; cbn [rights_eqb value_eqb];
      now rewrite ?name_eqb_refl, ?Z.eqb_refl.
Qed.

(** Changing a renewal's source preserves the other fields that the
    comparison inspects. *)
Local Lemma repoint_refines fuel moved i :
  schedule_refines_inst_b i (repointed_inst fuel moved i) = true.
Proof.
  destruct i; try apply refinement_refl. destruct k; try apply refinement_refl.
  destruct o; try apply refinement_refl.
  destruct args as [|[s| |] [|p [|]]]; try apply refinement_refl.
  unfold schedule_refines_inst_b. apply orb_true_iff; right.
  cbn [repointed_inst]. rewrite name_eqb_refl, !Z.eqb_refl. destruct r,p; cbn [rights_eqb value_eqb];
    now rewrite ?name_eqb_refl, ?Z.eqb_refl.
Qed.

(** The comparison measures the final span against the original one even
    when renewal follows widening. *)
Local Lemma schedule_point fuel moved i t u :
  CheckRenewProof.plain_op i = true -> widening i t -> single_renewal t u ->
  schedule_refines_inst_b i (repointed_inst fuel moved u) = true.
Proof.
  intros Plain W [<-|(q & o & p & lo & hi & r & al & src & -> & Op & ->)].
  - destruct W as [<-|(q & lo & hi & r & al & p & h & -> & -> & Up & Bd)].
    + apply repoint_refines.
    + apply widening_refines. right. exists q,lo,hi,r,al,p,h. auto.
  - destruct W as [->|(q0 & lo0 & hi0 & r0 & al0 & p0 & h & -> & E & Up & Bd)].
    + destruct o; try discriminate; injection Op as -> -> -> ->.
      unfold schedule_refines_inst_b. apply orb_true_iff; right.
      cbn [repointed_inst]. rewrite name_eqb_refl, !Z.eqb_refl, Z.leb_refl.
      destruct r,p; cbn [rights_eqb value_eqb]; now rewrite ?name_eqb_refl, ?Z.eqb_refl.
    + injection E as -> -> ->. injection Op as <- <- <- <-.
      unfold schedule_refines_inst_b. apply orb_true_iff; right. cbn [repointed_inst].
      rewrite name_eqb_refl, !Z.eqb_refl, (proj2 (Z.leb_le _ _) (Z.lt_le_incl _ _ Up)).
      destruct r0,p0; cbn [rights_eqb value_eqb]; now rewrite ?name_eqb_refl, ?Z.eqb_refl.
Qed.

(** A search with zero fuel keeps the source written in the renewal. *)
Local Lemma repoint_zero i : repointed_inst 0 nm_empty i = i.
Proof.
  destruct i; try reflexivity. destruct k; try reflexivity. destruct o; try reflexivity.
  destruct args as [|[| |] [|p [|]]]; reflexivity.
Qed.

(** The scheduler skips restoration when the renewal pass records no moved
    sources. *)
Local Definition compare_insts bad fuel moved (restore : bool) xs ys :=
  if restore then repointed_or_restored_insts bad fuel moved xs ys else ys.

(** The instruction comparison covers both ways to finish the block. *)
Local Lemma compare_walk bad fuel moved restore xs ys zs :
  forallb CheckRenewProof.plain_op xs = true -> Forall2 widening xs ys ->
  Forall2 single_renewal ys zs ->
  forall2b schedule_refines_inst_b xs (compare_insts bad fuel moved restore ys zs) = true.
Proof.
  intros Plain W. revert zs Plain. induction W as [|i t xs ys W Ws IH];
    intros zs Plain Ed; inversion Ed as [|t' u ys' us E Es]; subst; [now destruct restore|].
  cbn [forallb] in Plain. apply andb_true_iff in Plain as [Pr Tail].
  specialize (IH _ Tail Es). destruct restore; cbn [compare_insts] in IH |- *.
  - change (schedule_refines_inst_b i (restored_point bad fuel moved t u) &&
        forall2b schedule_refines_inst_b xs (repointed_or_restored_insts bad fuel moved ys us) = true).
    rewrite IH, andb_true_r. destruct (restored_choice bad fuel moved t u) as [-> | ->].
    + apply widening_refines,W.
    + exact (schedule_point _ _ _ _ _ Pr W E).
  - cbn [forall2b]. rewrite IH, andb_true_r, <- (repoint_zero u).
    exact (schedule_point _ _ _ _ _ Pr W E).
Qed.

(** The block comparison uses the renewed body when the scheduler skips
    restoration. *)
Local Definition compare_blocks bad fuel moved (restore : bool) xs ys :=
  if restore then repointed_or_restored_blocks bad fuel moved xs ys else ys.

(** The executable check compares each block with the one at its original
    position. *)
Local Lemma compare_body bad fuel moved restore xs ys zs :
  forallb (fun b => forallb CheckRenewProof.plain_op (b_insts b)) xs = true ->
  Forall2 (paired_block widening) xs ys -> Forall2 (paired_block single_renewal) ys zs ->
  forall2b schedule_refines_block_b xs (compare_blocks bad fuel moved restore ys zs) = true.
Proof.
  intros Plain W. revert zs Plain. induction W as [|b c bs cs W Ws IH];
    intros zs Plain Ed; inversion Ed as [|c' d cs' ds E Es]; subst; [now destruct restore|].
  cbn [forallb] in Plain. apply andb_true_iff in Plain as [Pr Tail].
  specialize (IH _ Tail Es). destruct W as (L & Ph & J & Ins), E as (L' & Ph' & J' & Ins').
  pose proof (compare_walk bad fuel moved restore _ _ _ Pr Ins Ins') as Ok.
  destruct restore; cbn [compare_blocks compare_insts repointed_or_restored_blocks forall2b] in *;
    rewrite IH, andb_true_r; unfold schedule_refines_block_b; cbn [b_label b_insts b_jump b_phis];
    rewrite <- L', <- Ph', <- J', <- L, <- Ph, <- J, name_eqb_refl, term_eqb_refl, Ok;
    rewrite HalfCheckProof.forall2b_refl by (intro; apply term_eqb_refl); reflexivity.
Qed.

(** A function that starts without anticipated checks passes the comparison
    with its scheduled body. *)
Local Lemma schedule_function_refines f : CheckRenewProof.body_all CheckRenewProof.plain_op f = true ->
  schedule_refines_func_b f (schedule_checks_func f) = true.
Proof.
  intros Plain. unfold schedule_checks_func.
  pose proof (widened_layout f) as (Nm & Lk & Rt & Ps & W).
  set (g := widened_func f) in *.
  pose proof (renewal_layout RNAny g ltac:(discriminate)) as (Nm' & Lk' & Rt' & Ps' & E).
  set (h := renew_checks_func RNAny g) in *.
  unfold repointed_func. destruct (moved_pairs_blocks _ _) as [|pair pairs].
  - unfold schedule_refines_func_b. rewrite <- Nm', <- Lk', <- Rt', <- Ps', <- Nm, <- Lk, <- Rt, <- Ps,
      name_eqb_refl, !term_eqb_refl, CheckRenewProof.param_refl.
    exact (compare_body nm_empty 0 nm_empty false _ _ _ Plain W E).
  - unfold schedule_refines_func_b. cbn [fn_name fn_linkage fn_ret fn_params fn_blocks].
    rewrite <- Nm', <- Lk', <- Rt', <- Ps', <- Nm, <- Lk, <- Rt, <- Ps,
      name_eqb_refl, !term_eqb_refl, CheckRenewProof.param_refl.
    exact (compare_body _ _ _ true _ _ _ Plain W E).
Qed.

(** Every output instruction passes the scheduler's executable comparison
    with the instruction at the same position in the input. *)
Theorem schedule_checks_refines_b : forall md,
  CheckRenewProof.no_check_ahead_module md = true ->
  schedule_refines_module_b md (schedule_checks_module md) = true.
Proof.
  induction md as [|it md IH]; intros Plain; [reflexivity|].
  apply andb_true_iff in Plain as [P Ps]. specialize (IH Ps).
  change (schedule_refines_item_b it (schedule_checks_item it) &&
    schedule_refines_module_b md (schedule_checks_module md) = true).
  rewrite IH, andb_true_r. destruct it; try apply term_eqb_refl. now apply schedule_function_refines.
Qed.

(** Running same-distance renewal after plain reuse introduces only
    ordinary renewals at rewritten sites. *)
Lemma no_check_ahead_after_renew : forall md,
  PizlonateEvidenceProof.unstaged_checks_module md = true ->
  CheckRenewProof.no_check_ahead_module
    (renew_checks_module RNZero (reuse_checks_module RPlain md)) = true.
Proof.
  intros md H. apply (CheckRenewProof.reuse_checks_preserves_unstaged RPlain) in H.
  apply CheckRenewProof.unstaged_implies_no_check_ahead in H.
  generalize dependent (reuse_checks_module RPlain md). intros xs.
  induction xs as [|it xs IH]; intros H; [reflexivity|].
  apply andb_true_iff in H as [P Ps]. apply andb_true_iff. split; [|now apply IH].
  destruct it as [f| | |]; try reflexivity.
  destruct (renewal_layout RNZero f ltac:(discriminate)) as (_ & _ & _ & _ & Bs).
  unfold CheckRenewProof.body_all in *. cbn [renew_checks_item].
  induction Bs as [|b c bs cs (_ & _ & _ & Ins) _ IHb]; cbn [forallb] in *; [reflexivity|].
  apply andb_true_iff in P as [Pb Pt]. apply andb_true_iff. split; [|now apply IHb].
  induction Ins as [|i t ins ts E _ IHi]; cbn [forallb] in *; [reflexivity|].
  apply andb_true_iff in Pb as [Pi Tail]. apply andb_true_iff. split; [|now apply IHi].
  destruct E as [<-|(? & ? & ? & ? & ? & ? & ? & ? & _ & _ & ->)]; auto.
Qed.

(** ## Direct evidence for raw accesses

    A standalone [[raw-access|raw access]] reads a proof from the live
    facts at its instruction. Scheduling requires that this proof itself
    covers the access, including its alignment and access rights. *)

Local Definition direct_access i live :=
  match raw_access i with
  | Some (q, _, _, _) =>
      match fact_of q live with
      | Some fa => covered_access i q (f_lo fa) (f_hi fa) (f_r fa) (f_al fa)
      | None => false
      end
  | None => true
  end.

(** Each step checks the current access and advances by the number of
    instructions the validator consumes. *)
Local Fixpoint direct_insts (s : src) (fuel : nat) (ins : list inst) (live : list fact)
  : option (list fact) :=
  match ins, fuel with
  | [], _ => Some live
  | i :: rest, S n =>
      if direct_access i live then
        match checked_inst_rest s i rest live with
        | Some (tail, fs) => direct_insts s n tail fs
        | None => None
        end
      else None
  | _, O => None
  end.

(** A successful block records its exit facts under its own label. *)
Local Definition direct_block s f (acc : option (list (name * list fact))) b :=
  let* exits := acc in
  let* out := direct_insts s (S (length (b_insts b))) (b_insts b) (entry_live f exits b) in
  Some (put (b_label b) out exits).

(** The block walk uses the validator's entry facts and consumes each
    check with its immediate access. *)
Definition plain_evidence_func md f :=
  if module_checked md then
    match block_intervals (fn_blocks f) with
    | Some doms =>
        match fold_left (direct_block (stage_sources md f doms) f) (fn_blocks f) (Some []) with
        | Some _ => true | None => false end
    | None => false
    end
  else true.

(** Hull renewals and half checks can depend on the upper bound that
    scheduling changes. *)
Local Definition no_hull_or_half i :=
  match i with Let _ _ (RenewHull _ _ _ _ | HalfCheck _ _ _ _ _) _ => false | _ => true end.

(** The scheduler accepts modules with unique proof names, plain evidence,
    and no earlier scheduled checks, hull renewals, or half checks. *)
Definition schedule_ready_module (md : module) : bool :=
  CheckRenewProof.no_check_ahead_module md &&
  PizlonateEvidenceProof.unique_proof_defs_module md &&
  CheckRenewProof.all_instructions no_hull_or_half md &&
  forallb (fun it => match it with IFunc f => plain_evidence_func md f | _ => true end) md.

(** An instruction without a raw access needs no separate covering fact. *)
Local Lemma direct_nonraw i live : raw_access i = None -> direct_access i live = true.
Proof. intros E. unfold direct_access; now rewrite E. Qed.

(** A check that consumes its successor passes the standalone access test at
    the check itself. *)
Local Lemma direct_paired i live : CheckReuseProof.form i <> CheckReuseProof.Ordinary ->
  direct_access i live = true.
Proof.
  intros N. apply direct_nonraw. destruct (raw_access i) eqn:E; [|reflexivity].
  elim N. apply CheckReuseProof.form_raw. congruence.
Qed.

(** Module validity supplies the validator's verdict on each function it
    contains. *)
Local Lemma valid_function_member md f :
  Validate.valid md = Some true -> In (IFunc f) md -> valid_func md f = true.
Proof.
  unfold Validate.valid. destruct (existsb _ md); [discriminate|]. intros V I0.
  injection V as V. apply andb_true_iff in V as [_ All].
  exact (proj1 (forallb_forall _ _) All _ I0).
Qed.

(** A valid function has dominator intervals and well-typed instructions. A
    checked module also supplies an evidence walk. *)
Local Lemma valid_function_parts md f : valid_func md f = true ->
  exists doms, block_intervals (fn_blocks f) = Some doms /\
    CheckRenewProof.body_all (valid_inst md (temp_defs f)) f = true /\
    temp_classes_ok (temp_defs f) = true /\
    (module_checked md = true -> evidence_pass (stage_sources md f doms) f = true).
Proof.
  unfold valid_func. destruct (fn_blocks f) as [|entry bs] eqn:B; [discriminate|].
  destruct (block_intervals _) as [doms|] eqn:D; [|discriminate].
  rewrite !andb_true_iff. intros [[[[[[[[[[_ _] _] _] C] _] _] _] _] Blocks] Stage].
  exists doms. split; auto. split; [apply CheckRenewProof.valid_body; now rewrite B|].
  split; auto. intro M. rewrite M in Stage. unfold stage_func in Stage.
  cbn [negb orb] in Stage. rewrite !andb_true_iff in Stage. tauto.
Qed.

(** A fresh stream pairs each raw access with a check that the validator
    consumes alongside it. *)
Local Lemma fresh_direct_insts md ds s fuel : forall ins live out,
  forallb (valid_inst md ds) ins = true -> PizlonateEvidenceProof.fresh_checks_insts ins = true ->
  checked_insts s fuel ins live = Some out -> direct_insts s fuel ins live = Some out.
Proof.
  induction fuel as [|n IH]; intros [|i xs] live out V F E; try exact E; try discriminate.
  apply andb_true_iff in V as [I0 V]. rewrite (CheckReuseProof.fresh_step _ _ _ _ I0) in F.
  cbn [checked_insts] in E. cbn [direct_insts].
  destruct (CheckReuseProof.form_split i) as [Form|[Form|[N A0]]].
  - rewrite Form in F. destruct (raw_access i) eqn:Raw; [discriminate|].
    rewrite (direct_nonraw _ _ Raw). destruct (checked_inst_rest s i xs live) as [[rem fs]|] eqn:Step; [|discriminate].
    destruct (CheckReuseProof.generic_update s i xs live (CheckReuseProof.ordinary_generic _ Form)
      Raw _ _ _ _ _ Step) as [-> _]. apply IH; assumption.
  - now rewrite Form in F.
  - rewrite (direct_paired _ _ N). rewrite (CheckReuseProof.form_pair s i xs live N A0) in E |- *.
    destruct xs as [|acc tail]; [discriminate|]. unfold CheckReuseProof.paired_rest in E |- *.
    destruct (CheckReuseProof.allowed _ _ && CheckReuseProof.following _ _); [|discriminate].
    apply andb_true_iff in V as [_ V]. eapply IH; [exact V| |exact E].
    destruct (CheckReuseProof.form i); congruence.
Qed.

(** A rejected block leaves the rest of the evidence walk without exit
    facts. *)
Local Lemma direct_fold_none s f bs : fold_left (direct_block s f) bs None = None.
Proof. induction bs; cbn [fold_left direct_block]; auto. Qed.

(** A block with incoming facts runs the instruction walk and records its
    result. *)
Local Lemma direct_block_some s f ex b :
  direct_block s f (Some ex) b =
  match direct_insts s (S (length (b_insts b))) (b_insts b) (entry_live f ex b) with
  | Some fs => Some (put (b_label b) fs ex) | None => None end.
Proof. reflexivity. Qed.

(** Fresh checks in a valid function supply all the evidence that the
    stricter walk needs. *)
Local Lemma fresh_direct_func md f : valid_func md f = true ->
  PizlonateEvidenceProof.fresh_checks_func f = true -> plain_evidence_func md f = true.
Proof.
  intros V Fresh. destruct (valid_function_parts _ _ V) as (doms & D & Types & _ & Pass).
  unfold plain_evidence_func. destruct (module_checked md); [|reflexivity].
  specialize (Pass eq_refl). rewrite D. set (s := stage_sources md f doms) in *.
  rewrite evidence_pass_exits in Pass. unfold pass_exits in Pass.
  assert (Fold : forall bs, incl bs (fn_blocks f) -> forall ex final,
    fold_left (pass_block s f) bs (Some ex) = Some final ->
    fold_left (direct_block s f) bs (Some ex) = Some final).
  { induction bs as [|b bs IH]; intros Inc ex final E; [exact E|].
    cbn [fold_left] in E |- *. rewrite pass_block_some in E. rewrite direct_block_some.
    destruct (checked_insts _ _ _ _) as [out|] eqn:Run;
      [|rewrite pass_fold_none in E; discriminate]. pose proof (Inc _ (in_eq _ _)) as B.
    rewrite (fresh_direct_insts md (temp_defs f) s _ _ _ out
      (proj1 (forallb_forall _ _) Types _ B) (proj1 (forallb_forall _ _) Fresh _ B) Run).
    apply IH; [intros z Z0; apply Inc; now right|exact E]. }
  destruct (fold_left (pass_block _ _) _ _) eqn:E; [|discriminate].
  now rewrite (Fold _ (incl_refl _) _ _ E).
Qed.

(** A fresh checked module pairs every raw access with its own check.
    Each proof name can therefore enter scheduling as soon as it has a
    single definition and the input has passed validation. *)
Lemma schedule_ready_fresh : forall md,
  Validate.valid md = Some true ->
  PizlonateEvidenceProof.fresh_checks_module md = true ->
  PizlonateEvidenceProof.unstaged_checks_module md = true ->
  PizlonateEvidenceProof.unique_proof_defs_module md = true ->
  schedule_ready_module md = true.
Proof.
  intros md V F U Q. unfold schedule_ready_module.
  rewrite Q, (CheckRenewProof.unstaged_implies_no_check_ahead md U). cbn [andb].
  apply andb_true_iff. split.
  - eapply CheckRenewProof.all_instructions_impl; [|exact U].
    intros [q k o args| | | | | | | | | |]; try easy. destruct o; easy.
  - apply forallb_forall. intros it I0. destruct it as [f| | |]; try reflexivity.
    apply fresh_direct_func; [exact (valid_function_member _ _ V I0)|exact (proj1 (forallb_forall _ _) F _ I0)].
Qed.

(** ## Readiness after reuse and renewal

    Plain reuse can remove an explicit check and leave its access behind.
    The proof follows the fact that covers that access through the rest of
    the block and across its successors. *)

(** Plain reuse redirects a raw access only when a single live fact covers
    its new offset. *)
Local Lemma redirect_direct ptr info st live fa acc root k cs q d once :
  CheckReuseProof.st_wf info st -> CheckReuseProof.tracks ptr (fs_facts st) live ->
  reuse_access RPlain acc (f_q fa) = true -> base_of info (f_p fa) = (root,k) ->
  nm_find (root_key root) (fs_by_root st) = Some cs ->
  covering RPlain once cs k (f_lo fa) (f_hi fa) (f_r fa) (f_al fa) acc = Some (q,d) ->
  proof_use acc (f_q fa) (f_lo fa) (f_hi fa) (f_r fa) (f_al fa) = true ->
  direct_access (renamed_access acc q d) live = true.
Proof.
  intros W T X Base Bucket Cov Use.
  destruct (CheckReuseProof.covering_witness _ _ _ _ _ _ _ _ _ _ _ Cov) as
    (j & a & I0 & <- & _ & [Sub|[Bad _]]); [|discriminate].
  destruct (CheckReuseProof.reusable_update _ _ _ (f_q a) d X) as
    (_ & _ & _ & typ & off & need & Raw & _).
  pose proof (proj1 (CheckReuseProof.bucket_related _ _ _ _ _ _ _ _ W Base Bucket I0)) as InF.
  destruct T as (U & Inc & _). unfold direct_access. rewrite Raw, (CheckReuseProof.unique_lookup _ _ U (Inc _ InF)).
  exact (CheckReuseProof.subsumed_access _ _ _ _ _ X Use Sub).
Qed.
(** The reuse scan tracks the validator's live facts as it keeps checks or
    redirects their accesses. *)
Local Lemma direct_scan md ds s0 s once rep info :
  let ptr := fun v => valid_use ds P v = true in
  (forall i, is_rep_getter rep i = true -> repeated_getter s i = true) ->
  forall fuel st ins outs fs live l0 out,
    (length outs < fuel)%nat -> CheckReuseProof.scan RPlain once rep info st ins outs fs ->
    Forall (CheckReuseProof.inst_condition md ds s0 s) ins ->
    PizlonateEvidenceProof.fresh_checks_insts ins = true -> walks s0 ins l0 out ->
    CheckReuseProof.st_wf info st -> CheckReuseProof.tracks ptr (fs_facts st) live ->
    exists exit_, direct_insts s fuel outs live = Some exit_ /\ CheckReuseProof.tracks ptr fs exit_.
Proof.
  intros ptr Getter fuel. induction fuel as [|fuel IH]; intros st ins outs fs live l0 out Len Sc Cond Fresh Input W T;
    [lia|]. destruct Sc as [st|st i ins outs fs Sc|st fa acc ins outs fs X Sc|
    st fa acc ins outs fs root k cs q d X Base Bucket Cov Single Sc].
  - exists live; split; auto.
  - inversion Cond as [|? ? [V Eq] Good]; subst. cbn [length] in Len.
    destruct (CheckReuseProof.form_split i) as [Fm|[Fm|[N A0]]].
    + rewrite (CheckReuseProof.fresh_step _ _ _ _ V),Fm in Fresh. destruct (raw_access i) eqn:Raw; [discriminate Fresh|].
      destruct (walks_cons _ _ _ _ _ Input) as (rem & l1 & Step & Tail).
      destruct (CheckReuseProof.generic_update s i outs live (CheckReuseProof.ordinary_generic _ Fm) Raw _ _ _ _ _ Step) as [-> E].
      cbn [direct_insts]. rewrite (direct_nonraw _ _ Raw), E. cbn [fst snd]. eapply IH; try eassumption; try lia.
      * apply CheckReuseProof.wf_fall; exact W.
      * exact (CheckReuseProof.fall_tracks ptr _ _ _ _ _ _ _ _ V Fm (Getter i) W T).
    + rewrite (CheckReuseProof.fresh_step _ _ _ _ V),Fm in Fresh. discriminate Fresh.
    + destruct (CheckReuseProof.pair_input _ _ _ _ _ N A0 Input) as (acc & rest & l1 & -> & OK & Follow & Tail).
      destruct (CheckReuseProof.scan_ordinary _ _ _ _ _ _ _ _ _ (CheckReuseProof.following_form _ _ Follow) Sc) as (ys & -> & Next).
      inversion Good as [|? ? [Vacc _] Good']; subst.
      cbn [direct_insts]. rewrite (direct_paired _ _ N), (CheckReuseProof.pair_output s _ _ _ _ N A0 ltac:(now rewrite Eq) Follow). cbn [fst snd].
      eapply IH; [cbn [length] in Len; lia|exact Next|exact Good'|exact (CheckReuseProof.fresh_pair md ds i acc rest V N A0 Fresh)|exact Tail| |].
      * apply CheckReuseProof.wf_fall,CheckReuseProof.wf_fall,W.
      * apply (CheckReuseProof.fall_follower ptr md ds info rep s (CheckReuseProof.form i) acc _ live Vacc Follow (Getter acc) (CheckReuseProof.wf_fall _ _ _ _ W)).
        eapply CheckReuseProof.middle_tracks; [reflexivity|exact N|exact A0| |exact W|exact T].
        intros a how Fm. exact (CheckReuseProof.form_typed _ _ _ _ _ V Fm).
  - inversion Cond as [|? ? [V Eq] Good]; subst. inversion Good as [|? ? _ Good']; subst.
    assert (N : CheckReuseProof.form (CheckReuseProof.checking fa) <> CheckReuseProof.Ordinary) by (rewrite CheckReuseProof.form_check; discriminate).
    assert (A0 : CheckReuseProof.form (CheckReuseProof.checking fa) <> CheckReuseProof.Scheduled) by (rewrite CheckReuseProof.form_check; discriminate).
    destruct (CheckReuseProof.pair_input _ _ _ _ _ N A0 Input) as (acc' & rest & l1 & E & OK & Follow & Tail).
    injection E as <- <-. cbn [direct_insts]. rewrite (direct_paired _ _ N), (CheckReuseProof.pair_output s _ _ _ _ N A0 ltac:(now rewrite Eq) Follow).
    cbn [fst snd]. rewrite CheckReuseProof.form_check. eapply IH;
      [cbn [length] in Len; lia|exact Sc|exact Good'|exact (CheckReuseProof.fresh_pair md ds (CheckReuseProof.checking fa) acc ins V N A0 Fresh)|exact Tail|apply CheckReuseProof.wf_kept,W|].
    eapply CheckReuseProof.kept_tracks; [exact X|exact (CheckReuseProof.form_typed _ _ _ _ _ V (CheckReuseProof.form_check fa))|exact W|exact T].
  - inversion Cond as [|? ? [V Eq] Good]; subst. inversion Good as [|? ? _ Good']; subst.
    assert (N : CheckReuseProof.form (CheckReuseProof.checking fa) <> CheckReuseProof.Ordinary) by (rewrite CheckReuseProof.form_check; discriminate).
    assert (A0 : CheckReuseProof.form (CheckReuseProof.checking fa) <> CheckReuseProof.Scheduled) by (rewrite CheckReuseProof.form_check; discriminate).
    destruct (CheckReuseProof.pair_input _ _ _ _ _ N A0 Input) as (acc' & rest & l1 & E & OK & Follow & Tail).
    injection E as <- <-. rewrite CheckReuseProof.form_check in Follow.
    destruct (CheckReuseProof.redirect_step ptr s RPlain once info st live fa acc root k cs q d outs W T ltac:(discriminate) X Base Bucket Cov Follow)
      as (next & Step & Tr).
    cbn [direct_insts]. rewrite (redirect_direct _ _ _ _ _ _ _ _ _ _ _ _ W T X Base Bucket Cov Follow), Step. cbn [fst snd].
    eapply IH; [cbn [length] in Len; lia|exact Sc|exact Good'|exact (CheckReuseProof.fresh_pair md ds (CheckReuseProof.checking fa) acc ins V N A0 Fresh)|exact Tail|
      exact (proj1 (CheckReuseProof.wf_after _ _ _ W))|exact Tr].
Qed.

(** Facts carried from predecessor blocks still cover redirected accesses in
    the next block. *)
Local Lemma direct_reuse_blocks md f g s0 s once rep :
  let info := build_names_info f in let inc := build_incoming (fn_blocks f) in
  let ptr := fun v => valid_use (temp_defs f) P v = true in
  (forall l, incoming (fn_blocks g) l = incoming (fn_blocks f) l) ->
  (forall b, In b (fn_blocks f) -> Forall (CheckReuseProof.inst_condition md (temp_defs f) s0 s) (b_insts b)) ->
  PizlonateEvidenceProof.fresh_checks_func f = true ->
  (forall i, is_rep_getter rep i = true -> repeated_getter s i = true) ->
  forall todo ex dest orig final, incl todo (fn_blocks f) -> CheckReuseProof.exits_track ptr ex dest ->
    fold_left (pass_block s0 f) todo (Some orig) = Some final ->
    exists final', fold_left (direct_block s g) (reused_blocks RPlain once rep info inc ex todo) (Some dest) = Some final'.
Proof.
  intros info inc ptr Incoming Types Fresh Getter todo. unfold PizlonateEvidenceProof.fresh_checks_func in Fresh.
  rewrite forallb_forall in Fresh. induction todo as [|b todo IH]; intros ex dest orig final Inc Tr Run.
  - now exists dest.
  - cbn [fold_left] in Run. rewrite pass_block_some in Run.
    destruct (checked_insts s0 _ _ _) as [old|] eqn:Input;
      [|rewrite pass_fold_none in Run; discriminate Run].
    cbn [reused_blocks]. change (match nm_find (b_label b) inc with Some es => es | None => [] end)
      with (CheckReuseProof.index_edges inc (b_label b)).
    fold (CheckReuseProof.start_facts info ex (CheckReuseProof.index_edges inc (b_label b)) (b_phis b)).
    set (entry := CheckReuseProof.start_facts info ex (CheckReuseProof.index_edges inc (b_label b)) (b_phis b)).
    destruct (reused_insts RPlain once rep info (build_facts_state info entry) (b_insts b)) as [ins fs] eqn:E.
    set (c := mkBlock (b_label b) (b_phis b) ins (b_jump b)). cbn [fold_left]. rewrite direct_block_some.
    pose proof (Inc b (in_eq _ _)) as B. destruct (CheckReuseProof.wf_build info entry) as [Fs W].
    assert (T : CheckReuseProof.tracks ptr (fs_facts (build_facts_state info entry)) (entry_live g dest c)).
    { rewrite Fs. unfold entry,inc,entry_live,c. cbn [b_label b_phis]. rewrite Incoming,CheckReuseProof.incoming_index.
      apply CheckReuseProof.entry_tracks,Tr. }
    destruct (direct_scan md (temp_defs f) s0 s once rep info Getter
      (S (length ins)) (build_facts_state info entry) (b_insts b) ins fs (entry_live g dest c) (entry_live f orig b) old (Nat.lt_succ_diag_r _) (CheckReuseProof.walk_scan _ _ _ _ _ _ _ _ E)
      (Types _ B) (Fresh _ B) ltac:(eexists; exact Input) W T) as (live & Step & Next).
    change (b_insts c) with ins. rewrite Step. cbn [b_label]. eapply IH;
      [intros z Z0; apply Inc; now right|apply CheckReuseProof.exits_extend; eassumption|exact Run].
Qed.

(** The validator needs no staged source table to authorize an unstaged
    check. *)
Local Lemma unstaged_allowed s t i : PizlonateEvidenceProof.unstaged_checks_inst i = true ->
  CheckReuseProof.allowed s (CheckReuseProof.form i) = CheckReuseProof.allowed t (CheckReuseProof.form i).
Proof.
  destruct i as [q k o args| | | | | | | | | |]; intro H; [|reflexivity..].
  destruct o; try discriminate H; destruct k; cbn [CheckReuseProof.form];
    first [solve [lazymatch goal with |- context [match args with _ => _ end] => destruct args as [|v [|v' vs]] end; reflexivity] | reflexivity].
Qed.

(** Every standalone raw access that plain reuse introduces has one covering
    fact. *)
Local Lemma plain_reuse_func md f :
  valid_func md f = true -> PizlonateEvidenceProof.unstaged_checks_func f = true ->
  PizlonateEvidenceProof.fresh_checks_func f = true ->
  plain_evidence_func (reuse_checks_module RPlain md) (reuse_checks_func md RPlain f) = true.
Proof.
  intros V U F. set (g := reuse_checks_func md RPlain f).
  set (md' := reuse_checks_module RPlain md).
  pose proof (CheckReuseProof.function_layout md RPlain f) as Layout. fold g in Layout.
  destruct Layout as (_ & _ & _ & _ & Bs).
  destruct (CheckReuseProof.layout_module_queries _ _ (CheckReuseProof.module_layout md RPlain))
    as (_ & _ & _ & _ & Checked).
  fold md' in Checked. unfold plain_evidence_func. rewrite Checked.
  destruct (module_checked md) eqn:M; [|reflexivity].
  destruct (valid_function_parts _ _ V) as (doms & D & Types & _ & Pass).
  specialize (Pass M). rewrite (CheckReuseProof.layout_intervals _ _ Bs), D.
  set (s := stage_sources md' g doms). set (s0 := stage_sources md f doms) in *.
  assert (Cond : forall b, In b (fn_blocks f) ->
    Forall (CheckReuseProof.inst_condition md (temp_defs f) s0 s) (b_insts b)).
  { intros b B. apply Forall_forall. intros i I0. split.
    - exact (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) Types _ B) _ I0).
    - apply unstaged_allowed. exact (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) U _ B) _ I0). }
  rewrite evidence_pass_exits in Pass. unfold pass_exits in Pass.
  destruct (fold_left _ _ (Some [])) as [final|] eqn:E; [|discriminate].
  destruct (direct_reuse_blocks md f g s0 s [] nm_empty
    (fun l => CheckReuseProof.layout_incoming _ _ l Bs) Cond F
    ltac:(intros i; rewrite CheckReuseProof.empty_getter; discriminate)
    (fn_blocks f) nm_empty [] [] final (incl_refl _) (CheckReuseProof.exits_empty _) E) as [final' Done].
  change (fold_left (direct_block s g) (fn_blocks g) (Some []) = Some final') in Done.
  now rewrite Done.
Qed.

(** Renewal consumes the same instruction pairs and preserves the direct
    evidence for standalone accesses. *)
Local Lemma renewal_direct_replay s0 s1 fuel xs ys live out :
  Forall2 (fun i t => CheckRenewProof.shape i t /\ CheckRenewProof.step_agrees s0 s1 i t) xs ys ->
  direct_insts s0 fuel xs live = Some out -> direct_insts s1 fuel ys live = Some out.
Proof.
  revert xs ys live out. induction fuel as [|n IH]; intros xs ys live out P0 H;
    destruct P0 as [|i t xs ys [Sh Step] Tail]; try exact H; try discriminate.
  cbn [direct_insts] in H |- *.
  assert (Raw : direct_access t live = direct_access i live).
  { destruct Sh as [<-|(? & [h|] & ? & ? & ? & ? & [src d|sl sh dl dh] & ? & -> & ->)]; reflexivity. }
  rewrite Raw. destruct (direct_access i live); [|discriminate].
  destruct (checked_inst_rest s0 i xs live) as [[rest fs]|] eqn:E; [|discriminate].
  destruct (Step xs ys live rest fs (CheckRenewProof.pair_weaken _ _ _ _ (fun _ _ h => proj1 h) Tail) E)
    as [[-> Next]|(a & b & r & u & -> & -> & _ & _ & -> & Next)].
  - rewrite Next. eapply IH; eauto.
  - rewrite Next. inversion Tail. eapply IH; eauto.
Qed.

(** Two successful block walks agree when corresponding steps produce the
    same exit state. *)
Local Lemma fold_matching_blocks {X Y T : Type} (p : X -> Y -> Prop)
    (step : option T -> X -> option T) (step' : option T -> Y -> option T) xs ys :
  Forall2 p xs ys -> (forall x, step None x = None) ->
  (forall x y a b, In x xs -> In y ys -> p x y ->
     step (Some a) x = Some b -> step' (Some a) y = Some b) ->
  forall a b, fold_left step xs (Some a) = Some b -> fold_left step' ys (Some a) = Some b.
Proof.
  intros Bs Failure. assert (Fail : forall zs, fold_left step zs None = None).
  { induction zs as [|z zs IH]; [reflexivity|]. cbn [fold_left]. now rewrite Failure. }
  induction Bs as [|x y xs ys P _ IH]; intros Each a b E; [exact E|].
  cbn [fold_left] in E |- *. destruct (step (Some a) x) as [next|] eqn:S; [|rewrite Fail in E; discriminate].
  rewrite (Each x y a next (in_eq _ _) (in_eq _ _) P S). eapply IH; [|exact E].
  intros u v c d U V. apply Each; now right.
Qed.

(** Renewal preserves direct evidence in a function that has no earlier
    renewal readers. *)
Local Lemma plain_renew_func dist md f :
  valid_func md f = true -> CheckRenewProof.body_all CheckRenewProof.no_reader f = true ->
  plain_evidence_func md f = true -> plain_evidence_func (renew_checks_module dist md) (renew_checks_func dist f) = true.
Proof.
  intros V Read Plain. set (g := renew_checks_func dist f). set (md' := renew_checks_module dist md).
  pose proof (CheckRenewProof.func_shape dist f) as Shape. fold g in Shape.
  pose proof (CheckRenewProof.module_shape dist md) as M. fold md' in M.
  destruct (CheckRenewProof.refines_module_queries _ _ M) as (_ & _ & _ & _ & Checked).
  unfold plain_evidence_func in *. rewrite Checked. destruct (module_checked md); [|reflexivity].
  destruct (valid_function_parts _ _ V) as (doms & D & Types & _).
  pose proof (CheckRenewProof.edits_for dist f doms D) as (_ & _ & _ & _ & Bs). fold g in Bs.
  rewrite <- (CheckRenewProof.layout_intervals _ _ _ Bs),D. rewrite D in Plain.
  set (s0 := stage_sources md f doms) in *. set (s1 := stage_sources md' g doms).
  destruct (fold_left _ _ (Some [])) as [out|] eqn:E in Plain; [|discriminate].
  destruct (setjmp_func f) eqn:Sj.
  { assert (Eq : g = f) by (unfold g,renew_checks_func; now rewrite Sj).
    assert (Src : s1 = s0) by (unfold s1,s0,stage_sources; now rewrite Eq,Sj).
    now rewrite Src,Eq,E. }
  assert (Next : forall b c ex res, In b (fn_blocks f) -> In c (fn_blocks g) ->
    CheckRenewProof.block_pair (CheckRenewProof.output_edit dist f g doms) b c ->
    direct_block s0 f (Some ex) b = Some res -> direct_block s1 g (Some ex) c = Some res).
  { intros b c ex res B C (L & Ph & J & Len & P) Step. rewrite direct_block_some in Step |- *.
    assert (Entry : entry_live g ex c = entry_live f ex b).
    { unfold entry_live. destruct Shape as (_ & _ & _ & _ & Blocks).
      rewrite <- Ph, <- L, (CheckRenewProof.refines_incoming _ _ _ Blocks). reflexivity. }
    rewrite Entry, <- Len, <- L. destruct (direct_insts _ _ _ _) as [fs|] eqn:I0 in Step; [|discriminate].
    injection Step as <-. enough (Run : direct_insts s1 (S (length (b_insts b))) (b_insts c)
                                          (entry_live f ex b) = Some fs) by now rewrite Run.
    eapply renewal_direct_replay; [|exact I0]. apply CheckRenewProof.pair_nth; [exact Len|].
      intros n i t Ni Nt. specialize (P _ _ _ Ni Nt). split; [exact (CheckRenewProof.to_shape _ _ _ _ _ _ _ _ P)|].
      eapply CheckRenewProof.point_agrees; try eassumption.
      + exact (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) Read _ B) _ (nth_error_In _ _ Ni)).
      + exact (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) Types _ B) _ (nth_error_In _ _ Ni)).
      + exists c. eauto using nth_error_In. }
  now rewrite (fold_matching_blocks _ (direct_block s0 f) (direct_block s1 g) _ _ Bs ltac:(reflexivity) Next _ _ E).
Qed.

(** A class-A definition must be the only definition of its name. *)
Local Definition unique_at once i :=
  match i with Let q A _ _ => once_has once q | _ => true end.

(** Every proof name that survives reuse had a unique definition before
    reuse. *)
Local Lemma reuse_keeps_proof_names md mode f :
  PizlonateEvidenceProof.unique_proof_defs_func f = true ->
  CheckRenewProof.body_all (unique_at (single_definitions f)) (reuse_checks_func md mode f) = true.
Proof.
  intros H. destruct (CheckReuseProof.function_layout md mode f) as (_ & _ & _ & _ & Bs).
  unfold CheckRenewProof.body_all, PizlonateEvidenceProof.unique_proof_defs_func in *.
  induction Bs as [|b c bs cs (_ & _ & _ & m & once & rep & info & st & fs & Sc) _ IH];
    cbn [forallb] in *; [reflexivity|].
  apply andb_true_iff in H as [Head Tail]. apply andb_true_iff. split; [|now apply IH].
  clear IH Tail. revert Head. induction Sc; cbn [forallb]; intros Input; try exact Input.
  - apply andb_true_iff in Input as [A B]. apply andb_true_iff. auto.
  - repeat rewrite andb_true_iff in *. tauto.
  - apply andb_true_iff in Input as [_ Rest]. apply andb_true_iff in Rest as [Access Tail].
    apply andb_true_iff. split; [|now apply IHSc].
    destruct (CheckReuseProof.reusable_shapes _ _ _ H) as
      [(dst & cls & t & off & ->)|[(dst & off & es & ->)|(w & off & v & ->)]]; tauto.
Qed.

(** Reuse can delete definitions of a name without increasing their count. *)
Local Lemma rows_shorter info n xs ys : CheckReuseProof.row_edits info n xs ys ->
  (length ys <= length xs)%nat.
Proof. induction 1; cbn [length]; lia. Qed.

(** A surviving proof has at least one definition after reuse and at most as
    many as before. *)
Local Lemma reuse_unique md mode f : PizlonateEvidenceProof.unique_proof_defs_func f = true ->
  PizlonateEvidenceProof.unique_proof_defs_func (reuse_checks_func md mode f) = true.
Proof.
  intros H. pose proof (reuse_keeps_proof_names md mode f H) as Old.
  set (g := reuse_checks_func md mode f) in *.
  apply forallb_forall. intros b B. apply forallb_forall. intros i I0.
  pose proof (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) Old _ B) _ I0) as U.
  destruct i as [q k o args| | | | | | | | | |]; try reflexivity. destruct k; try reflexivity.
  change (once_has (single_definitions f) q = true) in U.
  unfold once_has in *. rewrite !CheckReuseProof.lookup_single in *.
  pose proof (rows_shorter _ _ _ _ (CheckReuseProof.function_rows md mode f q)) as Len. fold g in Len.
  pose proof (CheckRenewProof.def_member g b q A o args B I0) as InD.
  assert (Row : In (DInst (Let q A o args)) (CheckReuseProof.rows q (all_defs g))).
  { unfold CheckReuseProof.rows. apply in_map_iff. exists (q,DInst (Let q A o args)).
    split; [reflexivity|]. apply filter_In. split; [exact InD|apply name_eqb_refl]. }
  destruct (CheckReuseProof.rows q (all_defs f)) as [|d [|e ds]]; try discriminate U.
  destruct (CheckReuseProof.rows q (all_defs g)) as [|d' [|e' ds']]; try reflexivity;
    [contradiction|cbn [length] in Len; lia].
Qed.

(** Replacing a check with a renewal keeps its unique proof destination. *)
Local Lemma renew_unique dist f : PizlonateEvidenceProof.unique_proof_defs_func f = true ->
  PizlonateEvidenceProof.unique_proof_defs_func (renew_checks_func dist f) = true.
Proof.
  intro H. pose proof (CheckRenewProof.func_shape dist f) as Shape.
  pose proof (CheckRenewProof.refines_single_definitions _ _ Shape) as Tables.
  destruct Shape as (_ & _ & _ & _ & Bs).
  unfold PizlonateEvidenceProof.unique_proof_defs_func in *. fold (unique_at (single_definitions f)) in H.
  induction Bs as [|b c bs cs (_ & _ & _ & Ins) _ IH]; cbn [forallb] in *; [reflexivity|].
  apply andb_true_iff in H as [Hb Ht]. apply andb_true_iff. split; [|now apply IH].
  induction Ins as [|i t xs ys Sh _ J]; cbn [forallb] in *; [reflexivity|].
  apply andb_true_iff in Hb as [Hi Hx]. apply andb_true_iff. split; [|now apply J].
  destruct Sh as [<-|(? & [h|] & ? & ? & ? & ? & [src d|sl sh dl dh] & ? & -> & ->)];
    try (erewrite CheckRenewProof.refines_once_has by exact Tables; exact Hi).
  { destruct i; try reflexivity. destruct k; try reflexivity. erewrite CheckRenewProof.refines_once_has by exact Tables. exact Hi. }
  all: cbn [CheckRenewProof.new_check]; erewrite CheckRenewProof.refines_once_has by exact Tables; exact Hi.
Qed.

(** Single-source renewal preserves the input restriction on hull and half
    checks. *)
Local Lemma renew_no_hull dist f : dist <> RNHull -> CheckRenewProof.body_all no_hull_or_half f = true ->
  CheckRenewProof.body_all no_hull_or_half (renew_checks_func dist f) = true.
Proof.
  intros D H. destruct (renewal_layout dist f D) as (_ & _ & _ & _ & Bs).
  unfold CheckRenewProof.body_all in *. induction Bs as [|b c bs cs (_ & _ & _ & Ins) _ IH];
    cbn [forallb] in *; [reflexivity|].
  apply andb_true_iff in H as [Hb Ht]. apply andb_true_iff. split; [|now apply IH].
  induction Ins as [|i t xs ys Sh _ J]; cbn [forallb] in *; [reflexivity|].
  apply andb_true_iff in Hb as [Hi Hx]. apply andb_true_iff. split; [|now apply J].
  destruct Sh as [<-|(? & ? & ? & ? & ? & ? & ? & ? & _ & _ & ->)]; auto.
Qed.

(** Plain reuse can redirect an access only when one live fact covers
    its bytes and alignment. Same-distance renewal retains those facts
    when it replaces a check. *)
Lemma schedule_ready_after_renew : forall md,
  Validate.valid md = Some true -> PizlonateEvidenceProof.fresh_checks_module md = true ->
  PizlonateEvidenceProof.unstaged_checks_module md = true ->
  PizlonateEvidenceProof.unique_proof_defs_module md = true ->
  schedule_ready_module (renew_checks_module RNZero (reuse_checks_module RPlain md)) = true.
Proof.
  intros md V F U Q. unfold schedule_ready_module. rewrite (no_check_ahead_after_renew md U).
  set (reused := reuse_checks_module RPlain md).
  pose proof (CheckRenewProof.reuse_checks_preserves_unstaged RPlain md U) as RU. fold reused in RU.
  pose proof (CheckRenewProof.unstaged_implies_no_renew_readers reused RU) as Readers.
  assert (NoHull : CheckRenewProof.all_instructions no_hull_or_half reused = true).
  { eapply CheckRenewProof.all_instructions_impl; [|exact RU].
    intros [q k o args| | | | | | | | | |]; try easy. destruct o; easy. }
  assert (Member : forall it, In it (renew_checks_module RNZero reused) ->
    exists old, In old md /\ it = renew_checks_item RNZero (reuse_checks_item md RPlain old)).
  { intros it I0. apply in_map_iff in I0 as (mid & <- & I0).
    apply in_map_iff in I0 as (old & <- & I0). eauto. }
  cbn [andb]. repeat rewrite andb_true_iff. repeat split; apply forallb_forall; intros it I0;
    destruct (Member it I0) as ([f| | |] & I1 & ->); try reflexivity.
  - apply renew_unique,reuse_unique. exact (proj1 (forallb_forall _ _) Q _ I1).
  - apply renew_no_hull; [discriminate|]. apply (proj1 (forallb_forall _ _) NoHull (IFunc (reuse_checks_func md RPlain f))).
    exact (in_map (reuse_checks_item md RPlain) _ _ I1).
  - pose proof (valid_function_member _ _ V I1) as VF.
    pose proof (proj1 (forallb_forall _ _) F _ I1) as Fresh.
    apply plain_renew_func.
    + apply CheckReuseProof.function_valid; assumption.
    + apply (proj1 (forallb_forall _ _) Readers (IFunc (reuse_checks_func md RPlain f))).
      exact (in_map (reuse_checks_item md RPlain) _ _ I1).
    + apply plain_reuse_func; [exact VF|exact (proj1 (forallb_forall _ _) U _ I1)|exact Fresh].
Qed.

(** ## What the validator reads from a check

    A heap check, a widened check, and a renewal can all establish a
    fact for the same pointer. The validator also inspects the surrounding
    instructions to compute pointer distances, dominators, and block entries. *)

Inductive check_kind :=
| HeapSpan (hi : Z)
| EarlySpan (hi own : Z)
| RenewSpan (hi : Z) (source : name).

(** Each form reconstructs an instruction from its bounds, proof name, and
    pointer. *)
Local Definition check_form q kind lo r al p :=
  match kind with
  | HeapSpan hi => Let q A (Check lo hi r al) [p]
  | EarlySpan hi own => Let q A (CheckAhead lo hi r al own) [p]
  | RenewSpan hi s => Let q A (Renew lo hi r al) [Tmp s;p]
  end.

(** Related instructions may change the check kind, upper bound, or renewal
    source while retaining the underlying pointer. *)
Local Definition shape i t := i = t \/ exists q before lo r al after p,
  i = check_form q before lo r al p /\ t = check_form q after lo r al p.
(** Each instruction retains its position relative to the phis and
    terminator of its block. *)
Local Definition shaped_block := paired_block shape.
(** The validator can use the same block order and function signature on
    both sides. *)
Local Definition shaped_func := paired_func shape.
(** Module items carry this relation through core function bodies. *)
Local Definition shaped_item i t := match i,t with IFunc f,IFunc g => shaped_func f g | _,_ => i = t end.
(** The module comparison pairs the declarations in their original order. *)
Local Definition shaped_module := Forall2 shaped_item.
(** A unique definition can change only when it comes from a rewritten
    instruction. *)
Local Definition shaped_def d e := match d,e with DInst i,DInst t => shape i t | _,_ => d = e end.

(** The three check kinds have the same effect on these structural queries. *)
Local Ltac form_observation := intros; repeat match goal with
  | k : check_kind |- _ => destruct k
  end; reflexivity.
(** The global name of each item survives the pass. *)
Local Lemma refines_defined_name : forall it0 it1,
  shaped_item it0 it1 -> Validate.defined_name it1 = Validate.defined_name it0.
Proof.
  intros it0 it1 H. destruct it0 as [f0 | | |], it1 as [f1 | | |]; simpl in *;
    try (inversion H; reflexivity).
  destruct H as (Hn & _). rewrite Hn. reflexivity.
Qed.

(** The validator sees the same names in the same order when it checks for
    duplicate definitions. *)
Local Lemma refines_unique_names : forall md0 md1,
  shaped_module md0 md1 -> unique_names md1 = unique_names md0.
Proof.
  intros md0 md1 H. unfold unique_names.
  assert (Hf : forall acc,
            fold_left (fun acc it =>
                         let* seen := acc in
                         match Validate.defined_name it with
                         | Some n => if nm_mem n seen then None else Some (nm_add n tt seen)
                         | None => Some seen
                         end) md1 acc =
            fold_left (fun acc it =>
                         let* seen := acc in
                         match Validate.defined_name it with
                         | Some n => if nm_mem n seen then None else Some (nm_add n tt seen)
                         | None => Some seen
                         end) md0 acc).
  { induction H as [|it0 it1 r0 r1 Hit Hrest IH]; intros acc; simpl; [reflexivity|].
    rewrite (refines_defined_name _ _ Hit). apply IH. }
  rewrite Hf. reflexivity.
Qed.

(** A search gives the same answer when its test treats an old check and its
    replacement alike. *)
Local Lemma refines_inst_existsb : forall (p : inst -> bool) is0 is1,
  (forall q ahi lo r al a v,
     p (check_form q a lo r al v) = p (check_form q ahi lo r al v)) ->
  Forall2 shape is0 is1 ->
  existsb p is1 = existsb p is0.
Proof.
  intros p is0 is1 Hp H. induction H as [|i0 i1 r0 r1 Hi Hr IH]; simpl; [reflexivity|].
  rewrite IH. f_equal.
  destruct Hi as [<- | (q & bd & lo & r & al & q1 & v & -> & ->)]; [reflexivity | apply Hp].
Qed.

(** A universal instruction test is invariant when its answer agrees on each
    changed pair. *)
Local Lemma refines_inst_forallb : forall (p : inst -> bool) is0 is1,
  (forall q ahi lo r al a v,
     p (check_form q a lo r al v) = p (check_form q ahi lo r al v)) ->
  Forall2 shape is0 is1 ->
  forallb p is1 = forallb p is0.
Proof.
  intros p is0 is1 Hp H. induction H as [|i0 i1 r0 r1 Hi Hr IH]; simpl; [reflexivity|].
  rewrite IH. f_equal.
  destruct Hi as [<- | (q & bd & lo & r & al & q1 & v & -> & ->)]; [reflexivity | apply Hp].
Qed.

(** A scan collects the same entries when each changed instruction contributes the
    same list. *)
Local Lemma refines_inst_flat_map {X : Type} : forall (g : inst -> list X) is0 is1,
  (forall q ahi lo r al a v,
     g (check_form q a lo r al v) = g (check_form q ahi lo r al v)) ->
  Forall2 shape is0 is1 ->
  flat_map g is1 = flat_map g is0.
Proof.
  intros g is0 is1 Hg H. induction H as [|i0 i1 r0 r1 Hi Hr IH]; simpl; [reflexivity|].
  rewrite IH. f_equal.
  destruct Hi as [<- | (q & bd & lo & r & al & q1 & v & -> & ->)]; [reflexivity | apply Hg].
Qed.

(** Corresponding blocks have the same labels. *)
Local Lemma refines_blocks_labels : forall bs0 bs1,
  Forall2 shaped_block bs0 bs1 -> map b_label bs1 = map b_label bs0.
Proof.
  intros bs0 bs1 H. induction H as [|b0 b1 r0 r1 (Hl & _) _ IH]; simpl; congruence.
Qed.
(** Renewal preserves every instruction that marks a function as variadic. *)
Local Lemma refines_variadic_func : forall f0 f1,
  shaped_func f0 f1 -> variadic_func f1 = variadic_func f0.
Proof.
  intros f0 f1 (_ & _ & Hr & _ & Hbs). unfold variadic_func. rewrite <- Hr. f_equal.
  induction Hbs as [|b0 b1 r0 r1 (_ & _ & _ & His) _ IH]; simpl; [reflexivity|].
  rewrite IH. f_equal. eapply refines_inst_existsb; [|exact His]. form_observation.
Qed.

(** Renewal preserves the instructions that identify a function that calls setjmp. *)
Local Lemma refines_setjmp_func : forall f0 f1,
  shaped_func f0 f1 -> setjmp_func f1 = setjmp_func f0.
Proof.
  intros f0 f1 (_ & _ & _ & _ & Hbs). unfold setjmp_func.
  induction Hbs as [|b0 b1 r0 r1 (_ & _ & _ & His) _ IH]; simpl; [reflexivity|].
  rewrite IH. f_equal. eapply refines_inst_existsb; [|exact His]. form_observation.
Qed.

(** Extended floating-point values cross the same function and block boundaries
    after scheduling. *)
Local Lemma refines_extended_crosses : forall f0 f1,
  shaped_func f0 f1 -> extended_crosses f1 = extended_crosses f0.
Proof.
  intros f0 f1 (_ & _ & Hr & Hps & Hbs). unfold extended_crosses.
  rewrite Hr, Hps. f_equal.
  induction Hbs as [|b0 b1 r0 r1 (_ & Hph & _ & His) _ IH]; simpl; [reflexivity|].
  rewrite Hph, IH. f_equal. f_equal.
  eapply refines_inst_existsb; [|exact His]. form_observation.
Qed.

(** The pass keeps the parameters, phi nodes, and calls that the validator
    inspects for proof-class definitions. *)
Local Lemma refines_proof_class_defs : forall f0 f1,
  shaped_func f0 f1 -> proof_class_defs f1 = proof_class_defs f0.
Proof.
  intros f0 f1 (_ & _ & _ & Hps & Hbs). unfold proof_class_defs.
  rewrite Hps. f_equal.
  induction Hbs as [|b0 b1 r0 r1 (_ & Hph & _ & His) _ IH]; simpl; [reflexivity|].
  rewrite Hph, IH. f_equal. f_equal.
  eapply refines_inst_forallb; [|exact His]. form_observation.
Qed.

(** Each cycle retains the same poll edges. *)
Local Lemma refines_polls_every_cycle : forall f0 f1,
  shaped_func f0 f1 -> polls_every_cycle f1 = polls_every_cycle f0.
Proof.
  intros f0 f1 (_ & _ & _ & _ & Hbs). unfold polls_every_cycle.
  assert (Hg : map (fun b => (b_label b, map edge_label (filter (fun t => negb (is_poll t))
                                                                (jump_targets (b_jump b))))) (fn_blocks f1) =
               map (fun b => (b_label b, map edge_label (filter (fun t => negb (is_poll t))
                                                                (jump_targets (b_jump b))))) (fn_blocks f0)).
  { induction Hbs as [|b0 b1 r0 r1 (Hl & _ & Hj & _) _ IH]; simpl; congruence. }
  rewrite Hg. reflexivity.
Qed.

(** The function declares the same local objects after scheduling. *)
Local Lemma refines_local_objects : forall f0 f1,
  shaped_func f0 f1 -> local_objects f1 = local_objects f0.
Proof.
  intros f0 f1 (_ & _ & _ & _ & Hbs). unfold local_objects.
  induction Hbs as [|b0 b1 r0 r1 (_ & _ & _ & His) _ IH]; simpl; [reflexivity|].
  rewrite IH. f_equal. eapply refines_inst_flat_map; [|exact His]. form_observation.
Qed.

(** Local allocations and local checks keep their original positions, so
    declaration order still satisfies the validator. *)
Local Lemma refines_valid_locals : forall f0 f1,
  shaped_func f0 f1 -> valid_locals f1 = valid_locals f0.
Proof.
  intros f0 f1 Hf.
  pose proof (refines_local_objects _ _ Hf) as Hlo.
  pose proof (refines_setjmp_func _ _ Hf) as Hsj.
  destruct Hf as (_ & _ & _ & _ & Hbs).
  unfold valid_locals. rewrite Hlo, Hsj.
  destruct Hbs as [|e0 e1 r0 r1 He Hr]; [reflexivity|].
  pose proof (Forall2_cons _ _ He Hr) as Hall.
  destruct He as (Hel & _ & _ & Heis).
  assert (Hdecl : forall acc,
            fold_left (fun (acc : list (name * Z) * Z) (i : inst) =>
                         let (ds, j) := acc in
                         match i with
                         | LocalAlloc x _ => (ds ++ [(x, j)], j + 1)
                         | _ => (ds, j + 1)
                         end) (b_insts e1) acc =
            fold_left (fun (acc : list (name * Z) * Z) (i : inst) =>
                         let (ds, j) := acc in
                         match i with
                         | LocalAlloc x _ => (ds ++ [(x, j)], j + 1)
                         | _ => (ds, j + 1)
                         end) (b_insts e0) acc).
  { induction Heis as [|i0 i1 xs ys Hi _ IH]; intros [ds j]; simpl; [reflexivity|].
    destruct Hi as [<- | (q & bd & lo & r & al & q1 & v & -> & ->)]; try apply IH; destruct bd, q1; apply IH. }
  rewrite Hdecl, <- Hel. f_equal. f_equal.
  induction Hall as [|b0 b1 bs0 bs1 (Hl & _ & _ & His) _ IH]; simpl; [reflexivity|].
  rewrite IH. f_equal.
  assert (Hchk : forall acc,
            fold_left (fun (acc : bool * Z) (i : inst) =>
                         let (ok, j) := acc in
                         (ok && match i with
                                | Let _ _ (CheckLocal x _ _ _ _) _ =>
                                    match lookup x (fst (fold_left (fun (acc0 : list (name * Z) * Z) (i0 : inst) =>
                                                                      let (ds, j0) := acc0 in
                                                                      match i0 with
                                                                      | LocalAlloc x0 _ => (ds ++ [(x0, j0)], j0 + 1)
                                                                      | _ => (ds, j0 + 1)
                                                                      end) (b_insts e0) ([], 0))) with
                                    | Some at_ => negb (name_eqb (b_label b1) (b_label e0)) || (at_ <? j)
                                    | None => false
                                    end
                                | _ => true
                                end, j + 1)) (b_insts b1) acc =
            fold_left (fun (acc : bool * Z) (i : inst) =>
                         let (ok, j) := acc in
                         (ok && match i with
                                | Let _ _ (CheckLocal x _ _ _ _) _ =>
                                    match lookup x (fst (fold_left (fun (acc0 : list (name * Z) * Z) (i0 : inst) =>
                                                                      let (ds, j0) := acc0 in
                                                                      match i0 with
                                                                      | LocalAlloc x0 _ => (ds ++ [(x0, j0)], j0 + 1)
                                                                      | _ => (ds, j0 + 1)
                                                                      end) (b_insts e0) ([], 0))) with
                                    | Some at_ => negb (name_eqb (b_label b0) (b_label e0)) || (at_ <? j)
                                    | None => false
                                    end
                                | _ => true
                                end, j + 1)) (b_insts b0) acc).
  { rewrite Hl. induction His as [|i0 i1 xs ys Hi _ IHi]; intros [ok j]; simpl; [reflexivity|].
    destruct Hi as [<- | (q & bd & lo & r & al & q1 & v & -> & ->)]; try apply IHi; destruct bd, q1; apply IHi. }
  rewrite Hchk. reflexivity.
Qed.

(** Every instruction defines the same temporary at the same class as before. *)
Local Lemma refines_temp_defs : forall f0 f1,
  shaped_func f0 f1 -> temp_defs f1 = temp_defs f0.
Proof.
  intros f0 f1 (_ & _ & _ & Hps & Hbs). unfold temp_defs.
  rewrite Hps. f_equal.
  induction Hbs as [|b0 b1 r0 r1 (_ & Hph & _ & His) _ IH]; simpl; [reflexivity|].
  rewrite Hph, IH. f_equal. f_equal.
  eapply refines_inst_flat_map; [|exact His]. form_observation.
Qed.

(** A temporary definition keeps its original block and index. *)
Local Lemma refines_temp_sites : forall f0 f1,
  shaped_func f0 f1 -> temp_sites f1 = temp_sites f0.
Proof.
  intros f0 f1 (_ & _ & _ & Hps & Hbs). unfold temp_sites.
  rewrite Hps.
  set (add := fun (m : nmap (list site)) (n : name) (s : site) =>
                nm_add n (s :: match nm_find n m with Some ss => ss | None => [] end) m).
  assert (Hf : forall m,
            fold_left (fun m b =>
                         let m1 := fold_left (fun m ph => match ph with Phi d _ _ => add m d (SAt (b_label b) (-1)) end)
                                             (b_phis b) m in
                         fst (fold_left (fun (acc : nmap (list site) * Z) ins =>
                                           let (m, j) := acc in
                                           (fold_left (fun m dk => add m (fst dk) (SAt (b_label b) j))
                                                      (inst_temp_defs ins) m, j + 1))
                                        (b_insts b) (m1, 0))) (fn_blocks f1) m =
            fold_left (fun m b =>
                         let m1 := fold_left (fun m ph => match ph with Phi d _ _ => add m d (SAt (b_label b) (-1)) end)
                                             (b_phis b) m in
                         fst (fold_left (fun (acc : nmap (list site) * Z) ins =>
                                           let (m, j) := acc in
                                           (fold_left (fun m dk => add m (fst dk) (SAt (b_label b) j))
                                                      (inst_temp_defs ins) m, j + 1))
                                        (b_insts b) (m1, 0))) (fn_blocks f0) m).
  { induction Hbs as [|b0 b1 r0 r1 (Hl & Hph & _ & His) _ IH]; intros m; simpl; [reflexivity|].
    rewrite <- Hl, Hph.
    assert (Hi : forall acc,
              fold_left (fun (acc : nmap (list site) * Z) ins =>
                           let (m, j) := acc in
                           (fold_left (fun m dk => add m (fst dk) (SAt (b_label b0) j))
                                      (inst_temp_defs ins) m, j + 1)) (b_insts b1) acc =
              fold_left (fun (acc : nmap (list site) * Z) ins =>
                           let (m, j) := acc in
                           (fold_left (fun m dk => add m (fst dk) (SAt (b_label b0) j))
                                      (inst_temp_defs ins) m, j + 1)) (b_insts b0) acc).
    { induction His as [|i0 i1 xs ys Hii _ IHi]; intros [m' j]; simpl; [reflexivity|].
      destruct Hii as [<- | (q & bd & lo & r & al & q1 & v & -> & ->)]; try apply IHi; destruct bd, q1; apply IHi. }
    rewrite Hi. apply IH. }
  apply Hf.
Qed.

(** Each incoming edge retains its origin and poll status. *)
Local Lemma refines_incoming : forall bs0 bs1 l,
  Forall2 shaped_block bs0 bs1 -> incoming bs1 l = incoming bs0 l.
Proof.
  intros bs0 bs1 l H. unfold incoming. f_equal.
  induction H as [|b0 b1 r0 r1 (Hl & _ & Hj & _) _ IH]; simpl; [reflexivity|].
  rewrite Hl, Hj, IH. reflexivity.
Qed.

(** The predecessor list depends only on block labels and jumps. *)
Local Lemma refines_preds_of : forall bs0 bs1 l,
  Forall2 shaped_block bs0 bs1 -> preds_of bs1 l = preds_of bs0 l.
Proof.
  intros bs0 bs1 l H. unfold preds_of.
  induction H as [|b0 b1 r0 r1 (Hl & _ & Hj & _) _ IH]; simpl; [reflexivity|].
  rewrite <- Hj. destruct (mem l (succ_labels (b_jump b0))); simpl; congruence.
Qed.

(** Direct calls and initializer references see the same declarations after
    scheduling. The module also keeps its checked-stage classification. *)
Local Lemma refines_module_queries : forall md0 md1,
  shaped_module md0 md1 ->
  (forall n, func_sig n md1 = func_sig n md0) /\
  (forall s, init_entry_named md1 s = init_entry_named md0 s) /\
  (forall g, first_func_linkage g md1 = first_func_linkage g md0) /\
  (forall g, first_data_linkage g md1 = first_data_linkage g md0) /\
  module_checked md1 = module_checked md0.
Proof.
  intros md0 md1 H.
  repeat split.
  - apply func_sig_ext. intros n. induction H as [|it0 it1 r0 r1 Hit _ [IH A]]; simpl; [auto|].
    destruct it0 as [f0 | | |], it1 as [f1 | | |]; simpl in *;
      try (inversion Hit; subst; rewrite IH, A; split; reflexivity).
    pose proof (refines_variadic_func f0 f1 Hit) as Hv.
    destruct Hit as (Hn & Hlk & Hr & Hps & _).
    rewrite Hn, Hlk, Hr, Hps, Hv, IH, A. split; reflexivity.
  - intros s. induction H as [|it0 it1 r0 r1 Hit _ IH]; simpl; [reflexivity|].
    destruct it0 as [f0 | | |], it1 as [f1 | | |]; simpl in *;
      try discriminate Hit; try (inversion Hit; subst; rewrite ?IH; reflexivity); exact IH.
  - intros g. induction H as [|it0 it1 r0 r1 Hit _ IH]; simpl; [reflexivity|].
    destruct it0 as [f0 | | |], it1 as [f1 | | |]; simpl in *;
      try discriminate Hit; try (inversion Hit; subst; rewrite ?IH; reflexivity).
    destruct Hit as (Hn & Hlk & _). rewrite Hn, Hlk, IH. reflexivity.
  - intros g. induction H as [|it0 it1 r0 r1 Hit _ IH]; simpl; [reflexivity|].
    destruct it0 as [f0 | | |], it1 as [f1 | | |]; simpl in *;
      try discriminate Hit; try (inversion Hit; subst; rewrite ?IH; reflexivity); exact IH.
  - unfold module_checked. induction H as [|it0 it1 r0 r1 Hit _ IH]; simpl; [reflexivity|].
    rewrite IH. f_equal.
    destruct it0 as [f0 | | |], it1 as [f1 | | |]; simpl in *;
      try (inversion Hit; reflexivity).
    destruct Hit as (_ & _ & _ & _ & Hbs).
    induction Hbs as [|b0 b1 xs ys (_ & _ & Hj & His) _ IHb]; simpl; [reflexivity|].
    rewrite Hj, IHb. f_equal. f_equal.
    eapply refines_inst_existsb; [|exact His]. form_observation.
Qed.

(** The module keeps the linkage of each function and data object. *)
Local Lemma refines_local_global : forall md0 md1 g,
  shaped_module md0 md1 -> local_global md1 g = local_global md0 g.
Proof.
  intros md0 md1 g H. destruct (refines_module_queries _ _ H) as (_ & _ & Hf & Hd & _).
  unfold local_global. rewrite Hf, Hd. reflexivity.
Qed.

(** Static initializers refer to the same globals after the pass. *)
Local Lemma refines_valid_data : forall md0 md1 n lk al its,
  shaped_module md0 md1 -> valid_data md1 n lk al its = valid_data md0 n lk al its.
Proof.
  intros md0 md1 n lk al its H.
  destruct (refines_module_queries _ _ H) as (_ & Hi & Hf & _ & _).
  unfold valid_data, data_names_ok, func_named.
  f_equal. f_equal.
  - destruct lk; try reflexivity.
    + destruct its as [|[| |f0| |] [|]]; try reflexivity. rewrite Hf. reflexivity.
    + rewrite (refines_local_global _ _ n H). reflexivity.
  - induction its as [|it rest IH]; simpl; [reflexivity|].
    destruct it; simpl; rewrite ?Hi, IH; reflexivity.
Qed.

(** An alias retains its target, its linkage, and the direct calls that constrain
    its validity. *)
Local Lemma refines_valid_alias : forall md0 md1 n lk tg,
  shaped_module md0 md1 -> valid_alias md1 n lk tg = valid_alias md0 n lk tg.
Proof.
  intros md0 md1 n lk tg H.
  destruct (refines_module_queries _ _ H) as (_ & _ & Hf & Hd & _).
  unfold valid_alias, func_named, data_named. rewrite !Hf, !Hd.
  assert (Hff : forall seen,
            existsb (fun it => match item_name it with
                               | Some g => negb (name_eqb g n) && calls_global it n
                               | None => false
                               end) (first_funcs seen md1) =
            existsb (fun it => match item_name it with
                               | Some g => negb (name_eqb g n) && calls_global it n
                               | None => false
                               end) (first_funcs seen md0)).
  { clear Hf Hd. induction H as [|it0 it1 r0 r1 Hit _ IH]; intros seen; simpl; [reflexivity|].
    destruct it0 as [f0 | | |], it1 as [f1 | | |]; simpl in *;
      try discriminate Hit;
      try (inversion Hit; subst; try (destruct (mem _ seen)); simpl; rewrite ?IH; reflexivity).
    destruct Hit as (Hn & _ & _ & _ & Hbs). rewrite <- Hn.
    destruct (mem (fn_name f0) seen); [apply IH|].
    simpl. rewrite <- Hn, IH. f_equal. f_equal.
    induction Hbs as [|b0 b1 xs ys (_ & _ & _ & His) _ IHb]; simpl; [reflexivity|].
    rewrite IHb. f_equal. eapply refines_inst_existsb; [|exact His]. form_observation. }
  rewrite Hff. reflexivity.
Qed.
(** Corresponding entries in the definition lists have equal keys and structurally
    related definitions. *)
Local Lemma refines_all_defs : forall f0 f1,
  shaped_func f0 f1 ->
  Forall2 (fun x y => fst x = fst y /\ shaped_def (snd x) (snd y))
          (all_defs f0) (all_defs f1).
Proof.
  intros f0 f1 (_ & _ & _ & Hps & Hbs). unfold all_defs.
  rewrite <- Hps. apply Forall2_app.
  - apply HalfCheckProof.Forall2_refl. intros [k d]. split; [reflexivity | destruct d; try reflexivity; left; reflexivity].
  - induction Hbs as [|b0 b1 r0 r1 (_ & Hph & _ & His) _ IH]; simpl; [constructor|].
    apply Forall2_app; [|exact IH].
    rewrite <- Hph. apply Forall2_app.
    + apply HalfCheckProof.Forall2_refl. intros [k d]. split; [reflexivity | destruct d; try reflexivity; left; reflexivity].
    + induction His as [|i0 i1 xs ys Hi _ IHi]; simpl; [constructor|].
      apply Forall2_app; [|exact IHi].
      pose proof Hi as Original. destruct Hi as [<- | (q & bd & lo & r & al & q1 & v & -> & ->)].
      * apply HalfCheckProof.Forall2_refl. intros [k d]. split; [reflexivity | destruct d; try reflexivity; left; reflexivity].
      * destruct bd, q1; cbn [check_form inst_temp_defs flat_map map app fst]; (constructor; [split; [reflexivity | exact Original] | constructor]).
Qed.

(** Filtering for unique keys retains the same positions in both definition lists. *)
Local Lemma refines_single_definitions : forall f0 f1,
  shaped_func f0 f1 ->
  Forall2 (fun x y => fst x = fst y /\ shaped_def (snd x) (snd y))
          (single_definitions f0) (single_definitions f1).
Proof.
  intros f0 f1 Hf.
  pose proof (refines_all_defs _ _ Hf) as Hall.
  assert (Hkeys : map fst (all_defs f0) = map fst (all_defs f1)).
  { clear -Hall. induction Hall as [|x y xs ys [Hxy _] _ IH]; simpl; congruence. }
  unfold single_definitions.
  assert (Hfilt : forall l0 l1,
            Forall2 (fun x y => fst x = fst y /\ shaped_def (snd x) (snd y)) l0 l1 ->
            Forall2 (fun x y => fst x = fst y /\ shaped_def (snd x) (snd y))
                    (filter (fun d => (length (filter (fun d' => name_eqb (fst d) (fst d')) (all_defs f0)) =? 1)%nat) l0)
                    (filter (fun d => (length (filter (fun d' => name_eqb (fst d) (fst d')) (all_defs f1)) =? 1)%nat) l1)).
  { induction 1 as [|x y xs ys [Hxy Hd] _ IH]; simpl; [constructor|].
    rewrite Hxy, (HalfCheckProof.key_count_eq _ _ (fst y) Hkeys).
    destruct (length (filter (fun d' => name_eqb (fst y) (fst d')) (all_defs f0)) =? 1)%nat;
      [constructor; [split; auto | exact IH] | exact IH]. }
  apply Hfilt. exact Hall.
Qed.

(** Looking up a unique name returns related definitions in the two tables. *)
Local Lemma refines_lookup_once : forall once0 once1 n,
  Forall2 (fun x y => fst x = fst y /\ shaped_def (snd x) (snd y)) once0 once1 ->
  match lookup n once0, lookup n once1 with
  | None, None => True
  | Some d0, Some d1 => shaped_def d0 d1
  | _, _ => False
  end.
Proof.
  intros once0 once1 n H. induction H as [|[k0 d0] [k1 d1] r0 r1 [Hk Hd] _ IH]; simpl in *; [exact I|].
  rewrite <- Hk. destruct (name_eqb n k0); [exact Hd | exact IH].
Qed.

(** Each name has a single definition in the output exactly when it has one in the
    input. *)
Local Lemma refines_once_has : forall once0 once1 n,
  Forall2 (fun x y => fst x = fst y /\ shaped_def (snd x) (snd y)) once0 once1 ->
  once_has once1 n = once_has once0 n.
Proof.
  intros once0 once1 n H. pose proof (refines_lookup_once _ _ n H) as Hl.
  unfold once_has. destruct (lookup n once0), (lookup n once1); try contradiction; reflexivity.
Qed.
(** The integer range evaluator follows the same operands and produces the same
    memo entries. *)
Local Lemma refines_oi : forall once0 once1,
  Forall2 (fun x y => fst x = fst y /\ shaped_def (snd x) (snd y)) once0 once1 ->
  forall fuel v k depth m, oi once1 fuel v k depth m = oi once0 fuel v k depth m.
Proof.
  intros once0 once1 Honce. induction fuel as [|f IH]; intros v k depth m; simpl.
  - destruct v; reflexivity.
  - destruct v as [n | c | g]; [|reflexivity | reflexivity].
    destruct (memo_lookup n k m); [reflexivity|].
    destruct (depth <? 32); [|reflexivity].
    pose proof (refines_lookup_once _ _ n Honce) as Hl.
    destruct (lookup n once0) as [d0|], (lookup n once1) as [d1|]; try contradiction; [|reflexivity].
    destruct d0 as [| |i0], d1 as [| |i1]; simpl in Hl; try discriminate; [reflexivity | reflexivity |].
    destruct Hl as [<- | (q & bd & lo & r & al & q1 & p & -> & ->)].
    + destruct i0 as [n' k' o args | | | | | | | | | | ]; [|reflexivity..].
      destruct (name_eqb n' n && class_eqb k' k); [|reflexivity].
      rewrite (HalfCheckProof.op_interval_ext _ _ o args k m (fun v0 k0 m0 => IH v0 k0 (depth + 1) m0)).
      reflexivity.
    + destruct bd, q1; cbn [check_form]; destruct (name_eqb q n && class_eqb A k); reflexivity.
Qed.

(** Operand ranges agree when the evaluator starts with an empty memo table. *)
Local Lemma refines_offset_interval : forall once0 once1 v k,
  Forall2 (fun x y => fst x = fst y /\ shaped_def (snd x) (snd y)) once0 once1 ->
  offset_interval once1 v k = offset_interval once0 v k.
Proof.
  intros once0 once1 v k Honce. unfold offset_interval. rewrite (refines_oi _ _ Honce). reflexivity.
Qed.

(** The guard-chain walker follows the same pointer flights and accumulates the
    same bounds. *)
Local Lemma refines_guard_chain_go : forall once0 once1,
  Forall2 (fun x y => fst x = fst y /\ shaped_def (snd x) (snd y)) once0 once1 ->
  forall fuel p lo hi, guard_chain_go once1 fuel p lo hi = guard_chain_go once0 fuel p lo hi.
Proof.
  intros once0 once1 Honce. induction fuel as [|f IH]; intros p lo hi; simpl; [reflexivity|].
  destruct p as [x | c | g]; [|reflexivity | reflexivity]. f_equal.
  pose proof (refines_lookup_once _ _ x Honce) as Hl.
  destruct (lookup x once0) as [d0|], (lookup x once1) as [d1|]; try contradiction; [|reflexivity].
  destruct d0 as [| |i0], d1 as [| |i1]; simpl in Hl; try discriminate; [reflexivity | reflexivity |].
  destruct Hl as [Eq | Change].
  2: { destruct Change as (q & bd & lo0 & r & al & q1 & p0 & Eq & Et).
       subst i0 i1. destruct bd, q1. all: cbn [check_form]; reflexivity. }
  subst i1.
  destruct i0 as [| d o args lw | | | | | | | | | ]; try reflexivity.
  destruct lw as [|b]; [reflexivity|].
  destruct (flight_term o args b) as [[ov sg]|]; [|reflexivity].
  rewrite (refines_offset_interval _ _ ov L Honce).
  destruct (offset_interval once0 ov L) as [[olo ohi]|]; [|reflexivity].
  destruct (sg =? 1); apply IH.
Qed.

(** The computed chain contains the same base pointers and offset intervals after
    scheduling. *)
Local Lemma refines_guard_chain : forall once0 once1 p,
  Forall2 (fun x y => fst x = fst y /\ shaped_def (snd x) (snd y)) once0 once1 ->
  guard_chain once1 p = guard_chain once0 p.
Proof.
  intros once0 once1 p Honce. unfold guard_chain. apply refines_guard_chain_go; exact Honce.
Qed.

(** The distance computation finds the same first common base in both pointer
    chains. *)
Local Lemma refines_pointer_distance : forall once0 once1 p p1,
  Forall2 (fun x y => fst x = fst y /\ shaped_def (snd x) (snd y)) once0 once1 ->
  pointer_distance once1 p p1 = pointer_distance once0 p p1.
Proof.
  intros once0 once1 p p1 Honce. unfold pointer_distance.
  rewrite !(refines_guard_chain _ _ _ Honce).
  assert (Hext : forall xs,
            first_some (fun e => match exact_base once1 e with
                                 | Some (n, k) =>
                                     first_some (fun e1 => match e1 with
                                                           | (Tmp n1, (k1, k1')) =>
                                                               if name_eqb n1 n && (k1 =? k1') then Some (k - k1) else None
                                                           | _ => None
                                                           end) (guard_chain once0 p1)
                                 | None => None
                                 end) xs =
            first_some (fun e => match exact_base once0 e with
                                 | Some (n, k) =>
                                     first_some (fun e1 => match e1 with
                                                           | (Tmp n1, (k1, k1')) =>
                                                               if name_eqb n1 n && (k1 =? k1') then Some (k - k1) else None
                                                           | _ => None
                                                           end) (guard_chain once0 p1)
                                 | None => None
                                 end) xs).
  { induction xs as [|e xs IH]; cbn [first_some]; [reflexivity|].
    assert (Heb : exact_base once1 e = exact_base once0 e).
    { unfold exact_base. destruct e as [[n|c|g] [k k']]; try reflexivity.
      rewrite (refines_once_has _ _ n Honce). reflexivity. }
    rewrite Heb, IH. reflexivity. }
  apply Hext.
Qed.

Local Opaque guard_chain offset_interval pointer_distance near_offset.
(** The tactic closes comparisons whose two observations reduce to the same
    expression. *)
Local Ltac form_refl := cbn [check_form]; match goal with |- ?x = ?x => reflexivity end.

(** Range guards cover the same accesses after the pass. *)
Local Lemma refines_guard_covers : forall once0 once1 p g lo hi,
  Forall2 (fun x y => fst x = fst y /\ shaped_def (snd x) (snd y)) once0 once1 ->
  guard_covers once1 p g lo hi = guard_covers once0 p g lo hi.
Proof.
  intros once0 once1 p g lo hi Honce. unfold guard_covers.
  destruct g as [gn | |]; [|reflexivity | reflexivity].
  pose proof (refines_lookup_once _ _ gn Honce) as Hl.
  destruct (lookup gn once0) as [d0|], (lookup gn once1) as [d1|]; try contradiction; [|reflexivity].
  destruct d0 as [| |i0], d1 as [| |i1]; simpl in Hl; try discriminate; [reflexivity | reflexivity |].
  destruct Hl as [Eq | Change].
  2: { destruct Change as (q & bd & lo0 & r & al & q1 & p0 & Eq & Et).
       subst i0 i1. destruct bd, q1. all: cbn [check_form]; reflexivity. }
  subst i1.
  destruct i0 as [| | | | | | | | | |]; try form_refl.
  destruct o; try form_refl. destruct args as [|v [|]]; try form_refl.
  destruct v as [n0 | |]; try form_refl.
  rewrite (refines_once_has _ _ n0 Honce), (refines_guard_chain _ _ p Honce). reflexivity.
Qed.

(** The lower-bound search follows the same capability donors. *)
Local Lemma refines_lower_chain : forall once0 once1 fuel p b,
  Forall2 (fun x y => fst x = fst y /\ shaped_def (snd x) (snd y)) once0 once1 ->
  lower_chain once1 fuel p b = lower_chain once0 fuel p b.
Proof.
  intros once0 once1 fuel p b Honce. revert p.
  induction fuel as [|f IH]; intros p; cbn [lower_chain]; [reflexivity|].
  destruct p as [x | |]; [|reflexivity | reflexivity].
  unfold lower_chain at 1 2. fold lower_chain.
  pose proof (refines_lookup_once _ _ x Honce) as Hl.
  destruct (lookup x once0) as [d0|], (lookup x once1) as [d1|]; try contradiction; [|reflexivity].
  destruct d0 as [| |i0], d1 as [| |i1]; simpl in Hl; try discriminate; [reflexivity | reflexivity |].
  destruct Hl as [Eq | Change].
  2: { destruct Change as (q & bd & lo0 & r & al & q1 & p0 & Eq & Et).
       subst i0 i1. destruct bd, q1. all: cbn [check_form]; reflexivity. }
  subst i1.
  destruct i0 as [| ? ? ? fl | | | | | | | | | ]; try form_refl.
  destruct fl as [|d']; [reflexivity | rewrite IH; reflexivity].
Qed.

Local Arguments lower_chain : simpl never.

(** Limit checks retain the same size and lower-bound chain. *)
Local Lemma refines_limit_covers : forall once0 once1 p u lo hi,
  Forall2 (fun x y => fst x = fst y /\ shaped_def (snd x) (snd y)) once0 once1 ->
  limit_covers once1 p u lo hi = limit_covers once0 p u lo hi.
Proof.
  intros once0 once1 p u lo hi Honce. unfold limit_covers.
  destruct u as [un | |]; [|reflexivity | reflexivity].
  pose proof (refines_lookup_once _ _ un Honce) as Hl.
  destruct (lookup un once0) as [d0|], (lookup un once1) as [d1|]; try contradiction; [|reflexivity].
  destruct d0 as [| |i0], d1 as [| |i1]; simpl in Hl; try discriminate; [reflexivity | reflexivity |].
  destruct Hl as [Eq | Change].
  2: { destruct Change as (q & bd & lo0 & r & al & q1 & p0 & Eq & Et).
       subst i0 i1. destruct bd, q1. all: cbn [check_form]; reflexivity. }
  subst i1.
  destruct i0 as [un' k o args | | | | | | | | | |]; try form_refl.
  destruct k; try form_refl. destruct o; try form_refl.
  destruct args as [|v [|]]; try form_refl.
  destruct v as [n0 | |]; try form_refl.
  rewrite (refines_once_has _ _ n0 Honce), (refines_lower_chain _ _ 64 p (Tmp n0) Honce). reflexivity.
Qed.

(** The single-definition tables relate each name to the corresponding
    instruction, parameter, or phi. *)
Local Definition tables := Forall2 (fun x y : name * def => fst x = fst y /\ shaped_def (snd x) (snd y)).

(** Each proof still protects the same pointer, even where renewal added proof
    operands. *)
Local Lemma proof_pointers_same f0 f1 : shaped_func f0 f1 ->
  proof_pointers f1 (single_definitions f1) = proof_pointers f0 (single_definitions f0).
Proof.
  intro H. pose proof (refines_single_definitions _ _ H) as Honce.
  destruct H as (_ & _ & _ & _ & Hbs).
  unfold proof_pointers.
  induction Hbs as [|b0 b1 r0 r1 (_ & _ & _ & His) _ IH]; simpl; [reflexivity|].
  rewrite IH. f_equal.
  induction His as [|i0 i1 xs ys Hi _ IHi]; simpl; [reflexivity|].
  rewrite IHi. f_equal.
  destruct Hi as [<- | (q & bd & lo & r & al & q1 & p & -> & ->)].
  - destruct i0 as [q k o args | | | | | | | | | |]; try reflexivity.
    destruct k; try reflexivity. destruct (proof_pointer o args); [|reflexivity].
    rewrite (refines_once_has _ _ q Honce). reflexivity.
  - destruct bd,q1; cbn [check_form proof_pointer]; rewrite (refines_once_has _ _ q Honce); reflexivity.
Qed.

(** The backward analysis sees the same access needs on both sides of each
    instruction. *)
Local Lemma ahead_step_same once0 once1 ptrs i0 i1 after : tables once0 once1 -> shape i0 i1 ->
  ahead_step once1 ptrs i1 after = ahead_step once0 ptrs i0 after.
Proof.
  intros Honce Hi.
  destruct Hi as [<- | (q & bd & lo & r & al & q1 & p & -> & ->)].
  - unfold ahead_step. destruct (ahead_transparent i0); [|reflexivity].
    destruct (raw_access i0) as [[[[q x] off] r']|]; [|reflexivity].
    destruct (lookup q ptrs) as [p|]; [|reflexivity].
    rewrite (refines_guard_chain _ _ p Honce).
    assert (Hrn : forall es fs0,
              fold_left (raise_need once1 off (fst (access_size_align x))) es fs0 =
              fold_left (raise_need once0 off (fst (access_size_align x))) es fs0).
    { induction es as [|e es IHe]; intros fs0; simpl; [reflexivity|].
      unfold raise_need, exact_base. destruct e as [[n|c|g] [k0 k1]]; try apply IHe.
      rewrite (refines_once_has _ _ n Honce). apply IHe. }
    apply Hrn.
  - destruct bd,q1; reflexivity.
Qed.

(** An unchanged scheduled check receives the same verdict from the two definition
    tables at the same future needs. *)
Local Lemma accepts_same once0 once1 next i0 : tables once0 once1 ->
  ahead_accepts once1 next i0 = ahead_accepts once0 next i0.
Proof.
  intro Honce.
  unfold ahead_accepts. destruct i0 as [q k o args | | | | | | | | | |]; try form_refl.
  destruct k; try form_refl. destruct o; try form_refl.
  destruct args as [|p [|]]; try form_refl.
  rewrite (refines_once_has _ _ q Honce), (refines_guard_chain _ _ p Honce).
  erewrite HalfCheckProof.existsb_ext; [reflexivity|]. intros e.
  unfold exact_base. destruct e as [[n|c|g] [k0 k1]]; try reflexivity.
  rewrite (refines_once_has _ _ n Honce). reflexivity.
Qed.

(** Local getter calls keep both their positions and their links to earlier calls. *)
Local Lemma getters_same md0 md1 f0 f1 doms : shaped_module md0 md1 -> shaped_func f0 f1 ->
  repeated_getters md1 f1 doms (single_definitions f1) = repeated_getters md0 f0 doms (single_definitions f0).
Proof.
  intros Hmd Hf. pose proof (refines_single_definitions _ _ Hf) as Honce.
  destruct Hf as (_ & _ & _ & _ & Hbs).
  unfold repeated_getters.
    assert (Hsites :
              flat_map (fun b =>
                          snd (fold_left (fun (acc : Z * list (name * Z * name * name)) (i : inst) =>
                                            let (j, ss) := acc in
                                            (j + 1, match i with
                                                    | Let d P Copy [Global g] =>
                                                        if local_global md1 g then ss ++ [(b_label b, j, d, g)] else ss
                                                    | _ => ss
                                                    end)) (b_insts b) (0, []))) (fn_blocks f1) =
              flat_map (fun b =>
                          snd (fold_left (fun (acc : Z * list (name * Z * name * name)) (i : inst) =>
                                            let (j, ss) := acc in
                                            (j + 1, match i with
                                                    | Let d P Copy [Global g] =>
                                                        if local_global md0 g then ss ++ [(b_label b, j, d, g)] else ss
                                                    | _ => ss
                                                    end)) (b_insts b) (0, []))) (fn_blocks f0)).
    { induction Hbs as [|b0 b1 r0 r1 (Hl & _ & _ & His) _ IH]; simpl; [reflexivity|].
      rewrite IH. f_equal. f_equal. rewrite <- Hl.
      assert (Hfi : forall acc,
                fold_left (fun (acc : Z * list (name * Z * name * name)) (i : inst) =>
                             let (j, ss) := acc in
                             (j + 1, match i with
                                     | Let d P Copy [Global g] =>
                                         if local_global md1 g then ss ++ [(b_label b0, j, d, g)] else ss
                                     | _ => ss
                                     end)) (b_insts b1) acc =
                fold_left (fun (acc : Z * list (name * Z * name * name)) (i : inst) =>
                             let (j, ss) := acc in
                             (j + 1, match i with
                                     | Let d P Copy [Global g] =>
                                         if local_global md0 g then ss ++ [(b_label b0, j, d, g)] else ss
                                     | _ => ss
                                     end)) (b_insts b0) acc).
      { induction His as [|i0 i1 xs ys Hi _ IHi]; intros [j ss]; simpl; [reflexivity|].
        destruct Hi as [<- | (q & bd & lo & r & al & q1 & p & -> & ->)]; [|destruct bd,q1; apply IHi].
        destruct i0 as [d k o args | | | | | | | | | |]; try apply IHi.
        destruct k; try apply IHi. destruct o; try apply IHi.
        destruct args as [|[| | g] [|]]; try apply IHi.
        rewrite (refines_local_global _ _ g Hmd). apply IHi. }
      apply Hfi. }
    rewrite Hsites.
    set (all_sites := flat_map (fun b =>
                          snd (fold_left (fun (acc : Z * list (name * Z * name * name)) (i : inst) =>
                                            let (j, ss) := acc in
                                            (j + 1, match i with
                                                    | Let d P Copy [Global g] =>
                                                        if local_global md0 g then ss ++ [(b_label b, j, d, g)] else ss
                                                    | _ => ss
                                                    end)) (b_insts b) (0, []))) (fn_blocks f0)).
    generalize all_sites at 2 4.
    intros xs. induction xs as [|[[[l i] d] g] rest IH]; simpl; [reflexivity|].
    rewrite (refines_once_has _ _ d Honce), IH. reflexivity.
Qed.

(** ## Guaranteed accesses on forward edges

    A need records the greatest byte offset that a later access reaches.
    The validator may keep a larger need than the scheduler because its
    transfer function recognizes more instructions. *)

(** A table entry witnesses every required upper bound up to the one it
    records. *)
Local Definition needed n h (fs : facts) :=
  exists hi, lookup n fs = Some hi /\ h <= hi.
(** One table covers another when it witnesses every bound that the other
    table requires. *)
Local Definition needs_le (fs gs : facts) := forall n h, needed n h fs -> needed n h gs.

(** An empty need table makes no claims about future accesses. *)
Local Lemma needs_empty gs : needs_le [] gs.
Proof. intros n h (hi & E & _). discriminate. Qed.

(** Deleting a temporary removes its needs and preserves the bounds for
    other names. *)
Local Lemma need_del_fs n h d fs : needed n h (del d fs) <-> n <> d /\ needed n h fs.
Proof.
  unfold needed. split.
  - intros (hi & E & Le). rewrite Doomed.lookup_del in E. destruct (name_eqb n d) eqn:Same; [discriminate|].
    split; [intros ->; now rewrite name_eqb_refl in Same|eauto].
  - intros (Ne & hi & E & Le). exists hi. rewrite Doomed.lookup_del.
    destruct (name_eqb n d) eqn:Same; [apply term_eqb_eq in Same; contradiction|auto].
Qed.

(** Raising a single base preserves the order between two tables of needs. *)
Local Lemma need_raise_step once off size e fs gs : needs_le fs gs ->
  needs_le (raise_need once off size fs e) (raise_need once off size gs e).
Proof.
  intros Rel n h (u & H & Le). unfold raise_need in H |- *.
  destruct (exact_base once e) as [[d k]|]; [|apply Rel; exists u; auto].
  destruct (_ && _); [|apply Rel; exists u; auto]. set (v := k+off+size) in *.
  destruct (name_eqb n d) eqn:Same.
  - apply term_eqb_eq in Same. subst d.
    destruct (lookup n fs) as [a|] eqn:A; [destruct (v <=? a) eqn:VA|];
      rewrite ?lookup_put_same, ?A in H; injection H as <-.
    + destruct (Rel n a ltac:(exists a; split; [exact A|lia])) as (b & B & AB).
      rewrite B. apply Z.leb_le in VA. rewrite (proj2 (Z.leb_le v b) ltac:(lia)).
      exists b. split; [exact B|lia].
    + unfold needed. destruct (lookup n gs) as [b|] eqn:B; [destruct (v <=? b) eqn:VB|];
        rewrite ?lookup_put_same; try (apply Z.leb_le in VB); eauto with zarith.
    + unfold needed. destruct (lookup n gs) as [b|] eqn:B; [destruct (v <=? b) eqn:VB|];
        rewrite ?lookup_put_same; try (apply Z.leb_le in VB); eauto with zarith.
  - assert (Old : lookup n fs = Some u).
    { destruct (lookup d fs) as [a|]; [destruct (v <=? a)|]; try (rewrite lookup_put,Same in H); exact H. }
    destruct (Rel n h (ex_intro _ u (conj Old Le))) as (b & B & Hb). exists b.
    destruct (lookup d gs) as [a|]; [destruct (v <=? a)|]; rewrite ?lookup_put, ?Same; auto.
Qed.

(** Raising every base of a pointer preserves the same order. *)
Local Lemma need_raise once off size es fs gs : needs_le fs gs ->
  needs_le (fold_left (raise_need once off size) es fs) (fold_left (raise_need once off size) es gs).
Proof. revert fs gs. induction es; cbn [fold_left]; auto using need_raise_step. Qed.

(** A bound that every successor guarantees also bounds their minimum from
    below. *)
Local Lemma meet_lower n h rest h0 : h <= h0 -> Forall (needed n h) rest ->
  exists u, Doomed.meet_fold n rest (Some h0) = Some u /\ h <= u.
Proof.
  intros H All. revert h0 H. induction All as [|fs rest (hi & L & Le) _ IH]; intros h0 H.
  - exists h0. split; auto.
  - unfold Doomed.meet_fold. cbn [fold_left]. rewrite L. apply IH. lia.
Qed.

(** The meet records the minimum found for a name in the first successor's
    table. *)
Local Lemma meet_lookup n fs rest hi u :
  lookup n fs = Some hi -> Doomed.meet_fold n rest (Some hi) = Some u ->
  lookup n (ahead_meet (fs::rest)) = Some u.
Proof.
  induction fs as [|[k v] fs IH]; [discriminate|]. cbn [lookup fst snd]. intros L Run.
  cbn [ahead_meet flat_map fst snd]. change (fold_left _ rest (Some v)) with (Doomed.meet_fold k rest (Some v)).
  destruct (name_eqb n k) eqn:Same.
  - apply term_eqb_eq in Same; subst k. injection L as ->. rewrite Run. cbn [app lookup]. now rewrite name_eqb_refl.
  - destruct (Doomed.meet_fold k rest (Some v)); cbn [app lookup]; rewrite ?Same; now apply IH.
Qed.

(** An output member has an input partner whenever two lists correspond. *)
Local Lemma member_right {X Y} (R : X -> Y -> Prop) xs ys y : Forall2 R xs ys ->
  In y ys -> exists x, In x xs /\ R x y.
Proof.
  intros P. induction P as [|a b xs ys H T IH]; intros I0; [contradiction|].
  destruct I0 as [<-|I0]; [exists a; auto using in_eq|].
  destruct (IH I0) as (x & I0' & Rx). exists x. auto using in_cons.
Qed.

(** Strengthening every successor's needs preserves the bounds guaranteed at
    their branch. *)
Local Lemma meet_le xs ys : Forall2 needs_le xs ys -> needs_le (ahead_meet xs) (ahead_meet ys).
Proof.
  intros R n h (u & L & Le). destruct (Doomed.meet_found _ _ _ L) as [Non All].
  assert (Needs : Forall (needed n h) ys).
  { induction R as [|fs gs xs ys Rel T IH]; constructor.
    - apply Rel. destruct (All fs (in_eq _ _)) as (v & V & U). exists v. split; [exact V|lia].
    - apply Forall_forall. intros g G. destruct (member_right _ _ _ g T G) as (f & F & FG).
      apply FG. destruct (All f (in_cons _ _ _ F)) as (v & V & U). exists v. split; [exact V|lia]. }
  destruct R as [|fs gs xs ys R T]; [contradiction|].
  inversion Needs as [|? ? (v & V & Hv) N]; subst. destruct (meet_lower n h ys v Hv N) as (w & W & Le').
  exists w. split; auto. now apply (meet_lookup n gs ys v).
Qed.

(** Removing the bases defined by phis preserves the order between entry
    needs. *)
Local Lemma phis_le phs fs gs : needs_le fs gs -> needs_le (phis_end_needs phs fs) (phis_end_needs phs gs).
Proof.
  revert fs gs. induction phs as [|[d k ps] phs IH]; intros fs gs Rel; [exact Rel|].
  apply IH. intros n h H. apply need_del_fs in H as [Ne H]. apply need_del_fs. auto.
Qed.

(** An instruction occurs in a function when one of its blocks contains it. *)
Local Definition occurs := CheckRenewProof.occurs.

(** A key with at least one entry and only one possible value returns that
    value. *)
Local Lemma lookup_unambiguous {X} n (v : X) xs : In (n,v) xs ->
  (forall w, In (n,w) xs -> w = v) -> lookup n xs = Some v.
Proof.
  induction xs as [|[k x] xs IH]; intros H Unique; [contradiction|].
  cbn [lookup]. destruct (name_eqb n k) eqn:Eq.
  - apply term_eqb_eq in Eq. subst k. f_equal. apply Unique. now left.
  - apply IH; [destruct H as [E|H]; [injection E as -> _; now rewrite name_eqb_refl in Eq|exact H]|].
    intros w I0. apply Unique. now right.
Qed.

(** A proof-pointer entry comes from a unique proof definition in the
    function body. *)
Local Lemma collect_pointer f q p : In (q,p) (proof_pointers f (single_definitions f)) <->
  exists o args, occurs f (Let q A o args) /\ once_has (single_definitions f) q = true /\
                 proof_pointer o args = Some p.
Proof.
  unfold proof_pointers,occurs,CheckRenewProof.occurs. split.
  - intros H. apply in_flat_map in H as (b & B & H). apply in_flat_map in H as (i & I0 & H).
    destruct i as [d k o args| | | | | | | | | |]; try contradiction. destruct k; try contradiction.
    destruct (proof_pointer o args) as [w|] eqn:Ptr; [|contradiction].
    destruct (once_has _ d) eqn:One; [|contradiction]. destruct H as [E|[]]. injection E as -> ->. eauto 7.
  - intros (o & args & (b & B & I0) & One & Ptr).
    apply in_flat_map. exists b. split; auto. apply in_flat_map. exists (Let q A o args).
    split; auto. rewrite Ptr,One. now left.
Qed.

(** Every pointer that the scheduler finds for a proof has the same entry in
    the validator's table. *)
Local Lemma proven_lookup f q p :
  nm_find q (build_proven (single_definitions f) (fn_blocks f)) = Some p ->
  lookup q (proof_pointers f (single_definitions f)) = Some p.
Proof.
  set (once := single_definitions f). set (ptrs := proof_pointers f once).
  assert (Good : forall b, In b (fn_blocks f) -> forall i, In i (b_insts b) ->
    forall m, (forall n v, nm_find n m = Some v -> In (n,v) ptrs) ->
    forall n v, nm_find n
      (match i with Let d A o args =>
         match sched_proven_pointer o args with Some w => if once_has once d then nm_add d w m else m
                                           | None => m end | _ => m end) = Some v -> In (n,v) ptrs).
  { intros b B [d k o args| | | | | | | | | |fm fins fouts] I0 m Prev n val; try apply Prev. destruct k; try apply Prev.
    destruct (sched_proven_pointer o args) as [w|] eqn:S; [|apply Prev].
    destruct (once_has once d) eqn:One; [|apply Prev]. rewrite nm_find_add.
    destruct (name_eqb n d) eqn:N; [|apply Prev]. apply term_eqb_eq in N. subst n. intros E. injection E as <-.
    apply collect_pointer. exists o,args. split; [exists b; auto|]. split; auto.
    destruct o; try discriminate; exact S. }
  assert (Found : forall n v, nm_find n (build_proven once (fn_blocks f)) = Some v -> In (n,v) ptrs).
  { unfold build_proven. apply CheckReuseProof.fold_members.
    - intros n v E. now rewrite nm_find_empty in E.
    - intros b B m H. apply CheckReuseProof.fold_members; [exact H|]. intros i I0. exact (Good b B i I0). }
  intro E. specialize (Found _ _ E). apply lookup_unambiguous; auto.
  intros w W. apply collect_pointer in Found as (o & args & (b & B & I0) & One & P).
  apply collect_pointer in W as (o' & args' & (c & C & I1) & _ & P').
  pose proof (HalfCheckProof.once_unique_def _ _ _ _ One
    (CheckRenewProof.def_member _ _ _ _ _ _ B I0) (CheckRenewProof.def_member _ _ _ _ _ _ C I1)) as Eq.
  injection Eq as -> ->. congruence.
Qed.

(** A well-typed instruction that the scheduler crosses also permits the
    validator to carry anticipated needs. *)
Local Lemma crossable_transparent md ds i : valid_inst md ds i = true ->
  crossable i = true -> ahead_transparent i = true.
Proof.
  intros V X. destruct i as [d k o args| | | | | | | | | |]; try exact X; try reflexivity; try discriminate.
  destruct k,o; cbn [crossable crossable_op] in X; try discriminate;
    cbn [ahead_transparent evidence_preserving]; rewrite ?andb_true_r; try exact X; try reflexivity;
    try (rewrite X; reflexivity);
    cbn [valid_inst op_result_ok class_eqb] in V; rewrite ?andb_false_r in V; try discriminate.
  all: unfold ahead_transparent; cbn [evidence_preserving]; now rewrite ?X, ?andb_true_r.
Qed.

(** The validator recognizes the same access width and offset for each
    access the scheduler finds. *)
Local Lemma sched_raw i q x off : sched_heap_access i = Some (q,x,off) ->
  exists r, raw_access i = Some (q,x,off,r).
Proof.
  destruct i as [dst k o args| | | | | | | | | |]; try discriminate.
  - destruct o; try discriminate; destruct args as [|[a| |] [|v vs]]; try discriminate;
      destruct k; try discriminate; intro E; injection E as <- <- <-; eexists; reflexivity.
  - destruct a; try discriminate. intro E; injection E as <- <- <-; eexists; reflexivity.
Qed.

(** Deleting an absent name leaves the need table unchanged. *)
Local Lemma del_absent n fs : lookup n fs = None -> del n fs = fs.
Proof.
  induction fs as [|[k v] fs IH]; [reflexivity|]. cbn [lookup]. unfold del. cbn [filter fst].
  rewrite (name_eqb_sym k n). destruct (name_eqb n k); [discriminate|].
  intros H. cbn [negb]. f_equal. now apply IH.
Qed.

(** The scheduler and validator discard the same redefined base when they
    cross an instruction. *)
Local Lemma sched_kill i fs : crossable i = true ->
  (match first_some (fun dk : name * class =>
     match lookup (fst dk) fs with Some _ => Some (fst dk) | None => None end) (inst_temp_defs i) with
   | Some d => del d fs | None => fs end) =
  match sched_defines i with Some d => del d fs | None => fs end.
Proof.
  destruct i; try reflexivity; try discriminate;
    cbn [inst_temp_defs first_some fst sched_defines]; destruct (lookup d fs) eqn:L; try reflexivity;
    intros; symmetry; now apply del_absent.
Qed.

(** Every bound propagated through one scheduler step survives the
    validator's backward step. *)
Local Lemma need_before_le md f i fs gs : valid_inst md (temp_defs f) i = true ->
  needs_le fs gs -> needs_le (need_before (single_definitions f)
     (build_proven (single_definitions f) (fn_blocks f)) i fs)
    (ahead_step (single_definitions f) (proof_pointers f (single_definitions f)) i gs).
Proof.
  intros V Rel. unfold need_before,ahead_step. destruct (crossable i) eqn:X; [|apply needs_empty].
  rewrite (crossable_transparent _ _ _ V X), (sched_kill _ _ X).
  assert (Kill : needs_le (match sched_defines i with Some d => del d fs | None => fs end)
                          (match sched_defines i with Some d => del d gs | None => gs end)).
  { destruct (sched_defines i) as [dst|]; [|exact Rel]. intros n h H. apply need_del_fs in H as [Ne H]. apply need_del_fs; auto. }
  destruct (sched_heap_access i) as [[[q x] off]|] eqn:S.
  - destruct (sched_raw _ _ _ _ S) as (r & ->).
    destruct (nm_find _ _) as [p|] eqn:P.
    + rewrite (proven_lookup _ _ _ P). apply need_raise, Kill.
    + destruct (lookup q _) as [p|]; [|exact Kill].
      intros n h H. destruct (Kill _ _ H) as (u & U & Le).
      destruct (Doomed.raise_keeps (single_definitions f) off (fst (access_size_align x)) (guard_chain (single_definitions f) p) _ _ _ U) as (v & V1 & Le'). exists v. split; auto; lia.
  - destruct (raw_access i) as [[[[q x] off] r]|]; [|exact Kill].
    destruct (lookup q _) as [p|]; [|exact Kill]. intros n h H. destruct (Kill _ _ H) as (u & U & Le).
    destruct (Doomed.raise_keeps (single_definitions f) off (fst (access_size_align x)) (guard_chain (single_definitions f) p) _ _ _ U) as (v & V1 & Le'). exists v. split; auto; lia.
Qed.

(** A widened check preserves its proof name and the fields that identify
    the accessed pointer. *)
Local Lemma widening_shape i t : widening i t -> shape i t.
Proof.
  intros [E|(q & lo & hi & r & al & p & h & -> & -> & _)].
  - now left.
  - right. exists q,(HeapSpan hi),lo,r,al,(EarlySpan h hi),p. auto.
Qed.

(** A weaker instruction relation also holds across the same function
    layout. *)
Local Lemma func_weaken (rel rel' : inst -> inst -> Prop) f g :
  (forall i t, rel i t -> rel' i t) -> paired_func rel f g -> paired_func rel' f g.
Proof.
  intros Convert (N & L & R & P & Bs). repeat split; auto.
  induction Bs as [|b c xs ys (Lab & Ph & J & Ins) _ IH]; constructor; auto.
  repeat split; auto. exact (CheckRenewProof.pair_weaken _ _ _ _ Convert Ins).
Qed.

(** The largest anticipated bound comes from one of the candidate bases. *)
Local Lemma max_is_member xs h : max_z_list xs = Some h -> In h xs.
Proof.
  revert h. induction xs as [|v xs IH]; intro h; [discriminate|]. cbn [max_z_list].
  destruct (max_z_list xs) as [u|] eqn:M; intros E; injection E as <-; [|now left].
  destruct (Z.max_spec v u) as [[L ->]|[L ->]]; [right; apply IH; reflexivity|now left].
Qed.

(** A well-formed anticipated check identifies the proof whose upper bound
    needs justification. *)
Local Definition early_name (i : inst) : option name :=
  match i with Let q A (CheckAhead _ _ _ _ _) [_] => Some q | _ => None end.

(** A block has a recorded justification when the backward scan lists each
    anticipated check it contains. *)
Local Definition recorded (ins : list inst) (js : list name) :=
  forall i q, In i ins -> early_name i = Some q -> In q js.

(** A base that justifies the scheduler's chosen bound also satisfies the
    validator's acceptance test. *)
Local Lemma widened_accepts once next acc i larger q :
  CheckRenewProof.plain_op i = true -> unique_at once i = true ->
  (forall fs, next = Some fs -> needs_le fs larger) ->
  early_name (widened_inst once next acc i) = Some q ->
  ahead_accepts once larger (widened_inst once next acc i) = Some q.
Proof.
  intros Plain Unique Rel. destruct i as [d k o args| | | | | | | | | |]; try discriminate.
  destruct k; try discriminate. destruct o; try discriminate.
  destruct args as [|p [|]], next as [fs|], acc as [|a more]; try discriminate.
  cbn [widened_inst]. destruct (crossable a); [|discriminate].
  destruct (max_z_list _) as [h|] eqn:M; [|discriminate].
  destruct (_ && _); [|discriminate]. intros E. injection E as <-.
  cbn [ahead_accepts]. change (once_has once d = true) in Unique. rewrite Unique.
  apply max_is_member in M. apply in_flat_map in M as (e & InE & M).
  destruct (exact_base once e) as [[b k]|] eqn:Base; [|contradiction].
  destruct (near_offset k && near_offset (k+lo)) eqn:Near; [|contradiction].
  destruct (lookup b fs) as [u|] eqn:L; [|contradiction]. destruct M as [<-|[]].
  destruct (Rel fs eq_refl b u (ex_intro _ u (conj L (Z.le_refl _)))) as (v & V & Le).
  assert (Find : existsb (fun e => match exact_base once e with
    | Some (n,j) => near_offset j && near_offset (j+lo) &&
       match lookup n larger with Some y => j + (u-k) <=? y | None => false end
    | None => false end) (guard_chain once p) = true).
  { apply existsb_exists. exists e. split; auto. rewrite Base,Near,V. apply Z.leb_le; lia. }
  now rewrite Find.
Qed.

(** The backward block walk records each widened check while preserving the
    needs passed to earlier instructions. *)
Local Lemma need_walk_cert md f g :
  shaped_func f g ->
  let once := single_definitions f in let once' := single_definitions g in
  let proven := build_proven once (fn_blocks f) in let ptrs := proof_pointers g once' in
  forall ris fs next acc larger nx js,
  (forall i, In i ris -> valid_inst md (temp_defs f) i = true /\
    CheckRenewProof.plain_op i = true /\ unique_at once i = true) ->
  needs_le fs larger -> (forall small, next = Some small -> needs_le small nx) ->
  exists prefix, snd (need_walk once proven ris fs next acc) = prefix ++ acc /\
    let result := ahead_insts once' ptrs (rev prefix) larger nx js in
    needs_le (fst (need_walk once proven ris fs next acc)) (fst result) /\
    incl js (snd result) /\ recorded prefix (snd result).
Proof.
  intros Shape once once' proven ptrs ris. induction ris as [|i ris IH]; intros fs next acc larger nx js Body Rel N.
  - exists []. split; [reflexivity|]. split; auto. split; [apply incl_refl|intros z q []].
  - set (t := widened_inst once next acc i).
    set (names := match ahead_accepts once' nx t with Some q => q::js | None => js end).
    destruct (Body i (in_eq _ _)) as (V & P & U).
    assert (Incl : incl js names) by (unfold names; destruct (ahead_accepts _ _ _); auto using incl_tl,incl_refl).
    assert (Head : forall q, early_name t = Some q -> In q names).
    { intros q Eq. unfold names. rewrite (accepts_same once once' nx t (refines_single_definitions _ _ Shape)).
      unfold t. rewrite (widened_accepts once next acc i nx q P U N Eq). now left. }
    assert (Before : needs_le (need_before once proven i fs) (ahead_step once' ptrs t larger)).
    { unfold ptrs,once'. rewrite (proof_pointers_same _ _ Shape).
      rewrite (ahead_step_same once once' _ i t larger (refines_single_definitions _ _ Shape)
        (widening_shape _ _ (widened_point _ _ _ _))). apply (need_before_le md f); auto. }
    destruct (IH _ (Some fs) (t::acc) _ larger names ltac:(intros j J; apply Body; now right)
      Before ltac:(intros small E; now injection E as <-)) as (prefix & Out & Smaller & Inc & Cert).
    exists (prefix ++ [t]). cbn [need_walk]. fold t. rewrite <- app_assoc. split; [exact Out|].
    rewrite rev_app_distr. cbn [rev app ahead_insts]. fold names. split; [exact Smaller|].
    split; [eapply incl_tran; eassumption|]. intros j q J Q. apply in_app_or in J as [J|[<-|[]]];
      [exact (Cert _ _ J Q)|now apply Inc,Head].
Qed.

(** The block-position index returns the same position as a search in the
    list of labels. *)
Local Lemma block_pos_eq bs n start : nm_find n (build_block_pos bs start) = index_of n (map b_label bs) start.
Proof.
  revert start. induction bs as [|b bs IH]; intros start; [apply nm_find_empty|].
  cbn [build_block_pos map index_of]. rewrite nm_find_add, IH. reflexivity.
Qed.

(** The validator's entry at each processed block covers the needs that the
    scheduler saved there. *)
Local Definition entries_le (m : nmap facts) (tab : list (name*facts)) :=
  forall l fs, nm_find l m = Some fs -> exists gs, lookup l tab = Some gs /\ needs_le fs gs.

(** At a branch, the validator covers every need that the scheduler carries
    across all its forward edges. *)
Local Lemma carried_le bs b m tab : In b bs -> entries_le m tab ->
  needs_le
    (ahead_meet (map (carried_edge (build_block_pos bs 0)
       (match nm_find (b_label b) (build_block_pos bs 0) with Some j => j | None => 0%nat end) m)
       (jump_targets (b_jump b))))
    (ahead_meet (map (ahead_edge (map b_label bs) (index_of (b_label b) (map b_label bs) 0) tab)
       (jump_targets (b_jump b)))).
Proof.
  intros B Rel. assert (Hit : forall labels n start, In n labels -> exists j, index_of n labels start = Some j).
  { induction labels as [|l ls IH]; intros n start H; [contradiction|].
    cbn [index_of]. destruct (name_eqb n l) eqn:L; [eauto|]. apply IH.
    destruct H as [<-|H]; [now rewrite name_eqb_refl in L|exact H]. }
  destruct (Hit _ _ 0%nat (in_map b_label _ _ B)) as [here Here]. apply meet_le. induction (jump_targets (b_jump b)) as [|t ts IH]; constructor; auto.
  destruct t as [l|l]; [|apply needs_empty]. unfold carried_edge,ahead_edge. rewrite !block_pos_eq.
  destruct (index_of l _ _) as [there|]; [|apply needs_empty].
  destruct (nm_find l m) as [fs|] eqn:L; [|apply needs_empty]. destruct (Rel _ _ L) as (gs & -> & R).
  rewrite Here. destruct (here <? there)%nat; auto using needs_empty.
Qed.

(** The validator records all anticipated checks introduced by widening,
    including those justified across a branch. *)
Local Lemma widened_ahead md f :
  valid_func md f = true -> CheckRenewProof.body_all CheckRenewProof.plain_op f = true ->
  PizlonateEvidenceProof.unique_proof_defs_func f = true ->
  let g := widened_func f in forall b, In b (fn_blocks g) ->
    recorded (b_insts b) (ahead_justified g (single_definitions g)).
Proof.
  intros V Plain Unique g. pose proof (func_weaken _ _ _ _ widening_shape (widened_layout f)) as Shape.
  fold g in Shape. destruct (valid_function_parts _ _ V) as (_ & _ & Types & _).
  assert (Body : forall b i, In b (fn_blocks f) -> In i (b_insts b) ->
    valid_inst md (temp_defs f) i = true /\ CheckRenewProof.plain_op i = true /\
    unique_at (single_definitions f) i = true).
  { intros b i B I0. repeat split; [apply (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) Types _ B) _ I0)
      |apply (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) Plain _ B) _ I0)
      |exact (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) Unique _ B) _ I0)]. }
  unfold widened_func in g. destruct (_ || negb _) eqn:Skip.
  { intros b B i q I0 E. destruct (Body _ _ B I0) as (_ & P & _).
    destruct i as [d k o args| | | | | | | | | |]; try discriminate.
    destruct k,o; discriminate. }
  set (bs := fn_blocks f) in *.
  set (once := single_definitions f) in *. set (ptrs := proof_pointers g (single_definitions g)).
  set (pos := build_block_pos bs 0). set (proven := build_proven once bs).
  set (step := widened_block once proven pos).
  set (check := ahead_block (map b_label bs) (single_definitions g) ptrs).
  set (cert := fun st : nmap facts * list block =>
    let verdict := fold_left check (rev (snd st)) ([],[]) in
    entries_le (fst st) (fst verdict) /\
    forall c, In c (snd st) -> recorded (b_insts c) (snd verdict)).
  assert (Done : cert (fold_left step (rev bs) (nm_empty,[]))).
  { apply CheckReuseProof.fold_members.
    - split; [intros l fs E; now rewrite nm_find_empty in E|intros b []].
    - intros b B [entries blocks] H. apply (proj2 (in_rev _ _)) in B.
      unfold cert in *. cbn [fst snd] in *. unfold step,widened_block.
      set (out := ahead_meet (map (carried_edge pos
        (match nm_find (b_label b) pos with Some j => j | None => 0%nat end) entries) (jump_targets (b_jump b)))).
      destruct (fold_left check (rev blocks) ([],[])) as [tab js] eqn:Tab.
      destruct H as [Maps Rec]. cbn [fst snd] in Maps,Rec.
      set (larger := ahead_meet (map (ahead_edge (map b_label bs) (index_of (b_label b) (map b_label bs) 0)
                                                tab) (jump_targets (b_jump b)))).
      destruct (need_walk_cert md f g Shape (rev (b_insts b)) out None [] larger [] js
        ltac:(intros i I0; apply (Body b i B); now apply (proj2 (in_rev _ _)))
        (carried_le bs b entries tab B Maps) ltac:(discriminate)) as (pref & Ins & Le & Inc & New).
      fold once bs proven ptrs in Ins,Le,Inc,New. rewrite app_nil_r in Ins.
      destruct (need_walk once proven (rev (b_insts b)) out None []) as [need ins] eqn:Walk.
      cbn [snd] in Ins. subst pref. cbn [fst] in Le.
      cbn [snd fst rev]. rewrite fold_left_app, Tab. cbn [fold_left check ahead_block b_label b_jump b_insts b_phis].
      fold larger. destruct (ahead_insts (single_definitions g) ptrs (rev ins) larger [] js) as [vf ks].
      cbn [fst snd] in *. split.
      + intros l fs E. rewrite nm_find_add in E. rewrite lookup_put. destruct (name_eqb l (b_label b)) eqn:Eq.
        * injection E as <-. eexists. split; [reflexivity|apply phis_le, Le].
        * exact (Maps _ _ E).
      + intros c [<-|C]; [exact New|]. intros i q I0 E. apply Inc. exact (Rec c C i q I0 E). }
  assert (Output : fn_blocks g = snd (fold_left step (rev bs) (nm_empty,[]))).
  { unfold g,step,pos,proven,once,bs. rewrite single_definitions_fast_eq.
    match goal with |- _ = snd ?walk => destruct walk end. reflexivity. }
  unfold cert in Done. rewrite <- Output in Done.
  unfold ahead_justified,ahead_fold. rewrite (refines_blocks_labels _ _ (proj2 (proj2 (proj2 (proj2 Shape))))).
  exact (proj2 Done).
Qed.

(** ## Live facts at joins

    Widening adds the same number of bytes to the upper bound of every
    live fact for a given proof name. This translation preserves equality
    of facts, so it commutes with the intersection at a block entry. *)

Local Definition grow (extra : name -> Z) fa :=
  mkFact (f_q fa) (f_p fa) (f_lo fa) (f_hi fa + extra (f_q fa)) (f_r fa) (f_al fa).

(** Translating the upper bound by a fixed amount for each proof preserves
    equality between facts. *)
Local Lemma grow_eq extra a b : fact_eqb (grow extra a) (grow extra b) = fact_eqb a b.
Proof.
  destruct a as [q p l h r al], b as [d v k u s a].
  unfold grow,fact_eqb; cbn [f_q f_p f_lo f_hi f_r f_al].
  destruct (name_eqb q d) eqn:E; [apply term_eqb_eq in E; subst d|reflexivity].
  assert (E : (h + extra q =? u + extra q) = (h =? u)) by (apply eq_true_iff_eq; rewrite !Z.eqb_eq; lia).
  now rewrite E.
Qed.

(** Filtering commutes with translation when both predicates select the same
    elements. *)
Local Lemma map_choose {X Y} (f : X -> Y) p q xs : (forall x, p (f x) = q x) ->
  filter p (map f xs) = map f (filter q xs).
Proof.
  intro E. induction xs as [|x xs IH]; cbn [map filter]; [reflexivity|]. rewrite E, IH. now destruct (q x).
Qed.

(** Translation preserves the facts that all incoming paths have in common. *)
Local Lemma grow_meet extra sets :
  evidence_meet (map (map (grow extra)) sets) = map (grow extra) (evidence_meet sets).
Proof.
  destruct sets as [|fs rest]; [reflexivity|]. cbn [map evidence_meet]. apply map_choose.
  intro fa. induction rest as [|vs rest IH]; cbn [map forallb]; [reflexivity|]. rewrite IH. f_equal.
  induction vs as [|fb vs IH']; cbn [map existsb]; [reflexivity|]. now rewrite grow_eq,IH'.
Qed.

(** Removing the facts for a redefined name commutes with translation. *)
Local Lemma grow_kill extra d fs : kill d (map (grow extra) fs) = map (grow extra) (kill d fs).
Proof. unfold kill. apply map_choose. reflexivity. Qed.

(** Related checks invalidate the same facts and leave the other translated
    facts live. *)
Local Lemma grow_after extra i t fs : shape i t ->
  evidence_after t (map (grow extra) fs) = map (grow extra) (evidence_after i fs).
Proof.
  intros [<-|(q & k & l & r & a & k' & p & -> & ->)].
  - unfold evidence_after. destruct (evidence_preserving i); [destruct (inst_def_first i)|]; auto using grow_kill.
  - destruct k,k'; apply grow_kill.
Qed.

(** The translation keeps each block label and changes the upper bounds of
    its exit facts. *)
Local Definition grow_table extra (tab : list (name * list fact)) :=
  map (fun e => (fst e,map (grow extra) (snd e))) tab.

(** Predecessor intersection and phi definitions give each rewritten block
    the translated original entry facts. *)
Local Lemma grow_entry extra f g b c ex :
  shaped_func f g -> b_label b = b_label c -> b_phis b = b_phis c ->
  entry_live g (grow_table extra ex) c = map (grow extra) (entry_live f ex b).
Proof.
  intros (_ & _ & _ & _ & Bs) L Ph. unfold entry_live. rewrite <- L, <- Ph,(refines_incoming _ _ _ Bs).
  assert (Edges : forall es, map (edge_set (grow_table extra ex)) es =
    map (map (grow extra)) (map (edge_set ex) es)).
  { intros es. rewrite map_map. apply map_ext. intros [l poll]. unfold edge_set,grow_table.
    cbn [fst snd]. destruct poll; [reflexivity|]. rewrite CheckReuseProof.lookup_move.
    destruct (lookup l ex); reflexivity. }
  rewrite Edges,grow_meet. clear Ph. generalize (evidence_meet (map (edge_set ex) (incoming (fn_blocks f) (b_label b)))). induction (b_phis b) as [|[d k ps] phs IH];
    intro live; [reflexivity|]. change (entry_kill phs (kill d (map (grow extra) live)) = map (grow extra) (entry_kill phs (kill d live))).
  rewrite grow_kill. apply IH.
Qed.

(** Recording a block's translated exit facts gives the same table as
    translating after insertion. *)
Local Lemma grow_put extra lab fs ex : grow_table extra (put lab fs ex) =
  put lab (map (grow extra) fs) (grow_table extra ex).
Proof.
  unfold put,grow_table. cbn [map fst snd]. f_equal. symmetry. apply map_choose. reflexivity.
Qed.

(** Looking up a proof in translated live facts returns its translated fact. *)
Local Lemma grow_lookup extra fs q : fact_of q (map (grow extra) fs) =
  option_map (grow extra) (fact_of q fs).
Proof.
  induction fs as [|fa fs IH]; cbn [map fact_of grow f_q]; [reflexivity|].
  destruct (name_eqb (f_q fa) q); auto.
Qed.

(** Increasing the upper bound preserves coverage of the same access. *)
Local Lemma covers_larger i q lo hi hi' r al : hi <= hi' -> covered_access i q lo hi r al = true ->
  covered_access i q lo hi' r al = true.
Proof.
  intros H. unfold covered_access. destruct (raw_access i) as [[[[n x] off] need]|]; [|discriminate].
  destruct (access_size_align x). repeat rewrite andb_true_iff. repeat rewrite Z.leb_le. intuition lia.
Qed.

(** The same proof covers a standalone access after its upper bound grows. *)
Local Lemma direct_larger extra i fs : (forall q, 0 <= extra q) ->
  direct_access i fs = true -> direct_access i (map (grow extra) fs) = true.
Proof.
  intros Pos. unfold direct_access. destruct (raw_access i) as [[[[n x] off] need]|]; [|easy].
  rewrite grow_lookup. destruct (fact_of n fs) as [fa|]; [|discriminate].
  cbn [option_map grow f_q f_lo f_hi f_r f_al]. apply covers_larger. specialize (Pos (f_q fa)); lia.
Qed.

(** An ordinary instruction preserves direct coverage and produces the
    translated exit facts. *)
Local Lemma ordinary_transfer extra s t i rest tail fs rem out :
  s_getters t = s_getters s -> (forall q, 0 <= extra q) ->
  pass_special i = false -> direct_access i fs = true ->
  checked_inst_rest s i rest fs = Some (rem,out) ->
  rem = rest /\ checked_inst_rest t i tail (map (grow extra) fs) = Some (tail,map (grow extra) out).
Proof.
  intros G Pos Ordinary Direct. rewrite !checked_inst_rest_generic by exact Ordinary.
  unfold generic_rest. cbv beta iota zeta. rewrite G.
  assert (Upd : (match i with Let d P Copy [Global g] =>
       match lookup d (s_getters s) with Some g1 => if name_eqb g1 g then kill d (map (grow extra) fs)
         else evidence_after i (map (grow extra) fs) | None => evidence_after i (map (grow extra) fs) end
       | _ => evidence_after i (map (grow extra) fs) end) =
     map (grow extra) (match i with Let d P Copy [Global g] =>
       match lookup d (s_getters s) with Some g1 => if name_eqb g1 g then kill d fs
         else evidence_after i fs | None => evidence_after i fs end | _ => evidence_after i fs end)).
  { rewrite (grow_after extra i i fs (or_introl eq_refl)). destruct i; try reflexivity.
    destruct k; try reflexivity. destruct o; try reflexivity. destruct args as [|[| |g] [|]]; try reflexivity.
    destruct (lookup _ _) as [g1|]; [destruct (name_eqb g1 g)|]; auto using grow_kill. }
  rewrite Upd. pose proof (direct_larger extra i fs Pos Direct) as Bigger.
  unfold direct_access in Direct,Bigger. destruct (raw_access i) as [[[[n x] off] need]|].
  - destruct (fact_of n fs) as [fa|] eqn:F; [|discriminate].
    destruct (fact_of n (map (grow extra) fs)) as [fb|]; [|discriminate].
    rewrite Direct,Bigger. cbn [orb]. destruct (reusing_access i x); [|discriminate]. intros E. now injection E as <- <-.
  - destruct (match i with RawCall _ _ _ | Touch _ | Call _ (Tmp _) _ | Let _ P (Add|Sub|Itop) _
      | Let _ P Copy [Tmp _] | Let _ P Copy [Const _] => false | _ => true end); [|discriminate].
    intros E. now injection E as <- <-.
Qed.

(** The validator checks the source for a renewal and the backward
    justification for an anticipated check. *)
Local Definition permission s i :=
  match early_name i with Some q => mem q (s_ahead s)
  | None => CheckReuseProof.allowed s (CheckReuseProof.form i) end.

(** The following access must use the proof within its authorized span and
    rights. *)
Local Definition use_fact a fa := proof_use a (f_q fa) (f_lo fa) (f_hi fa) (f_r fa) (f_al fa).
(** An anticipated check requires its immediate access to fit the original
    span and permit anticipation. *)
Local Definition follows i a :=
  match access_fact i with
  | Some fa => use_fact a fa && match early_name i with Some _ => ahead_transparent a | None => true end
  | None => false
  end.

(** The validator consumes a heap check and its next access in one step when
    both tests succeed. *)
Local Lemma heap_run s i fa rest live : check_fact i = Some fa ->
  checked_inst_rest s i rest live =
  match rest with
  | a::tail => if permission s i && follows i a then
      Some (tail,evidence_after a (fa::evidence_after i live)) else None
  | [] => None end.
Proof.
  destruct i as [q k o args| | | | | | | | | |]; try discriminate. destruct k; try discriminate.
  destruct o; try discriminate; destruct args as [|v [|w [|u [|v4 more]]]]; try discriminate;
    intros H; injection H as <-.
  all: first [match goal with |- context[CheckAhead _ _ _ _ _] =>
      cbn [checked_inst_rest permission early_name follows access_fact use_fact f_q f_lo f_hi f_r f_al];
      destruct (mem _ _),rest; reflexivity end | idtac].
  all: rewrite CheckReuseProof.form_pair by discriminate.
  all: unfold CheckReuseProof.paired_rest,permission,follows,use_fact; cbn [early_name access_fact check_fact];
    destruct rest as [|a tail]; [reflexivity|]; cbn [CheckReuseProof.form CheckReuseProof.following
      CheckReuseProof.added f_q f_lo f_hi f_r f_al]; now rewrite andb_true_r.
Qed.

(** An immediate access accepted by the original check keeps its instruction
    through scheduling. *)
Local Lemma follower_fixed i a b : follows i a = true -> shape a b -> a = b.
Proof.
  intros F [E|(q & k & l & r & al & k' & p & -> & ->)]; auto.
  unfold follows,use_fact in F. destruct (access_fact i); [|discriminate].
  destruct k; discriminate.
Qed.

(** A heap check defines a proof and performs no standalone raw access. *)
Local Lemma raw_free_check i fa live : check_fact i = Some fa -> direct_access i live = true.
Proof.
  destruct i; try discriminate. destruct k; try discriminate. destruct o; try discriminate; reflexivity.
Qed.

(** The two instruction walks consume corresponding positions and produce
    corresponding live facts. *)
Local Definition translated_step extra s t i j :=
  forall xs ys live rem out, Forall2 shape xs ys ->
  (forall a tail, ys = a::tail -> early_name j <> None -> ahead_transparent a = true) ->
  direct_access i live = true -> checked_inst_rest s i xs live = Some (rem,out) ->
  direct_access j (map (grow extra) live) = true /\
  ((rem = xs /\ checked_inst_rest t j ys (map (grow extra) live) = Some (ys,map (grow extra) out)) \/
   exists a b tail tail', xs = a::tail /\ ys = b::tail' /\ rem = tail /\
     checked_inst_rest t j ys (map (grow extra) live) = Some (tail',map (grow extra) out)).

(** A heap check replays its paired step when the output proof has
    permission and authorizes the same access. *)
Local Lemma heap_translate extra s t i j fa :
  shape i j -> check_fact i = Some fa -> check_fact j = Some (grow extra fa) ->
  (permission s i = true -> permission t j = true) ->
  (forall a, (early_name j <> None -> ahead_transparent a = true) -> follows i a = true -> follows j a = true) ->
  translated_step extra s t i j.
Proof.
  intros Shape Old New Perm Use xs ys live rem out Tail Next _ Step.
  split; [eapply raw_free_check; exact New|]. right.
  rewrite (heap_run _ _ _ _ _ Old) in Step. inversion Tail as [|a b as_ bs_ Sh T]; subst; [discriminate|].
  destruct (_ && _) eqn:OK in Step; [|discriminate]. injection Step as <- <-.
  apply andb_true_iff in OK as [P U]. apply follower_fixed with (b:=b) in U as Eq; [subst b|exact Sh].
  exists a,a,as_,bs_. repeat split. rewrite (heap_run _ _ _ _ _ New), (Perm P), (Use a (Next a bs_ eq_refl) U).
  rewrite (grow_after extra i j live Shape).
  now rewrite <- (grow_after extra a a (fa::evidence_after i live) (or_introl eq_refl)).
Qed.

(** Local and function checks keep their immediate consumers. Ordinary
    instructions keep their direct evidence. *)
Local Lemma nonheap_translate extra s t i : (forall q, 0 <= extra q) -> s_getters t = s_getters s ->
  check_fact i = None -> translated_step extra s t i i.
Proof.
  intros Pos Getter No xs ys live rem out Tail Next Direct Step. split; [now apply direct_larger|].
  destruct (pass_special i) eqn:S.
  2: { left. exact (ordinary_transfer extra s t i xs ys live rem out Getter Pos S Direct Step). }
  right. destruct (pass_special_cases _ S No) as [LocalCheck|FuncCheck].
  - destruct i as [q k o args| | | | | | | | | |]; try discriminate. destruct k,o; try discriminate.
    destruct args; try discriminate. inversion Tail as [|a b as_ bs_ Sh T]; subst; [discriminate|].
    pose proof (checked_inst_rest_local_cov _ _ _ _ _ _ _ _ _ _ _ Step) as (ac & E & C & Facts).
    injection E as <- <-. destruct Sh as [Eq|(d & k & lo & rr & al & k' & p & -> & ->)];
      [subst b|destruct k; discriminate C].
    exists a,a,as_,bs_. repeat split.
    cbn [checked_inst_rest] in Step |- *. destruct (raw_access a) as [[[[d ty] ofs] rights]|]; [|discriminate].
    destruct ofs; try discriminate. destruct (_ && _) eqn:OK in Step; [|discriminate]. rewrite OK.
    rewrite grow_kill,(grow_after extra a a _ (or_introl eq_refl)),Facts. reflexivity.
  - destruct i as [q k o args| | | | | | | | | |]; try discriminate. destruct k,o; try discriminate.
    inversion Tail as [|a b as_ bs_ Sh T]; subst; [discriminate|].
    destruct a; try discriminate Step. destruct callee; try discriminate Step.
    destruct Sh as [<-|(? & k & ? & ? & ? & ? & ? & E & _)]; [|destruct k; discriminate].
    cbn [checked_inst_rest] in Step |- *. destruct (name_eqb _ _) eqn:N in Step; [|discriminate].
    injection Step as <- <-. do 4 eexists. repeat split. now rewrite N.
Qed.

(** Each anticipated check constrains the instruction immediately after it
    when that instruction exists. *)
Local Fixpoint followers (test : inst -> bool) (xs : list inst) : Prop :=
  match xs with [] => True | i::rest =>
    (forall a tail, rest = a::tail -> early_name i <> None -> test a = true) /\ followers test rest end.

(** Widening introduces an anticipated check only before a crossable
    instruction. *)
Local Lemma widened_follows once next acc i : CheckRenewProof.plain_op i = true ->
  followers crossable acc -> followers crossable (widened_inst once next acc i :: acc).
Proof.
  intros Plain Rest. split; [|exact Rest]. intros a tail -> E.
  destruct i as [q k o args| | | | | | | | | |]; try (elim E; reflexivity).
  destruct k; try (elim E; reflexivity). destruct o; try (elim E; reflexivity); try discriminate Plain.
  destruct args as [|p [|]],next as [fs|]; try (elim E; reflexivity).
  destruct (crossable a) eqn:X; [reflexivity|]. elim E. cbn [widened_inst]. now rewrite X.
Qed.

(** Every anticipated check in an output block inherits this restriction
    from the backward walk. *)
Local Lemma widened_followers f : CheckRenewProof.body_all CheckRenewProof.plain_op f = true ->
  forall b, In b (fn_blocks (widened_func f)) -> followers crossable (b_insts b).
Proof.
  intros P. unfold widened_func. destruct (_ || negb _).
  - intros b B. pose proof (proj1 (forallb_forall _ _) P _ B) as H. cbv beta in H.
    induction (b_insts b) as [|i xs IH]; [exact I|]. apply andb_true_iff in H as [Pl H].
    split; [|auto]. intros a tail Eq N. destruct i; try (elim N; reflexivity).
    destruct k,o; first [discriminate Pl|elim N; reflexivity].
  - set (once := single_definitions_fast f). set (proven := build_proven once (fn_blocks f)).
    set (step := widened_block once proven (build_block_pos (fn_blocks f) 0)).
    assert (All : forall b, In b (snd (fold_left step (rev (fn_blocks f)) (nm_empty,[]))) ->
                              followers crossable (b_insts b)).
    { apply CheckReuseProof.fold_members; [intros b []|]. intros b B [table done] Done.
      apply (proj2 (in_rev _ _)) in B. pose proof (proj1 (forallb_forall _ _) P _ B) as Hb.
      unfold step,widened_block.
      assert (Walk : forall ris fs next acc, Forall (fun i => CheckRenewProof.plain_op i = true) ris ->
        followers crossable acc -> followers crossable (snd (need_walk once proven ris fs next acc))).
      { induction ris as [|i ris IH]; intros fs next acc H Acc; [exact Acc|].
        inversion H; subst. apply IH; auto using widened_follows. }
      assert (Rev : Forall (fun i => CheckRenewProof.plain_op i = true) (rev (b_insts b))).
      { apply Forall_rev,Forall_forall. exact (proj1 (forallb_forall _ _) Hb). }
      destruct (need_walk once proven _ _ _ _) as [need ins] eqn:Eq.
      intros c [<-|InDone]; [|apply Done; exact InDone].
      match type of Eq with need_walk _ _ _ ?fs _ _ = _ =>
        specialize (Walk _ fs None [] Rev I) end. rewrite Eq in Walk. exact Walk. }
    destruct (fold_left step _ _) as [table bs]. exact All.
Qed.

(** A stronger fact about each successor transfers the block's follower
    test. *)
Local Lemma followers_map_test (test test' : inst -> bool) xs :
  (forall i, In i xs -> test i = true -> test' i = true) -> followers test xs -> followers test' xs.
Proof.
  induction xs as [|i xs IH]; intros Change F; [exact I|]. destruct F as [Now Tail].
  split; [|apply IH; [intros z Z0; apply Change; now right|exact Tail]].
  intros a tl E Early. apply Change; [rewrite E; right; now left|exact (Now a tl E Early)].
Qed.

(** Related steps preserve direct evidence through a whole instruction list. *)
Local Lemma translated_walk extra s t fuel : forall xs ys live out,
  Forall2 (fun i j => shape i j /\ translated_step extra s t i j) xs ys ->
  followers ahead_transparent ys ->
  direct_insts s fuel xs live = Some out -> direct_insts t fuel ys (map (grow extra) live) = Some (map (grow extra) out).
Proof.
  induction fuel as [|n IH]; intros xs ys live out R F Run; destruct R as [|i j xs ys [Sh Step] T];
    try discriminate; try (injection Run as <-; reflexivity).
  cbn [direct_insts] in Run |- *. destruct (direct_access i live) eqn:D; [|discriminate].
  destruct (checked_inst_rest s i xs live) as [[rem fs]|] eqn:E; [|discriminate].
  destruct F as [Now Tail]. destruct (Step xs ys live rem fs (CheckRenewProof.pair_weaken _ _ _ _
    (fun _ _ h => proj1 h) T) Now D E) as [-> [[-> ->]|(a & b & r & u & -> & -> & -> & ->)]].
  - eapply IH; eauto.
  - inversion T; subst. eapply IH; [eassumption|exact (proj2 Tail)|exact Run].
Qed.

(** Corresponding block entries let the evidence walk replay all the way to
    the final exit table. *)
Local Lemma direct_pass_transfer extra md md' f g doms :
  shaped_func f g ->
  (forall b c, In b (fn_blocks f) -> In c (fn_blocks g) -> b_label b = b_label c ->
     Forall2 (fun i j => shape i j /\
       translated_step extra (stage_sources md f doms) (stage_sources md' g doms) i j)
       (b_insts b) (b_insts c)) ->
  (forall c, In c (fn_blocks g) -> followers ahead_transparent (b_insts c)) ->
  forall out, fold_left (direct_block (stage_sources md f doms) f) (fn_blocks f) (Some []) = Some out ->
    fold_left (direct_block (stage_sources md' g doms) g) (fn_blocks g) (Some []) = Some (grow_table extra out).
Proof.
  intros Shape Points Follow. destruct Shape as (N & L & R & P & Bs).
  set (s := stage_sources md f doms). set (t := stage_sources md' g doms).
  fold s t in Points.
  assert (Fold : forall xs ys, Forall2 shaped_block xs ys -> incl xs (fn_blocks f) -> incl ys (fn_blocks g) ->
    forall ex out, fold_left (direct_block s f) xs (Some ex) = Some out ->
      fold_left (direct_block t g) ys (Some (grow_table extra ex)) = Some (grow_table extra out)).
  { intros xs ys H. induction H as [|b c xs ys (Lab & Ph & J & Ins) _ IH]; intros BX CY ex out Run;
      [injection Run as Eq; now subst out|].
    cbn [fold_left] in Run |- *. rewrite direct_block_some in Run |- *.
    destruct (direct_insts s _ _ _) as [fs|] eqn:Step; [|rewrite direct_fold_none in Run; discriminate].
    assert (B := BX b (in_eq _ _)). assert (C := CY c (in_eq _ _)).
    pose proof (translated_walk extra s t _ _ _ _ _ (Points _ _ B C Lab) (Follow c C) Step) as New.
    rewrite (grow_entry extra f g b c ex ltac:(repeat split; assumption) Lab Ph).
    rewrite <- (Forall2_length Ins),New, <- Lab, <- grow_put. eapply IH; [| |exact Run]; intros z Z0;
      [apply BX|apply CY]; now right. }
  exact (Fold _ _ Bs (incl_refl _) (incl_refl _) []).
Qed.
(** An unchanged instruction sees the same signatures and initialization
    entries in the two modules. *)
Local Lemma valid_same_inst : forall md0 md1 defs i, shaped_module md0 md1 ->
  valid_inst md1 defs i = valid_inst md0 defs i.
Proof.
  intros md0 md1 defs i Hmd.
  destruct (refines_module_queries _ _ Hmd) as (Hsig & Hinit & _ & _ & _).
  destruct i as [q k o args | | | | r cl args | | | | | |]; simpl; try reflexivity.
  - destruct k; try reflexivity. destruct o; try reflexivity.
    destruct args as [|[| |g] [|]]; try reflexivity. rewrite Hinit. reflexivity.
  - destruct cl as [| |g]; try reflexivity. rewrite Hinit, Hsig. reflexivity.
Qed.

(** ## Static validation at corresponding sites

    The evidence walk handles bounds and rights. The validator also checks
    the types of new operands, whether their definitions dominate their
    uses, and where limit temporaries are read. *)

(** A limit temporary can appear only as the limit operand of a limit check. *)
Local Definition limit_use limits i :=
  let none_read us := negb (existsb (fun u => mem u limits) us) in
  match i with
  | Let _ _ (CheckLimit _ _ _ _) [p; u] =>
      none_read (value_temps [p]) && match u with Tmp n => mem n limits | _ => false end
  | _ => none_read (inst_uses i) end.

(** The validator checks each rewritten instruction's types, operand
    dominance, and use of limit temporaries. *)
Local Definition static_point md f doms l j i t :=
  (valid_inst md (temp_defs f) i = true -> valid_inst md (temp_defs f) t = true) /\
  (forallb (dominated_use (temp_sites f) doms l j) (inst_uses i) = true ->
   forallb (dominated_use (temp_sites f) doms l j) (inst_uses t) = true) /\
  (limit_use (CheckRenewProof.limit_names f) i = true -> limit_use (CheckRenewProof.limit_names f) t = true).
(** Scheduling keeps the list of temporaries that hold limits. *)
Local Lemma limits_same f g : shaped_func f g -> CheckRenewProof.limit_names g = CheckRenewProof.limit_names f.
Proof.
  intros (_ & _ & _ & _ & Bs). unfold CheckRenewProof.limit_names. induction Bs as [|b c bs cs (_ & _ & _ & Ins) _ IH];
    cbn [flat_map]; [reflexivity|]. rewrite IH. f_equal.
  eapply refines_inst_flat_map; [|exact Ins]. form_observation.
Qed.

(** Each new read refers to an access proof, so the transformed function still
    obeys the restriction on limit reads. *)
Local Lemma limits_ok md (rel : CheckRenewProof.point_relation) f g doms :
  (forall l j i t, rel l j i t -> static_point md f doms l j i t) ->
  shaped_func f g -> temp_classes_ok (temp_defs f) = true ->
  CheckRenewProof.layout rel (fn_blocks f) (fn_blocks g) ->
  limit_reads f = true -> limit_reads g = true.
Proof.
  intros Point Shape Classes Bs. unfold limit_reads. fold (CheckRenewProof.limit_names f) (CheckRenewProof.limit_names g).
  rewrite (limits_same _ _ Shape). remember (CheckRenewProof.limit_names f) as limits eqn:E.
  destruct limits as [|n ns]; [easy|]. fold (limit_use (n::ns)).
  apply (CheckRenewProof.layout_forall _ _ _ _ _ Bs). intros b c Pair.
  pose proof Pair as Original. destruct Pair as (L & Ph & J & Len & Pt). rewrite <- Ph, <- J.
  rewrite !andb_true_iff. intros [[Ins Jump] Phis]. repeat split; auto.
  eapply CheckRenewProof.inst_forall; [exact Original| |exact Ins].
  intros k i t Edit. rewrite E. exact (proj2 (proj2 (Point _ _ _ _ Edit))).
Qed.

(** Each new operand passes the dominance test at the position where it is
    read. *)
Local Lemma dominance_ok md (rel : CheckRenewProof.point_relation) f g doms :
  (forall l j i t, rel l j i t -> static_point md f doms l j i t) ->
  shaped_func f g -> temp_classes_ok (temp_defs f) = true ->
  CheckRenewProof.layout rel (fn_blocks f) (fn_blocks g) ->
  definitions_dominate f doms = true -> definitions_dominate g doms = true.
Proof.
  intros Point Shape Classes Bs. unfold definitions_dominate. rewrite (refines_temp_sites _ _ Shape).
  assert (Ends : map (fun b => (b_label b,Z.of_nat (length (b_insts b)))) (fn_blocks g) =
                 map (fun b => (b_label b,Z.of_nat (length (b_insts b)))) (fn_blocks f)).
  { clear -Bs. induction Bs as [|b c bs cs (L & _ & _ & Len & _) _ IH]; cbn [map]; congruence. }
  rewrite Ends. apply (CheckRenewProof.layout_forall _ _ _ _ _ Bs). intros b c (L & Ph & J & Len & Pt).
  rewrite <- L, <- Ph, <- J. destruct (negb (is_reachable doms (b_label b))); [easy|].
  rewrite !andb_true_iff. intros [Ins Phi]. split; [|exact Phi].
  apply (CheckRenewProof.walk_ok (temp_sites f) doms (b_label b) (b_jump b) (b_insts b) (b_insts c) 0 Len); [|exact Ins].
  intros n i t N T. rewrite Z.add_0_l.
  exact (proj1 (proj2 (Point _ _ _ _ (Pt _ _ _ N T)))).
Qed.

(** The validator accepts the new instructions alongside the original jump and phi
    nodes. *)
Local Lemma blocks_ok (rel : CheckRenewProof.point_relation) md0 md1 f g doms :
  (forall l j i t, rel l j i t -> static_point md0 f doms l j i t) ->
  shaped_module md0 md1 -> shaped_func f g -> temp_classes_ok (temp_defs f) = true ->
  CheckRenewProof.layout rel (fn_blocks f) (fn_blocks g) ->
  forallb (valid_block md0 f (temp_defs f)) (fn_blocks f) = true ->
  forallb (valid_block md1 g (temp_defs f)) (fn_blocks g) = true.
Proof.
  intros Point M (_ & _ & Ret & _ & Shapes) Classes Bs. apply (CheckRenewProof.layout_forall _ _ _ _ _ Bs).
  intros b c Pair. pose proof Pair as (L & Ph & J & Len & Pt).
  unfold valid_block, valid_jump, labels. rewrite <- L, <- Ph, <- J, <- Ret,
    (refines_blocks_labels _ _ Shapes), (refines_preds_of _ _ _ Shapes).
  rewrite !andb_true_iff. intros [[[P0 Ins] Ju] K]. repeat split; auto.
  eapply CheckRenewProof.inst_forall; [exact Pair| |exact Ins]. intros n i t E.
  rewrite (valid_same_inst _ _ _ _ M). exact (proj1 (Point _ _ _ _ E)).
Qed.

(** Pairing instructions in order also pairs the two instructions at every
    concrete index. *)
Local Lemma body_layout (rel : inst -> inst -> Prop) xs ys :
  Forall2 (paired_block rel) xs ys -> CheckRenewProof.layout (fun _ _ => rel) xs ys.
Proof.
  induction 1 as [|b c xs ys (L & Ph & J & Ins) _ IH]; constructor; auto.
  repeat split; try assumption; [exact (Forall2_length Ins)|]. induction Ins; intros [|n] i t A B;
    try discriminate; [injection A as EqA; injection B as EqB; subst i t; assumption|eapply IHIns; eassumption].
Qed.

(** Unique labels identify the same block pair as the ordered layout. *)
Local Lemma matching_block (rel : CheckRenewProof.point_relation) bs cs b c :
  CheckRenewProof.layout rel bs cs -> NoDup (map b_label bs) ->
  In b bs -> In c cs -> b_label b = b_label c -> CheckRenewProof.block_pair rel b c.
Proof.
  intros Layout Unique B C L. destruct (member_right _ _ _ _ Layout C) as (a & A0 & Pair).
  assert (a = b) by (eapply CheckRenewProof.unique_key; [exact Unique|exact A0|exact B|rewrite L; exact (proj1 Pair)]).
  now subst a.
Qed.

(** The validator requires distinct block labels before it accepts a
    function. *)
Local Lemma valid_labels md f : valid_func md f = true -> NoDup (map b_label (fn_blocks f)).
Proof.
  unfold valid_func. destruct (fn_blocks f) as [|b bs]; [discriminate|].
  destruct (block_intervals _); [|discriminate]. rewrite !andb_true_iff.
  intros H. apply PizlonateProof.nodup_names; tauto.
Qed.

(** The ordinary validator accepts each successful direct-evidence walk with
    the same exit facts. *)
Local Lemma direct_insts_valid s fuel xs live fs : direct_insts s fuel xs live = Some fs ->
  checked_insts s fuel xs live = Some fs.
Proof.
  revert xs live. induction fuel as [|n IH]; intros [|i xs] live H; try exact H; try discriminate.
  cbn [direct_insts] in H. cbn [checked_insts]. destruct (direct_access i live); [|discriminate].
  destruct (checked_inst_rest _ _ _ _) as [[rem out]|]; [now apply IH|discriminate].
Qed.

(** Direct coverage in every block supplies the evidence verdict required
    for function validity. *)
Local Lemma direct_valid s f fs : fold_left (direct_block s f) (fn_blocks f) (Some []) = Some fs ->
  evidence_pass s f = true.
Proof.
  intro E. rewrite evidence_pass_exits. unfold pass_exits.
  assert (Same : forall b c ex out, b = c -> direct_block s f (Some ex) b = Some out ->
                                                  pass_block s f (Some ex) c = Some out).
  { intros b c ex out <-. rewrite direct_block_some,pass_block_some.
    destruct (direct_insts _ _ _ _) eqn:I0; [now rewrite (direct_insts_valid _ _ _ _ _ I0)|discriminate]. }
  rewrite (fold_matching_blocks eq (direct_block s f) (pass_block s f) _ _
    (HalfCheckProof.Forall2_refl eq (@eq_refl block) (fn_blocks f)) ltac:(reflexivity)
    ltac:(intros b c ex out _ _ H; apply Same,H) _ _ E). reflexivity.
Qed.

(** Structural preservation and direct evidence discharge the remaining
    function-level validation checks. *)
Local Lemma valid_by_sites md md' f g (rel : CheckRenewProof.point_relation) :
  shaped_module md md' -> shaped_func f g ->
  CheckRenewProof.layout rel (fn_blocks f) (fn_blocks g) ->
  (forall doms, block_intervals (fn_blocks f) = Some doms ->
    forall l j i t, rel l j i t -> static_point md f doms l j i t) ->
  plain_evidence_func md' g = true -> valid_func md f = true -> valid_func md' g = true.
Proof.
  intros M Shape Bs Point Plain V. pose proof Shape as (_ & Link & Ret & _ & Shapes).
  destruct (refines_module_queries _ _ M) as (_ & _ & _ & _ & Checked).
  assert (Edges : forall l, existsb (fun b => mem l (succ_labels (b_jump b))) (fn_blocks g) =
                           existsb (fun b => mem l (succ_labels (b_jump b))) (fn_blocks f)).
  { clear -Shapes. intro l. induction Shapes as [|b c bs cs (_ & _ & J & _) _ IH]; cbn [existsb]; congruence. }
  pose proof (refines_blocks_labels _ _ Shapes) as Labels.
  unfold valid_func in V |- *. rewrite (refines_temp_defs _ _ Shape), (refines_extended_crosses _ _ Shape),
    (refines_proof_class_defs _ _ Shape), (refines_valid_locals _ _ Shape), <- Link, <- Ret, Checked, Labels.
  destruct (fn_blocks f) as [|b bs] eqn:B; [discriminate|].
  destruct (fn_blocks g) as [|c cs] eqn:C; [discriminate Labels|]. injection Labels as Lab _.
  rewrite Edges, Lab. destruct (block_intervals (b::bs)) as [doms|] eqn:D; [|discriminate].
  pose proof (CheckRenewProof.layout_intervals _ _ _ Bs) as DI. rewrite D in DI. rewrite <- DI.
  repeat rewrite andb_true_iff in V |- *.
  destruct V as [[[[[[[[[[[SSA VL] VR] VX] VD] Classes] VE] VP] Dom] Locals] Blocks] Stage].
  rewrite <- B in D,Bs,Blocks. rewrite <- C in Bs. specialize (Point _ eq_refl).
  repeat split; try assumption.
  - exact (dominance_ok _ _ _ _ _ Point Shape Classes Bs Dom).
  - rewrite <- C. exact (blocks_ok _ _ _ _ _ _ Point M Shape Classes Bs Blocks).
  - destruct (module_checked md) eqn:On; [|reflexivity].
    change (stage_func md f doms = true) in Stage. change (stage_func md' g doms = true).
    unfold stage_func in *. rewrite !andb_true_iff in Stage |- *. destruct Stage as [[_ Lim] Poll].
    split; [split|].
    + unfold plain_evidence_func in Plain. rewrite Checked in Plain. rewrite C, <- DI in Plain.
      destruct (fold_left _ _ (Some [])) eqn:E; [|discriminate].
      rewrite <- C in E. exact (direct_valid _ _ _ E).
    + exact (limits_ok _ _ _ _ _ Point Shape Classes Bs Lim).
    + now rewrite (refines_polls_every_cycle _ _ Shape).
Qed.

(** The module validator accepts a transformation that preserves function
    validity and the declarations used by other items. *)
Local Lemma valid_transform (edit : func -> func) md :
  let transform it := match it with IFunc f => IFunc (edit f) | _ => it end in
  let md' := map transform md in
  shaped_module md md' ->
  (forall f, In (IFunc f) md -> valid_func md f = true -> valid_func md' (edit f) = true) ->
  Validate.valid md = Some true -> Validate.valid md' = Some true.
Proof.
  intros transform md' M Good V. unfold Validate.valid in V |- *.
  assert (Out : existsb (fun it => match it with IOutside _ _ => true | _ => false end) md' =
                existsb (fun it => match it with IOutside _ _ => true | _ => false end) md).
  { unfold md'. clear. induction md as [|it xs IH]; cbn [map existsb]; [reflexivity|]. rewrite IH. now destruct it. }
  rewrite Out. destruct (existsb _ md); [discriminate|]. injection V as V. f_equal.
  unfold valid_items in V |- *. apply andb_true_iff in V as [Un All]. apply andb_true_iff. split.
  - now rewrite (refines_unique_names _ _ M).
  - apply forallb_forall. intros it I0. apply in_map_iff in I0 as (old & <- & I0).
    pose proof (proj1 (forallb_forall _ _) All old I0) as Val. destruct old; cbn [transform];
      [now apply Good|reflexivity|now rewrite (refines_valid_data _ _ _ _ _ _ M)|now rewrite (refines_valid_alias _ _ _ _ _ M)].
Qed.

(** ## Upper bounds in the widened body

    A proof name with a unique definition determines how much its checked
    range grew. This lets the two validation walks agree on the facts that
    meet at a branch. *)

(** Scheduling preserves the number of definitions of each proof name. *)
Local Lemma unique_shape f g : shaped_func f g -> PizlonateEvidenceProof.unique_proof_defs_func f = true ->
  PizlonateEvidenceProof.unique_proof_defs_func g = true.
Proof.
  intros H U. pose proof (refines_single_definitions _ _ H) as Tabs.
  destruct H as (_ & _ & _ & _ & Bs). unfold PizlonateEvidenceProof.unique_proof_defs_func in *.
  induction Bs as [|b c bs cs (_ & _ & _ & Ins) _ IH]; cbn [forallb] in *; [reflexivity|].
  apply andb_true_iff in U as [B R]. apply andb_true_iff. split; [|now apply IH].
  induction Ins as [|i t xs ys Sh _ J]; cbn [forallb] in *; [reflexivity|].
  apply andb_true_iff in B as [Hi T]. apply andb_true_iff. split; [|now apply J].
  destruct Sh as [<-|(q & k & lo & r & al & k' & p & -> & ->)].
  - destruct i; try reflexivity. destruct k; try reflexivity. now rewrite (refines_once_has _ _ _ Tabs).
  - destruct k,k'; cbn [check_form] in *; now rewrite (refines_once_has _ _ _ Tabs).
Qed.

(** A unique name resolves to the actual instruction that defines it. *)
Local Lemma only_definition f q k o args : occurs f (Let q k o args) ->
  once_has (single_definitions f) q = true -> lookup q (single_definitions f) = Some (DInst (Let q k o args)).
Proof.
  intros (b & B & I0) One. pose proof One as H. unfold once_has in H.
  destruct (lookup q (single_definitions f)) as [d|] eqn:L; [|discriminate].
  destruct (lookup_some_in _ _ _ _ L) as (q' & Eq & InD). apply term_eqb_eq in Eq. subst q'.
  apply filter_In in InD as [InD _]. f_equal. exact (HalfCheckProof.once_unique_def _ _ _ _ One InD
    (CheckRenewProof.def_member _ _ _ _ _ _ B I0)).
Qed.

(** The function's uniqueness test applies to each access-proof definition
    in its body. *)
Local Lemma once_at f q o args : PizlonateEvidenceProof.unique_proof_defs_func f = true ->
  occurs f (Let q A o args) -> once_has (single_definitions f) q = true.
Proof.
  intros U (b & B & I0). exact (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) U _ B) _ I0).
Qed.

(** Each widened proof contributes the difference between its new bound and
    the bound for its own access. *)
Local Definition extension f q :=
  match lookup q (single_definitions f) with
  | Some (DInst (Let _ A (CheckAhead _ hi _ _ own) _)) => Z.max 0 (hi-own)
  | _ => 0 end.

(** The translation can only increase the upper bound. *)
Local Lemma extension_pos f q : 0 <= extension f q.
Proof.
  unfold extension. destruct (lookup _ _) as [[| |i]|]; try lia.
  destruct i; try lia. destruct k,o; first [apply Z.le_max_l|lia].
Qed.

(** A heap fact takes its proof name from the class-A instruction that
    established it. *)
Local Lemma check_definition i fa : check_fact i = Some fa ->
  exists o args, i = Let (f_q fa) A o args.
Proof.
  destruct i; try discriminate. destruct k; try discriminate. destruct o; try discriminate;
    destruct args as [|u [|v [|w [|z more]]]]; try discriminate; intros E; injection E as <-; do 2 eexists; reflexivity.
Qed.

(** Each widened check establishes the translated fact for its proof name.
    Unchanged checks retain their bounds. *)
Local Lemma wider_fact f i t fa :
  PizlonateEvidenceProof.unique_proof_defs_func f = true -> occurs f t ->
  CheckRenewProof.plain_op i = true -> widening i t -> check_fact i = Some fa ->
  check_fact t = Some (grow (extension f) fa).
Proof.
  intros U Occ Plain [<-|(q & lo & hi & r & al & p & h & -> & -> & Up & _)] Fac.
  - destruct (check_definition _ _ Fac) as (o & args & Eq). rewrite Eq in Occ, Plain.
    rewrite Fac. unfold grow,extension. rewrite (only_definition _ _ _ _ _ Occ (once_at _ _ _ _ U Occ)).
    destruct o; try discriminate Plain; destruct fa; now rewrite Z.add_0_r.
  - injection Fac as <-. unfold grow,extension. cbn [f_q f_hi f_lo f_al f_r f_p check_fact].
    rewrite (only_definition _ _ _ _ _ Occ (once_at _ _ _ _ U Occ)), Z.max_r by lia.
    replace (hi+(h-hi)) with h by lia. reflexivity.
Qed.

(** The validator indexes eligible renewal sources by proof name. *)
Local Definition sources f := CheckReuseProof.renews_for (single_definitions f) (fn_blocks f).

(** Each source table entry comes from a specific instruction in the
    function body. *)
Local Lemma source_member f q row : In (q,row) (sources f) <->
  exists i, occurs f i /\ renew_source (single_definitions f) i = Some (q,row).
Proof.
  unfold sources,CheckReuseProof.renews_for,occurs,CheckRenewProof.occurs. split.
  - intros H. apply in_flat_map in H as (b & B & H). apply in_flat_map in H as (i & I0 & H).
    destruct (renew_source _ i) eqn:S; [|contradiction]. destruct H as [->|[]]. eauto.
  - intros (i & (b & B & I0) & Eq). apply in_flat_map. exists b. split; auto.
    apply in_flat_map. exists i. split; auto. rewrite Eq. now left.
Qed.

(** An indexed source has a unique proof name and checks a pointer with a
    unique definition. *)
Local Lemma source_fields once i q p l h al : renew_source once i = Some (q,(p,l,h,al)) ->
  exists o args, i = Let q A o args /\ CheckReuseProof.renew_args o args = Some (p,l,h,al) /\
    once_has once q = true /\ once_has once p = true.
Proof.
  destruct i as [d k o args| | | | | | | | | |]; try discriminate. destruct k; try discriminate.
  unfold renew_source. fold (CheckReuseProof.renew_args o args).
  destruct (CheckReuseProof.renew_args o args) as [[[[b lo] hi] a]|] eqn:Row; [|discriminate].
  destruct (_ && _) eqn:U; [|discriminate]. intros E. injection E as -> -> -> -> ->.
  apply andb_true_iff in U. exists o,args. auto.
Qed.

(** A lookup recovers the row of the source instruction because its proof
    name is unique. *)
Local Lemma sources_spec f q row :
  lookup q (sources f) = Some row <-> exists i, occurs f i /\ renew_source (single_definitions f) i = Some (q,row).
Proof.
  split.
  - intros L. destruct (lookup_some_in _ _ _ _ L) as (n & E & I0). apply term_eqb_eq in E; subst n.
    now apply source_member.
  - intros H. apply lookup_unambiguous; [now apply source_member|].
    intros w W. apply source_member in W. destruct H as (i & Occ & Row), W as (t & Occ' & Row').
    destruct row as [[[p l] h] al], w as [[[p' l'] h'] al'].
    destruct (source_fields _ _ _ _ _ _ _ Row) as (o & args & -> & _ & One & _).
    destruct (source_fields _ _ _ _ _ _ _ Row') as (o' & args' & -> & _ & _).
    pose proof (only_definition _ _ _ _ _ Occ One). pose proof (only_definition _ _ _ _ _ Occ' One). congruence.
Qed.

(** Corresponding single-definition tables give the same source row for an
    unchanged instruction. *)
Local Lemma source_table_eq once once' i : tables once once' ->
  renew_source once' i = renew_source once i.
Proof.
  intros T. destruct i as [q k o args| | | | | | | | | |]; try reflexivity. destruct k; try reflexivity.
  unfold renew_source. fold (CheckReuseProof.renew_args o args).
  destruct (CheckReuseProof.renew_args o args) as [[[[p l] h] al]|]; [|reflexivity].
  now rewrite !(refines_once_has _ _ _ T).
Qed.

(** Each input instruction has a corresponding instruction in the output
    body. *)
Local Lemma occurs_next rel f g i : paired_func rel f g -> occurs f i -> exists t, occurs g t /\ rel i t.
Proof.
  intros (_ & _ & _ & _ & Bs) (b & B & I0). destruct (In_nth_error _ _ I0) as [n N].
  destruct (CheckRenewProof.layout_forward _ _ _ (b_label b) (Z.of_nat n) i (body_layout _ _ _ Bs)
    ltac:(exists b,n; auto)) as (t & (c & j & C & _ & _ & T) & R).
  exists t. split; [exists c; split; [exact C|eapply nth_error_In; exact T]|exact R].
Qed.

(** Every original renewal source retains its pointer and alignment and
    covers at least its old span. *)
Local Lemma source_widens f g q p lo hi al : paired_func widening f g ->
  lookup q (sources f) = Some (p,lo,hi,al) ->
  exists h, lookup q (sources g) = Some (p,lo,h,al) /\ hi <= h.
Proof.
  intros W L. apply sources_spec in L as (i & Occ & Row).
  destruct (occurs_next _ _ _ _ W Occ) as (t & O & R).
  pose proof (refines_single_definitions _ _ (func_weaken _ _ _ _ widening_shape W)) as Tabs.
  destruct R as [<-|(d & l & u & r & a & ptr & z & -> & -> & Up & _)].
  - exists hi. split; [apply sources_spec; exists i; now rewrite (source_table_eq _ _ i Tabs)|lia].
  - destruct ptr; try discriminate Row. cbn [renew_source] in Row.
    destruct (_ && _) eqn:Same in Row; [|discriminate]. injection Row as -> -> -> -> ->.
    exists z. split; [|lia]. apply sources_spec. eexists; split; [exact O|].
    rewrite (source_table_eq _ _ _ Tabs). cbn [renew_source]. now rewrite Same.
Qed.

(** A source row covers a renewal when the pointer distance places its span
    within the source at the requested alignment. *)
Local Definition cover_row once row ptr lo hi al :=
  match row with
  | Some (p,l,h,a) => match pointer_distance once ptr (Tmp p) with
    | Some d => (l <=? lo+d) && (hi+d <=? h) && (a mod al =? 0) && ((lo+d-l) mod al =? 0)
    | None => false end
  | None => false end.

(** The validator uses this row test for a renewal with a named source. *)
Local Lemma permission_renew s q ptr lo hi r al n :
  permission s (Let q A (Renew lo hi r al) [Tmp n;ptr]) =
    cover_row (s_once s) (lookup n (s_renews s)) ptr lo hi al.
Proof. reflexivity. Qed.

(** Expanding a source row preserves the bounds and alignment tests for an
    existing renewal. *)
Local Lemma cover_wider once once' src src' n p lo hi al : tables once once' ->
  (forall b l u a, lookup n src = Some (b,l,u,a) ->
    exists v, lookup n src' = Some (b,l,v,a) /\ u <= v) ->
  cover_row once (lookup n src) p lo hi al = true -> cover_row once' (lookup n src') p lo hi al = true.
Proof.
  intros T W. unfold cover_row. destruct (lookup n src) as [[[[b l] u] a]|] eqn:L; [|discriminate].
  destruct (W _ _ _ _ eq_refl) as (v & -> & Le). rewrite (refines_pointer_distance _ _ _ _ T).
  destruct (pointer_distance once p (Tmp b)); [|discriminate]. repeat rewrite andb_true_iff.
  repeat rewrite Z.leb_le. intuition lia.
Qed.

(** A whole-function instruction test holds at every occurrence in the body. *)
Local Lemma occurs_body f i test : CheckRenewProof.body_all test f = true -> occurs f i -> test i = true.
Proof.
  intros H (b & B & I0). exact (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) H _ B) _ I0).
Qed.

(** Each output instruction can be traced back to its input partner. *)
Local Lemma occurs_prev rel f g t : paired_func rel f g -> occurs g t -> exists i, occurs f i /\ rel i t.
Proof.
  intros (_ & _ & _ & _ & Bs) (c & C & T).
  destruct (member_right _ _ _ _ Bs C) as (b & B & _ & _ & _ & Ins).
  destruct (member_right _ _ _ _ Ins T) as (i & I0 & H). exists i. split; [exists b; auto|exact H].
Qed.

(** Widening preserves typing, reads the original pointer, and keeps the old
    bound inside the new span. *)
Local Lemma widening_static md f doms l j i t : widening i t -> static_point md f doms l j i t.
Proof.
  intros [<-|(q & lo & hi & r & al & p & h & -> & -> & Up & _)]; [repeat split; auto|].
  split; [|split; auto]. cbn [valid_inst valid_op op_result_ok op_arg_classes]. unfold check_ok.
  repeat rewrite andb_true_iff. repeat rewrite Z.ltb_lt. intuition lia.
Qed.

(** The immediate access of each widened check permits anticipation in the
    validator. *)
Local Lemma widened_transparent md f : valid_func md f = true ->
  CheckRenewProof.body_all CheckRenewProof.plain_op f = true ->
  forall c, In c (fn_blocks (widened_func f)) -> followers ahead_transparent (b_insts c).
Proof.
  intros V P c C. eapply followers_map_test; [|exact (widened_followers _ P _ C)].
  destruct (valid_function_parts _ _ V) as (doms & _ & Types & _).
  intros t T. apply (crossable_transparent md (temp_defs f)).
  destruct (occurs_prev _ _ _ t (widened_layout f) ltac:(exists c; auto)) as (i & I0 & W).
  apply (proj1 (widening_static md f doms (fn_name f) 0 _ _ W)). exact (occurs_body _ _ _ Types I0).
Qed.

(** The two validation stages agree on repeated getters and on which names
    have single definitions. *)
Local Lemma stage_shape md md' f g doms : shaped_module md md' -> shaped_func f g ->
  let s := stage_sources md f doms in let t := stage_sources md' g doms in
  s_getters t = s_getters s /\ tables (s_once s) (s_once t).
Proof.
  intros M Sh. unfold stage_sources. rewrite (refines_setjmp_func _ _ Sh).
  destruct (setjmp_func f); cbn [s_getters s_once]; split.
  - reflexivity.
  - exact (Forall2_nil _).
  - exact (getters_same _ _ _ _ _ M Sh).
  - exact (refines_single_definitions _ _ Sh).
Qed.

Local Opaque guard_covers limit_covers pointer_distance half_known hull_renewable.

(** Excluding hull and half checks rules out their corresponding forms of
    evidence. *)
Local Lemma plain_form i : no_hull_or_half i = true ->
  match CheckReuseProof.form i with
  | CheckReuseProof.Bounds _ (CheckReuseProof.HalfFrom _ _ | CheckReuseProof.HullFrom _ _) => False
  | _ => True end.
Proof.
  destruct i as [q k o args| | | | | | | | | |]; intro H; try exact I.
  destruct k,o; try discriminate H; cbn [CheckReuseProof.form];
    first [exact I|destruct args as [|v [|p [|w xs]]]; exact I].
Qed.

(** Unchanged checks keep their permission when renewal coverage transfers
    and guard and limit queries agree. *)
Local Lemma plain_permission s t i : tables (s_once s) (s_once t) ->
  (forall n p lo hi al, cover_row (s_once s) (lookup n (s_renews s)) p lo hi al = true ->
    cover_row (s_once t) (lookup n (s_renews t)) p lo hi al = true) ->
  no_hull_or_half i = true -> early_name i = None -> permission s i = true -> permission t i = true.
Proof.
  intros T Cover H N. pose proof (plain_form i H) as Form. unfold permission. rewrite N.
  destruct (CheckReuseProof.form i) as [| |fa how| |]; [exact (fun h => h)|exact (fun h => h)| |exact (fun h => h)|exact (fun h => h)].
  destruct how as [|v|bd v|vl vh|v|v]; [| |contradiction|contradiction| |].
  - exact (fun h => h).
  - destruct v; [apply Cover|exact (fun h => h)..].
  - cbn [CheckReuseProof.allowed CheckReuseProof.justified]. now rewrite (refines_guard_covers _ _ _ _ _ _ T).
  - cbn [CheckReuseProof.allowed CheckReuseProof.justified]. now rewrite (refines_limit_covers _ _ _ _ _ _ T).
Qed.

(** A newly anticipated check obtains its permission from the backward walk.
    Other checks keep their original permission. *)
Local Lemma widened_permission md md' f doms i t :
  shaped_module md md' -> valid_func md f = true ->
  CheckRenewProof.body_all CheckRenewProof.plain_op f = true ->
  PizlonateEvidenceProof.unique_proof_defs_func f = true ->
  CheckRenewProof.body_all no_hull_or_half f = true ->
  occurs f i -> occurs (widened_func f) t -> widening i t ->
  permission (stage_sources md f doms) i = true ->
  permission (stage_sources md' (widened_func f) doms) t = true.
Proof.
  intros M V P U No Occ New W. pose proof (widened_layout f) as All.
  pose proof (func_weaken _ _ _ _ widening_shape All) as Sh.
  destruct (stage_shape _ _ _ _ doms M Sh) as [_ T].
  destruct W as [<-|(q & lo & hi & r & al & p & h & -> & -> & _)].
  - apply plain_permission; [exact T| |exact (occurs_body _ _ _ No Occ)|].
    + intros n ptr lo hi al. apply cover_wider; [exact T|].
      unfold stage_sources. rewrite (refines_setjmp_func _ _ Sh).
      destruct (setjmp_func f); intros b l u a L; [discriminate|exact (source_widens _ _ _ _ _ _ _ All L)].
    + pose proof (occurs_body _ _ _ P Occ) as Plain. destruct i; try reflexivity.
      destruct k,o; first [reflexivity|discriminate Plain].
  - intros _. unfold permission,stage_sources. cbn [early_name]. rewrite (refines_setjmp_func _ _ Sh).
    destruct (setjmp_func f) eqn:J.
    + unfold widened_func in New. rewrite J in New. cbn [orb] in New. discriminate (occurs_body _ _ _ P New).
    + cbn [s_ahead]. apply (proj2 (mem_in _ _)). destruct New as (c & C & Ins).
      eapply (widened_ahead _ _ V P U c C); [exact Ins|reflexivity].
Qed.

(** The anticipated check requires the original access to fit its own bound. *)
Local Lemma widening_use i t : widening i t ->
  forall a, (early_name t <> None -> ahead_transparent a = true) -> follows i a = true -> follows t a = true.
Proof.
  intros [<-|(q & lo & hi & r & al & p & h & -> & -> & _)] a Next; [trivial|].
  cbn [follows access_fact check_fact early_name]. rewrite andb_true_r, (Next ltac:(discriminate)),andb_true_r.
  trivial.
Qed.

(** Translating facts by proof name preserves the direct evidence walk
    through the widened function. *)
Local Lemma widened_direct md md' f :
  shaped_module md md' -> valid_func md f = true ->
  CheckRenewProof.body_all CheckRenewProof.plain_op f = true ->
  PizlonateEvidenceProof.unique_proof_defs_func f = true ->
  CheckRenewProof.body_all no_hull_or_half f = true ->
  plain_evidence_func md f = true -> plain_evidence_func md' (widened_func f) = true.
Proof.
  intros M V P U No. set (g := widened_func f).
  pose proof (widened_layout f) as W. fold g in W.
  pose proof (func_weaken _ _ _ _ widening_shape W) as Sh.
  pose proof (body_layout _ _ _ (proj2 (proj2 (proj2 (proj2 W))))) as Layout.
  destruct (refines_module_queries _ _ M) as (_ & _ & _ & _ & Checked).
  unfold plain_evidence_func. rewrite Checked, <- (CheckRenewProof.layout_intervals _ _ _ Layout).
  destruct (module_checked md); [|trivial]. destruct (block_intervals (fn_blocks f)) as [doms|]; [|trivial].
  destruct (fold_left _ _ (Some [])) as [ex|] eqn:Run; [|discriminate]. intros _.
  assert (Points : forall b c, In b (fn_blocks f) -> In c (fn_blocks g) -> b_label b = b_label c ->
    Forall2 (fun i t => shape i t /\ translated_step (extension g) (stage_sources md f doms)
      (stage_sources md' g doms) i t) (b_insts b) (b_insts c)).
  { intros b c B C L. destruct (matching_block _ _ _ _ _ Layout (valid_labels _ _ V) B C L)
      as (_ & _ & _ & Len & Match). apply CheckRenewProof.pair_nth; [exact Len|].
    intros n i t I0 T. pose proof (Match _ _ _ I0 T) as Wid.
    assert (Occ : occurs f i) by (exists b; split; [exact B|eapply nth_error_In; exact I0]).
    assert (New : occurs g t) by (exists c; split; [exact C|eapply nth_error_In; exact T]).
    pose proof (widening_shape _ _ Wid) as S. split; [exact S|].
    destruct (check_fact i) as [fa|] eqn:E.
    - eapply heap_translate; [exact S|exact E| | |apply widening_use,Wid].
      + eapply wider_fact; [exact (unique_shape _ _ Sh U)|exact New|exact (occurs_body _ _ _ P Occ)|exact Wid|exact E].
      + exact (widened_permission _ _ _ _ _ _ M V P U No Occ New Wid).
    - destruct Wid as [<-|(? & ? & ? & ? & ? & ? & ? & -> & _)]; [|discriminate].
      apply nonheap_translate; [apply extension_pos|exact (proj1 (stage_shape _ _ _ _ _ M Sh))|exact E]. }
  rewrite (direct_pass_transfer _ _ _ _ _ _ Sh Points (widened_transparent _ _ V P) _ Run). reflexivity.
Qed.

(** Every widened function in a ready input passes the structural and
    evidence portions of validation. *)
Local Lemma widened_valid md md' f : shaped_module md md' -> valid_func md f = true ->
  CheckRenewProof.body_all CheckRenewProof.plain_op f = true ->
  PizlonateEvidenceProof.unique_proof_defs_func f = true ->
  CheckRenewProof.body_all no_hull_or_half f = true ->
  plain_evidence_func md f = true -> valid_func md' (widened_func f) = true.
Proof.
  intros M V P U No Direct. pose proof (widened_layout f) as W.
  eapply valid_by_sites; [exact M|exact (func_weaken _ _ _ _ widening_shape W)
    |exact (body_layout _ _ _ (proj2 (proj2 (proj2 (proj2 W)))))
    |intros; apply widening_static; assumption|eapply widened_direct; eassumption|exact V].
Qed.

(** ## Renewal sources after restoration

    The renewal pass records the location and source of each rewritten check.
    The scheduler indexes these edits by proof name so that a later reader
    can find the surviving check or keep its restored source. *)

Local Definition moved_at i t : list (name * name) := moved_pairs_insts [i] [t].

(** The pair at the head of two instruction streams precedes all pairs
    collected from their tails. *)
Local Lemma moved_cons i t xs ys :
  moved_pairs_insts (i::xs) (t::ys) = moved_at i t ++ moved_pairs_insts xs ys.
Proof.
  cbn [moved_at moved_pairs_insts]. now rewrite app_nil_r.
Qed.

(** Each moved pair identifies two instructions at the same index in
    corresponding streams. *)
Local Lemma moved_inst_index xs ys pair :
  In pair (moved_pairs_insts xs ys) <->
  exists n i t, nth_error xs n = Some i /\ nth_error ys n = Some t /\ In pair (moved_at i t).
Proof.
  revert ys. induction xs as [|i xs IH]; intros [|t ys]; try (split; [intros []|intros ([|n] & x & y & X & Y & H); discriminate]).
  rewrite moved_cons,in_app_iff,IH. split.
  - intros [H|(n & x & y & X & Y & H)]; [exists O,i,t|exists (S n),x,y]; auto.
  - intros ([|n] & x & y & X & Y & H); [injection X as <-; injection Y as <-; now left|right; exists n,x,y; auto].
Qed.

(** A block label and instruction index identify the input and output at one
    position. *)
Local Definition same_site bs cs l j i t := CheckRenewProof.at_site bs l j i /\ CheckRenewProof.at_site cs l j t.

(** Each recorded move has an input site, an output site, and the edit
    relating them. *)
Local Lemma moved_from_layout (rel : CheckRenewProof.point_relation) bs cs q n :
  CheckRenewProof.layout rel bs cs ->
  In (q,n) (moved_pairs_blocks bs cs) ->
  exists l j i t, same_site bs cs l j i t /\ rel l j i t /\ In (q,n) (moved_at i t).
Proof.
  induction 1 as [|b c bs cs (Lab & Ph & Ju & Len & Point) _ IH]; [intros []|].
  cbn [moved_pairs_blocks]. rewrite in_app_iff,moved_inst_index.
  intros [(k & i & t & X & Y & M)|H].
  - exists (b_label b),(Z.of_nat k),i,t. split; [split; [exists b,k|exists c,k]; auto using in_eq|].
    split; [exact (Point _ _ _ X Y)|exact M].
  - destruct (IH H) as (l & j & i & t & [(b1 & k & B & L & J & X) (c1 & m & C & L' & J' & Y)] & R & M).
    exists l,j,i,t. split; [split; [exists b1,k|exists c1,m]; auto using in_cons|auto].
Qed.

(** Every changed position contributes its moved pair to the function-wide
    list. *)
Local Lemma moved_in_layout (rel : CheckRenewProof.point_relation) bs cs :
  CheckRenewProof.layout rel bs cs ->
  CheckRenewProof.layout (fun _ _ i t => incl (moved_at i t) (moved_pairs_blocks bs cs)) bs cs.
Proof.
  intros H. remember (moved_pairs_blocks bs cs) as pairs. assert (Sub : incl (moved_pairs_blocks bs cs) pairs) by now subst.
  clear Heqpairs. induction H as [|b c bs cs (L & Ph & J & Len & R) _ IH]; constructor.
  - repeat split; try assumption. intros k i t X Y z M. apply Sub,in_or_app; left. apply moved_inst_index; exists k,i,t; auto.
  - apply IH. intros z InZ. apply Sub,in_or_app. now right.
Qed.

(** The edit records the original check, the replacement renewal, and the
    surviving source that dominates their position. *)
Local Definition move_info f g doms l j q s :=
  CheckRenewProof.known_source (build_names_info f) (fn_blocks f) s /\
  CheckRenewProof.source_site (fn_blocks g) s /\
  source_dominates doms (rs_label s) (rs_idx s) l j = true /\
  exists o p lo hi r al,
    CheckRenewProof.at_site (fn_blocks f) l j (Let q A o [p]) /\
    renewal_check o = Some (lo,hi,r,al) /\
    CheckRenewProof.at_site (fn_blocks g) l j (Let q A (Renew lo hi r al) [Tmp (rs_q s);p]).

(** An unchanged instruction contributes no moved pair. *)
Local Lemma moved_identical i : moved_at i i = [].
Proof.
  destruct i; try reflexivity. destruct k,o; try reflexivity. now destruct args as [|[| |] [|p [|]]].
Qed.

(** Each move in the scheduler's list has a certificate from the single-
    source renewal pass. *)
Local Lemma moved_certificate f doms q n : block_intervals (fn_blocks f) = Some doms ->
  let g := renew_checks_func RNAny f in In (q,n) (moved_pairs_blocks (fn_blocks f) (fn_blocks g)) ->
  exists l j s, rs_q s = n /\ move_info f g doms l j q s.
Proof.
  intros D g. destruct (CheckRenewProof.edits_for RNAny _ _ D) as (_ & _ & _ & _ & Bs). fold g in Bs.
  intros H. destruct (moved_from_layout _ _ _ _ _ Bs H) as (l & j & i & t & [I0 T] & Edit & M).
  destruct Edit as [<-|(k & _ & o & p & lo & hi & r & al & a & -> & Op & -> & Sup & Os)].
  - now rewrite moved_identical in M.
  - destruct a as [s d|s u d e]; [|discriminate (proj1 Sup)].
    assert (Row : moved_at (Let k A o [p]) (CheckRenewProof.new_check k p lo hi r al (CheckRenewProof.FromOne s d)) =
      [(k,rs_q s)]) by (destruct o; try discriminate; cbn [moved_at moved_pairs_insts CheckRenewProof.new_check]; now rewrite name_eqb_refl).
    rewrite Row in M. destruct M as [E|[]]. injection E as Eq En. subst k n.
    inversion Os as [|? ? [Known [Site Dom]] Tail]; subst. exists l,j,s. split; [reflexivity|].
    unfold move_info. split; [exact Known|]. split; [exact Site|]. split; [exact Dom|]. exists o,p,lo,hi,r,al; auto.
Qed.

(** The index inserts rows in list order and retains the last value for each
    name. *)
Local Definition index_rows {X} (pairs : list (name * X)) :=
  fold_left (fun m qq => nm_add (fst qq) (snd qq) m) pairs nm_empty.

(** A lookup in the completed index agrees with a search from the end of the
    list. *)
Local Lemma index_lookup {X} q (pairs : list (name * X)) : nm_find q (index_rows pairs) = lookup q (rev pairs).
Proof.
  unfold index_rows. assert (Gen : forall xs (m : nmap X), nm_find q
    (fold_left (fun m qq => nm_add (fst qq) (snd qq) m) xs m) =
    match lookup q (rev xs) with Some v => Some v | None => nm_find q m end).
  { induction xs as [|[k v] xs IH]; intro m; [reflexivity|].
    cbn [fold_left rev]. rewrite IH,lookup_app,nm_find_add. destruct (lookup q (rev xs)); [reflexivity|].
    cbn [lookup fst snd]. now destruct (name_eqb q k). }
  rewrite Gen,nm_find_empty. now destruct (lookup q (rev pairs)).
Qed.

(** Each successful lookup identifies an entry that occurred in the input
    rows. *)
Local Lemma indexed_member {X} (ps : list (name * X)) q v : nm_find q (index_rows ps) = Some v -> In (q,v) ps.
Proof.
  rewrite index_lookup. intro L. destruct (lookup_some_in _ _ _ _ L) as (k & E & H).
  apply term_eqb_eq in E. subst k. now apply (proj2 (in_rev _ _)).
Qed.

(** An unambiguous row remains available after every insertion. *)
Local Lemma indexed_unique {X} (ps : list (name * X)) q v :
  (forall w, In (q,w) ps -> w = v) -> In (q,v) ps -> nm_find q (index_rows ps) = Some v.
Proof.
  intros U H. rewrite index_lookup. apply lookup_unambiguous; [now apply (proj1 (in_rev _ _))|].
  intros w I0. apply U. now apply (proj2 (in_rev _ _)).
Qed.

(** A successful lookup by block label and instruction index witnesses an
    occurrence in the function. *)
Local Definition site_occurs f l j i (H : CheckRenewProof.at_site (fn_blocks f) l j i) : occurs f i.
Proof. destruct H as (b & n & B & L & J & X). exists b. split; [exact B|eapply nth_error_In; exact X]. Qed.

(** The move list pairs each replaced proof with the source used by its new
    renewal. *)
Local Definition edits f := moved_pairs_blocks (fn_blocks f) (fn_blocks (renew_checks_func RNAny f)).
(** The scheduler sorts these pairs before inserting them into its source
    map. *)
Local Definition sorted_edits f := Order.msort
  (fun a b : name * name => thenc (term_compare (fst a) (fst b)) (term_compare (snd a) (snd b))) (edits f).

(** Sorting preserves membership of each moved pair. *)
Local Lemma sorted_in f z : In z (sorted_edits f) <-> In z (edits f).
Proof.
  unfold sorted_edits. split; eapply Permutation_in; [apply CheckRenewProof.msort_perm|apply Permutation_sym,CheckRenewProof.msort_perm].
Qed.

(** A proof's unique destination instruction determines which source its
    replacement reads. *)
Local Lemma edit_unique f doms q n m : block_intervals (fn_blocks f) = Some doms ->
  PizlonateEvidenceProof.unique_proof_defs_func (renew_checks_func RNAny f) = true ->
  In (q,n) (edits f) -> In (q,m) (edits f) -> n = m.
Proof.
  intros D U N M. destruct (moved_certificate _ _ _ _ D N) as (l & j & s & <- & _ & _ & _ & o & p & lo & hi & r & al & _ & _ & I0).
  destruct (moved_certificate _ _ _ _ D M) as (k & z & t & <- & _ & _ & _ & o' & p' & lo' & hi' & r' & al' & _ & _ & J).
  apply site_occurs in I0,J. pose proof (once_at _ _ _ _ U I0) as One.
  pose proof (only_definition _ _ _ _ _ I0 One) as A0. pose proof (only_definition _ _ _ _ _ J One) as B0. congruence.
Qed.

(** A surviving source still defines a check in the renewed function, so its
    name cannot also define a moved renewal. *)
Local Lemma source_unmoved f doms s : block_intervals (fn_blocks f) = Some doms ->
  let g := renew_checks_func RNAny f in PizlonateEvidenceProof.unique_proof_defs_func g = true ->
  CheckRenewProof.source_site (fn_blocks g) s -> forall n, ~ In (rs_q s,n) (edits f).
Proof.
  intros D g U (b & j & o & r & B & L & J & N & Op) n H.
  destruct (moved_certificate _ _ _ _ D H) as (l & k & s' & _ & _ & _ & _ & o' & p & lo & hi & r' & al & _ & _ & T).
  apply site_occurs in T. assert (I0 : occurs g (Let (rs_q s) A o [Tmp (rs_p s)])).
  { exists b. split; [exact B|eapply nth_error_In; exact N]. }
  pose proof (once_at _ _ _ _ U I0) as One.
  pose proof (only_definition _ _ _ _ _ I0 One) as Eq. pose proof (only_definition _ _ _ _ _ T One) as Eq'.
  fold g in Eq'. rewrite Eq in Eq'. discriminate.
Qed.

(** An instruction contributes either a singleton row or no rows. *)
Local Definition optional_row {X} (v : option X) := match v with Some x => [x] | None => [] end.
(** Flattening the blocks lists the rows in the order in which their
    instructions occur. *)
Local Definition body_rows {X} (read_row : inst -> option (name * X)) bs :=
  flat_map (fun b => flat_map (fun i => optional_row (read_row i)) (b_insts b)) bs.
(** An instruction with a row updates the table at that row's name. *)
Local Definition insert_row {X} (read_row : inst -> option (name * X)) (m : nmap X) i :=
  match read_row i with Some (q,v) => nm_add q v m | None => m end.

(** The nested block and instruction folds build the same index as the
    flattened list. *)
Local Lemma body_index {X} (read_row : inst -> option (name * X)) bs :
  fold_left (fun m b => fold_left (insert_row read_row) (b_insts b) m) bs nm_empty =
  index_rows (body_rows read_row bs).
Proof.
  unfold body_rows,index_rows. generalize (@nm_empty X). induction bs as [|b bs IH]; intro m; [reflexivity|].
  cbn [fold_left flat_map]. rewrite IH,fold_left_app. f_equal. generalize m.
  induction (b_insts b) as [|i xs J]; intro acc; [reflexivity|]. cbn [flat_map fold_left]. rewrite J,fold_left_app.
  unfold insert_row. destruct (read_row i) as [[q v]|]; reflexivity.
Qed.

(** Every row has an instruction that produced it, and every such
    instruction contributes its row. *)
Local Lemma rows_occurrence {X} (read_row : inst -> option (name * X)) f z :
  In z (body_rows read_row (fn_blocks f)) <-> exists i, occurs f i /\ read_row i = Some z.
Proof.
  unfold body_rows. split.
  - intro T. apply in_flat_map in T as (b & B & T). apply in_flat_map in T as (i & I0 & T).
    destruct (read_row i) eqn:R; [|contradiction]. destruct T as [->|[]]. exists i; split; [exists b; auto|exact R].
  - intros (i & (b & B & I0) & R). apply in_flat_map. exists b. split; auto. apply in_flat_map.
    exists i. split; auto. rewrite R. now left.
Qed.

(** The repointing index returns the same bounds and alignment as the
    validator's renewal-source table. *)
Local Lemma repoint_lookup f q :
  nm_find q (build_repoint_sources (single_definitions f) (fn_blocks f)) = lookup q (sources f).
Proof.
  unfold build_repoint_sources. change (nm_find q (fold_left (fun m b =>
     fold_left (insert_row (renew_source (single_definitions f))) (b_insts b) m) (fn_blocks f) nm_empty) = lookup q (sources f)).
  rewrite body_index. set (ps := body_rows (renew_source (single_definitions f)) (fn_blocks f)).
  assert (Spec : forall row, In (q,row) ps <-> lookup q (sources f) = Some row).
  { intro row. unfold ps. rewrite rows_occurrence,sources_spec. reflexivity. }
  destruct (lookup q (sources f)) as [v|] eqn:L.
  - apply indexed_unique; [intros w H; apply Spec in H; congruence|apply Spec; reflexivity].
  - destruct (nm_find q (index_rows ps)) eqn:M; [|reflexivity]. apply indexed_member,Spec in M. discriminate.
Qed.

(** A renewal flags its old source if the proposed root fails to cover its
    pointer, span, or alignment. *)
Local Definition bad_row once srcs fuel moved i :=
  match i with
  | Let _ A (Renew lo hi _ al) [Tmp s;p] =>
      match nm_find s moved with Some _ =>
        if repoint_covers once srcs (root_source fuel moved s) p lo hi al then None else Some (s,tt)
      | None => None end
  | _ => None end.

(** Scanning for failed readers indexes precisely the rows that their
    instructions contribute. *)
Local Lemma bad_index once srcs fuel moved f :
  find_bad_repoints once srcs fuel moved (fn_blocks f) =
  index_rows (body_rows (bad_row once srcs fuel moved) (fn_blocks f)).
Proof.
  unfold find_bad_repoints. rewrite <- body_index. generalize (@nm_empty unit).
  induction (fn_blocks f) as [|b bs IH]; intro m; [reflexivity|]. cbn [fold_left]. rewrite IH. f_equal.
  generalize m. induction (b_insts b) as [|i xs J]; intro acc; [reflexivity|]. cbn [fold_left]. rewrite J. f_equal.
  unfold insert_row,bad_row. destruct i; try reflexivity. destruct k,o; try reflexivity.
  destruct args as [|[s| |] [|p [|]]]; try reflexivity. destruct (nm_find s moved); [|reflexivity].
  now destruct (repoint_covers _ _ _ _ _ _ _).
Qed.

(** The scheduler uses any-distance renewal after widening. *)
Local Definition renewed f := renew_checks_func RNAny f.
(** The final function repairs source references in the renewed body. *)
Local Definition restored f := repointed_func f (renewed f).
(** The source search allows one more step than the number of recorded
    moves. *)
Local Definition move_fuel f := S (length (sorted_edits f)).
(** The first map indexes every change before any source is restored. *)
Local Definition all_moves f := index_rows (sorted_edits f).
(** The scheduler collects each moved source for which at least one reader
    fails the coverage test. *)
Local Definition bad_sources f :=
  let g := renewed f in let once := single_definitions g in
  find_bad_repoints once (build_repoint_sources once (fn_blocks g)) (move_fuel f) (all_moves f) (fn_blocks g).
(** The final map retains only moves whose readers passed the test. *)
Local Definition good_moves f := index_rows (filter (fun z => negb (nm_mem (fst z) (bad_sources f))) (sorted_edits f)).
(** Readers follow the final map to their surviving source. *)
Local Definition root f q := root_source (move_fuel f) (good_moves f) q.
(** Each instruction position uses the same failed-reader set and final map
    as the whole function. *)
Local Definition restore_at f := restored_point (bad_sources f) (move_fuel f) (good_moves f).

(** Filtering rows by a predicate on their keys removes exactly the rejected
    keys from the index. *)
Local Lemma filtered_index {X} (ps : list (name * X)) pred q :
  nm_find q (index_rows (filter (fun p => pred (fst p)) ps)) =
  if pred q then nm_find q (index_rows ps) else None.
Proof.
  rewrite !index_lookup, <- filter_rev. induction (rev ps) as [|[k v] xs IH]; [now destruct (pred q)|].
  cbn [filter fst]. destruct (name_eqb q k) eqn:E.
  - apply term_eqb_eq in E. subst k. destruct (pred q) eqn:P; cbn [lookup]; rewrite ?name_eqb_refl; congruence.
  - destruct (pred k); cbn [lookup]; rewrite E; exact IH.
Qed.

(** A flagged source disappears from the final move map. Every other lookup
    keeps its original value. *)
Local Lemma kept_lookup f q :
  nm_find q (good_moves f) = if nm_mem q (bad_sources f) then None else nm_find q (all_moves f).
Proof. unfold good_moves. rewrite (filtered_index _ (fun n => negb (nm_mem n (bad_sources f))) q). now destruct (nm_mem q (bad_sources f)). Qed.

(** The indexed moves correspond exactly to the recorded pairs because each
    proof has one definition. *)
Local Lemma moves_spec f doms q n : block_intervals (fn_blocks f) = Some doms ->
  PizlonateEvidenceProof.unique_proof_defs_func f = true ->
  (nm_find q (all_moves f) = Some n <-> In (q,n) (edits f)).
Proof.
  intros D U. split; [intros H; apply sorted_in,indexed_member,H|].
  intros H. apply indexed_unique; [|now apply sorted_in]. intros w W. apply sorted_in in W.
  eapply edit_unique; [exact D|exact (renew_unique _ _ U)|exact W|exact H].
Qed.

(** A source chosen by the renewal pass is absent from both move maps. *)
Local Lemma source_absent f doms s : block_intervals (fn_blocks f) = Some doms ->
  PizlonateEvidenceProof.unique_proof_defs_func f = true ->
  CheckRenewProof.source_site (fn_blocks (renewed f)) s ->
  nm_find (rs_q s) (all_moves f) = None /\ nm_find (rs_q s) (good_moves f) = None.
Proof.
  intros D U Site. assert (N : nm_find (rs_q s) (all_moves f) = None).
  { destruct (nm_find (rs_q s) (all_moves f)) eqn:E; [|reflexivity]. exfalso.
    apply (source_unmoved _ _ _ D (renew_unique _ _ U) Site n), (moves_spec _ _ _ _ D U), E. }
  split; [exact N|rewrite kept_lookup,N; now destruct (nm_mem _ _)].
Qed.

(** The source search stops at a name with no outgoing move. *)
Local Lemma root_absent fuel moves q : nm_find q moves = None -> root_source fuel moves q = q.
Proof. intro N. destruct fuel; [reflexivity|cbn [root_source]; now rewrite N]. Qed.

(** The preliminary search follows one move to a surviving source. The final
    search keeps the starting name when the scheduler restores its check. *)
Local Lemma root_case f doms q n : block_intervals (fn_blocks f) = Some doms ->
  PizlonateEvidenceProof.unique_proof_defs_func f = true -> nm_find q (all_moves f) = Some n ->
  root_source (move_fuel f) (all_moves f) q = n /\
  root f q = if nm_mem q (bad_sources f) then q else n.
Proof.
  intros D U N. destruct (moved_certificate _ _ _ _ D (proj1 (moves_spec _ _ _ _ D U) N))
    as (l & j & s & <- & _ & Site & _).
  destruct (source_absent _ _ _ D U Site) as [A B].
  unfold root,move_fuel. cbn [root_source]. rewrite N,kept_lookup,N. rewrite (root_absent _ _ _ A).
  split; [reflexivity|]. destruct (nm_mem _ _); [reflexivity|apply root_absent,B].
Qed.

(** Every reader of a retained move passes the validator's exact pointer-
    distance and range test against the surviving source. *)
Local Lemma reader_covers f doms q n ptr lo hi r al dst :
  block_intervals (fn_blocks f) = Some doms -> PizlonateEvidenceProof.unique_proof_defs_func f = true ->
  occurs (renewed f) (Let dst A (Renew lo hi r al) [Tmp q;ptr]) ->
  nm_find q (all_moves f) = Some n -> nm_mem q (bad_sources f) = false ->
  cover_row (single_definitions (renewed f)) (lookup n (sources (renewed f))) ptr lo hi al = true.
Proof.
  intros D U Occ Move Good. set (g := renewed f) in *.
  set (once := single_definitions g). set (srcs := build_repoint_sources once (fn_blocks g)).
  pose proof (proj1 (root_case _ _ _ _ D U Move)) as ToRoot.
  assert (C : repoint_covers once srcs n ptr lo hi al = true).
  { destruct (repoint_covers once srcs n ptr lo hi al) eqn:C; [reflexivity|].
    exfalso. unfold bad_sources in Good. fold g once srcs in Good. rewrite bad_index in Good.
    set (pairs := body_rows (bad_row once srcs (move_fuel f) (all_moves f)) (fn_blocks g)) in *.
    assert (InP : In (q,tt) pairs).
    { unfold pairs. apply rows_occurrence. eexists. split; [exact Occ|].
      cbn [bad_row]. rewrite Move,ToRoot,C. reflexivity. }
    pose proof (indexed_unique pairs q tt ltac:(intros [] _; reflexivity) InP) as InBad.
    unfold nm_mem in Good. rewrite InBad in Good. discriminate. }
  unfold repoint_covers in C. unfold srcs,once in C. rewrite repoint_lookup in C. exact C.
Qed.

(** ## Instruction sites after restoration

    Restoration reads the original and renewed blocks together. Keeping both
    instruction positions ties each final check or renewal to the source
    that the renewal pass selected. *)

(** Two comparisons at the same position can share the concrete input and
    output sites as witnesses. *)
Local Lemma extend_layout (R0 R1 : CheckRenewProof.point_relation) bs cs :
  CheckRenewProof.layout R0 bs cs -> CheckRenewProof.layout R1 bs cs ->
  CheckRenewProof.layout (fun l j i t => same_site bs cs l j i t /\ R0 l j i t /\ R1 l j i t) bs cs.
Proof.
  intros X Y. assert (F : forall xs ys, incl xs bs -> incl ys cs -> CheckRenewProof.layout R0 xs ys ->
    CheckRenewProof.layout R1 xs ys ->
    CheckRenewProof.layout (fun l j i t => same_site bs cs l j i t /\ R0 l j i t /\ R1 l j i t) xs ys).
  { intros xs ys B C H. induction H as [|b c xs ys (L & Ph & J & Len & R) _ IH]; intro H1;
      inversion H1 as [|? ? ? ? Pair More]; subst; constructor.
    - destruct Pair as (_ & _ & _ & _ & S). split; [exact L|]. split; [exact Ph|]. split; [exact J|]. split; [exact Len|].
      intros n i t N T. split; [|split; [apply R|apply S]; assumption].
      split; [exists b,n; split; [apply B; now left|auto]|exists c,n; split; [apply C; now left|auto]].
    - apply IH; [intros z Z0; apply B; now right|intros z Z0; apply C; now right|exact More]. }
  apply F; auto using incl_refl.
Qed.

(** The indexed edit connects a renewal certificate to the move list at the
    same instruction position. *)
Local Definition indexed_edit f doms l j i t :=
  same_site (fn_blocks f) (fn_blocks (renewed f)) l j i t /\
  CheckRenewProof.output_edit RNAny f (renewed f) doms l j i t /\ incl (moved_at i t) (edits f).
(** The instruction at the final site comes from restoring or repointing the
    intermediate edit. *)
Local Definition final_edit f doms l j i u :=
  exists t, indexed_edit f doms l j i t /\ u = restore_at f i t.

(** Restoring two instruction streams preserves their length and computes
    the final instruction at each index. *)
Local Lemma zip_edits bad fuel moves xs ys :
  length xs = length ys ->
  length (repointed_or_restored_insts bad fuel moves xs ys) = length xs /\
  forall n i, nth_error xs n = Some i -> exists t, nth_error ys n = Some t /\
    nth_error (repointed_or_restored_insts bad fuel moves xs ys) n = Some (restored_point bad fuel moves i t).
Proof.
  revert ys. induction xs as [|i xs IH]; intros [|t ys] Len; try discriminate.
  - split; [reflexivity|intros [|n] z H; discriminate].
  - injection Len as Len. destruct (IH _ Len) as [N S]. split.
    + cbn [repointed_or_restored_insts length]. now rewrite N.
    + intros [|n] z Z0; [injection Z0 as <-; exists t; now split|apply S; exact Z0].
Qed.

(** Walking the paired blocks carries their renewal certificates into the
    restored body. *)
Local Lemma zip_layout f doms bs cs : CheckRenewProof.layout (indexed_edit f doms) bs cs ->
  CheckRenewProof.layout (final_edit f doms) bs
    (repointed_or_restored_blocks (bad_sources f) (move_fuel f) (good_moves f) bs cs).
Proof.
  induction 1 as [|b c xs ys (L & Ph & J & Len & E) _ IH]; constructor; [|exact IH].
  cbn [repointed_or_restored_blocks]. destruct (zip_edits (bad_sources f) (move_fuel f) (good_moves f)
    _ _ Len) as [N S]. repeat split; try assumption; [symmetry; exact N|].
  intros n i u X Y. destruct (S _ _ X) as (t & T & Eq). cbn [b_insts] in Y. rewrite Eq in Y.
  exists t. split; [exact (E _ _ _ X T)|now injection Y].
Qed.

(** With no recorded moves, restoration keeps every instruction in the
    intermediate body. *)
Local Lemma empty_restore f : edits f = [] -> forall i t, restore_at f i t = t.
Proof.
  intros E. assert (Sorted : sorted_edits f = []) by (unfold sorted_edits; rewrite E; reflexivity).
  assert (Good : good_moves f = nm_empty) by (unfold good_moves; rewrite Sorted; reflexivity).
  assert (All : all_moves f = nm_empty) by (unfold all_moves; rewrite Sorted; reflexivity).
  assert (Bad : forall q, nm_mem q (bad_sources f) = false).
  { intro q. unfold bad_sources. rewrite All,bad_index. unfold nm_mem. destruct (nm_find q _) eqn:M; [|reflexivity].
    apply indexed_member,rows_occurrence in M as (i & Occ & R).
    destruct i; try discriminate. destruct k,o; try discriminate.
    destruct args as [|[n| |] [|p [|]]]; discriminate. }
  intros i t. unfold restore_at,restored_point. rewrite Good.
  assert (Unchanged : repointed_inst (move_fuel f) nm_empty t = t).
  { destruct t; try reflexivity. destruct k,o; try reflexivity. destruct args as [|[n| |] [|p [|]]]; reflexivity. }
  destruct i; try exact Unchanged. destruct k; try exact Unchanged. destruct t; try exact Unchanged.
  destruct k; try exact Unchanged. destruct o0; try exact Unchanged. destruct o; rewrite ?Bad,?andb_false_r; exact Unchanged.
Qed.

(** A site comparison can forget information while keeping the same pairs of
    instruction positions. *)
Local Lemma layout_weaken (R S : CheckRenewProof.point_relation) bs cs :
  CheckRenewProof.layout R bs cs -> (forall l j i t, R l j i t -> S l j i t) ->
  CheckRenewProof.layout S bs cs.
Proof.
  intros H F. induction H as [|b c bs cs (L & Ph & J & Len & E) _ IH]; constructor; auto.
  repeat split; try assumption. intros n i t X Y. apply F; eauto.
Qed.

(** Each final instruction has an intermediate witness, including when the
    scheduler skips an empty move list. *)
Local Lemma final_layout f doms : block_intervals (fn_blocks f) = Some doms ->
  CheckRenewProof.function_pair (final_edit f doms) f (restored f).
Proof.
  intros D. destruct (CheckRenewProof.edits_for RNAny f doms D) as (N & L & Rt & P & Bs).
  fold (renewed f) in *. pose proof (extend_layout _ _ _ _ Bs (moved_in_layout _ _ _ Bs)) as Layout.
  change (CheckRenewProof.layout (indexed_edit f doms) (fn_blocks f) (fn_blocks (renewed f))) in Layout.
  unfold restored,repointed_func. change (moved_pairs_blocks (fn_blocks f) (fn_blocks (renewed f))) with (edits f).
  destruct (edits f) as [|z zs] eqn:E.
  - repeat split; try assumption. unfold final_edit.
    eapply layout_weaken; [exact Layout|]. intros. eexists; split; [eassumption|].
    symmetry; now apply empty_restore.
  - replace (z::zs) with (edits f) by exact E. fold (sorted_edits f) (move_fuel f).
    rewrite single_definitions_fast_eq. repeat split; try assumption. exact (zip_layout _ _ _ _ Layout).
Qed.

(** A renewal with a named source identifies both that proof and the pointer
    whose range it requests. *)
Local Definition reader i :=
  match i with Let q A (Renew lo hi r al) [Tmp s;p] => Some (q,lo,hi,r,al,s,p) | _ => None end.

(** A successful reader lookup recovers the original renewal and its
    operands. *)
Local Lemma reader_shape i :
  match reader i with Some (q,lo,hi,r,al,s,p) => i = Let q A (Renew lo hi r al) [Tmp s;p] | None => True end.
Proof.
  destruct i; try exact I. destruct k,o; try exact I. destruct args as [|[s| |] [|p [|]]]; first [reflexivity|exact I].
Qed.

(** An existing renewal follows the final source map even when the renewal
    pass left its instruction untouched. *)
Local Lemma restore_same f i :
  restore_at f i i = match reader i with
  | Some (q,lo,hi,r,al,s,p) => Let q A (Renew lo hi r al) [Tmp (root f s);p] | None => i end.
Proof.
  destruct i; try reflexivity. destruct k,o; try reflexivity. destruct args as [|[s| |] [|p [|]]]; reflexivity.
Qed.

(** A newly introduced renewal reverts to its original check if any reader
    flags its destination. *)
Local Lemma restore_changed f q o ptr lo hi r al s :
  renewal_check o = Some (lo,hi,r,al) ->
  restore_at f (Let q A o [ptr]) (Let q A (Renew lo hi r al) [Tmp s;ptr]) =
    if nm_mem q (bad_sources f) then Let q A o [ptr] else Let q A (Renew lo hi r al) [Tmp (root f s);ptr].
Proof.
  destruct o; try discriminate; intro Eq; unfold restore_at,restored_point; now rewrite name_eqb_refl.
Qed.

(** A replacement that reads a named source records the pair of proof names
    in the move list. *)
Local Lemma moved_changed q o ptr lo hi r al s :
  renewal_check o = Some (lo,hi,r,al) ->
  In (q,s) (moved_at (Let q A o [ptr]) (Let q A (Renew lo hi r al) [Tmp s;ptr])).
Proof.
  destruct o; try discriminate; intros; cbn [moved_at moved_pairs_insts]; rewrite name_eqb_refl; now left.
Qed.

(** A site can keep its instruction, redirect an existing renewal, or
    introduce a renewal with a dominating source. *)
Local Definition ordinary_edit f doms l j i t :=
  (i = t /\ reader i = None) \/
  (exists q lo hi r al s ptr, i = Let q A (Renew lo hi r al) [Tmp s;ptr] /\
    t = Let q A (Renew lo hi r al) [Tmp (root f s);ptr] /\ occurs (renewed f) i) \/
  exists q o ptr lo hi r al s d, i = Let q A o [ptr] /\ renewal_check o = Some (lo,hi,r,al) /\
    t = Let q A (Renew lo hi r al) [Tmp (rs_q s);ptr] /\
    CheckRenewProof.supports RNAny (build_names_info f) (single_definitions f) ptr lo hi r al (CheckRenewProof.FromOne s d) /\
    CheckRenewProof.known_source (build_names_info f) (fn_blocks f) s /\
    CheckRenewProof.source_site (fn_blocks (renewed f)) s /\ source_dominates doms (rs_label s) (rs_idx s) l j = true.

(** These cases account for every restored site. A new renewal already reads
    a surviving source. *)
Local Lemma classify_edit f doms l j i u :
  block_intervals (fn_blocks f) = Some doms -> PizlonateEvidenceProof.unique_proof_defs_func f = true ->
  final_edit f doms l j i u -> ordinary_edit f doms l j i u.
Proof.
  intros D U (t & [[I0 T] [Edit All]] & ->).
  destruct Edit as [<-|(q & _ & o & p & lo & hi & r & al & a & -> & Op & -> & Sup & Os)].
  - rewrite restore_same. pose proof (reader_shape i) as Eq.
    destruct (reader i) as [[[[[[[q lo] hi] r] al] s] p]|] eqn:Read; [right; left|left; now split].
    exists q,lo,hi,r,al,s,p. split; [exact Eq|]. split; [reflexivity|exact (site_occurs _ _ _ _ T)].
  - destruct a as [s d|s v d e]; [|discriminate (proj1 Sup)].
    inversion Os as [|? ? [K [Site Dom]] More]; subst. cbn [CheckRenewProof.new_check].
    rewrite (restore_changed _ _ _ _ _ _ _ _ _ Op). destruct (nm_mem q (bad_sources f)).
    + left. split; [reflexivity|destruct o; try discriminate; reflexivity].
    + right; right. unfold root. rewrite root_absent by exact (proj2 (source_absent _ _ _ D U Site)).
      exists q,o,p,lo,hi,r,al,s,d. split; [reflexivity|]. split; [exact Op|]. split; [reflexivity|].
      split; [exact Sup|]. auto.
Qed.

(** A changed site in the final pass always produces a renewal. *)
Local Definition pruning i t := i = t \/ exists q before lo r al hi s p,
  i = check_form q before lo r al p /\ t = Let q A (Renew lo hi r al) [Tmp s;p].

(** Replacing a check or repointing a renewal keeps its proof destination
    and pointer. *)
Local Lemma prune_shape i t : pruning i t -> shape i t.
Proof.
  intros [Eq|(q & k & lo & r & al & hi & s & p & -> & ->)]; [now left|right; now exists q,k,lo,r,al,(RenewSpan hi s),p].
Qed.

(** Every final edit either retains the instruction or leaves a renewal at
    its site. *)
Local Lemma final_prunes f doms l j i t : ordinary_edit f doms l j i t -> pruning i t.
Proof.
  intros [[Eq _]|[(q & lo & hi & r & al & s & p & -> & -> & _)|
    (q & o & p & lo & hi & r & al & s & d & -> & Op & -> & _)]]; [now left| |].
  - right. now exists q,(RenewSpan hi s),lo,r,al,hi,(root f s),p.
  - right. destruct o; try discriminate; injection Op as -> -> -> ->.
    + now exists q,(HeapSpan hi),lo,r,al,hi,(rs_q s),p.
    + now exists q,(EarlySpan hi ahi),lo,r,al,hi,(rs_q s),p.
Qed.

(** Each class of final edit preserves the instruction fields used in the
    structural comparison. *)
Local Lemma edit_shape f doms l j i t : ordinary_edit f doms l j i t -> shape i t.
Proof. intros E. exact (prune_shape _ _ (final_prunes _ _ _ _ _ _ E)). Qed.

(** A positional certificate implies a pairwise instruction relation
    whenever each edit satisfies that relation. *)
Local Lemma paired_layout (R0 : CheckRenewProof.point_relation) (rel : inst -> inst -> Prop) f g :
  CheckRenewProof.function_pair R0 f g -> (forall l j i t, R0 l j i t -> rel i t) -> paired_func rel f g.
Proof.
  intros (N & L & Rt & P & Bs) F. split; [exact N|]. split; [exact L|]. split; [exact Rt|]. split; [exact P|].
  induction Bs as [|b c bs cs (Lab & Ph & Ju & Len & E) _ IH]; constructor; [|exact IH].
  repeat split; try assumption. apply CheckRenewProof.pair_nth; [exact Len|]. intros; eapply F,E; eauto.
Qed.

(** Restoring or redirecting renewals preserves the function signature and
    control-flow layout. *)
Local Lemma restored_shape f doms : block_intervals (fn_blocks f) = Some doms ->
  PizlonateEvidenceProof.unique_proof_defs_func f = true -> shaped_func f (restored f).
Proof.
  intros D U. eapply paired_layout; [exact (final_layout _ _ D)|].
  intros l j i t E. exact (edit_shape _ _ _ _ _ _ (classify_edit _ _ _ _ _ _ D U E)).
Qed.

(** Any-distance renewal retains the instruction positions and pointer
    operands used for validation. *)
Local Lemma renewal_shape f : shaped_func f (renewed f).
Proof.
  eapply func_weaken; [|exact (renewal_layout RNAny f ltac:(discriminate))].
  intros i t [Eq|(q & o & p & lo & hi & r & al & s & -> & Op & ->)]; [now left|right].
  destruct o; try discriminate; injection Op as -> -> -> ->.
  - now exists q,(HeapSpan hi),lo,r,al,(RenewSpan hi s),p.
  - now exists q,(EarlySpan hi ahi),lo,r,al,(RenewSpan hi s),p.
Qed.

(** Every intermediate instruction has a corresponding final site where
    restoration applies to its original partner. *)
Local Lemma middle_occurs f doms t : block_intervals (fn_blocks f) = Some doms ->
  NoDup (map b_label (fn_blocks f)) -> occurs (renewed f) t ->
  exists i, occurs (restored f) (restore_at f i t).
Proof.
  intros D U (c & C & T). destruct (In_nth_error _ _ T) as (n & X).
  assert (Site : CheckRenewProof.at_site (fn_blocks (renewed f)) (b_label c) (Z.of_nat n) t) by (exists c,n; auto).
  destruct (CheckRenewProof.edits_for RNAny _ _ D) as (_ & _ & _ & _ & Bs). fold (renewed f) in Bs.
  destruct (CheckRenewProof.layout_back _ _ _ _ _ _ Bs Site) as (i & I0 & _).
  destruct (final_layout _ _ D) as (_ & _ & _ & _ & F).
  destruct (CheckRenewProof.layout_forward _ _ _ _ _ _ F I0) as (u & Out & v & [[_ V] _] & ->).
  assert (t = v) as <- by (eapply CheckRenewProof.site_unique; [|exact Site|exact V]; rewrite <- (CheckRenewProof.layout_labels _ _ _ Bs); exact U).
  exists i. exact (site_occurs _ _ _ _ Out).
Qed.

(** An instruction that supplies a renewal source survives restoration
    because it still defines a check. *)
Local Lemma source_ignores_restore f once i t q row : renew_source once t = Some(q,row) -> restore_at f i t = t.
Proof.
  destruct row as [[[p lo] hi] al]. intro R. destruct (source_fields _ _ _ _ _ _ _ R) as (o & args & -> & Arg & _).
  destruct i; try (destruct o; first [discriminate Arg|reflexivity]). destruct k,o; first [discriminate Arg|reflexivity].
Qed.

(** Every source in the intermediate validator table keeps its row in the
    final function. *)
Local Lemma middle_source f doms q row : block_intervals (fn_blocks f) = Some doms ->
  NoDup (map b_label (fn_blocks f)) -> PizlonateEvidenceProof.unique_proof_defs_func f = true ->
  lookup q (sources (renewed f)) = Some row -> lookup q (sources (restored f)) = Some row.
Proof.
  intros D Labels U R. apply sources_spec in R as (t & Occ & Row).
  destruct (middle_occurs _ _ _ D Labels Occ) as (i & New). rewrite (source_ignores_restore _ _ _ _ _ _ Row) in New.
  apply sources_spec. exists t. split; [exact New|]. rewrite (source_table_eq _ _ _ (refines_single_definitions _ _ (restored_shape _ _ D U))).
  now rewrite <- (source_table_eq _ _ _ (refines_single_definitions _ _ (renewal_shape f))).
Qed.

(** A source absent from the final move map keeps its original row,
    including the bounds of a restored check. *)
Local Lemma kept_source f doms q row : block_intervals (fn_blocks f) = Some doms ->
  PizlonateEvidenceProof.unique_proof_defs_func f = true -> nm_find q (good_moves f) = None ->
  lookup q (sources f) = Some row -> lookup q (sources (restored f)) = Some row.
Proof.
  intros D U NotMoved R. apply sources_spec in R as (i & (b & B & I0) & Row).
  destruct (In_nth_error _ _ I0) as (n & N).
  destruct (final_layout _ _ D) as (_ & _ & _ & _ & F).
  destruct (CheckRenewProof.layout_forward _ _ _ (b_label b) (Z.of_nat n) i F ltac:(exists b,n; auto))
    as (u & Out & t & [[_ T] [Edit All]] & ->).
  assert (E : restore_at f i t = i).
  { destruct Edit as [<-|(k & _ & o & p & lo & hi & r & al & a & -> & Op & -> & Sup & Os)].
    - exact (source_ignores_restore _ _ _ _ _ _ Row).
    - destruct a as [s d|]; [|discriminate (proj1 Sup)]. cbn [CheckRenewProof.new_check] in *.
      rewrite (restore_changed _ _ _ _ _ _ _ _ _ Op). destruct row as [[[p1 l1] h1] a1].
      destruct (source_fields _ _ _ _ _ _ _ Row) as (o' & args & Eq & _). injection Eq as -> _ _.
      rewrite kept_lookup in NotMoved. destruct (nm_mem q (bad_sources f)); [reflexivity|].
      pose proof (proj2 (moves_spec _ _ q (rs_q s) D U) (All _ (moved_changed _ _ _ _ _ _ _ _ Op))) as M. congruence. }
  rewrite E in Out. apply sources_spec. exists i. split; [exact (site_occurs _ _ _ _ Out)|].
  now rewrite (source_table_eq _ _ _ (refines_single_definitions _ _ (restored_shape _ _ D U))).
Qed.

(** A certified source appears in the final validator table with the bounds
    and alignment recorded in its certificate. *)
Local Lemma surviving_source f doms s : block_intervals (fn_blocks f) = Some doms ->
  NoDup (map b_label (fn_blocks f)) -> PizlonateEvidenceProof.unique_proof_defs_func f = true ->
  CheckRenewProof.known_source (build_names_info f) (fn_blocks f) s ->
  CheckRenewProof.source_site (fn_blocks (renewed f)) s ->
  lookup (rs_q s) (sources (restored f)) = Some(rs_p s,rs_lo s,rs_hi s,rs_al s).
Proof.
  intros D L U [_ [Q P0]] Site. apply (middle_source _ _ _ _ D L U), sources_spec.
  apply CheckRenewProof.source_as_site in Site as (o & r & S & Op).
  eexists. split; [exact (site_occurs _ _ _ _ S)|].
  unfold CheckRenewProof.source_inst in Op. pose proof (refines_single_definitions _ _ (renewal_shape f)) as Tabs.
  destruct o; try discriminate Op; injection Op as -> -> -> ->; cbn [renew_source];
    rewrite !(refines_once_has _ _ _ Tabs), !CheckRenewProof.count_once, Q, P0; reflexivity.
Qed.

(** An existing renewal either keeps its original covering source or passes
    the coverage test for its new source. *)
Local Lemma reader_permission md md' f doms dst q ptr lo hi r al :
  block_intervals (fn_blocks f) = Some doms -> setjmp_func f = false ->
  NoDup (map b_label (fn_blocks f)) -> PizlonateEvidenceProof.unique_proof_defs_func f = true ->
  occurs (renewed f) (Let dst A (Renew lo hi r al) [Tmp q;ptr]) ->
  permission (stage_sources md f doms) (Let dst A (Renew lo hi r al) [Tmp q;ptr]) = true ->
  permission (stage_sources md' (restored f) doms) (Let dst A (Renew lo hi r al) [Tmp (root f q);ptr]) = true.
Proof.
  intros D Sj Labels U Occ. rewrite !permission_renew. unfold stage_sources.
  pose proof (restored_shape _ _ D U) as Sh. rewrite (refines_setjmp_func _ _ Sh),Sj.
  change (cover_row (single_definitions f) (lookup q (sources f)) ptr lo hi al = true ->
    cover_row (single_definitions (restored f)) (lookup (root f q) (sources (restored f))) ptr lo hi al = true).
  assert (Keep : nm_find q (good_moves f) = None -> root f q = q ->
    cover_row (single_definitions f) (lookup q (sources f)) ptr lo hi al = true ->
    cover_row (single_definitions (restored f)) (lookup (root f q) (sources (restored f))) ptr lo hi al = true).
  { intros N ->. apply cover_wider; [exact (refines_single_definitions _ _ Sh)|].
    intros b l h a Row. exists h; split; [exact (kept_source _ _ _ _ D U N Row)|lia]. }
  destruct (nm_find q (all_moves f)) as [s|] eqn:M.
  - destruct (root_case _ _ _ _ D U M) as [_ To]. destruct (nm_mem q (bad_sources f)) eqn:B.
    + apply Keep; [now rewrite kept_lookup,B|exact To].
    + intros _. rewrite To. pose proof (reader_covers _ _ _ _ _ _ _ _ _ _ D U Occ M B) as Cov.
      unfold cover_row in Cov |- *. destruct (lookup s (sources (renewed f))) as [[[[p l] h] a]|] eqn:Row; [|discriminate].
      rewrite (middle_source _ _ _ _ D Labels U Row), (refines_pointer_distance _ _ _ _ (refines_single_definitions _ _ Sh)).
      rewrite (refines_pointer_distance _ _ _ _ (refines_single_definitions _ _ (renewal_shape f))) in Cov. exact Cov.
  - assert (Empty : nm_find q (good_moves f) = None) by (rewrite kept_lookup,M; now destruct (nm_mem _ _)).
    apply Keep; [exact Empty|apply root_absent,Empty].
Qed.

(** The final function only removes anticipated checks when it replaces them
    with renewals. *)
Local Lemma pruning_layout f doms : block_intervals (fn_blocks f) = Some doms ->
  PizlonateEvidenceProof.unique_proof_defs_func f = true -> paired_func pruning f (restored f).
Proof.
  intros D U. eapply paired_layout; [exact (final_layout _ _ D)|].
  intros l j i t E. exact (final_prunes _ _ _ _ _ _ (classify_edit _ _ _ _ _ _ D U E)).
Qed.

(** Removing an anticipated check cannot remove the justification of a
    different surviving check with a unique name. *)
Local Lemma push_justification f0 f1 n lo hi r al ahi p :
  shaped_func f0 f1 -> PizlonateEvidenceProof.unique_proof_defs_func f1 = true ->
  occurs f1 (Let n A (CheckAhead lo hi r al ahi) [p]) ->
  forall i t next js ks, pruning i t -> occurs f1 t -> mem n ks = mem n js ->
  mem n (match ahead_accepts (single_definitions f1) next t with Some q => q::ks | None => ks end) =
  mem n (match ahead_accepts (single_definitions f0) next i with Some q => q::js | None => js end).
Proof.
  intros Sh U Target i t next js ks [<-|(q & k & l & rr & a & h & s & ptr & -> & ->)] Occ Acc.
  - rewrite (accepts_same _ _ _ _ (refines_single_definitions _ _ Sh)).
    destruct (ahead_accepts _ _ _) as [q|]; [|exact Acc].
    change (name_eqb n q || mem n ks = name_eqb n q || mem n js). now rewrite Acc.
  - destruct k; try exact Acc. cbn [check_form ahead_accepts]. destruct (_ && _); [|exact Acc].
    change (mem n ks = name_eqb n q || mem n js). rewrite Acc. destruct (name_eqb n q) eqn:E; [|reflexivity].
    apply term_eqb_eq in E; subst q. pose proof (once_at _ _ _ _ U Target) as One.
    pose proof (only_definition _ _ _ _ _ Occ One) as A0. pose proof (only_definition _ _ _ _ _ Target One) as B0. congruence.
Qed.
(** The backward validator carries the same needs and records the same
    verdict for each anticipated check that survives. *)
Local Lemma ahead_kept f0 f1 n lo hi r al ahi p :
  paired_func pruning f0 f1 -> PizlonateEvidenceProof.unique_proof_defs_func f1 = true -> occurs f1 (Let n A (CheckAhead lo hi r al ahi) [p]) ->
  mem n (ahead_justified f1 (single_definitions f1)) = mem n (ahead_justified f0 (single_definitions f0)).
Proof.
  intros Pr U Target. pose proof (func_weaken _ _ _ _ prune_shape Pr) as F. pose proof (refines_single_definitions _ _ F) as Tbl.
  pose proof (proof_pointers_same _ _ F) as P0.
  destruct Pr as (N & L & Rt & Ps & Bs).
  pose proof (HalfCheckProof.Forall2_rev _ _ _ Bs) as Rev.
  unfold ahead_justified, ahead_fold. rewrite P0, (refines_blocks_labels _ _ (proj2 (proj2 (proj2 (proj2 F))))).
  set (ptrs := proof_pointers f0 (single_definitions f0)). set (order := map b_label (fn_blocks f0)).
  set (rel := fun (s t : list (name*facts) * list name) => fst s = fst t /\ mem n (snd s) = mem n (snd t)).
  assert (Fold : forall xs ys, Forall2 (paired_block pruning) xs ys -> (forall c, In c ys -> In c (fn_blocks f1)) ->
    forall st0 st1, rel st1 st0 ->
    rel (fold_left (ahead_block order (single_definitions f1) ptrs) ys st1)
        (fold_left (ahead_block order (single_definitions f0) ptrs) xs st0)).
  { intros xs ys H. induction H as [|b c xs ys (Lab & Ph & Ju & Ins) _ IH];
      intros Sub [m js] [m' ks] [Eq Mem]; cbn [fst snd] in Eq,Mem; subst m'; [now split|].
    cbn [fold_left]. apply IH; [intros; apply Sub; now right|]. unfold ahead_block. rewrite Lab,Ph,Ju.
    assert (Walk : forall ins outs, Forall2 pruning ins outs -> (forall t, In t outs -> occurs f1 t) ->
      forall after next js ks, mem n ks = mem n js ->
      let p0 := ahead_insts (single_definitions f0) ptrs ins after next js in
      let p1 := ahead_insts (single_definitions f1) ptrs outs after next ks in
      fst p1 = fst p0 /\ mem n (snd p1) = mem n (snd p0)).
    { intros ins outs R0. induction R0 as [|i t ins outs Sh _ Ind]; intros Sub0 after next u v E;
        [now split|]. cbn [ahead_insts]. rewrite (ahead_step_same _ _ _ _ _ _ Tbl (prune_shape _ _ Sh)).
      apply Ind; [intros; apply Sub0; now right|]. eapply push_justification;
        [exact F|exact U|exact Target|exact Sh|apply Sub0; now left|exact E]. }
    specialize (Walk _ _ (HalfCheckProof.Forall2_rev _ _ _ Ins)
      ltac:(intros t T; exists c; split; [apply Sub; now left|apply (proj2 (in_rev _ _)); exact T])).
    match goal with |- context [ahead_insts _ _ _ ?after ?next ks] => specialize (Walk after next js ks Mem) end.
    destruct (ahead_insts _ _ _ _ _ ks), (ahead_insts _ _ _ _ _ js).
    cbn [fst snd] in Walk. destruct Walk as [-> K]. now split. }
  specialize (Fold _ _ Rev ltac:(intros c H; apply (proj2 (in_rev _ _)); exact H) ([],[]) ([],[]) ltac:(now split)).
  exact (proj2 Fold).
Qed.

(** ## Dominance and evidence after repointing

    A redirected renewal reads a new proof operand. Its definition dominates
    the old source, and the old source dominates the reader. *)

(** When a use of a unique proof is dominated, the dominating definition
    must be the site where that proof was written. *)
Local Lemma named_site f doms l j q k o args u ix :
  CheckRenewProof.at_site (fn_blocks f) u ix (Let q k o args) ->
  once_has (single_definitions f) q = true -> dominated_use (temp_sites f) doms l j q = true ->
  site_dominates doms l j (SAt u ix) = true.
Proof.
  intros Site One. pose proof (only_definition _ _ _ _ _ (site_occurs _ _ _ _ Site) One) as Def.
  destruct (once_position _ _ _ Def) as (z & _ & Unique). destruct Site as (b & n & B & <- & -> & X).
  destruct (HalfCheckProof.temp_sites_has_inst _ _ _ _ _ _ _ B X) as (ss & S & I0).
  unfold dominated_use. rewrite S. intros H. apply existsb_exists in H as (v & InV & Dom).
  destruct (temp_sites_sound _ _ _ _ S I0) as (d & P0). destruct (temp_sites_sound _ _ _ _ S InV) as (e & P1).
  rewrite (proj1 (Unique _ _ P0)), <- (proj1 (Unique _ _ P1)). exact Dom.
Qed.

(** A redirected reader inherits dominance through its old source. Its new
    source also has the required class and is distinct from every limit
    temporary. *)
Local Lemma reader_static md f doms l j dst lo hi r al q p :
  block_intervals (fn_blocks f) = Some doms -> PizlonateEvidenceProof.unique_proof_defs_func f = true ->
  temp_classes_ok (temp_defs f) = true ->
  static_point md f doms l j (Let dst A (Renew lo hi r al) [Tmp q;p])
    (Let dst A (Renew lo hi r al) [Tmp (root f q);p]).
Proof.
  intros D U Classes. destruct (nm_find q (all_moves f)) as [n|] eqn:M.
  2: { unfold root. rewrite root_absent by (rewrite kept_lookup,M; now destruct (nm_mem _ _)). repeat split; trivial. }
  rewrite (proj2 (root_case _ _ _ _ D U M)). destruct (nm_mem q (bad_sources f)); [repeat split; trivial|].
  destruct (moved_certificate _ _ _ _ D (proj1 (moves_spec _ _ _ _ D U) M))
    as (lab & idx & s & <- & Known & _ & Dom & o & ptr & ll & hh & rr & aa & Site & _).
  destruct (CheckRenewProof.source_static _ _ _ _ _ Classes Known Dom) as (V & _ & Lim).
  assert (Transfer : dominated_use (temp_sites f) doms l j q = true ->
    dominated_use (temp_sites f) doms l j (rs_q s) = true).
  { intros Use. pose proof (once_at _ _ _ _ U (site_occurs _ _ _ _ Site)) as One.
    pose proof (named_site _ _ _ _ _ _ _ _ _ _ Site One Use) as Edge.
    apply (proj1 (proj2 (CheckRenewProof.source_static f doms l j s Classes Known ltac:(
      change (site_dominates doms l j (SAt (rs_label s) (rs_idx s)) = true);
      destruct (fn_blocks f) as [|b bs] eqn:Bs; [discriminate D|
      eapply Chain.site_dominates_trans; [exact D|exact Edge|exact Dom]])))). }
  unfold static_point. cbn [valid_inst op_arg_classes valid_op op_result_ok combine fst snd length
    Nat.eqb class_eqb forallb limit_use inst_uses value_temps flat_map app existsb].
  rewrite V,Lim. cbn [andb orb]. repeat rewrite andb_true_iff. rewrite negb_orb,andb_true_iff. intuition.
Qed.

(** Each final instruction passes the original site's typing, dominance, and
    limit-use obligations. *)
Local Lemma final_static md f doms l j i t : block_intervals (fn_blocks f) = Some doms ->
  PizlonateEvidenceProof.unique_proof_defs_func f = true -> temp_classes_ok (temp_defs f) = true ->
  final_edit f doms l j i t -> static_point md f doms l j i t.
Proof.
  intros D U C E. destruct (classify_edit _ _ _ _ _ _ D U E) as [[<- _]|
    [(q & lo & hi & r & al & s & p & -> & -> & Occ)|
     (q & o & p & lo & hi & r & al & s & d & -> & O & -> & Sup & K & Src & Dom)]].
  - repeat split; auto.
  - now apply reader_static.
  - destruct (CheckRenewProof.source_static _ _ _ _ _ C K Dom) as (V & G & Lim).
    destruct o; try discriminate; injection O as -> -> -> ->; unfold static_point;
      cbn [valid_inst op_arg_classes valid_op op_result_ok combine fst snd length
        Nat.eqb class_eqb forallb limit_use inst_uses value_temps flat_map app existsb];
      rewrite V,G,Lim; cbn [andb orb]; repeat rewrite andb_true_iff; tauto.
Qed.

(** Replacing a check with a renewal preserves transparency at the immediate
    access of every surviving anticipated check. *)
Local Lemma prune_followers xs ys : Forall2 pruning xs ys ->
  followers ahead_transparent xs -> followers ahead_transparent ys.
Proof.
  induction 1 as [|i t xs ys P Tail IH]; [trivial|]. intros [Now F]. split; [|now apply IH].
  intros b tl E Early. destruct P as [<-|(? & ? & ? & ? & ? & ? & ? & ? & _ & ->)];
    [|elim Early; reflexivity].
  rewrite E in Tail. inversion Tail as [|a b' rest tl' R T]; subst.
  specialize (Now a rest eq_refl Early). destruct R as [<-|(q & k & l & rr & al & h & s & p & -> & ->)]; [exact Now|].
  reflexivity.
Qed.

(** An instruction without a named renewal source cannot ask the validator
    to look up such a source. *)
Local Lemma unseen_form i : reader i = None ->
  match CheckReuseProof.form i with
  | CheckReuseProof.Bounds _ (CheckReuseProof.RenewFrom (Tmp _)) => False | _ => True end.
Proof.
  destruct i as [q k o args| | | | | | | | | |]; intro H; try exact I.
  destruct k,o; cbn [CheckReuseProof.form]; first [exact I|destruct args as [|[s| |] [|p [|w [|z xs]]]]; first [discriminate H|exact I]].
Qed.

(** Unchanged instructions keep their staged permissions. A surviving
    anticipated check retains its backward justification. *)
Local Lemma stable_permission md md' f doms i :
  block_intervals (fn_blocks f) = Some doms -> setjmp_func f = false ->
  PizlonateEvidenceProof.unique_proof_defs_func f = true -> occurs (restored f) i ->
  no_hull_or_half i = true -> reader i = None ->
  permission (stage_sources md f doms) i = true -> permission (stage_sources md' (restored f) doms) i = true.
Proof.
  intros D Sj U Occ No N. pose proof (restored_shape _ _ D U) as Sh.
  pose proof (refines_single_definitions _ _ Sh) as T. unfold permission,stage_sources.
  rewrite (refines_setjmp_func _ _ Sh),Sj. destruct (early_name i) as [n|] eqn:Early.
  - destruct i as [q k o args| | | | | | | | | |]; try discriminate. destruct k,o; try discriminate.
    destruct args as [|p [|]]; try discriminate. injection Early as <-. cbn [s_ahead].
    rewrite (ahead_kept _ _ _ _ _ _ _ _ _ (pruning_layout _ _ D U) (unique_shape _ _ Sh U) Occ). trivial.
  - pose proof (plain_form _ No) as P. pose proof (unseen_form _ N) as Z0.
    destruct (CheckReuseProof.form i) as [| |fa how| |]; [trivial|trivial| |trivial|trivial].
    destruct how as [|v|bd v|vl vh|v|v]; [trivial|destruct v; [contradiction|trivial|trivial]|contradiction|contradiction| |].
    + cbn [CheckReuseProof.allowed CheckReuseProof.justified s_once]. now rewrite (refines_guard_covers _ _ _ _ _ _ T).
    + cbn [CheckReuseProof.allowed CheckReuseProof.justified s_once]. now rewrite (refines_limit_covers _ _ _ _ _ _ T).
Qed.

(** A new renewal obtains its permission from the distance and span proved
    for its source. *)
Local Lemma fresh_permission md' f doms dst o ptr lo hi r al s d :
  block_intervals (fn_blocks f) = Some doms -> setjmp_func f = false ->
  NoDup (map b_label (fn_blocks f)) -> PizlonateEvidenceProof.unique_proof_defs_func f = true ->
  CheckRenewProof.supports RNAny (build_names_info f) (single_definitions f) ptr lo hi r al (CheckRenewProof.FromOne s d) ->
  CheckRenewProof.known_source (build_names_info f) (fn_blocks f) s ->
  CheckRenewProof.source_site (fn_blocks (renewed f)) s -> renewal_check o = Some(lo,hi,r,al) ->
  permission (stage_sources md' (restored f) doms) (Let dst A (Renew lo hi r al) [Tmp (rs_q s);ptr]) = true.
Proof.
  intros D Sj Labels U (_ & _ & Dist & Sub) K Src Op. rewrite permission_renew.
  unfold stage_sources. pose proof (restored_shape _ _ D U) as Sh. rewrite (refines_setjmp_func _ _ Sh),Sj.
  change (cover_row (single_definitions (restored f)) (lookup (rs_q s) (sources (restored f))) ptr lo hi al = true).
  unfold cover_row. rewrite (surviving_source _ _ _ D Labels U K Src),
    (refines_pointer_distance _ _ _ _ (refines_single_definitions _ _ Sh)),Dist.
  unfold subsumes in Sub. rewrite !andb_true_iff in Sub. rewrite !andb_true_iff. tauto.
Qed.

(** Leaving all upper bounds fixed preserves the entire live fact. *)
Local Lemma zero_growth fa : grow (fun _ => 0) fa = fa.
Proof. destruct fa; unfold grow; now rewrite Z.add_0_r. Qed.

(** An access that fits the original check's immediate bound also fits the
    replacement renewal's full span. *)
Local Lemma replacement_follows md f q o p lo hi r al s a :
  renewal_check o = Some(lo,hi,r,al) -> valid_inst md (temp_defs f) (Let q A o [p]) = true ->
  follows (Let q A o [p]) a = true -> follows (Let q A (Renew lo hi r al) [Tmp s;p]) a = true.
Proof.
  destruct o; try discriminate; intros Op V; injection Op as -> -> -> ->.
  - trivial.
  - cbn [follows access_fact early_name check_fact use_fact f_q f_hi f_lo f_al f_r].
    rewrite andb_true_iff,andb_true_r. intros [Use _]. eapply CheckRenewProof.use_larger; [|exact Use].
    change (ahi <= hi). cbn [valid_inst valid_op] in V. rewrite !andb_true_iff in V. rewrite !Z.ltb_lt in V. intuition lia.
Qed.

(** Each restored or redirected instruction consumes the same accesses and
    leaves the same live facts as its input. *)
Local Lemma final_step md md' f doms l j i t :
  shaped_module md md' -> valid_func md f = true -> block_intervals (fn_blocks f) = Some doms -> setjmp_func f = false ->
  PizlonateEvidenceProof.unique_proof_defs_func f = true -> CheckRenewProof.body_all no_hull_or_half f = true ->
  occurs (restored f) t -> final_edit f doms l j i t ->
  translated_step (fun _ => 0) (stage_sources md f doms) (stage_sources md' (restored f) doms) i t.
Proof.
  intros M V D Sj U No New E. pose proof E as (mid & [[Site _] _] & _).
  pose proof (site_occurs _ _ _ _ Site) as Old.
  pose proof (restored_shape _ _ D U) as Sh. destruct (valid_function_parts _ _ V) as (_ & _ & Types & _).
  pose proof (classify_edit _ _ _ _ _ _ D U E) as Cl. pose proof (edit_shape _ _ _ _ _ _ Cl) as S.
  destruct Cl as [[<- N]|[(q & lo & hi & r & al & n & ptr & -> & -> & Occ)|
    (q & o & ptr & lo & hi & r & al & s & d & -> & Op & -> & Sup & K & Src & Dom)]].
  - destruct (check_fact i) as [fa|] eqn:Fac.
    + eapply heap_translate; [exact S|exact Fac|now rewrite zero_growth| |intros; assumption].
      exact (stable_permission _ _ _ _ _ D Sj U New (occurs_body _ _ _ No Old) N).
    + apply nonheap_translate; [intros; lia|exact (proj1 (stage_shape _ _ _ _ _ M Sh))|exact Fac].
  - eapply heap_translate; [exact S|reflexivity|now rewrite zero_growth| |intros; assumption].
    exact (reader_permission _ _ _ _ _ _ _ _ _ _ _ D Sj (valid_labels _ _ V) U Occ).
  - assert (Fac : check_fact (Let q A o [ptr]) = Some(mkFact q ptr lo hi r al)).
    { destruct o; try discriminate; injection Op as -> -> -> ->; reflexivity. }
    eapply heap_translate; [exact S|exact Fac|now rewrite zero_growth| |].
    + intros _. exact (fresh_permission _ _ _ _ _ _ _ _ _ _ _ _ D Sj (valid_labels _ _ V) U Sup K Src Op).
    + intros a _. eapply replacement_follows; [exact Op|exact (occurs_body _ _ _ Types Old)].
Qed.

(** The scheduler leaves a function that can return twice unchanged during
    renewal and restoration. *)
Local Lemma setjmp_restored f : setjmp_func f = true -> restored f = f.
Proof.
  intros Sj. assert (Eq : renewed f = f) by (unfold renewed,renew_checks_func; now rewrite Sj).
  unfold restored,repointed_func. rewrite Eq.
  assert (Empty : forall bs, moved_pairs_blocks bs bs = []).
  { induction bs as [|b bs IH]; [reflexivity|]. cbn [moved_pairs_blocks]. rewrite IH,app_nil_r.
    induction (b_insts b) as [|i xs J]; [reflexivity|now rewrite moved_cons,moved_identical,J]. }
  now rewrite Empty.
Qed.

(** The final validator walk combines direct evidence at unchanged bounds
    with the source and dominance proofs for each edit. *)
Local Lemma restored_valid md md' f : shaped_module md md' -> valid_func md f = true ->
  PizlonateEvidenceProof.unique_proof_defs_func f = true -> CheckRenewProof.body_all no_hull_or_half f = true ->
  (forall b, In b (fn_blocks f) -> followers ahead_transparent (b_insts b)) ->
  plain_evidence_func md f = true -> valid_func md' (restored f) = true.
Proof.
  intros M V U No Follow Plain. destruct (valid_function_parts _ _ V) as (doms & D & Types & Classes & _).
  pose proof (restored_shape _ _ D U) as Sh. destruct (final_layout _ _ D) as (_ & _ & _ & _ & Layout).
  eapply valid_by_sites; [exact M|exact Sh|exact Layout| | |exact V].
  - intros d H. assert (d = doms) as -> by congruence. intros. eapply final_static; eassumption.
  - destruct (refines_module_queries _ _ M) as (_ & _ & _ & _ & Checked).
    unfold plain_evidence_func in Plain |- *. rewrite Checked. destruct (module_checked md); [|reflexivity].
    destruct (setjmp_func f) eqn:Sj.
    + rewrite (setjmp_restored _ Sj). unfold stage_sources in Plain |- *. now rewrite Sj in Plain |- *.
    + rewrite <- (CheckRenewProof.layout_intervals _ _ _ Layout),D. rewrite D in Plain.
      destruct (fold_left _ _ (Some [])) as [out|] eqn:Run; [|discriminate].
      assert (Points : forall b c, In b (fn_blocks f) -> In c (fn_blocks (restored f)) -> b_label b = b_label c ->
        Forall2 (fun i t => shape i t /\ translated_step (fun _ => 0) (stage_sources md f doms)
          (stage_sources md' (restored f) doms) i t) (b_insts b) (b_insts c)).
      { intros b c B C L. destruct (matching_block _ _ _ _ _ Layout (valid_labels _ _ V) B C L)
          as (_ & _ & _ & Len & E). apply CheckRenewProof.pair_nth; [exact Len|].
        intros n i t X Y. specialize (E n i t X Y). split.
        - exact (edit_shape _ _ _ _ _ _ (classify_edit _ _ _ _ _ _ D U E)).
        - eapply final_step; [exact M|exact V|exact D|exact Sj|exact U|exact No| |exact E].
          exists c. split; [exact C|eapply nth_error_In; exact Y]. }
      assert (Followers : forall c, In c (fn_blocks (restored f)) -> followers ahead_transparent (b_insts c)).
      { intros c C. destruct (pruning_layout _ _ D U) as (_ & _ & _ & _ & Bs).
        destruct (member_right _ _ _ _ Bs C) as (b & B & _ & _ & _ & P). exact (prune_followers _ _ P (Follow _ B)). }
      now rewrite (direct_pass_transfer _ _ _ _ _ _ Sh Points Followers _ Run).
Qed.

(** A function transformation applies to core function items and preserves
    the other declarations. *)
Local Definition on_func (edit : func -> func) (it : item) :=
  match it with IFunc f => IFunc (edit f) | _ => it end.

(** Checking each transformed function establishes the structural comparison
    for the whole module. *)
Local Lemma map_shaped edit md : (forall f, In (IFunc f) md -> shaped_func f (edit f)) ->
  shaped_module md (map (on_func edit) md).
Proof.
  induction md as [|it xs IH]; intros All; constructor.
  - destruct it; cbn [on_func shaped_item]; [apply All; now left|reflexivity..].
  - apply IH. intros f H. apply All; now right.
Qed.

(** Module readiness supplies the four local hypotheses for each core
    function. *)
Local Lemma ready_at md f : schedule_ready_module md = true -> In (IFunc f) md ->
  CheckRenewProof.body_all CheckRenewProof.plain_op f = true /\
  PizlonateEvidenceProof.unique_proof_defs_func f = true /\
  CheckRenewProof.body_all no_hull_or_half f = true /\ plain_evidence_func md f = true.
Proof.
  unfold schedule_ready_module. rewrite !andb_true_iff. intros [[[P U] No] Direct] I0.
  repeat split; [exact (proj1 (forallb_forall _ _) P _ I0)|exact (proj1 (forallb_forall _ _) U _ I0)
    |exact (proj1 (forallb_forall _ _) No _ I0)|exact (proj1 (forallb_forall _ _) Direct _ I0)].
Qed.

(** Changing a plain check into an anticipated check preserves the
    restriction on hull and half checks. *)
Local Lemma widened_no_hull f : CheckRenewProof.body_all no_hull_or_half f = true ->
  CheckRenewProof.body_all no_hull_or_half (widened_func f) = true.
Proof.
  intros No. apply forallb_forall. intros b B. apply forallb_forall. intros t T.
  destruct (occurs_prev _ _ _ t (widened_layout f) ltac:(exists b; auto)) as (i & I0 & W).
  destruct W as [<-|(? & ? & ? & ? & ? & ? & ? & _ & -> & _)]; [exact (occurs_body _ _ _ No I0)|reflexivity].
Qed.

(** Scheduling preserves the validator's verdict for each ready module.
    Widening proves anticipation first. Restoration then checks the source
    and dominance of every renewal that reads a moved proof. *)
Theorem schedule_checks_preserves_valid : forall md,
  Validate.valid md = Some true -> schedule_ready_module md = true ->
  Validate.valid (schedule_checks_module md) = Some true.
Proof.
  intros md V Ready. set (wide := map (on_func widened_func) md).
  set (out := map (on_func restored) wide).
  assert (Compose : schedule_checks_module md = out).
  { unfold out,wide,schedule_checks_module. rewrite map_map. apply map_ext. intros [f| | |]; reflexivity. }
  assert (W : shaped_module md wide).
  { apply map_shaped. intros f _. exact (func_weaken _ _ _ _ widening_shape (widened_layout f)). }
  assert (VW : Validate.valid wide = Some true).
  { eapply valid_transform; [exact W| |exact V]. intros f B VF. destruct (ready_at _ _ Ready B) as (P & U & No & Direct).
    exact (widened_valid _ _ _ W VF P U No Direct). }
  assert (Origin : forall g, In (IFunc g) wide -> exists f, In (IFunc f) md /\ g = widened_func f).
  { intros g B. apply in_map_iff in B as (it & Eq & I0). destruct it; try discriminate. injection Eq as <-. eauto. }
  assert (S : shaped_module wide out).
  { apply map_shaped. intros g B. destruct (Origin _ B) as (f & F & ->).
    destruct (valid_function_parts _ _ (valid_function_member _ _ VW B)) as (d & D & _).
    destruct (ready_at _ _ Ready F) as (_ & U & _).
    exact (restored_shape _ _ D (unique_shape _ _ (func_weaken _ _ _ _ widening_shape (widened_layout f)) U)). }
  rewrite Compose. eapply valid_transform; [exact S| |exact VW].
  intros g B VG. destruct (Origin _ B) as (f & F & ->). destruct (ready_at _ _ Ready F) as (P & U & No & Direct).
  pose proof (valid_function_member _ _ V F) as VF. apply (restored_valid _ _ _ S VG).
  - exact (unique_shape _ _ (func_weaken _ _ _ _ widening_shape (widened_layout f)) U).
  - exact (widened_no_hull _ No).
  - exact (widened_transparent _ _ VF P).
  - exact (widened_direct _ _ _ W VF P U No Direct).
Qed.

(** ## Runtime soundness

    The validator rules out an [[unchecked]] outcome at every reachable
    interpreter state. Pizlonation supplies the validity and proof-name
    conditions that let scheduling use this result. *)

Module ScheduleSound (R : Runtime).
  Module PS := PizlonateSound R.

  (** Every reachable step of a scheduled, valid module respects the
      runtime's memory checks. *)
  Theorem valid_schedule_checks_no_unchecked : forall md ge f xs fr m fuel s0 c s w,
    Validate.valid md = Some true -> schedule_ready_module md = true ->
    ge_module ge = schedule_checks_module md -> ge_free ge = R.free ->
    In (IFunc f) (schedule_checks_module md) -> call_frame f xs = Some fr -> R.ready s0 m ->
    PS.S.GD.G.H.P.I.RM.mreachable ge (mkConfig fr [] m fuel, s0) (c, s) ->
    step ge c <> Done (Unchecked w).
  Proof.
    intros md ge f xs fr m fuel s0 c s w V Ready.
    exact (PS.valid_module_no_unchecked ge _ f xs fr m fuel s0 c s w
      (schedule_checks_preserves_valid md V Ready)).
  Qed.

  (** Pizlonation produces fresh checks that scheduling can widen directly. *)
  Theorem pizlonate_schedule_checks_no_unchecked : forall m_in m_out md ge f xs fr m fuel s0 c s w,
    PizlonateEvidenceProof.valid_unchecked_module m_in ->
    Pizlonate.pizlonate_module m_in = Some m_out -> Transport.decode_module m_out = Some md ->
    ge_module ge = schedule_checks_module md -> ge_free ge = R.free ->
    In (IFunc f) (schedule_checks_module md) -> call_frame f xs = Some fr -> R.ready s0 m ->
    PS.S.GD.G.H.P.I.RM.mreachable ge (mkConfig fr [] m fuel, s0) (c, s) ->
    step ge c <> Done (Unchecked w).
  Proof.
    intros m_in m_out md ge f xs fr m fuel s0 c s w Input Run Dec.
    destruct (PizlonateProof.pizlonate_module_valid _ _ Input Run) as (out & Decode & V).
    rewrite Dec in Decode. injection Decode as <-.
    apply (valid_schedule_checks_no_unchecked md); [exact V|].
    eapply schedule_ready_fresh; [exact V|exact (PizlonateProof.pizlonate_module_fresh_checks _ _ _ Input Run Dec)
      |exact (PizlonateProof.pizlonate_module_unstaged_checks _ _ _ Input Run Dec)
      |exact (PizlonateProof.pizlonate_module_unique_proofs _ _ _ Input Run Dec)].
  Qed.

  (** Plain reuse and zero-distance renewal also preserve the conditions
      that scheduling needs. *)
  Theorem pizlonate_schedule_pipeline_no_unchecked : forall m_in m_out md ge f xs fr m fuel s0 c s w,
    let md' := schedule_checks_module (renew_checks_module RNZero (reuse_checks_module RPlain md)) in
    PizlonateEvidenceProof.valid_unchecked_module m_in ->
    Pizlonate.pizlonate_module m_in = Some m_out -> Transport.decode_module m_out = Some md ->
    ge_module ge = md' -> ge_free ge = R.free ->
    In (IFunc f) md' -> call_frame f xs = Some fr -> R.ready s0 m ->
    PS.S.GD.G.H.P.I.RM.mreachable ge (mkConfig fr [] m fuel, s0) (c, s) ->
    step ge c <> Done (Unchecked w).
  Proof.
    intros m_in m_out md ge f xs fr m fuel s0 c s w md' Input Run Dec.
    destruct (PizlonateProof.pizlonate_module_valid _ _ Input Run) as (out & Decode & V).
    rewrite Dec in Decode. injection Decode as <-.
    pose proof (PizlonateProof.pizlonate_module_fresh_checks _ _ _ Input Run Dec) as Fresh.
    pose proof (PizlonateProof.pizlonate_module_unstaged_checks _ _ _ Input Run Dec) as Unstaged.
    pose proof (PizlonateProof.pizlonate_module_unique_proofs _ _ _ Input Run Dec) as Unique.
    apply (valid_schedule_checks_no_unchecked (renew_checks_module RNZero (reuse_checks_module RPlain md))).
    - apply CheckRenewProof.renew_checks_preserves_valid.
      + now apply CheckReuseProof.reuse_checks_preserves_valid.
      + now apply CheckRenewProof.unstaged_implies_no_renew_readers, CheckRenewProof.reuse_checks_preserves_unstaged.
    - exact (schedule_ready_after_renew md V Fresh Unstaged Unique).
  Qed.
End ScheduleSound.

(** The interpreter instantiates the scheduler's runtime interface. *)
Module InterpScheduleSound := ScheduleSound InterpRuntime.

(** The interpreter can run a scheduled function from any ready call frame. *)
Corollary interp_schedule_checks_no_unchecked : forall md globals f xs fr m fuel s0 c s w,
  let md' := schedule_checks_module md in let ge := mkGenv md' globals InterpRuntime.free in
  Validate.valid md = Some true -> schedule_ready_module md = true ->
  In (IFunc f) md' -> call_frame f xs = Some fr -> InterpRuntime.ready s0 m ->
  InterpScheduleSound.PS.S.GD.G.H.P.I.RM.mreachable ge (mkConfig fr [] m fuel, s0) (c, s) ->
  step ge c <> Done (Unchecked w).
Proof.
  intros md globals f xs fr m fuel s0 c s w md' ge V Ready.
  exact (InterpScheduleSound.valid_schedule_checks_no_unchecked md ge f xs fr m fuel s0 c s w
    V Ready eq_refl eq_refl).
Qed.

(** The interpreter can schedule fresh checks immediately after pizlonation. *)
Corollary interp_pizlonate_schedule_checks_no_unchecked : forall m_in m_out md globals f xs fr m fuel s0 c s w,
  let md' := schedule_checks_module md in let ge := mkGenv md' globals InterpRuntime.free in
  PizlonateEvidenceProof.valid_unchecked_module m_in ->
  Pizlonate.pizlonate_module m_in = Some m_out -> Transport.decode_module m_out = Some md ->
  In (IFunc f) md' -> call_frame f xs = Some fr -> InterpRuntime.ready s0 m ->
  InterpScheduleSound.PS.S.GD.G.H.P.I.RM.mreachable ge (mkConfig fr [] m fuel, s0) (c, s) ->
  step ge c <> Done (Unchecked w).
Proof.
  intros m_in m_out md globals f xs fr m fuel s0 c s w md' ge Input Run Dec.
  exact (InterpScheduleSound.pizlonate_schedule_checks_no_unchecked m_in m_out md ge f xs fr m fuel s0 c s w
    Input Run Dec eq_refl eq_refl).
Qed.

(** The interpreter can run the scheduled output of plain reuse and zero-distance renewal. *)
Corollary interp_pizlonate_schedule_pipeline_no_unchecked : forall m_in m_out md globals f xs fr m fuel s0 c s w,
  let md' := schedule_checks_module (renew_checks_module RNZero (reuse_checks_module RPlain md)) in
  let ge := mkGenv md' globals InterpRuntime.free in
  PizlonateEvidenceProof.valid_unchecked_module m_in ->
  Pizlonate.pizlonate_module m_in = Some m_out -> Transport.decode_module m_out = Some md ->
  In (IFunc f) md' -> call_frame f xs = Some fr -> InterpRuntime.ready s0 m ->
  InterpScheduleSound.PS.S.GD.G.H.P.I.RM.mreachable ge (mkConfig fr [] m fuel, s0) (c, s) ->
  step ge c <> Done (Unchecked w).
Proof.
  intros m_in m_out md globals f xs fr m fuel s0 c s w md' ge Input Run Dec.
  exact (InterpScheduleSound.pizlonate_schedule_pipeline_no_unchecked m_in m_out md ge f xs fr m fuel s0 c s w
    Input Run Dec eq_refl eq_refl).
Qed.

(** In the diamond example, the entry check covers the field read on both
    arms. Each arm renews that check before reading its field. *)
Example example_schedule_no_unchecked : forall globals xs fr m fuel s0 c s w,
  let md := [IFunc example_schedule_output] in let ge := mkGenv md globals InterpRuntime.free in
  call_frame example_schedule_output xs = Some fr -> InterpRuntime.ready s0 m ->
  InterpScheduleSound.PS.S.GD.G.H.P.I.RM.mreachable ge (mkConfig fr [] m fuel, s0) (c, s) ->
  step ge c <> Done (Unchecked w).
Proof.
  intros globals xs fr m fuel s0 c s w md ge. destruct example_schedule_checks as (Result & _ & Valid & _).
  assert (E : schedule_checks_module [IFunc example_schedule_input] = md).
  { cbn [schedule_checks_module schedule_checks_item map]. now rewrite Result. }
  apply (InterpScheduleSound.valid_schedule_checks_no_unchecked [IFunc example_schedule_input] ge
    example_schedule_output xs fr m fuel s0 c s w); [exact Valid|vm_compute; reflexivity|exact (eq_sym E)|reflexivity|rewrite E; now left].
Qed.
