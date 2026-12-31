(** A C function can call [setjmp] twice, once with a buffer [a] and once
    with a buffer [b]. A later [longjmp] through [a] must resume at the
    first call, with the state that the first call saved. The runtime
    therefore keeps a separate jump buffer for each call in the source.

    The compiled function remembers each buffer in a hidden word of its own
    stack frame. When control reaches the call again, the runtime reads that
    word. A zero tells it to create a buffer, and any other value names the
    buffer to reuse. If two calls shared one word, the second call would
    overwrite the buffer of the first, and [longjmp] through [a] would
    resume at the wrong place. If the word held whatever an earlier function
    left on the stack, the runtime would treat that garbage as a buffer.

    We prove that the compiler prevents both mistakes in every function that
    it accepts. Each [setjmp] in the assembly plan comes from one in the
    source, its hidden word belongs to no other value in the frame, and the
    code at function entry sets every hidden word to zero. *)
From Stdlib Require Import String List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Text Asm Plan PlanTerm Fuse Abi Layout EmitInst Emit
  Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Frame Amd64Checks
  Amd64Asm Amd64ProofPrefix Amd64Flow Amd64Setjmp Amd64Reload Amd64Layout.
From Backend Require Regs RegsProof Amd64FullCheck Amd64Lowering.
From Nanofil Require Validate.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

(** ## Where the hidden word lives

    The collector scans part of each frame for pointers that must stay
    alive, and each scanned word is a [[root]]. The hidden word is one of
    these roots, because the frame must keep its jump buffer alive. The
    runtime also expects the hidden words to come after all other roots,
    where it can find them by counting back from the end. *)

(** The variable that receives the result of [setjmp] identifies the call.
    The compiler invents a pointer named after that variable, and the
    [[lower]] of the invented pointer is the hidden word. *)
Definition buffer_root d := KLower (KTmp (setjmp_buf d)).
(** The roots before the hidden words hold the function's other pointers.
    We count them to say where the hidden words begin. *)
Definition ordinary_roots p := (length (fr_roots (pl_frame p)) - length (pl_sites p))%nat.

(** The optimizing emitter gives no slot to a value that never reaches the
    frame, so its payload can be shorter than the plan's. The roots stay the
    same. We state the facts about the frame for any payload, and each
    emitter then supplies its own. *)
Definition with_payload p ks := mkPlan (pl_name p) (pl_linkage p) (pl_ret p) (pl_sig p)
  (mkFrame ks (fr_roots (pl_frame p)) (fr_aliases (pl_frame p)))
  (pl_return p) (pl_incoming p) (pl_payload p) (pl_blocks p) (pl_object p) (pl_nlocals p) (pl_sites p).
Lemma own_payload p : with_payload p (fr_plain (pl_frame p)) = p.
Proof. now destruct p as [? ? ? ? []]. Qed.

(** The hidden words are the last roots, in the order of the calls. A
    function that calls [setjmp] also gives up slot sharing, so its frame
    records no aliases between variables. *)
Lemma site_roots sy f p d : lower_function sy f = Some p -> In d (pl_sites p) ->
  fr_aliases (pl_frame p) = [] /\ exists pre, fr_roots (pl_frame p) = pre ++ map buffer_root (pl_sites p).
Proof.
  unfold lower_function,Abi.frame_of. intro L.
  destruct (fused_blocks _ _); [|discriminate]. destruct (signature _ _); [|discriminate].
  destruct (return_protocol _); [|discriminate].
  destruct (temp_storage _ _ _ _) as [[[keys roots] als]|] eqn:Store in L; [|discriminate].
  destruct (all_some _ _) in L; [|discriminate]. destruct (public_object _) in L; [|discriminate].
  injection L as <-. cbn [pl_sites pl_frame fr_aliases fr_roots]. intro I.
  split.
  - destruct (setjmp_sites _) in Store,I; [contradiction|]. cbn [temp_storage] in Store.
    destruct (_ || _) in Store; [discriminate|]. now injection Store as _ _ <-.
  - rewrite !app_assoc. eexists. reflexivity.
Qed.

(** ## Every emitted call comes from the source

    The compiler rewrites a block before it chooses instructions, and it can
    merge a bounds check with the access that follows. We follow a [setjmp]
    backwards through these rewrites to the source block that contains it.
    A proof about the emitted call can then speak about the same call in the
    source program. *)

Local Lemma all_some_in {A B} (f : A -> option B) (xs : list A) (ys : list B) (y : B) :
  all_some f xs = Some ys ->
  In y ys ->
  exists x, In x xs /\ f x = Some y.
Proof.
  revert ys. induction xs as [| x xs IH]; intros ys H InY.
  - injection H as <-. contradiction.
  - cbn [all_some] in H.
    destruct (f x) as [y0|] eqn:Fx; [|discriminate].
    destruct (all_some f xs) as [ys'|] eqn:Rest; [|discriminate].
    injection H as <-. destruct InY as [<- | InY'].
    + exists x. split; [left; reflexivity | exact Fx].
    + destruct (IH ys' eq_refl InY') as (x' & InX' & Fx').
      exists x'. split; [right; exact InX' | exact Fx'].
Qed.

Local Lemma lower_inst_returns_twice sy payload reads fi d kind_num buf mask ks :
  Abi.lower_inst sy payload reads fi =
    Some (PAbi [AOrigin; AReturnsTwice d kind_num buf mask ks]) ->
  ks = payload /\
  exists k, kind_num = Abi.setjmp_kind_number k /\
            fi = FPlain (Let d W (Setjmp k) [buf; mask]).
Proof.
  intro H. destruct fi as [i | | | ]; try discriminate H.
  - destruct i as [d' cl op args | | | | | | | | | | ]; try discriminate H.
    + cbn [Abi.lower_inst] in H.
      destruct cl; try discriminate H; destruct op; try discriminate H;
      repeat match type of H with
      | context [match ?x with _ => _ end] => destruct x eqn:?; try discriminate H
      end.
      injection H as <- <- <- <- <-.
      split; [reflexivity | eexists; split; reflexivity].
    + cbn [Abi.lower_inst] in H.
      repeat match type of H with
      | context [match ?x with _ => _ end] => destruct x eqn:?; try discriminate H
      end.
  - cbn [Abi.lower_inst] in H.
    repeat match type of H with
    | context [match ?x with _ => _ end] => destruct x eqn:?; try discriminate H
    end.
Qed.

Local Lemma access_not_setjmp st i q p ac d k args :
  Fuse.proven_access st i q p = Some ac ->
  i <> Let d W (Setjmp k) args.
Proof.
  intros H ->. discriminate H.
Qed.

Local Lemma fused_step_setjmp_in single pr i rest fi take d k args :
  Fuse.fused_step single pr i rest = Some (fi, take) ->
  (fi = FPlain (Let d W (Setjmp k) args) \/ In (Let d W (Setjmp k) args) (remaining take rest)) ->
  In (Let d W (Setjmp k) args) (i :: rest).
Proof.
  unfold Fuse.fused_step. intros Step Hit.
  match type of Step with
  | (match ?found with _ => _ end) = _ => destruct found as [[[q offset] p]|]
  end.
  - destruct (_ && _) in Step; [|discriminate].
    destruct (Fuse.proven_access Fuse.Heap i q (Plan.AtValue p)) as [a|] eqn:Acc; [|discriminate].
    injection Step as <- <-. destruct Hit as [Bad | InR].
    + discriminate Bad.
    + right. exact InR.
  - unfold Fuse.fused_inst in Step.
    repeat match type of Step with
    | (match Fuse.proven_access ?st ?j ?q ?p with _ => _ end) = _ =>
        destruct (Fuse.proven_access st j q p) eqn:Acc
    | (match ?v with _ => _ end) = _ => destruct v
    end; try discriminate; injection Step as <- <-;
    cbn [remaining tl] in Hit;
    destruct Hit as [Eq | InR];
    try discriminate Eq;
    try (inversion Eq; subst; left; reflexivity);
    try (right; exact InR);
    try (right; right; exact InR);
    try (simpl in InR; contradiction).
Qed.

Local Lemma fused_insts_setjmp_in single ins pr acc code d k args :
  Fuse.fused_insts single ins pr acc = Some code ->
  In (FPlain (Let d W (Setjmp k) args)) code ->
  In (FPlain (Let d W (Setjmp k) args)) acc \/ In (Let d W (Setjmp k) args) ins.
Proof.
  remember (length ins) as fuel.
  assert (Len : (length ins <= fuel)%nat) by lia.
  clear Heqfuel. revert ins pr acc Len.
  induction fuel as [| fuel IH]; intros [| i rest] pr acc Len Run InC.
  - injection Run as <-. unfold rev' in InC. rewrite <- rev_alt in InC.
    left. apply in_rev. exact InC.
  - inversion Len.
  - injection Run as <-. unfold rev' in InC. rewrite <- rev_alt in InC.
    left. apply in_rev. exact InC.
  - rewrite fused_cons in Run.
    destruct (Fuse.fused_step _ _ _ _) as [[fi take]|] eqn:Step in Run; [|discriminate].
    assert (Short : (length (remaining take rest) <= fuel)%nat).
    { destruct take, rest; cbn [remaining tl length] in *; lia. }
    destruct (IH _ _ _ Short Run InC) as [[Eq | InAcc] | InRem].
    + right. eapply fused_step_setjmp_in; [exact Step | left; exact Eq].
    + left. exact InAcc.
    + right. eapply fused_step_setjmp_in; [exact Step | right; exact InRem].
Qed.

Local Lemma prepared_insts_setjmp_in ins d k args :
  In (Let d W (Setjmp k) args) (Fuse.prepared_insts ins) ->
  In (Let d W (Setjmp k) args) ins.
Proof.
  intro Hin. eapply Amd64FullCheck.prepared_member; [exact Hin | discriminate].
Qed.

Local Lemma fused_blocks_setjmp_in ps bs fs fb d k args :
  Fuse.fused_blocks ps bs = Some fs ->
  In fb fs ->
  In (FPlain (Let d W (Setjmp k) args)) (fb_insts fb) ->
  exists sb, In sb bs /\ b_label sb = fb_label fb /\ In (Let d W (Setjmp k) args) (b_insts sb).
Proof.
  unfold Fuse.fused_blocks. intros Run InF InI.
  destruct (all_some_in _ _ _ _ Run InF) as (pb & InPB & LowB).
  apply in_map_iff in InPB as (sb & <- & InSB).
  destruct (Fuse.fused_insts _ _ _ _) as [code|] eqn:Blk in LowB; [|discriminate].
  injection LowB as <-. cbn [fb_insts fb_label Fuse.prepared_block b_label b_insts] in InI |- *.
  destruct (fused_insts_setjmp_in _ _ _ _ _ _ _ _ Blk InI) as [[] | InPrep].
  exists sb. split; [exact InSB | split; [reflexivity | exact (prepared_insts_setjmp_in _ _ _ _ InPrep)]].
Qed.

(** A call that can return twice appears in the plan only when the source
    block with the same label contains that [setjmp]. The call keeps its
    result variable, its buffer and its mask. It also saves the whole list of
    payload slots, so no variable is missing when the call returns again. *)
Theorem lower_returns_twice_source sy f pl pb d kind_num buf mask ks :
  Abi.lower_function sy f = Some pl ->
  In pb (pl_blocks pl) ->
  In (PAbi [AOrigin; AReturnsTwice d kind_num buf mask ks]) (pb_insts pb) ->
  ks = pl_payload pl /\
  exists k sb,
    kind_num = Abi.setjmp_kind_number k /\
    In sb (fn_blocks f) /\
    b_label sb = pb_label pb /\
    In (Let d W (Setjmp k) [buf; mask]) (b_insts sb).
Proof.
  intros Low InPB InI.
  unfold Abi.lower_function in Low. cbv zeta in Low.
  destruct (Fuse.fused_blocks (fn_params f) (fn_blocks f)) as [bs|] eqn:Fb in Low; [|discriminate].
  destruct (Abi.signature _ _) as [sig|] eqn:Sig in Low; [|discriminate].
  destruct (Abi.return_protocol _) as [ret|] eqn:Ret in Low; [|discriminate].
  destruct (Abi.frame_of _ _ _ _) as [[[fr payload] nloc]|] eqn:Fr in Low; [|discriminate].
  cbn [fst snd] in Low.
  destruct (all_some (Abi.lower_block sy payload (fn_ret f) ret (Abi.auxiliary_reads bs)) bs)
    as [blocks|] eqn:Blks in Low; [|discriminate].
  destruct (Abi.public_object f) as [obj|] eqn:Obj in Low; [|discriminate].
  injection Low as <-. cbn [pl_blocks pl_payload] in InPB |- *.
  destruct (all_some_in _ _ _ _ Blks InPB) as (fb & InFB & LowB).
  unfold Abi.lower_block in LowB.
  destruct (all_some (Abi.lower_inst sy payload (Abi.auxiliary_reads bs)) (fb_insts fb))
    as [pins|] eqn:Pins; [|discriminate].
  injection LowB as <-. cbn [pb_insts pb_label] in InI |- *.
  destruct (all_some_in _ _ _ _ Pins InI) as (fi & InFI & LowI).
  destruct (lower_inst_returns_twice _ _ _ _ _ _ _ _ _ LowI) as [-> (k & -> & ->)].
  destruct (fused_blocks_setjmp_in _ _ _ _ _ _ _ Fb InFB InFI) as (sb & InSB & Lab & InInst).
  split; [reflexivity|]. exists k, sb. auto.
Qed.

Local Lemma copy_filter sy f r args a : Abi.small_copy sy f r args = Some a ->
  exists d s n r', a = ACopyFilter d s n r'.
Proof.
  unfold Abi.small_copy. intro H.
  repeat match type of H with
  | context [match ?x with _ => _ end] => destruct x; try discriminate H
  end; injection H as <-; eauto.
Qed.

(** Lowering emits the call in no other form. We use this to show that the
    emitter's case for [setjmp] never runs in an ordinary function. *)
Local Lemma returns_twice_shape sy payload reads fi acts d kind_num buf mask ks :
  Abi.lower_inst sy payload reads fi = Some (PAbi acts) ->
  In (AReturnsTwice d kind_num buf mask ks) acts ->
  acts = [AOrigin; AReturnsTwice d kind_num buf mask ks].
Proof.
  intros H I. destruct fi as [i | | | ]; try discriminate H.
  - destruct i as [d' cl op args | | | | | | | | | | ]; try discriminate H.
    all: cbn [Abi.lower_inst] in H; try discriminate H.
    all: repeat match type of H with
      | context [match ?x with _ => _ end] => destruct x eqn:?; try discriminate H
      end.
    all: inversion H; subst acts; clear H; cbn [In app] in I.
    all: repeat match goal with J : _ \/ _ |- _ => destruct J as [J|J] end; try discriminate; try contradiction.
    + injection I as <- <- <- <- <-. reflexivity.
    + subst a. match goal with C : Abi.small_copy _ _ _ _ = Some _ |- _ => destruct (copy_filter _ _ _ _ _ C) as (? & ? & ? & ? & E) end. discriminate E.
  - cbn [Abi.lower_inst] in H.
    repeat match type of H with
    | context [match ?x with _ => _ end] => destruct x eqn:?; try discriminate H
    end.
    all: inversion H; subst acts; clear H; cbn [In app] in I.
    all: repeat match goal with J : _ \/ _ |- _ => destruct J as [J|J] end; try discriminate; contradiction.
Qed.

(** A function that never calls [setjmp] has no such call in its plan. The
    register emitter treats these functions differently in only one other
    place: its entry code allocates snapshots, and
    [Amd64Setjmp.no_entry_snapshots] shows that an ordinary function has
    none. *)
Theorem ordinary_plan_returns_once sy f pl pb acts d kind_num buf mask ks :
  Abi.lower_function sy f = Some pl -> setjmp_func f = false ->
  In pb (pl_blocks pl) -> In (PAbi acts) (pb_insts pb) ->
  ~ In (AReturnsTwice d kind_num buf mask ks) acts.
Proof.
  intros Low Plain InPB InI Call.
  assert (Shape : acts = [AOrigin; AReturnsTwice d kind_num buf mask ks]).
  { pose proof Low as L. unfold Abi.lower_function in L. cbv zeta in L.
    destruct (Fuse.fused_blocks _ _) as [bs|] in L; [|discriminate].
    destruct (Abi.signature _ _) in L; [|discriminate].
    destruct (Abi.return_protocol _) as [ret|] in L; [|discriminate].
    destruct (Abi.frame_of _ _ _ _) as [[[fr payload] nloc]|] in L; [|discriminate].
    destruct (all_some _ bs) as [blocks|] eqn:Blks in L; [|discriminate].
    destruct (Abi.public_object f) in L; [|discriminate].
    injection L as <-. cbn [pl_blocks fst snd] in *.
    destruct (all_some_in _ _ _ _ Blks InPB) as (fb & _ & Block). unfold Abi.lower_block in Block.
    destruct (all_some _ (fb_insts fb)) as [pins|] eqn:Pins in Block; [|discriminate].
    injection Block as <-. cbn [pb_insts] in InI.
    destruct (all_some_in _ _ _ _ Pins InI) as (fi & _ & Inst).
    exact (returns_twice_shape _ _ _ _ _ _ _ _ _ _ Inst Call). }
  subst acts.
  destruct (lower_returns_twice_source _ _ _ _ _ _ _ _ _ Low InPB InI) as (_ & k & sb & _ & InS & _ & Src).
  assert (Jumps : setjmp_func f = true).
  { apply existsb_exists. exists sb. split; [exact InS|]. apply existsb_exists.
    eexists. split; [exact Src|reflexivity]. }
  congruence.
Qed.

(** The converse holds for a valid module. The plan records a site for each
    [setjmp] in the source, and its blocks contain the call for that site. *)
Theorem site_is_emitted md sy f pl d :
  Validate.valid md = Some true -> In (IFunc f) md ->
  Abi.lower_function sy f = Some pl -> In d (pl_sites pl) ->
  exists pb kind_num buf mask, In pb (pl_blocks pl) /\
    In (PAbi [AOrigin; AReturnsTwice d kind_num buf mask (pl_payload pl)]) (pb_insts pb).
Proof.
  intros Valid Fn Low Site. unfold Abi.lower_function in Low. cbv zeta in Low.
  destruct (Fuse.fused_blocks (fn_params f) (fn_blocks f)) as [bs|] eqn:Fb in Low; [|discriminate].
  destruct (Abi.signature _ _) in Low; [|discriminate].
  destruct (Abi.return_protocol _) as [ret|] in Low; [|discriminate].
  destruct (Abi.frame_of _ _ _ _) as [[[fr payload] nloc]|] in Low; [|discriminate].
  destruct (all_some _ bs) as [blocks|] eqn:Blks in Low; [|discriminate].
  destruct (Abi.public_object f) in Low; [|discriminate].
  injection Low as <-. cbn [pl_blocks pl_payload pl_sites fst snd] in *.
  unfold setjmp_sites in Site. apply in_flat_map in Site as (fb & InF & Site).
  apply in_flat_map in Site as (fi & InI & Site).
  destruct fi as [[d0 [] [] args| | | | | | | | | | ]| | |]; try contradiction Site.
  destruct Site as [->|[]].
  destruct (fused_blocks_setjmp_in _ _ _ _ _ _ _ Fb InF InI) as (sb & InS & _ & Src).
  pose proof (Amd64Lowering.validated_inst _ _ _ _ Valid Fn InS Src) as Ok.
  destruct (Amd64Lowering.all_some_in _ _ _ _ Blks InF) as (pb & Block & InP).
  exists pb. unfold Abi.lower_block in Block. cbn [fst snd] in Block.
  destruct (all_some _ (fb_insts fb)) as [pins|] eqn:Pins in Block; [|discriminate].
  injection Block as <-. destruct (Amd64Lowering.all_some_in _ _ _ _ Pins InI) as (pi & Inst & InP').
  unfold Validate.valid_inst, Validate.valid_inst_by in Ok. repeat rewrite andb_true_iff in Ok. destruct Ok as [[[_ _] _] Ok].
  cbn [op_arg_classes] in Ok.
  destruct args as [|buf [|mask [|]]]; try discriminate Ok.
  injection Inst as <-. eauto 6.
Qed.

(** ## The address of each hidden word

    Each [setjmp] passes the runtime a pointer to its own hidden word. If the
    compiler computed that pointer wrongly, the runtime would write a buffer
    over some other variable. We work out where each word lies in the stack
    frame, so that a later proof can check the pointer. *)

Local Lemma nodup_nth_error_in {A} (xs : list A) (x : A) :
  NoDup xs ->
  In x xs ->
  exists idx pre post,
    xs = pre ++ x :: post /\
    length pre = idx /\
    nth_error xs idx = Some x /\
    ~ In x pre /\ ~ In x post.
Proof.
  intros ND Hin. induction ND as [| a l NotIn ND IH]; [contradiction|].
  destruct Hin as [-> | Hin].
  - exists 0%nat, [], l. repeat split; try reflexivity; [simpl; tauto | exact NotIn].
  - destruct (IH Hin) as (idx & pre & post & Eq & Len & Nth & NotPre & NotPost).
    exists (S idx), (a :: pre), post. repeat split.
    + rewrite Eq. reflexivity.
    + cbn [length]. congruence.
    + cbn [nth_error]. exact Nth.
    + intros [<- | H]; [exact (NotIn Hin) | exact (NotPre H)].
    + exact NotPost.
Qed.

Local Lemma fold_lower_slot_at base pre k post tab start :
  ~ In k post ->
  nm_find (key_term k) (fst (fold_left (lower_slot base) (pre ++ k :: post) (tab, start))) =
    Some (base - 16 - 8 * (start + Z.of_nat (length pre))).
Proof.
  revert tab start. induction pre as [| a pre IH]; intros tab start NotPost.
  - cbn [app fold_left length]. rewrite Z.add_0_r.
    assert (Keep : forall ks t j, ~ In k ks ->
      nm_find (key_term k) (fst (fold_left (lower_slot base) ks (t, j))) = nm_find (key_term k) t).
    { induction ks as [| x ks Step]; intros t j Miss; [reflexivity|].
      cbn [fold_left lower_slot]. rewrite Step by (intro B; apply Miss; right; exact B).
      rewrite nm_find_add. destruct (name_eqb (key_term k) (key_term x)) eqn:Eq; [|reflexivity].
      apply term_eqb_eq, RegsProof.key_term_inj in Eq. subst. exfalso. apply Miss. left. reflexivity. }
    cbn [lower_slot]. rewrite Keep by exact NotPost.
    rewrite nm_find_add, term_eqb_refl. reflexivity.
  - cbn [app fold_left length lower_slot].
    rewrite IH by exact NotPost. f_equal. lia.
Qed.

(** Suppose that a function calls [setjmp] three times. Its frame ends with
    three hidden words, eight bytes apart, in the order of the calls. The
    theorem gives the offset of each one. It also shows that the collector
    scans the word, so the buffer stays alive while the frame uses it. *)
Theorem hidden_root_index sy f pl ks d :
  Abi.lower_function sy f = Some pl ->
  In d (pl_sites pl) ->
  let cx := plan_ctx (with_payload pl ks) in
  exists idx,
    (idx < length (pl_sites pl))%nat /\
    nth_error (pl_sites pl) idx = Some d /\
    Layout.slot cx (buffer_root d) =
      Some (cx_base cx - 16 - 8 * Z.of_nat (ordinary_roots pl + idx)) /\
    (Z.of_nat (ordinary_roots pl + idx) < Zlength (fr_roots (pl_frame pl)))%Z.
Proof.
  intros Low InD cx. unfold cx. clear cx.
  destruct (Amd64Setjmp.distinct_setjmp_sites sy f pl Low) as [SitesEq ND].
  rewrite <- SitesEq in ND.
  destruct (nodup_nth_error_in (pl_sites pl) d ND InD) as (idx & pre_s & post_s & SitesSplit & LenPre & Nth & _ & NotPost).
  destruct (site_roots sy f pl d Low InD) as (AlsEmpty & pre_r & RootsEq0).
  set (post_r := map buffer_root (pl_sites pl)) in RootsEq0. pose proof RootsEq0 as RootsEq.
  assert (LenPost : length post_r = length (pl_sites pl)) by apply length_map.
  assert (PostEq : post_r = map (fun x => KLower (KTmp (setjmp_buf x))) (pl_sites pl)) by reflexivity.
  assert (OrdEq : ordinary_roots pl = length pre_r).
  { unfold ordinary_roots. rewrite RootsEq, length_app, LenPost. lia. }
  assert (NotInPost : ~ In (buffer_root d) (map (fun x => KLower (KTmp (setjmp_buf x))) post_s)).
  { intro Bad. apply in_map_iff in Bad as (x & Eq & InX).
    unfold buffer_root in Eq. injection Eq as ->. exact (NotPost InX). }
  exists idx. split; [rewrite SitesSplit, length_app; cbn [length]; lia|].
  split; [exact Nth|].
  split.
  - unfold Layout.slot, Layout.plan_ctx, with_payload. cbn [pl_frame fr_plain fr_roots fr_aliases pl_blocks pl_name].
    rewrite AlsEmpty, RootsEq, PostEq, SitesSplit, map_app.
    cbn [map]. rewrite app_assoc.
    destruct (fold_left plain_slot _ _) as [[tab locals] plain_b].
    pose proof (fold_lower_slot_at (plain_b + sixteen + eight * Zlength ((pre_r ++ map (fun x => KLower (KTmp (setjmp_buf x))) pre_s) ++ buffer_root d :: map (fun x => KLower (KTmp (setjmp_buf x))) post_s))
                  (pre_r ++ map (fun x => KLower (KTmp (setjmp_buf x))) pre_s)
                  (buffer_root d) (map (fun x => KLower (KTmp (setjmp_buf x))) post_s) tab 0 NotInPost) as Hf.
    unfold buffer_root in Hf |- *.
    destruct (fold_left (lower_slot _) _ _) as [slots2 j0] in Hf |- *.
    cbn [cx_slots cx_base fst fold_left] in Hf |- *.
    rewrite Hf, length_app, length_map, LenPre, <- OrdEq, Z.add_0_l, Nat2Z.inj_add.
    reflexivity.
  - rewrite Zlength_correct, RootsEq, length_app, LenPost, <- OrdEq.
    assert (IdxLt : (idx < length (pl_sites pl))%nat) by (rewrite SitesSplit, length_app; cbn [length]; lia).
    lia.
Qed.

(** ## No other value shares the word

    An ordinary assignment in the function writes to the slot of some
    variable. If that slot were also a hidden word, the assignment would
    replace the jump buffer. We show that the frame layout gives different
    names different offsets when it records no aliases. *)

Local Definition injective (m : nmap Z) :=
  forall n n' o, nm_find n m = Some o -> nm_find n' m = Some o -> n = n'.

Local Lemma injective_add m n o :
  injective m -> (forall n' o', nm_find n' m = Some o' -> o' <> o) -> injective (nm_add n o m).
Proof.
  intros I New a b x A B. rewrite nm_find_add in A, B.
  destruct (name_eqb a n) eqn:Ea, (name_eqb b n) eqn:Eb.
  - apply term_eqb_eq in Ea, Eb. congruence.
  - injection A as ->. contradiction (New _ _ B eq_refl).
  - injection B as ->. contradiction (New _ _ A eq_refl).
  - exact (I _ _ _ A B).
Qed.

(** Payload slots are handed out at increasing offsets, so each new one
    lies beyond everything placed before it. *)
Local Lemma plain_injective ks slots locals off :
  (forall x size, In (KLocal x size) ks -> 0 <= size) ->
  0 <= off -> off mod 8 = 0 -> bounded_by slots off -> injective slots ->
  let '(slots', _, off') := fold_left plain_slot ks (slots, locals, off) in
  0 <= off' /\ bounded_by slots' off' /\ injective slots'.
Proof.
  revert slots locals off. induction ks as [| k ks IH]; intros slots locals off Size Lo Mod B I.
  - cbn [fold_left]. auto.
  - pose proof (plain_slot_bounded slots locals off k
      ltac:(intros x n ->; exact (Size x n (or_introl eq_refl))) Lo Mod B) as Step.
    assert (Inj : injective (fst (fst (plain_slot (slots, locals, off) k)))).
    { destruct k as [| | [| |] | | | | | | |]; cbn [plain_slot fst]; try exact I;
        apply injective_add; try exact I; intros ? ? F;
        destruct (B _ _ F) as [[_ Hi] _]; unfold eight, sixteen; lia. }
    cbn [fold_left]. destruct (plain_slot (slots, locals, off) k) as [[slots1 locals1] off1].
    destruct Step as (Le & Mod1 & B1). cbn [fst] in Inj.
    apply IH; try assumption; [|lia]. intros x n In1. exact (Size x n (or_intror In1)).
Qed.

(** Root slots are handed out at decreasing offsets, all of them beyond
    the payload. *)
Local Lemma roots_injective base plain ks slots i :
  base = plain + 16 + 8 * (i + Zlength ks) -> 0 <= i ->
  (forall n o, nm_find n slots = Some o -> o <= plain \/ base - 16 - 8 * i < o) ->
  injective slots ->
  injective (fst (fold_left (lower_slot base) ks (slots, i))).
Proof.
  revert slots i. induction ks as [| k ks IH]; intros slots i Base Lo Gap I; [exact I|].
  assert (Len : Zlength (k :: ks) = 1 + Zlength ks /\ 0 <= Zlength ks)
    by (rewrite !Zlength_correct; cbn [List.length]; lia).
  destruct Len as [Len Pos]. rewrite Len in Base.
  cbn [fold_left lower_slot]. apply IH; [lia | lia | |].
  - intros n o F. rewrite nm_find_add in F. unfold eight, sixteen in F.
    destruct (name_eqb n (key_term k)); [apply (f_equal (fun z => match z with Some v => v | None => 0 end)) in F; cbv beta iota in F; right; lia|].
    destruct (Gap _ _ F); [left; assumption | right; lia].
  - apply injective_add; [exact I|]. intros n o F. unfold eight, sixteen.
    destruct (Gap _ _ F); lia.
Qed.

(** Two names that receive the same offset are the same name. The premise
    about sizes rules out a local variable of negative size, which would let
    the next slot overlap the previous one. *)
Theorem slots_injective p k k' o :
  locals_sized p -> fr_aliases (pl_frame p) = [] ->
  slot (plan_ctx p) k = Some o -> slot (plan_ctx p) k' = Some o -> k = k'.
Proof.
  intros Size NoAls. unfold slot, plan_ctx. rewrite NoAls.
  pose proof (plain_injective (fr_plain (pl_frame p)) nm_empty nm_empty 0 Size ltac:(lia) eq_refl
    ltac:(intros n x F; rewrite nm_find_empty in F; discriminate)
    ltac:(intros n n' x F; rewrite nm_find_empty in F; discriminate)) as Plain.
  destruct (fold_left plain_slot _ _) as [[tab locals] plain]. destruct Plain as (Lo & B & I).
  set (base := plain + sixteen + eight * Zlength (fr_roots (pl_frame p))).
  pose proof (roots_injective base plain (fr_roots (pl_frame p)) tab 0
    ltac:(unfold base, sixteen, eight; lia) ltac:(lia)
    ltac:(intros n x F; left; destruct (B _ _ F); lia) I) as Inj.
  destruct (fold_left (lower_slot base) _ _) as [out j]. cbn [fst fold_left cx_slots] in *.
  intros A C. apply RegsProof.key_term_inj. exact (Inj _ _ _ A C).
Qed.

(** A frame could satisfy the last theorem by giving a name no slot at all.
    The next lemmas show that every name in the payload does receive one. *)

Local Lemma plain_keeps ks st n :
  nm_find n (fst (fst st)) <> None ->
  nm_find n (fst (fst (fold_left plain_slot ks st))) <> None.
Proof.
  revert st. induction ks as [| k ks IH]; intros [[slots locals] off] H; [exact H|].
  cbn [fold_left]. apply IH. cbn [fst] in H.
  destruct k as [| | [| |] | | | | | | |]; cbn [plain_slot fst]; try exact H;
    rewrite nm_find_add; destruct (name_eqb _ _); (discriminate || exact H).
Qed.
Local Lemma plain_places ks st k :
  In k ks -> (forall x n, k <> KLocal x n) ->
  nm_find (key_term k) (fst (fst (fold_left plain_slot ks st))) <> None.
Proof.
  revert st. induction ks as [| a ks IH]; intros [[slots locals] off] I Ne; [contradiction|].
  cbn [fold_left]. destruct I as [-> | I]; [|now apply IH]. apply plain_keeps.
  destruct k as [| | [| |] | | | | x n | | |]; cbn [plain_slot fst];
    try (rewrite nm_find_add; unfold name_eqb; rewrite term_eqb_refl; discriminate).
  contradiction (Ne x n eq_refl).
Qed.
Local Lemma roots_keep base ks st n :
  nm_find n (fst st) <> None -> nm_find n (fst (fold_left (lower_slot base) ks st)) <> None.
Proof.
  revert st. induction ks as [| k ks IH]; intros [slots i] H; [exact H|].
  cbn [fold_left]. apply IH. cbn [lower_slot fst] in *. rewrite nm_find_add.
  destruct (name_eqb _ _); [discriminate | exact H].
Qed.
(** Local variables are the exception here because the layout records their
    offsets in a separate table. *)
Lemma payload_has_slot p k :
  fr_aliases (pl_frame p) = [] -> In k (fr_plain (pl_frame p)) -> (forall x n, k <> KLocal x n) ->
  exists o, slot (plan_ctx p) k = Some o.
Proof.
  intros NoAls I Ne. unfold slot, plan_ctx. rewrite NoAls.
  pose proof (plain_places _ (nm_empty, nm_empty, 0) k I Ne) as Has.
  destruct (fold_left plain_slot _ _) as [[tab locals] plain].
  pose proof (roots_keep (plain + sixteen + eight * Zlength (fr_roots (pl_frame p)))
    (fr_roots (pl_frame p)) (tab, 0) (key_term k) Has) as Has'.
  destruct (fold_left (lower_slot _) _ _) as [out j]. cbn [fst fold_left cx_slots] in *.
  change (exists o, nm_find (key_term k) out = Some o).
  destruct (nm_find (key_term k) out) as [o|]; [exists o; reflexivity | now contradiction Has'].
Qed.

(** The invented pointer has an address as well as a lower, and the compiler
    keeps that address in the payload. The payload also holds the scratch
    word that the pointer store after the runtime call needs. *)
Lemma site_payload sy f p d : lower_function sy f = Some p -> In d (pl_sites p) ->
  In (KTmp (setjmp_buf d)) (fr_plain (pl_frame p)) /\ In KAux (fr_plain (pl_frame p)).
Proof.
  unfold lower_function, Abi.frame_of. intros L.
  destruct (Fuse.fused_blocks _ _); [|discriminate]. destruct (signature _ _); [|discriminate].
  destruct (return_protocol _); [|discriminate].
  destruct (temp_storage _ _ _ _) as [[[keys roots] als]|]; [|discriminate].
  destruct (all_some _ _) in L; [|discriminate]. destruct (public_object _) in L; [|discriminate].
  injection L as <-. cbn [pl_sites pl_frame fr_plain]. intro I.
  pose proof (in_map (fun d => KTmp (setjmp_buf d)) _ _ I) as Here. cbv beta in Here.
  split; repeat first [rewrite in_app_iff | progress cbn [In]]; tauto.
Qed.

(** The hidden word of one call differs from every other named slot in the
    frame. In particular, two calls to [setjmp] in one function never share
    a hidden word. *)
Corollary root_alone sy f p ks d k jb o :
  let q := with_payload p ks in
  lower_function sy f = Some p -> In d (pl_sites p) -> locals_sized q ->
  slot (plan_ctx q) (buffer_root d) = Some jb -> slot (plan_ctx q) k = Some o ->
  k <> buffer_root d -> jb <> o.
Proof.
  intros q L I Size Root K Ne ->. destruct (site_roots _ _ _ _ L I) as [NoAls _].
  exact (Ne (slots_injective q _ _ _ Size NoAls K Root)).
Qed.

(** ## Function entry clears the hidden words

    A new frame reuses stack memory that earlier calls have written. The
    function clears its roots before it does anything that could read them.
    We run those instructions on the processor model and check that each store
    lands on its own root and that every hidden word reads as zero. *)

Local Lemma decode_movq_rax_rbp d :
  fits_signed S32 d = true ->
  decode_line (ins "mov"%string "q"%string [reg "rax"%string; Layout.mem d "rbp"%string]) =
    Some (IStore S64 RAX (mkAddress RBP d)).
Proof.
  intro Fit.
  lazy -[fits_signed]. rewrite Fit. reflexivity.
Qed.

Local Lemma step_movq_rax_rbp rt h d s :
  fits_signed S32 d = true ->
  accessible S64 (effective_address (mkAddress RBP d) s) s = true ->
  flow_step rt h (ins "mov"%string "q"%string [reg "rax"%string; Layout.mem d "rbp"%string]) s =
    Some (None, set_bytes (write_at S64 (bytes s) (effective_address (mkAddress RBP d) s) (get_reg S64 RAX s)) s, []).
Proof.
  intros Fit Acc. unfold flow_step, check_step.
  cbn [ins reg Layout.mem].
  change (Ins "mov"%string (Some "q"%string) [OReg "rax"%string; OMem (LInt d) "rbp"%string])
    with (ins "mov"%string "q"%string [reg "rax"%string; Layout.mem d "rbp"%string]).
  rewrite (decode_movq_rax_rbp d Fit). cbn [Amd64Step.step]. cbv zeta. rewrite Acc. reflexivity.
Qed.

(** The optimizing emitter skips a root that a parameter fills a moment
    later. We therefore run the loop with a list of offsets to skip. The
    other emitter passes no such list. *)
Local Lemma lower_entry_stores_run rt hs fuel start base skip s :
  0 <= start ->
  (forall k, start <= k < start + Z.of_nat fuel ->
    fits_signed S32 (16 + 8 * k - base) = true /\
    effective_address (mkAddress RBP (16 + 8 * k - base)) s = regs s RBP - (base - 16 - 8 * k) /\
    accessible S64 (regs s RBP - (base - 16 - 8 * k)) s = true) ->
  get_reg S64 RAX s = 0 ->
  exists t,
    run_flow rt hs (Regs.rlower_entry_stores fuel start base skip) s = Some (None, t, []) /\
    regs t = regs s /\
    mapped t = mapped s /\
    (forall k, start <= k < start + Z.of_nat fuel -> ~ In (base - 16 - 8 * k) skip ->
      read_at S64 (bytes t) (regs s RBP - (base - 16 - 8 * k)) = 0) /\
    (forall x, (forall k, start <= k < start + Z.of_nat fuel ->
                  x < regs s RBP - (base - 16 - 8 * k) \/
                  regs s RBP - (base - 16 - 8 * k) + 8 <= x) ->
      bytes t x = bytes s x).
Proof.
  revert start hs s.
  induction fuel as [| fuel IH]; intros start hs s Hst Hcond Hrax.
  - exists s. split; [reflexivity | split; [reflexivity | split; [reflexivity | split; [intros k Hk; lia | intros; reflexivity]]]].
  - destruct (Hcond start ltac:(lia)) as (Fit0 & Eff0 & Acc0).
    cbn [Regs.rlower_entry_stores]. cbv zeta.
    destruct (existsb (fun off => - off =? sixteen + eight * start - base) skip) eqn:Skip; cbn [app].
    { destruct (IH (start + 1) hs s ltac:(lia) ltac:(intros k Hk; exact (Hcond k ltac:(lia))) Hrax)
        as (t & Run1 & Regs1 & Map1 & Zero1 & Keep1).
      exists t. split; [exact Run1|]. split; [exact Regs1|]. split; [exact Map1|]. split.
      - intros k Hk Out. destruct (Z.eq_dec k start) as [->|Hne]; [|exact (Zero1 k ltac:(lia) Out)].
        contradiction Out. apply existsb_exists in Skip as (off & In0 & Eq). apply Z.eqb_eq in Eq.
        unfold sixteen, eight in Eq. now replace (base - 16 - 8 * start) with off by lia.
      - intros x Hout. apply Keep1. intros k Hk. apply Hout. lia. }
    set (addr0 := regs s RBP - (base - 16 - 8 * start)).
    set (s1 := set_bytes (write_at S64 (bytes s) addr0 0) s).
    assert (Step0 : flow_step rt (hs O)
                      (ins "mov"%string "q"%string [reg "rax"%string; Layout.mem (sixteen + eight * start - base) "rbp"%string]) s =
                    Some (None, s1, [])).
    { unfold sixteen, eight.
      rewrite step_movq_rax_rbp; [rewrite Eff0, Hrax; reflexivity | exact Fit0 | rewrite Eff0; exact Acc0]. }
    assert (Hcond1 : forall k, start + 1 <= k < start + 1 + Z.of_nat fuel ->
      fits_signed S32 (16 + 8 * k - base) = true /\
      effective_address (mkAddress RBP (16 + 8 * k - base)) s1 = regs s1 RBP - (base - 16 - 8 * k) /\
      accessible S64 (regs s1 RBP - (base - 16 - 8 * k)) s1 = true).
    { intros k Hk. exact (Hcond k ltac:(lia)). }
    destruct (IH (start + 1) (fun i => hs (S i)) s1 ltac:(lia) Hcond1 Hrax)
      as (t & Run1 & Regs1 & Map1 & Zero1 & Keep1).
    exists t. split.
    + unfold run_flow. cbn [Amd64Flow.forward]. rewrite Step0, record_empty. exact Run1.
    + split; [exact Regs1|]. split; [exact Map1|]. split.
      * intros k Hk Out.
        destruct (Z.eq_dec k start) as [-> | Hne]; [|exact (Zero1 k ltac:(lia) Out)].
        assert (EqB : read_at S64 (bytes t) addr0 = read_at S64 (bytes s1) addr0).
        { apply read_at_agree. intros i Hi. cbn in Hi. apply Keep1.
          intros k' Hk'. unfold addr0, s1. cbn [regs set_bytes]. left. lia. }
        fold addr0. rewrite EqB. unfold s1. cbn [bytes set_bytes].
        rewrite read_write_at_same. reflexivity.
      * intros x Hout.
        rewrite Keep1 by (intros k Hk; unfold s1; cbn [regs set_bytes]; apply Hout; lia).
        unfold s1, write_at. cbn [bytes set_bytes size_bytes Z.of_nat].
        apply write_bytes_outside. pose proof (Hout start ltac:(lia)). unfold addr0. lia.
Qed.
Local Lemma stores_without_skips fuel start base :
  Regs.rlower_entry_stores fuel start base [] = Emit.lower_entry_stores fuel start base.
Proof. revert start. induction fuel as [|fuel IH]; intro start; [reflexivity|]. cbn. now rewrite IH. Qed.

(** When a function starts, its stack may still hold a buffer from a function
    that has already returned. The first [setjmp] must not reuse that buffer.
    The theorem shows that every hidden word is zero after the entry code
    runs, so the runtime creates a new buffer instead. We assume that the
    stack frame is mapped and large enough to hold the words, and that no
    parameter fills a hidden word. *)
Theorem zeroing_clears_hidden_words rt hs sy f pl ks skip d0 s :
  let cx := plan_ctx (with_payload pl ks) in
  Abi.lower_function sy f = Some pl ->
  In d0 (pl_sites pl) ->
  (forall d jb, In d (pl_sites pl) -> Layout.slot cx (buffer_root d) = Some jb -> ~ In jb skip) ->
  frame_encodable cx ->
  frame_placed cx s ->
  16 + 8 * Zlength (fr_roots (pl_frame pl)) <= cx_base cx ->
  cx_base cx <= cx_size cx ->
  exists t,
    run_flow rt hs (Regs.rlowers_zeroing (Zlength (fr_roots (pl_frame pl))) (cx_base cx) skip) s =
      Some (None, t, []) /\
    regs t RBP = regs s RBP /\
    mapped t = mapped s /\
    forall d jb,
      In d (pl_sites pl) ->
      Layout.slot cx (buffer_root d) = Some jb ->
      read_at S64 (bytes t) (slot_address jb t) = 0.
Proof.
  intros cx Low InD0 Unskipped Enc Placed BaseLo BaseHi.
  set (n := Zlength (fr_roots (pl_frame pl))) in *.
  destruct (hidden_root_index sy f pl ks d0 Low InD0) as (idx0 & _ & _ & Off0 & Npos). fold cx in Off0.
  set (s0 := set_flags (hs O) (binary_flags BXor S32 (get_reg S32 RAX s) (get_reg S32 RAX s))
               (set_reg S32 RAX 0 s)).
  assert (Xor0 : flow_step rt (hs O) (ins "xor"%string "l"%string [reg "eax"%string; reg "eax"%string]) s =
                 Some (None, s0, [])).
  { unfold flow_step, check_step, s0.
    cbn [ins reg].
    replace (decode_line (ins "xor"%string "l"%string [reg "eax"%string; reg "eax"%string]))
      with (Some (IBinary BXor S32 (SReg RAX) RAX)) by reflexivity.
    cbn [Amd64Step.step]; cbv zeta; cbn [binary_writes binary_value source_value].
    rewrite Z.lxor_nilpotent. reflexivity. }
  assert (Rax0 : get_reg S64 RAX s0 = 0) by reflexivity.
  assert (Rbp0 : regs s0 RBP = regs s RBP) by reflexivity.
  assert (Map0 : mapped s0 = mapped s) by reflexivity.
  destruct Placed as [RbpRange MappedF].
  assert (Cond : forall k, 0 <= k < 0 + Z.of_nat (Z.to_nat n) ->
    fits_signed S32 (16 + 8 * k - cx_base cx) = true /\
    effective_address (mkAddress RBP (16 + 8 * k - cx_base cx)) s0 =
      regs s0 RBP - (cx_base cx - 16 - 8 * k) /\
    accessible S64 (regs s0 RBP - (cx_base cx - 16 - 8 * k)) s0 = true).
  { intros k Hk. rewrite Z2Nat.id in Hk by lia. split.
    - apply fits_signed_iff. unfold frame_encodable in Enc.
      change (-2147483648 <= 16 + 8 * k - cx_base cx < 2147483648). lia.
    - split.
      + unfold effective_address, get_reg. cbn [address_base address_displacement].
        rewrite Rbp0. rewrite (wrap_small S64 (regs s RBP)) by lia.
        rewrite wrap_small by lia. lia.
      + unfold accessible. apply all_mapped_spec. intros i Hi. cbn in Hi.
        rewrite Map0. apply MappedF. rewrite Rbp0. lia. }
  (* The loop always emits a store, because it cannot skip the first hidden word. *)
  assert (Some_line : Regs.rlower_entry_stores (Z.to_nat n) 0 (cx_base cx) skip <> []).
  { intro Empty. apply (Unskipped _ _ InD0 Off0).
    assert (Gen : forall fuel start k, Regs.rlower_entry_stores fuel start (cx_base cx) skip = [] ->
      start <= k < start + Z.of_nat fuel -> In (cx_base cx - 16 - 8 * k) skip).
    { induction fuel as [|fuel IH]; intros start k E Hk; [lia|].
      cbn [Regs.rlower_entry_stores] in E. cbv zeta in E.
      destruct (existsb _ skip) eqn:Skip; [|discriminate]. cbn [app] in E.
      destruct (Z.eq_dec k start) as [->|]; [|apply (IH _ k E); lia].
      apply existsb_exists in Skip as (off & In0 & Eq). apply Z.eqb_eq in Eq.
      unfold sixteen, eight in Eq. now replace (cx_base cx - 16 - 8 * start) with off by lia. }
    apply (Gen _ _ _ Empty). fold n in Npos. rewrite Z2Nat.id; lia. }
  destruct (lower_entry_stores_run rt (fun i => hs (S i)) (Z.to_nat n) 0 (cx_base cx) skip s0
              ltac:(lia) Cond Rax0)
    as (t & Run & RegsT & MapT & ZeroT & _).
  exists t. split.
  - unfold Regs.rlowers_zeroing. destruct (Regs.rlower_entry_stores _ _ _ _) as [|l ls]; [contradiction|].
    unfold run_flow. cbn [Amd64Flow.forward]. rewrite Xor0, record_empty. exact Run.
  - split; [rewrite RegsT, Rbp0; reflexivity|].
    split; [rewrite MapT, Map0; reflexivity|].
    intros d jb InD SlotD. pose proof (Unskipped _ _ InD SlotD) as Out.
    destruct (hidden_root_index sy f pl ks d Low InD) as (idx & _ & _ & OffD & LtN).
    fold cx n in OffD, LtN.
    assert (EqJb : jb = cx_base cx - 16 - 8 * Z.of_nat (ordinary_roots pl + idx)) by congruence.
    subst jb.
    unfold slot_address. rewrite RegsT, Rbp0.
    rewrite <- Rbp0. apply ZeroT; [rewrite Z2Nat.id by lia; lia | exact Out].
Qed.

(** The other emitter clears every root and skips none. *)
Corollary lowers_zeroing_zeroes_roots rt hs sy f pl d0 s :
  Abi.lower_function sy f = Some pl ->
  In d0 (pl_sites pl) ->
  frame_encodable (plan_ctx pl) ->
  frame_placed (plan_ctx pl) s ->
  16 + 8 * Zlength (fr_roots (pl_frame pl)) <= cx_base (plan_ctx pl) ->
  cx_base (plan_ctx pl) <= cx_size (plan_ctx pl) ->
  exists t,
    run_flow rt hs (Emit.lowers_zeroing (Zlength (fr_roots (pl_frame pl))) (cx_base (plan_ctx pl))) s =
      Some (None, t, []) /\
    regs t RBP = regs s RBP /\
    mapped t = mapped s /\
    forall d jb,
      In d (pl_sites pl) ->
      Layout.slot (plan_ctx pl) (buffer_root d) = Some jb ->
      read_at S64 (bytes t) (slot_address jb t) = 0.
Proof.
  intros Low InD0 Enc Placed BaseLo BaseHi.
  pose proof (zeroing_clears_hidden_words rt hs sy f pl (fr_plain (pl_frame pl)) [] d0 s) as Clear.
  cbv zeta in Clear. rewrite own_payload in Clear.
  destruct (Clear Low InD0 ltac:(intros ? ? _ _ []) Enc Placed BaseLo BaseHi) as (t & Run & Rest).
  exists t. split; [|exact Rest]. rewrite <- Run. unfold Emit.lowers_zeroing, Regs.rlowers_zeroing.
  destruct (hidden_root_index sy f pl (fr_plain (pl_frame pl)) d0 Low InD0) as (idx0 & _ & _ & _ & Npos).
  assert (Ngt : (Zlength (fr_roots (pl_frame pl)) >? 0) = true) by (apply Z.gtb_lt; lia).
  rewrite Ngt, stores_without_skips. destruct (Z.to_nat _) eqn:N; [lia|]. reflexivity.
Qed.
