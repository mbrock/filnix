(** ResultRow.v shows when a direct call and its callee disagree about the
    result area. The caller ignores a large result and reserves no memory for
    it. The validator accepts such a module, so the theorems of ResultExit.v
    need a premise that rules it out.

    In this file we give that premise as a test on the module. The test plans
    every function and looks up the callee of every direct call. Both sides
    must use the same protocol. It fails when it cannot find the callee, or
    when a function has no plan. A passed test gives the agreement for any
    module, even one that the validator never saw.

    We then compare the test with the source. On a validated module that the
    compiler can plan, it fails exactly when a call ignores a large result. No
    validator, compiler or admission rule uses the test yet. *)
From Stdlib Require Import String List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Nanofil Require Validate Cfg.
From Backend Require Import Asm Plan Fuse Abi Layout Regs ResultRow.
From Backend Require Amd64ByteOpenLookup Amd64Lowering.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The check

    The plan of a call names the callee and the protocol that the caller
    follows. We compare that protocol with the callee's return type. We look
    only at calls to a fast entry of the same module. *)
Definition same_protocol p q := match p,q with Registers,Registers => true | Buffer m,Buffer n => m =? n | _,_ => false end.
Lemma same_protocol_eq p q : same_protocol p q = true <-> p = q.
Proof. destruct p, q; cbn; rewrite ?Z.eqb_eq; split; intro E; congruence. Qed.
Definition action_agrees md a := match a with
  | AInvoke (TImplementation g _) q _ => match find_direct g md with
      | Some (Semantics.Defined h) => match return_protocol (fn_ret h) with Some p => same_protocol p q | None => false end
      | _ => false end
  | _ => true end.
Definition plan_agrees md p := forallb (fun b => forallb (fun i => match i with PAbi acts => forallb (action_agrees md) acts | PInst _ => true end) (pb_insts b)) (pl_blocks p).
(** A module passes when every function has a plan and every such call agrees. *)
Definition results_agree md := forallb (fun it => match it with
  | IFunc f => match lower_function (module_symbols md) f with Some p => plan_agrees md p | None => false end
  | IOutside _ _ => false
  | _ => true end) md.

(** ## What a passed check says

    We write [invokes md f g q] when the plan of f calls the fast entry of g
    with the protocol q. These two theorems need no validator. *)
Definition invokes md f g q := exists p b acts s ws, lower_function (module_symbols md) f = Some p /\ In b (pl_blocks p) /\ In (PAbi acts) (pb_insts b) /\
  In (AInvoke (TImplementation g s) q ws) acts.
Theorem passed_call md f g q : results_agree md = true -> In (IFunc f) md -> invokes md f g q ->
  exists h, find_direct g md = Some (Semantics.Defined h) /\ return_protocol (fn_ret h) = Some q.
Proof.
  intros Ok F (p & b & acts & s & ws & Low & B & I & A). apply (proj1 (forallb_forall _ _) Ok) in F. rewrite Low in F.
  apply (proj1 (forallb_forall _ _) F) in B. apply (proj1 (forallb_forall _ _) B) in I. apply (proj1 (forallb_forall _ _) I) in A. cbn [action_agrees] in A.
  destruct (find_direct g md) as [[h|]|]; try discriminate. exists h. split; [reflexivity|]. destruct (return_protocol _); [|discriminate]. apply same_protocol_eq in A. now subst.
Qed.
(** This is the premise [Agreed] of ResultExit.v, when q is the area that the
    caller reserves. *)
Corollary passed_plan md f g q h p : results_agree md = true -> In (IFunc f) md -> invokes md f g q ->
  find_direct g md = Some (Semantics.Defined h) -> lower_function (module_symbols md) h = Some p -> pl_return p = q.
Proof. intros Ok F I H Low. destruct (passed_call _ _ _ _ Ok F I) as (h' & H' & R). apply plan_return in Low. congruence. Qed.

(** ## Direct calls survive fusion

    Before planning, the compiler joins each check with the access that it
    guards. This could hide a call or invent one. We show that it does neither
    for a call to a named function. *)
Lemma fused_inst_call i rest fi take r g args : fused_inst i rest = Some (fi,take) -> let c := Call r (Global g) args in
  (i = c <-> fi = FPlain c) /\ (take = true -> fi <> FPlain c /\ exists next more, rest = next::more /\ next <> c).
Proof.
  intros S c.
  assert (Plain : fi = FPlain i -> take = false -> (i = c <-> fi = FPlain c) /\ (take = true -> fi <> FPlain c /\ exists next more, rest = next::more /\ next <> c)).
  { intros -> ->. split; [split; congruence|discriminate]. }
  assert (Fuse : forall st q p a op next more, i <> c -> rest = next::more -> proven_access st next q p = Some a -> fi = FFused op a -> take = true ->
    (i = c <-> fi = FPlain c) /\ (take = true -> fi <> FPlain c /\ exists next more, rest = next::more /\ next <> c)).
  { intros st q p a op next more N -> Acc -> ->. split; [split; [contradiction|discriminate]|]. intros _. split; [discriminate|]. exists next, more. split; [reflexivity|]. intros ->. discriminate Acc. }
  unfold fused_inst in S. destruct i as [d k o xs| | | | | | | | | |];
    try (destruct (not_emitted _) in S; [discriminate|injection S as <- <-; now apply Plain]).
  destruct k; try (destruct (not_emitted _) in S; [discriminate|injection S as <- <-; now apply Plain]).
  - destruct o; try discriminate; repeat match type of S with context [match ?e with _ => _ end] => is_var e; destruct e; try discriminate end;
      match type of S with context [proven_access ?st ?n ?q ?p] => destruct (proven_access st n q p) as [a|] eqn:Acc; [|discriminate] end;
      destruct (_ && _)%bool in S || destruct (_ =? _) in S; try discriminate; injection S as <- <-; eapply Fuse; try reflexivity; try exact Acc; discriminate.
  - destruct o; try (destruct (not_emitted _) in S; [discriminate|injection S as <- <-; now apply Plain]).
    repeat match type of S with context [match ?e with _ => _ end] => is_var e; destruct e; try discriminate end;
      try (destruct (not_emitted _) in S; [discriminate|injection S as <- <-; now apply Plain]).
    destruct (name_eqb _ _); [|discriminate]. injection S as <- <-. split; [split; discriminate|]. intros _. split; [discriminate|]. eexists _, _. split; [reflexivity|discriminate].
Qed.
Lemma fused_step_call single pr i rest fi take r g args : fused_step single pr i rest = Some (fi,take) -> let c := Call r (Global g) args in
  (i = c <-> fi = FPlain c) /\ (take = true -> fi <> FPlain c /\ exists next more, rest = next::more /\ next <> c).
Proof.
  intros S c. unfold fused_step in S. destruct (reusable i) as [[q off]|] eqn:U; [|now apply fused_inst_call].
  destruct (match nm_find q (by_q pr) with Some p => Some (q,off,p) | None => match nm_find q single with Some p => Some (q,off,p) | None => None end end) as [[[q' off'] p]|]; [|now apply fused_inst_call].
  destruct (_ && _)%bool; [|discriminate]. destruct (proven_access _ _ _ _); [|discriminate]. injection S as <- <-. split; [|discriminate]. split; [intros ->; discriminate U|discriminate].
Qed.
Lemma fused_call single r g args : let c := Call r (Global g) args in forall k ins pr acc out, (List.length ins <= k)%nat -> fused_insts single ins pr acc = Some out ->
  In (FPlain c) out <-> In c ins \/ In (FPlain c) acc.
Proof.
  intro c. induction k as [|k IH]; intros [|i rest] pr acc out Len F; cbn [List.length] in Len; try lia; cbn [fused_insts] in F.
  1,2: injection F as <-; unfold rev'; rewrite <- rev_alt, <- in_rev; cbn; tauto.
  cbv zeta in F. destruct (fused_step _ _ _ _) as [[fi take]|] eqn:S; [|discriminate]. cbn [fst snd] in F. destruct (fused_step_call _ _ _ _ _ _ r g args S) as [Same Skip]. fold c in Same, Skip.
  destruct take.
  - destruct (Skip eq_refl) as (Nf & next & more & -> & Ne). cbn [List.length] in Len. apply IH in F; [|lia]. rewrite F. cbn [In]. rewrite <- Same in Nf. intuition congruence.
  - assert (F' : exists pr', fused_insts single rest pr' (fi::acc) = Some out) by (eexists; exact F). destruct F' as [pr' F'].
    apply IH in F'; [|lia]. rewrite F'. cbn [In]. intuition congruence.
Qed.
Lemma prepared_call r g args ins : let c := Call r (Global g) args in In c (prepared_insts ins) <-> In c ins.
Proof.
  intro c. unfold prepared_insts. rewrite in_flat_map.
  assert (Same : forall i, prepared_check i = c -> i = c).
  { intros i E. destruct i; try exact E. cbn [prepared_check] in E. repeat match type of E with context [match ?e with _ => _ end] => is_var e; destruct e; try discriminate E end. }
  split.
  - intros (i & I & E). assert (i = c) as <-; [|exact I]. destruct i; try (destruct E as [E|[]]; now apply Same). contradiction.
  - intro I. exists c. split; [exact I|now left].
Qed.

(** ## From the source to the plan

    We write [calls md f r g] when the source of f calls g through its fast
    entry and reads the result r. We show that the plan holds the same calls
    with the protocol of r. *)
Definition calls md f r g := exists b args sig s, In b (fn_blocks f) /\ In (Call r (Global g) args) (b_insts b) /\
  call_symbol_signature r args = Some sig /\ direct_target (module_symbols md) g sig = Some (TImplementation g s).
Lemma lowered_call sy payload reads fi acts g s q ws : lower_inst sy payload reads fi = Some (PAbi acts) -> In (AInvoke (TImplementation g s) q ws) acts ->
  exists r args sig, fi = FPlain (Call r (Global g) args) /\ call_symbol_signature r args = Some sig /\ direct_target sy g sig = Some (TImplementation g s) /\
    return_protocol (result_ret r) = Some q /\ exists c, acts = [AOrigin;AReserveResult q;AInvoke (TImplementation g s) q ws;AResult q c;AReleaseResult q].
Proof.
  intros L I. destruct fi as [i|o a|a|r p args]; try (cbn [lower_inst] in L; discriminate).
  2: { cbn [lower_inst] in L. destruct (call_signature r args); [|discriminate]. destruct (Abi.fast_result r); [|discriminate]. cbv beta iota zeta in L. injection L as <-. cbn in I. intuition discriminate. }
  destruct i as [d k o xs| | | |r v args| |x size| | | |]; [| | | |destruct v as [?|?|n]| | | | | |]; cbn [lower_inst] in L; try discriminate.
  1: { exfalso. destruct o; try discriminate; destruct k; try discriminate; repeat match type of L with context [match ?e with _ => _ end] => destruct e; try discriminate end;
    injection L as <-; cbn in I; intuition discriminate. }
  2: { injection L as <-. cbn in I. intuition discriminate. }
  destruct (call_symbol_signature r args) as [sig|] eqn:Sg; [|discriminate]. destruct (direct_target sy n sig) as [t|] eqn:T; [|discriminate].
  unfold Abi.fast_result in L. destruct (return_protocol (result_ret r)) as [ret|] eqn:R; [|discriminate]. cbv beta iota zeta in L. cbn [fst snd] in L.
  assert (None' : forall h k, t = TImplementation h k -> small_copy sy n r args = None).
  { intros h k ->. unfold direct_target in T. unfold small_copy,nm_mem. destruct (nm_find n (sy_funcs sy)) as [fe|]; [|discriminate].
    repeat match goal with |- context [match ?e with _ => _ end] => is_var e; destruct e; try reflexivity end; cbn [negb]; now rewrite !andb_false_r. }
  assert (E : t = TImplementation g s /\ ret = q /\ fast_args args = ws).
  { destruct (small_copy sy n r args) as [filter|] eqn:Sm; injection L as <-.
    - unfold small_copy in Sm. cbn in I. destruct I as [E|[E|[E|[E|[E|[E|[E|[]]]]]]]]; try discriminate; [|injection E; auto].
      exfalso. repeat match type of Sm with context [match ?e with _ => _ end] => destruct e; try discriminate end; injection Sm as <-; discriminate.
    - cbn in I. destruct I as [E|[E|[E|[E|[E|[]]]]]]; try discriminate. injection E; auto. }
  destruct E as (-> & -> & <-). rewrite (None' _ _ eq_refl) in L. injection L as <-.
  assert (n = g) as ->; [|exists r, args, sig; repeat (split; [assumption || reflexivity|]); eexists; reflexivity].
  unfold direct_target in T. destruct (nm_find _ _) as [fe|]; [destruct (_ && _)%bool; [destruct (fe_sig fe)|]|]; try discriminate; now injection T.
Qed.
Lemma call_lowered sy payload reads r g args sig s i : call_symbol_signature r args = Some sig -> direct_target sy g sig = Some (TImplementation g s) ->
  lower_inst sy payload reads (FPlain (Call r (Global g) args)) = Some i -> exists acts q ws, i = PAbi acts /\ In (AInvoke (TImplementation g s) q ws) acts.
Proof.
  intros Sg T L. cbn [lower_inst] in L. rewrite Sg, T in L. destruct (Abi.fast_result r) as [res|]; [|discriminate]. cbv beta iota zeta in L.
  destruct (small_copy _ _ _ _); injection L as <-; do 3 eexists; (split; [reflexivity|]); cbn; eauto 6.
Qed.
Lemma plan_blocks sy f p : lower_function sy f = Some p -> exists bs payload ret,
  fused_blocks (fn_params f) (fn_blocks f) = Some bs /\ all_some (lower_block sy payload (fn_ret f) ret (auxiliary_reads bs)) bs = Some (pl_blocks p).
Proof.
  intro Low. unfold lower_function in Low. destruct (fused_blocks _ _) as [bs|]; [|discriminate]. destruct (signature _ _); [|discriminate].
  destruct (return_protocol _) as [ret|]; [|discriminate]. destruct (frame_of _ _ _ _) as [[[fr payload] count]|]; [|discriminate]. cbn [fst snd] in Low.
  destruct (all_some _ _) as [blocks|] eqn:Bl in Low; [|discriminate]. destruct (public_object _) in Low; [|discriminate]. injection Low as <-. exists bs, payload, ret. split; [reflexivity|exact Bl].
Qed.
(** The actions of such a call are always these five. The theorem
    [direct_lines] of ResultArea.v gives their assembly. *)
Theorem planned_shape sy f p b acts g s q ws : lower_function sy f = Some p -> In b (pl_blocks p) -> In (PAbi acts) (pb_insts b) -> In (AInvoke (TImplementation g s) q ws) acts ->
  exists c, acts = [AOrigin;AReserveResult q;AInvoke (TImplementation g s) q ws;AResult q c;AReleaseResult q].
Proof.
  intros Low B I A. destruct (plan_blocks _ _ _ Low) as (bs & payload & ret & _ & Bl). destruct (Amd64Lowering.all_some_out _ _ _ _ Bl B) as (fb & _ & E).
  unfold lower_block in E. destruct (all_some _ _) as [out|] eqn:Out in E; [|discriminate]. injection E as <-. cbn [pb_insts] in I.
  destruct (Amd64Lowering.all_some_out _ _ _ _ Out I) as (fi & _ & L). now destruct (lowered_call _ _ _ _ _ _ _ _ _ L A) as (_ & _ & _ & _ & _ & _ & _ & S).
Qed.
Lemma call_planned md f p r g : lower_function (module_symbols md) f = Some p -> calls md f r g ->
  exists q, return_protocol (result_ret r) = Some q /\ invokes md f g q.
Proof.
  intros Low (b & args & sig & s & B & I & Sg & T). destruct (plan_blocks _ _ _ Low) as (bs & payload & ret & Fu & Bl). unfold fused_blocks in Fu. cbv zeta in Fu.
  destruct (Amd64Lowering.all_some_in _ _ _ _ Fu (in_map prepared_block _ _ B)) as (fb & E & Fb). destruct (fused_insts _ _ _ _) as [out|] eqn:Out in E; [|discriminate]. injection E as <-.
  apply (fused_call _ r g args _ _ _ _ _ (Nat.le_refl _)) in Out. pose proof (proj2 Out (or_introl (proj2 (prepared_call r g args _) I))) as Fi.
  destruct (Amd64Lowering.all_some_in _ _ _ _ Bl Fb) as (pb & E & Pb). unfold lower_block in E. destruct (all_some _ _) as [out'|] eqn:Is in E; [|discriminate]. injection E as <-.
  destruct (Amd64Lowering.all_some_in _ _ _ _ Is Fi) as (pi & L & Pi). destruct (call_lowered _ _ _ _ _ _ _ _ _ Sg T L) as (acts & q & ws & -> & A).
  destruct (lowered_call _ _ _ _ _ _ _ _ _ L A) as (r' & args' & sig' & E & _ & _ & R & _). injection E as <- <-. exists q. split; [exact R|].
  do 5 eexists. split; [exact Low|]. split; [exact Pb|]. split; [exact Pi|exact A].
Qed.
(** Every planned call comes from a source call, and every source call is
    planned. *)
Theorem planned_calls md f p g q : lower_function (module_symbols md) f = Some p ->
  invokes md f g q <-> exists r, calls md f r g /\ return_protocol (result_ret r) = Some q.
Proof.
  intro Low. split.
  - destruct (plan_blocks _ _ _ Low) as (bs & payload & ret & Fu & Bl). unfold fused_blocks in Fu. cbv zeta in Fu.
    intros (p' & pb & acts & s & ws & Low' & B & I & A). assert (p' = p) as -> by congruence.
    destruct (Amd64Lowering.all_some_out _ _ _ _ Bl B) as (fb & Fb & E). unfold lower_block in E. destruct (all_some _ _) as [out'|] eqn:Is in E; [|discriminate]. injection E as <-. cbn [pb_insts] in I.
    destruct (Amd64Lowering.all_some_out _ _ _ _ Is I) as (fi & Fi & L). destruct (lowered_call _ _ _ _ _ _ _ _ _ L A) as (r & args & sig & -> & Sg & T & R & _).
    destruct (Amd64Lowering.all_some_out _ _ _ _ Fu Fb) as (b' & B' & E). destruct (fused_insts _ _ _ _) as [out|] eqn:Out in E; [|discriminate]. injection E as <-. cbn [fb_insts] in Fi.
    apply in_map_iff in B' as (b & <- & B'). apply (fused_call _ r g args _ _ _ _ _ (Nat.le_refl _)) in Out. apply Out in Fi as [Fi|[]]. apply (proj1 (prepared_call r g args _)) in Fi.
    exists r. split; [exists b, args, sig, s; auto|exact R].
  - intros (r & C & R). destruct (call_planned _ _ _ _ _ Low C) as (q' & R' & I). assert (q' = q) as -> by congruence. exact I.
Qed.
(** So a passed check says that the source agrees as well. *)
Theorem passed_source md f r g h : results_agree md = true -> In (IFunc f) md -> calls md f r g -> find_direct g md = Some (Semantics.Defined h) ->
  return_protocol (result_ret r) = return_protocol (fn_ret h).
Proof.
  intros Ok F C H. pose proof (proj1 (forallb_forall _ _) Ok _ F) as P. cbn beta iota in P. destruct (lower_function _ f) as [p|] eqn:Low; [|discriminate].
  destruct (call_planned _ _ _ _ _ Low C) as (q & R & I). destruct (passed_call _ _ _ _ Ok F I) as (h' & H' & R'). congruence.
Qed.
(** A module fails if any function ignores a large result of a fast call. *)
Corollary void_refused md f g h n : In (IFunc f) md -> calls md f CVoid g -> find_direct g md = Some (Semantics.Defined h) ->
  return_protocol (fn_ret h) = Some (Buffer n) -> results_agree md = false.
Proof.
  intros F C H R. destruct (results_agree md) eqn:Ok; [|reflexivity]. pose proof (passed_source _ _ _ _ _ Ok F C H) as E. rewrite R in E. discriminate E.
Qed.

(** ## Exactly which validated modules pass

    The check must not refuse more than it has to. We show that a validated
    module passes if the compiler can plan it and no call ignores a large
    result. *)
Lemma valid_call md f b r g args : Validate.valid md = Some true -> In (IFunc f) md -> In b (fn_blocks f) -> In (Call r (Global g) args) (b_insts b) ->
  Validate.valid_inst md (Validate.temp_defs f) (Call r (Global g) args) = true.
Proof.
  intros V F B I. apply valid_member with (f := f) in V; [|exact F]. unfold Validate.valid_func in V.
  assert (Bl : forallb (Validate.valid_block md f (Validate.temp_defs f)) (fn_blocks f) = true).
  { destruct (fn_blocks f) as [|e bs]; [discriminate|]. destruct (Cfg.block_intervals _); [|discriminate]. repeat match goal with H : (_ && _)%bool = true |- _ => apply andb_prop in H as [? ?] end. assumption. }
  apply (proj1 (forallb_forall _ _) Bl) in B. unfold Validate.valid_block in B. cbv zeta in B. repeat match goal with H : (_ && _)%bool = true |- _ => apply andb_prop in H as [? ?] end.
  match goal with H : forallb (Validate.valid_inst _ _) _ = true |- _ => exact (proj1 (forallb_forall _ _) H _ I) end.
Qed.
Lemma symbol_source md : forall sy g fe, nm_find g (sy_funcs (fold_left add_item md sy)) = Some fe -> existsb (fun it => match it with IOutside _ _ => true | _ => false end) md = false ->
  nm_find g (sy_funcs sy) = Some fe \/ exists h, In (IFunc h) md /\ fn_name h = g.
Proof.
  induction md as [|it md IH]; intros sy g fe N No; [now left|]. cbn [existsb] in No. apply orb_false_iff in No as [Here No]. cbn [fold_left] in N.
  destruct (IH _ _ _ N No) as [N'|(h & I & E)]; [|right; exists h; split; [now right|exact E]].
  destruct it as [h|n t|n lk al its|n lk t]; try discriminate; cbn [add_item] in N'.
  - destruct (nm_mem (fn_name h) (sy_funcs sy)); [now left|]. cbn [sy_funcs] in N'. rewrite nm_find_add in N'. destruct (name_eqb g (fn_name h)) eqn:E; [|now left].
    right. exists h. split; [now left|]. apply term_eqb_eq in E. now symmetry.
  - left. destruct lk, its; try exact N'; now destruct (nm_mem n (sy_data sy)).
  - now left.
Qed.
(** The fast entry of a name belongs to a function of the module. *)
Lemma fast_symbol md g g' sig s : Validate.valid md = Some true -> direct_target (module_symbols md) g sig = Some (TImplementation g' s) ->
  exists h, In (IFunc h) md /\ fn_name h = g /\ find_direct g md = Some (Semantics.Defined h).
Proof.
  intros V T. unfold direct_target in T. destruct (nm_find g (sy_funcs (module_symbols md))) as [fe|] eqn:N; [|discriminate].
  change (module_symbols md) with (fold_left add_item md (mkSymbols nm_empty nm_empty nm_empty)) in N.
  destruct (symbol_source _ _ _ _ N) as [Bad|(h & I & E)]; [unfold Validate.valid in V; now destruct (existsb _ md)|discriminate Bad|].
  exists h. split; [exact I|]. split; [exact E|]. rewrite <- E. now apply Amd64ByteOpenLookup.valid_member_direct.
Qed.
Definition plannable md := forall f, In (IFunc f) md -> exists p, lower_function (module_symbols md) f = Some p.
Definition reads_large_results md := forall f g h n, In (IFunc f) md -> calls md f CVoid g -> find_direct g md = Some (Semantics.Defined h) -> return_protocol (fn_ret h) <> Some (Buffer n).
Theorem agreement_exact md : Validate.valid md = Some true -> results_agree md = true <-> plannable md /\ reads_large_results md.
Proof.
  intro V. split.
  - intro Ok. split.
    + intros f F. pose proof (proj1 (forallb_forall _ _) Ok _ F) as P. cbn beta iota in P. destruct (lower_function _ f) as [p|]; [now exists p|discriminate].
    + intros f g h n F C H R. rewrite (void_refused _ _ _ _ _ F C H R) in Ok. discriminate.
  - intros [Plans Reads]. apply forallb_forall. intros it It. destruct it as [f|n t|n lk al its|n lk t]; trivial.
    2: { unfold Validate.valid in V. destruct (existsb _ md) eqn:E; [discriminate|]. rewrite <- E. apply existsb_exists. now exists (IOutside n t). }
    destruct (Plans f It) as [p Low]. rewrite Low. apply forallb_forall. intros pb B. apply forallb_forall. intros [i|acts] I; [reflexivity|]. apply forallb_forall. intros a A.
    destruct a as [| |t q ws| | | | | | | | | |]; try reflexivity. destruct t as [g s|n s]; [|reflexivity].
    destruct (proj1 (planned_calls _ _ _ g q Low)) as (r & C & R); [exists p, pb, acts, s, ws; auto|].
    pose proof C as (b & args & sig & s' & Bb & Ib & Sg & T). pose proof (valid_call _ _ _ _ _ _ V It Bb Ib) as Ok.
    destruct (fast_symbol _ _ _ _ _ V T) as (h & Ih & <- & H). cbn [action_agrees]. rewrite H. destruct (Plans h Ih) as [ph Lh]. rewrite (plan_return _ _ _ Lh).
    apply same_protocol_eq. pose proof (plan_return _ _ _ Lh) as Rh. destruct (call_void r) as [->|Void].
    + assert (q = Registers) as -> by (vm_compute in R; congruence). destruct (pl_return ph) as [|n] eqn:E; [reflexivity|]. now contradiction (Reads f (fn_name h) h n It C H).
    + pose proof (reader_agrees _ _ _ _ _ _ _ _ V Ih Ok T Void) as Same. rewrite R, Rh in Same.
      destruct q as [|n], (pl_return ph) as [|n'] eqn:E; try reflexivity; [pose proof (proj2 (Same n') eq_refl)|pose proof (proj1 (Same n) eq_refl)|pose proof (proj1 (Same n) eq_refl)]; congruence.
Qed.
