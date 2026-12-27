(** The [[validator]] names a checked pointer in each live fact.
    We follow an access under that fact through fusion and ABI
    lowering to the instruction that the allocator keeps in the
    block. The pointer that the instruction will reload names the
    same value as the proof in the IR environment. *)

From Stdlib Require Import ZArith List Bool.
From Nanofil Require Import Term Maps Syntax Cfg Values Memory Semantics Validate
  Evidence Walk Sites Single Invariant.
From Backend Require Import Plan Abi Layout Regs Amd64Survives
  Amd64ProofSources Amd64ProofMaps Amd64ProofPrefix Amd64ReusedEvidence.
From Backend Require Fuse.
Import ListNotations.
Local Open Scope list_scope.

(** ## From fusion to the allocation plan

    Fusion accumulates instructions in reverse order. Every
    instruction it has already selected belongs to the final
    list, and lowering preserves a reused access as it stands. *)

Local Lemma all_some_member {X Y} (g : X -> option Y) xs ys x :
  all_some g xs = Some ys -> In x xs ->
  exists y, g x = Some y /\ In y ys.
Proof.
  revert ys. induction xs as [|u xs IH]; intros ys Done At; [contradiction|].
  cbn [all_some] in Done. destruct (g u) as [v|] eqn:One; [|discriminate].
  destruct (all_some g xs) as [tail|]; [|discriminate]. injection Done as <-.
  destruct At as [<-|At].
  - exists v. split; [exact One|now left].
  - destruct (IH _ eq_refl At) as [y [Hit InTail]].
    exists y. split; [exact Hit|now right].
Qed.

Local Lemma fused_member single ins pr acc code fi :
  Fuse.fused_insts single ins pr acc = Some code -> In fi acc -> In fi code.
Proof.
  revert ins pr acc. fix IH 1. intros [|i rest] pr acc Run Member.
  - cbn [Fuse.fused_insts] in Run. clear IH. injection Run as <-.
    unfold rev'. rewrite <- rev_alt, <- in_rev. exact Member.
  - rewrite fused_cons in Run.
    destruct (Fuse.fused_step _ _ _ _) as [[head take]|]; [|discriminate].
    destruct take.
    + destruct rest as [|j tail].
      * cbn [remaining tl Fuse.fused_insts] in Run. clear IH. injection Run as <-.
        unfold rev'. rewrite <- rev_alt, <- in_rev. now right.
      * exact (IH tail _ _ Run (or_intror Member)).
    + exact (IH rest _ _ Run (or_intror Member)).
Qed.

Lemma lowered_block sy f pl b :
  lower_function sy f = Some pl -> In b (fn_blocks f) ->
  exists code pb,
    Fuse.fused_insts (single_table f) (Fuse.prepared_insts (b_insts b)) Fuse.proofs_empty [] =
      Some code /\
    In pb (pl_blocks pl) /\ pb_label pb = b_label b /\
    forall ac, In (FReused ac) code -> In (PInst (FReused ac)) (pb_insts pb).
Proof.
  unfold lower_function. intros Done Block.
  destruct (Fuse.fused_blocks _ _) as [bs|] eqn:Fused; [|discriminate].
  destruct (signature _ _) as [sig|]; [|discriminate].
  destruct (return_protocol _) as [ret|]; [|discriminate].
  destruct (frame_of _ _ _ _) as [fr|]; [|discriminate].
  destruct (all_some _ _) as [blocks|] eqn:Lower; [|discriminate].
  destruct (public_object _) as [obj|]; [|discriminate]. injection Done as <-.
  unfold Fuse.fused_blocks in Fused.
  destruct (all_some_member _ _ _ (Fuse.prepared_block b) Fused (in_map _ _ _ Block))
    as [fb [Step Here]].
  cbn [Fuse.prepared_block b_insts] in Step.
  destruct (Fuse.fused_insts _ _ _ _) as [code|] eqn:Emit in Step; [|discriminate].
  injection Step as <-.
  destruct (all_some_member _ _ _ _ Lower Here) as [pb [Body InPlan]].
  unfold lower_block in Body. cbn [Fuse.fb_insts] in Body.
  destruct (all_some _ _) as [ins|] eqn:Acts in Body; [|discriminate].
  injection Body as <-. exists code. eexists. split; [exact Emit|].
  split; [exact InPlan|]. split; [reflexivity|]. intros ac Use.
  destruct (all_some_member _ _ _ _ Acts Use) as [pi [Result At]].
  now injection Result as <-.
Qed.

(** ## A live proof in the source block

    We consider the point just before a raw access whose live
    fact names a temporary. The proof and pointer values come
    from that fact. The validator need not have used a single
    range to justify the access. *)

Definition reuse_site ge md fr m b raw q p :=
  let f := fr_fn fr in
  checked_module md /\ In (IFunc f) md /\ In b (fn_blocks f) /\
  is_reachable (fn_doms f) (b_label b) = true /\
  scope_plain ge fr m /\ fr_doomed fr = None /\
  exists k entry live live' rest fa,
    fr_at fr = Exec (b_label b) (raw :: rest) (b_jump b) /\
    point_site f (fr_at fr) = Some (b_label b,k) /\
    facts_hold ge m (fr_env fr) live /\ facts_dominate f (b_label b) k live /\
    sourced f entry /\
    validation_prefix (fn_src md f) (b_insts b) entry (raw :: rest) live /\
    checked_inst_rest (fn_src md f) raw rest live = Some (rest,live') /\
    fact_of q live = Some fa /\ f_p fa = Tmp p.

Definition reused_source fr m raw q p pp ac :=
  lookup p (fr_env fr) = Some (WPtr pp) /\ lookup q (fr_env fr) = Some (WPtr pp) /\
  reuse_evidence m pp raw q /\
  Fuse.proven_access Fuse.Heap raw q (AtValue (Tmp p)) = Some ac /\
  exists pr rest, Fuse.fused_step (single_table (fr_fn fr)) pr raw rest = Some (FReused ac,false).

Lemma reused_plan sy pl ge md fr m b raw q p x off need :
  lower_function sy (fr_fn fr) = Some pl -> reuse_site ge md fr m b raw q p ->
  raw_access raw = Some (q,x,off,need) ->
  exists pb pp ac,
    In pb (pl_blocks pl) /\ pb_label pb = b_label b /\
    In (PInst (FReused ac)) (pb_insts pb) /\ reused_source fr m raw q p pp ac.
Proof.
  intros Lower [Md [Fn [Block [Reach [Scope [_ Site]]]]]] Raw.
  destruct Site as [k [entry [live [live' [rest [fa
    [_ [Point [Live [Dom [Sources [Prefix [Valid [Fact Temp]]]]]]]]]]]]]].
  destruct (lowered_block _ _ _ _ Lower Block) as [code [pb [Run [InPlan [Label Keep]]]]].
  destruct (compiled_reuse ge md fr m b k entry raw rest live rest live' code q x off need
    Md Fn Block Reach Scope Point Live Dom Sources Prefix Raw Valid Run)
    as [pr [acc [v [ac [pp [_ [Access [Step [Tail [Q [Pointer [Evidence [fb [Found Eq]]]]]]]]]]]]]].
  rewrite Fact in Found. injection Found as <-. rewrite Temp in Eq. subst v.
  exists pb, pp, ac. split; [exact InPlan|]. split; [exact Label|]. split.
  - apply Keep. exact (fused_member _ _ _ _ _ _ Tail (or_introl eq_refl)).
  - split.
    + cbn [value_x] in Pointer. destruct (lookup p (fr_env fr)) as [w|]; [|discriminate].
      exact Pointer.
    + split; [exact Q|]. split; [exact Evidence|]. split; [exact Access|]. eauto.
Qed.

(** A reused access cannot be folded into a pointer addition or
    the block's final comparison. It therefore remains a distinct
    instruction in the allocator's block. *)
Theorem selected_reuse sy pl ge md fr m b raw q p x off need :
  lower_function sy (fr_fn fr) = Some pl -> reuse_site ge md fr m b raw q p ->
  raw_access raw = Some (q,x,off,need) ->
  exists eb i pp ac,
    In eb (allocated_blocks pl) /\ eb_label eb = b_label b /\
    In (EPlain i (PInst (FReused ac))) (eb_insts eb) /\ reused_source fr m raw q p pp ac.
Proof.
  intros Lower Site Raw.
  destruct (reused_plan sy pl ge md fr m b raw q p x off need Lower Site Raw)
    as [pb [pp [ac [Block [Label [Use Source]]]]]].
  set (reads := plan_read_counts_acc (pl_blocks pl) nm_empty).
  destruct (kept_reused_instruction reads pb ac Use) as [i [Name Here]].
  exists (build_eblock reads pb), i, pp, ac.
  exact (conj (selected_block_in _ _ Block) (conj (eq_trans Name Label) (conj Here Source))).
Qed.
