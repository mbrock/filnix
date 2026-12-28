(** A check in the IR can justify several native accesses.
    We translate its [[live-fact|live fact]] to a claim
    about a pointer argument. A later write can draw its
    range and its write permission from different checks
    of that same pointer. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg Values Memory Semantics Validate
  Evidence Walk Sites Single Invariant.
From Nanofil Require Dominance.
From Backend Require Import Amd64EmitHistory Plan Abi Regs RegsProof Amd64ProofSources Amd64ProofPrefix
  Amd64Lowering Amd64AllocatedClasses Amd64EmitAllocation Amd64EmitLiveness Amd64WordSubset
  Amd64Machine Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditAccess
  Amd64AuditWriteAccess Amd64NativeReusePolicy Amd64ReusedEvidence Amd64ProofMaps Amd64Checks Amd64EmitLimitUses.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Naming the checked interval

    The two input registers contain the address and the
    capability of the pointer argument. The register
    allocator can move either word to the stack without
    changing the origins in these claims. *)

Definition word_span root addr fa :=
  Span root (Origin addr 0) (f_hi fa) (f_r fa) (f_al fa).

Definition word_spans root addr live := map (word_span root addr) live.

Definition word_sources p live :=
  forall fa, In fa live -> f_p fa = Tmp p /\ f_lo fa = 0.

Lemma word_facts f p live :
  supported_function p f -> sourced f live -> word_sources p live.
Proof.
  intros Sub Sources fa Here.
  destruct (Sources fa Here) as (b & i & Block & Inst & Def).
  pose proof (supported_member _ _ _ _ Sub Block Inst) as Ok.
  destruct Ok as [q n r al o args origin Test| |d k t off a Int| |d k o vs Op]; try discriminate.
  3: now destruct Op.
  2: destruct k; discriminate.
  rewrite (test_fact _ _ _ _ _ _ _ Test) in Def. injection Def as <-. now split.
Qed.

Lemma word_spans_incl root addr live more :
  incl live more -> incl (word_spans root addr live) (word_spans root addr more).
Proof. apply incl_map. Qed.

Lemma word_covers root addr off n width have need al :
  0 <= off -> off + width <= n -> 0 < width -> rights_allow have need = true ->
  covers (Origin addr off) width need 1 (Span root (Origin addr 0) n have al) = true.
Proof.
  intros Low High Size Rights. cbn [covers].
  rewrite gpr_eqb_refl, !Z.mod_1_r, Z.add_0_l, Rights.
  now rewrite !andb_true_iff, !Z.leb_le, !Z.ltb_lt.
Qed.

Lemma direct_word root addr live fa raw q x off need size :
  In fa live -> f_lo fa = 0 ->
  Validate.raw_access raw = Some (q,x,off,need) ->
  access_size_align x = (size,1) -> 0 < size ->
  covered_access raw q (f_lo fa) (f_hi fa) (f_r fa) (f_al fa) = true ->
  spans_allow (Origin addr off) size need 1 (word_spans root addr live) = true.
Proof.
  intros Here Lo Raw Width Positive Check.
  pose proof (covered_offset _ _ _ _ _ _ _ _ _ Raw Check) as Bounds.
  rewrite Width, Lo in Bounds. cbn [fst snd] in Bounds.
  apply direct_span, existsb_exists. exists (word_span root addr fa).
  split; [now apply in_map|]. apply word_covers; tauto.
Qed.


(** ## Combining checks

    The IR's hull test can use the lower bound of one
    interval and the upper bound of another. Here all the
    intervals start at the argument address. The interval
    with the chosen upper bound therefore covers the
    entire access. *)

Definition hull_ranges once p live :=
  flat_map (fun fa =>
    match pointer_distance once (f_p fa) (Tmp p) with
    | Some d =>
        let l := f_lo fa + d in
        let h := f_hi fa + d in
        if near_offset d && near_offset l && near_offset h then [(l,h,f_r fa)] else []
    | None => []
    end) live.

Lemma hull_source once p live l h r :
  word_sources p live -> In (l,h,r) (hull_ranges once p live) ->
  l = 0 /\ exists fa, In fa live /\ f_hi fa = h /\ f_r fa = r.
Proof.
  intros Sources Range. apply in_flat_map in Range as (fa & Here & Range).
  destruct (Sources fa Here) as [Ptr Lo]. rewrite Ptr, Lo in Range.
  destruct (self_distance once p) as [Absent|Distance]; [rewrite Absent in Range; contradiction|].
  rewrite Distance, !Z.add_0_r in Range.
  cbv zeta in Range.
  destruct (near_offset _ && near_offset _ && near_offset _) in Range; [|contradiction].
  destruct Range as [Eq|[]]. injection Eq as <- <- <-. split; [reflexivity|].
  exists fa. auto.
Qed.

Lemma hull_word root addr once p live raw q x off need size lo al :
  word_sources p live -> Validate.raw_access raw = Some (q,x,off,need) ->
  access_size_align x = (size,1) -> 0 < size ->
  hull_covered raw q (Tmp p) lo al live once = true ->
  spans_allow (Origin addr off) size need 1 (word_spans root addr live) = true.
Proof.
  intros Sources Raw Width Positive Hull.
  unfold hull_covered in Hull. rewrite Raw, Width in Hull. cbv zeta in Hull.
  fold (hull_ranges once p live) in Hull.
  repeat rewrite andb_true_iff in Hull.
  destruct Hull as [[[_ Low] High] Right].
  apply existsb_exists in Low as ([[l h] r] & Below & Low).
  apply existsb_exists in High as ([[l' h'] r'] & Above & High).
  destruct (hull_source _ _ _ _ _ _ Sources Below) as [-> _].
  destruct (hull_source _ _ _ _ _ _ Sources Above) as [_ (fa & Here & <- & _)].
  apply Z.leb_le in Low, High.
  destruct need.
  - apply direct_span, existsb_exists. exists (word_span root addr fa).
    split; [now apply in_map|].
    apply word_covers; [exact Low|exact High|exact Positive|now destruct (f_r fa)].
  - apply existsb_exists in Right as ([[lo' hi'] w] & Writable & WriteOk).
    destruct w; [discriminate|].
    destruct (hull_source _ _ _ _ _ _ Sources Writable) as [_ (writer & Member & _ & Permission)].
    unfold spans_allow. destruct (existsb _ _); [reflexivity|].
    apply joined_write_spec. split; [reflexivity|]. exists (word_span root addr fa).
    split; [now apply in_map|]. split.
    + apply word_covers; [exact Low|exact High|exact Positive|reflexivity].
    + exists (Origin addr 0),(f_hi writer),(f_al writer).
      rewrite <- Permission. exact (in_map (word_span root addr) live writer Member).
Qed.


(** ## The instructions after fusion

    We classify the operands that survive fusion and attach
    a permission to each load or store. The proof for a
    reused access also identifies the exact pointer that
    fusion recovered from the proof name. *)

Definition at_pointer p := AtValue (Tmp p).

Inductive word_data f p addr cs : access -> Prop :=
| LoadData d k t off :
    reads_integer t k = true -> scalar f d ->
    spans_allow (Origin addr off) (access_bytes (XLoad t)) Read 1 cs = true ->
    word_data f p addr cs (ALoad d k t off (at_pointer p))
| StoreData w v off :
    writes_integer w = true -> scalar_operand f v ->
    spans_allow (Origin addr off) (width_bytes w) Write 1 cs = true ->
    word_data f p addr cs (AStore w off v (at_pointer p)).

Definition add_span root addr n r al cs := Span root (Origin addr 0) n r al :: cs.

Definition after_word root addr cs fi :=
  match fi with
  | FFused (Check _ n r al | HalfCheck _ _ n r al) _ => add_span root addr n r al cs
  | _ => cs
  end.

(** ## The comparison omitted by a half check

    A full bounds check needs no help. A partial
    check needs a range on the same pointer with
    a strong enough lower or upper bound. The
    validator supplies the proof name. We recover
    its origin before fusion drops it. *)

Definition prior_bound root addr side n cs :=
  match side with
  | None => True
  | Some bd => exists old rights alignment,
      In (Span root (Origin addr 0) old rights alignment) cs /\
      half_known bd 0 n 0 0 old = true
  end.

Lemma sourced_history f b pre :
  In b (fn_blocks f) -> incl pre (b_insts b) ->
  sourced f (history_at f (b_label b) pre).
Proof.
  intros Member Part fa Here.
  apply in_app_or in Here as [Earlier|Local].
  - unfold inherited in Earlier. destruct (uses_halves f); [|contradiction].
    apply recorded_spec in Earlier as (i & Here & Def).
    apply (previous_spec f (b_label b)) in Here as (a & Block & Inst & _).
    now exists a, i.
  - apply recorded_spec in Local as (i & Here & Def).
    exists b, i. auto.
Qed.

Lemma history_for md f p b pre origin q n r al i rest live tail after root addr cs :
  valid md = Some true -> In (IFunc f) md -> supported_function p f ->
  In b (fn_blocks f) -> b_insts b = pre ++ i :: rest ->
  prepares origin q (Tmp p) n r al i ->
  checked_inst_rest (fn_src md f) i rest live = Some (tail,after) ->
  incl (word_spans root addr (history_at f (b_label b) pre)) cs ->
  prior_bound root addr (test_bound origin) n cs.
Proof.
  intros Valid Fn Sub Member Body Test Step History.
  destruct origin as [[bd earlier]|]; [|exact I].
  cbn [prepares] in Test. subst i.
  destruct (half_history _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Valid Fn Member Body Step)
    as (fa & d & Here & _ & Distance & Known).
  assert (Part : incl pre (b_insts b)) by (rewrite Body; apply incl_appl, incl_refl).
  destruct (word_facts _ _ _ Sub (sourced_history _ _ _ Member Part) _ Here) as [Ptr Lo].
  rewrite Ptr in Distance. rewrite Lo in Known.
  destruct (self_distance (s_once (fn_src md f)) p) as [Absent|Zero]; [congruence|].
  rewrite Zero in Distance. injection Distance as <-.
  exists (f_hi fa), (f_r fa), (f_al fa). split; [|exact Known].
  apply History. exact (in_map (word_span root addr) _ _ Here).
Qed.

Inductive word_rule f p root addr cs : finst -> Prop :=
| CheckData side n r al a :
    supported_check n al -> Fuse.access_offset a = 0 ->
    (a = ATouch (at_pointer p) \/ word_data f p addr (add_span root addr n r al cs) a) ->
    prior_bound root addr side n cs ->
    word_rule f p root addr cs (FFused (test_opcode side n r al) a)
| UseData a :
    word_data f p addr cs a -> -2147483648 <= Fuse.access_offset a <= 2147483647 ->
    word_rule f p root addr cs (FReused a)
| ProbeData d lo hi :
    scalar f d -> word_rule f p root addr cs (FPlain (Let d W (SpanTest lo hi) [Tmp p])).

(** Fusion still contains the [[limit]] definitions.
    The following pass removes them all. We record
    their names here so that the later proof can
    invoke the general erasure theorem. *)
Inductive fused_rule f p root addr cs : finst -> Prop :=
| Executable fi : word_rule f p root addr cs fi -> fused_rule f p root addr cs fi
| PendingLimit d size : In d (limit_names f) ->
    fused_rule f p root addr cs (FPlain (Let d L (Limit size) [Tmp p])).

Lemma plain_rule md f p b d k o vs root addr cs :
  valid md = Some true -> In (IFunc f) md ->
  In b (fn_blocks f) -> In (Let d k o vs) (b_insts b) ->
  plain_op p k o vs -> fused_rule f p root addr cs (FPlain (Let d k o vs)).
Proof.
  intros Valid Fn Block Inst Op. destruct Op.
  - apply Executable, ProbeData.
    exact (defined_scalar _ _ _ _ _ _ (or_introl eq_refl) Block Inst).
  - apply PendingLimit. exact (limit_defined _ _ _ _ _ _ Block Inst).
Qed.

Fixpoint word_rules f p root addr cs ins out : Prop :=
  match ins with
  | [] => incl out cs
  | fi :: tail =>
      fused_rule f p root addr cs fi /\
      word_rules f p root addr (after_word root addr cs fi) tail out
  end.

Lemma word_width p i q x off need :
  supported_inst p i -> Validate.raw_access i = Some (q,x,off,need) ->
  access_size_align x = (access_bytes x,1) /\ 0 < access_bytes x.
Proof.
  intros Ok Raw. destruct (word_raw _ _ _ Ok Raw) as [(d & k & t & disp & a0 & Int & ->)|(w & disp & val & a0 & Int & ->)].
  all: injection Raw as <- <- <- <-.
  - exact (integer_read_size _ _ Int).
  - unfold access_bytes. rewrite (proj1 (integer_write_size _ Int)).
    split; [reflexivity|exact (proj2 (integer_write_size _ Int))].
Qed.

Lemma proven_load d k t off q st place :
  Fuse.proven_access st (Let d k (RawLoad t off) [Tmp q]) q place =
    Some (ALoad d k t off place).
Proof.
  destruct k; cbn [Fuse.proven_access]; now rewrite name_eqb_refl.
Qed.

Lemma word_operand md f p b i q x off need addr cs a :
  valid md = Some true -> In (IFunc f) md -> supported_function p f ->
  In b (fn_blocks f) -> In i (b_insts b) ->
  Validate.raw_access i = Some (q,x,off,need) ->
  Fuse.proven_access Fuse.Heap i q (at_pointer p) = Some a ->
  spans_allow (Origin addr off) (access_bytes x) need 1 cs = true ->
  word_data f p addr cs a.
Proof.
  intros Valid Fn Sub Block Inst Raw Access Allowed.
  destruct (word_raw _ _ _ (supported_member _ _ _ _ Sub Block Inst) Raw) as [(d & k & t & disp & a0 & Int & ->)|(w & disp & val & a0 & Int & ->)].
  all: injection Raw as <- <- <- <-.
  all: first [rewrite proven_load in Access|cbn [Fuse.proven_access] in Access; rewrite name_eqb_refl in Access].
  all: injection Access as <-.
  - constructor; [exact Int| |exact Allowed]. exact (load_scalar _ _ _ _ _ _ _ Int Block Inst).
  - unfold access_bytes in Allowed. rewrite (proj1 (integer_write_size _ Int)) in Allowed.
    constructor; [exact Int| |exact Allowed]. exact (scalar_store _ _ _ _ _ _ _ Valid Fn Block Inst Int).
Qed.

(** A reused access becomes a displacement in an LEA
    or an immediate in an addition. Fusion checks the
    signed encoding for both choices. *)
Lemma reuse_displacement single pr p i rest q x off need v a :
  supported_inst p i -> Validate.raw_access i = Some (q,x,off,need) ->
  Fuse.proven_access Fuse.Heap i q (AtValue v) = Some a ->
  Fuse.fused_step single pr i rest = Some (FReused a,false) ->
  -2147483648 <= Fuse.access_offset a <= 2147483647.
Proof.
  intros Sub Raw Access Step. destruct (word_raw _ _ _ Sub Raw) as [(d & k & t & disp & a0 & Int & ->)|(w & disp & val & a0 & Int & ->)].
  all: injection Raw as <- <- <- <-.
  all: first [rewrite proven_load in Access|cbn [Fuse.proven_access] in Access; rewrite name_eqb_refl in Access].
  all: injection Access as <-.
  - apply fuse_reused_load in Step. exact (proj2 Step).
  - apply fuse_reused_store in Step. exact (proj2 Step).
Qed.

Lemma reuse_rule md f p b s i rest live tail after pr q x off need v a root addr cs :
  valid md = Some true -> In (IFunc f) md -> supported_function p f ->
  In b (fn_blocks f) -> In i (b_insts b) ->
  sourced f live -> local_agrees pr live -> incl (word_spans root addr live) cs ->
  checked_inst_rest s i rest live = Some (tail,after) ->
  Validate.raw_access i = Some (q,x,off,need) ->
  proof_operand (single_table f) (before_inst i pr) q = Some v ->
  Fuse.proven_access Fuse.Heap i q (AtValue v) = Some a ->
  -2147483648 <= Fuse.access_offset a <= 2147483647 ->
  tail = rest /\ word_rule f p root addr cs (FReused a) /\
    incl (word_spans root addr after) cs.
Proof.
  intros Valid Fn Sub Block Inst Sources Agree Have Step Raw Selected Access Range.
  rewrite checked_inst_rest_generic in Step by exact (raw_access_not_special _ _ Raw).
  destruct (generic_rest_shape _ _ _ _ _ _ Step) as (Tail & Next & Lookup).
  destruct (Lookup _ _ _ _ Raw) as (fa & Found & Test).
  pose proof (word_facts _ _ _ Sub Sources) as Words.
  destruct (word_width _ _ _ _ _ _ (supported_member _ _ _ _ Sub Block Inst) Raw) as [Width Positive].
  pose proof (proj1 (fact_of_in _ _ _ Found)) as Here.
  destruct (Words _ Here) as [Ptr Lo].
  rewrite <- (operand_agrees _ _ _ _ _ _ _ Sources Agree Found Selected), Ptr in Access.
  split; [exact Tail|]. split.
  - constructor; [|exact Range]. eapply word_operand; [exact Valid|exact Fn|exact Sub|exact Block|exact Inst|
      exact Raw|exact Access|].
    apply (spans_allow_more _ _ _ _ _ _ Have).
    destruct Test as [Direct|Hull].
    + eapply direct_word; [exact Here|exact Lo|exact Raw|exact Width|exact Positive|exact Direct].
    + rewrite Ptr in Hull. eapply hull_word; [exact Words|exact Raw|exact Width|exact Positive|exact Hull].
  - eapply incl_tran; [|exact Have]. apply word_spans_incl.
    destruct Next as [->|(d & g & Eq & _)]; [exact (evidence_after_incl _ _)|].
    subst i. discriminate.
Qed.


Lemma supported_size n r al :
  Fuse.emitted_check (Check 0 n r al) = true -> supported_check n al.
Proof.
  cbn [Fuse.emitted_check]. rewrite !andb_true_iff, !orb_true_iff, !Z.eqb_eq, Z.ltb_lt, Z.leb_le.
  intros [[Pos Bound] Alignment]. split; [lia|tauto].
Qed.

Lemma paired_data md f p b i q q' x off need n r al a root addr cs :
  valid md = Some true -> In (IFunc f) md -> supported_function p f ->
  In b (fn_blocks f) -> In i (b_insts b) ->
  Validate.raw_access i = Some (q',x,off,need) ->
  covered_access i q 0 n r al = true ->
  Fuse.proven_access Fuse.Heap i q (at_pointer p) = Some a ->
  word_data f p addr (add_span root addr n r al cs) a.
Proof.
  intros Valid Fn Sub Block Inst Raw Cover Access.
  destruct (word_width _ _ _ _ _ _ (supported_member _ _ _ _ Sub Block Inst) Raw)
    as [Width Positive].
  unfold covered_access in Cover. rewrite Raw, Width in Cover.
  rewrite !andb_true_iff, !Z.leb_le in Cover.
  destruct Cover as [[[[[Same Low] High] _] _] Right].
  apply term_eqb_eq in Same. subst q'.
  eapply word_operand; [exact Valid|exact Fn|exact Sub|exact Block|exact Inst|exact Raw|exact Access|].
  apply direct_span, existsb_exists. exists (Span root (Origin addr 0) n r al).
  split; [now left|apply word_covers; [exact Low|exact High|exact Positive|exact Right]].
Qed.

Lemma paired_rule md f p b s q n r al i rest live tail after a root addr cs side :
  valid md = Some true -> In (IFunc f) md -> supported_function p f ->
  In b (fn_blocks f) -> In i (b_insts b) ->
  incl (word_spans root addr live) cs ->
  checked_inst_rest s (Let q A (Check 0 n r al) [Tmp p]) (i :: rest) live = Some (tail,after) ->
  Fuse.emitted_check (Check 0 n r al) = true ->
  Fuse.proven_access Fuse.Heap i q (at_pointer p) = Some a ->
  Fuse.access_offset a = 0 ->
  prior_bound root addr side n cs ->
  tail = rest /\ word_rule f p root addr cs (FFused (test_opcode side n r al) a) /\
    incl (word_spans root addr after) (add_span root addr n r al cs).
Proof.
  intros Valid Fn Sub Block Inst Have Step Size Access Zero Prior.
  cbn [checked_inst_rest negb] in Step.
  destruct (proof_use i q 0 n r al) eqn:Checked; [|discriminate].
  injection Step as <- <-. split; [reflexivity|]. split.
  - constructor; [exact (supported_size _ _ _ Size)|exact Zero| |exact Prior].
    destruct (supported_member _ _ _ _ Sub Block Inst) as [d m right align o args origin Test| | | |d k o vs Op].
    5: now destruct Op.
    { rewrite (test_consumer _ _ _ _ _ _ _ _ _ _ Test) in Access. discriminate. }
    { left. cbn [Fuse.proven_access] in Access.
      destruct (name_eqb _ _) in Access; [|discriminate]. now injection Access as <-. }
    all: right; unfold proof_use in Checked; apply andb_true_iff in Checked as [Cover _].
    all: eapply paired_data;
      [exact Valid|exact Fn|exact Sub|exact Block|exact Inst|reflexivity|exact Cover|exact Access].
  - unfold after_check. intros c Here.
    apply in_map_iff in Here as (fa & <- & Present).
    apply evidence_after_incl in Present. destruct Present as [<-|Old]; [now left|].
    right. apply Have, in_map. now apply evidence_after_incl in Old.
Qed.


(** ## The block induction

    The validator and fusion each consume either one
    instruction or a check together with its consumer.
    After each step the native claims cover every fact
    still live in the validator. *)


Lemma after_test_word root addr cs side n r al a :
  after_word root addr cs (FFused (test_opcode side n r al) a) = add_span root addr n r al cs.
Proof. now destruct side. Qed.

Lemma consumer_fact p i q a :
  supported_inst p i -> Fuse.proven_access Fuse.Heap i q (at_pointer p) = Some a ->
  check_fact i = None.
Proof.
  intros Supported Access. destruct Supported as [d n r al o args origin Test| |d k t off x Int| |d k o vs Op]; try reflexivity.
  3: exact (plain_fact _ _ _ _ _ Op).
  2: now destruct k.
  rewrite (test_consumer _ _ _ _ _ _ _ _ _ _ Test) in Access. discriminate.
Qed.

Lemma word_step md f p b pre i rest live tail after pr acc code root addr cs :
  valid md = Some true -> In (IFunc f) md -> supported_function p f ->
  In b (fn_blocks f) -> b_insts b = pre ++ i :: rest ->
  sourced f live -> local_agrees pr live -> incl (word_spans root addr live) cs ->
  incl (word_spans root addr (history_at f (b_label b) pre)) cs ->
  checked_inst_rest (fn_src md f) i rest live = Some (tail,after) ->
  Fuse.fused_insts (single_table f) (Fuse.prepared_insts (i :: rest)) pr acc = Some code ->
  exists fi pre',
    b_insts b = pre' ++ tail /\
    fused_rule f p root addr cs fi /\
    incl (word_spans root addr after) (after_word root addr cs fi) /\
    incl (word_spans root addr (history_at f (b_label b) pre')) (after_word root addr cs fi) /\
    Fuse.fused_insts (single_table f) (Fuse.prepared_insts tail)
      (after_inst (prepare_check i) fi pr) (fi :: acc) = Some code.
Proof.
  intros Valid Fn Sub Block Body Sources Agree Have History Step Run.
  assert (Part : incl (i :: rest) (b_insts b)) by (rewrite Body; apply incl_appr, incl_refl).
  pose proof (Part _ (or_introl eq_refl)) as Inst.
  pose proof (supported_member _ _ _ _ Sub Block Inst) as Supported.
  destruct (Validate.raw_access i) as [[[[q x] off] need]|] eqn:Raw.
  - destruct (emitted_operand _ _ _ _ _ _ _ _ _ _ Raw Run)
      as (v & a & Found & Access & Selected & Next).
    pose proof (reuse_displacement _ _ _ _ _ _ _ _ _ _ _ Supported Raw Access Selected) as Range.
    destruct (reuse_rule _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Valid Fn Sub Block Inst Sources Agree Have Step Raw Found Access Range) as (-> & Rule & Keep).
    exists (FReused a), (pre ++ [i]). split; [now rewrite Body, <- app_assoc|].
    split; [now apply Executable|]. split; [exact Keep|]. split.
    + rewrite history_same; [exact History|].
      destruct (word_raw _ _ _ Supported Raw) as [(d & k & t & disp & a0 & Int & ->)|(w & disp & val & a0 & Int & ->)];
        [now destruct k|reflexivity].
    + destruct (Amd64ProofPrefix.raw_shape _ _ _ _ _ [] Raw) as [_ [Same _]].
      now rewrite Same.
  - rewrite (word_cons _ _ _ Supported) in Run.
    destruct Supported as [q n r al o args origin Test|q| | |d k op vs Op]; try discriminate Raw.
    2: discriminate Step.
    2: { rewrite (plain_checked _ _ _ _ _ _ _ _ Op) in Step. injection Step as <- <-.
         rewrite fused_cons, (plain_step _ _ _ _ _ _ _ _ Op) in Run.
         set (i := Let d k op vs).
         exists (FPlain i), (pre ++ [i]). split; [now rewrite Body, <- app_assoc|].
         split; [exact (plain_rule _ _ _ _ _ _ _ _ _ _ _ Valid Fn Block Inst Op)|].
         split.
         - apply incl_tran with (m := word_spans root addr live); [|exact Have].
           apply word_spans_incl. exact (evidence_after_incl _ _).
         - split; [|exact Run].
           rewrite history_same; [exact History|exact (plain_fact _ _ _ _ _ Op)]. }
    pose proof (history_for _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Valid Fn Sub Block Body Test Step History) as Prior.
    pose proof (validated_test _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (validated_inst _ _ _ _ Valid Fn Block Inst) Test Step) as Checked.
    destruct rest as [|j rest]; [discriminate Checked|].
    pose proof (Part j (or_intror (or_introl eq_refl))) as Seen.
    pose proof (supported_member _ _ _ _ Sub Block Seen) as Consumer.
    rewrite (word_cons _ _ _ Consumer), fused_cons, (fused_test _ _ _ _ _ _ _ _ _ _ _ Test) in Run.
    unfold test_result in Run.
    destruct (Fuse.proven_access _ _ _ _) as [a|] eqn:Access; [|discriminate].
    destruct (Fuse.emitted_check _ && _) eqn:Encode; [|discriminate].
    apply andb_true_iff in Encode as [Size Zero]. apply Z.eqb_eq in Zero.
    destruct (paired_rule _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Valid Fn Sub Block Seen Have Checked Size Access Zero Prior) as (-> & Rule & Keep).
    exists (FFused (test_opcode (test_bound origin) n r al) a), (pre ++ [Let q A o args;j]).
    split; [now rewrite Body, <- app_assoc|]. split; [now apply Executable|].
    rewrite after_test_word. split; [exact Keep|]. split; [|exact Run].
    rewrite (history_next _ _ _ _ _ _ (test_fact _ _ _ _ _ _ _ Test)
      (consumer_fact _ _ _ _ Consumer Access)).
    unfold word_spans. rewrite map_app. apply incl_app.
    + intros claim Here. right. now apply History.
    + intros claim [<-|[]]. now left.
Qed.


Lemma fused_suffix md f p b pre code root addr fuel ins live out pr acc cs :
  valid md = Some true -> In (IFunc f) md -> supported_function p f ->
  In b (fn_blocks f) -> b_insts b = pre ++ ins ->
  sourced f live -> local_agrees pr live -> incl (word_spans root addr live) cs ->
  incl (word_spans root addr (history_at f (b_label b) pre)) cs ->
  checked_insts (fn_src md f) fuel ins live = Some out ->
  Fuse.fused_insts (single_table f) (Fuse.prepared_insts ins) pr acc = Some code ->
  exists rest, code = rev acc ++ rest /\
    word_rules f p root addr cs rest (word_spans root addr (out ++ history_at f (b_label b) (b_insts b))).
Proof.
  intros Valid Fn Sub Block. revert pre ins live pr acc cs.
  induction fuel as [|fuel IH]; intros pre [|i ins] live pr acc cs Body Sources Agree Have History Pass Run.
  all: try solve [discriminate Pass].
  all: try solve [
    injection Pass as <-; injection Run as <-; exists [];
    split; [unfold rev'; rewrite <- rev_alt, app_nil_r; reflexivity|];
    rewrite app_nil_r in Body; subst pre; unfold word_spans; rewrite map_app;
    apply incl_app; [exact Have|exact History]].
  cbn [checked_insts] in Pass.
  destruct (checked_inst_rest _ _ _ _) as [[tail after]|] eqn:Step; [|discriminate].
  destruct (word_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Valid Fn Sub Block Body
    Sources Agree Have History Step Run) as (fi & pre' & Later & Rule & Keep & Past & Next).
  assert (Member : In i (b_insts b)) by (rewrite Body; apply in_or_app; right; now left).
  pose proof (source_step _ _ _ _ _ _ _ _ Block Member Sources Step) as Fresh.
  destruct (IH _ _ _ _ _ _ Later Fresh (local_agrees_step _ _ _ _ _ _ _ fi Agree Step)
    Keep Past Pass Next) as (rest & Done & Rules).
  exists (fi :: rest). split; [|exact (conj Rule Rules)].
  rewrite Done. cbn [rev]. now rewrite <- app_assoc.
Qed.

(** The validator forgets its live permissions on a
    poll edge. The native poll contract preserves
    the earlier bounds used by partial checks. We
    carry those bounds separately from live permissions. *)
Definition native_facts md f :=
  let facts := entries md f in
  let prior := inherited f in
  fun l => facts_at facts l ++ prior l.

Definition passes_claims (table : name -> list fact) b out :=
  forall t, In t (jump_targets (b_jump b)) -> incl (table (edge_label t)) out.

Theorem fused_word_rules md f p b code root addr :
  valid md = Some true -> In (IFunc f) md -> supported_function p f -> In b (fn_blocks f) ->
  Fuse.fused_insts (single_table f) (Fuse.prepared_insts (b_insts b))
    Fuse.proofs_empty [] = Some code ->
  let table := native_facts md f in
  exists out, passes_claims table b out /\
    word_rules f p root addr (word_spans root addr (table (b_label b)))
      code (word_spans root addr out).
Proof.
  intros Valid Fn Sub Block Run table.
  pose proof (proj2 (validated_entries _ _ _ Valid Fn Sub)) as Blocks.
  apply Forall_forall with (x := b) in Blocks; [|exact Block].
  destruct Blocks as (Sources & out & [fuel Pass] & Edges).
  exists (out ++ history_at f (b_label b) (b_insts b)). split.
  - intros t Target. apply incl_app.
    + specialize (Edges t Target). apply incl_appl.
      destruct (is_poll t); [|exact Edges].
      intros fa Here. exact (False_ind _ (Edges fa Here)).
    + apply incl_appr. exact (inherited_edge _ _ _ _ Valid Fn Block Target).
  - assert (Agree : local_agrees Fuse.proofs_empty (facts_at (entries md f) (b_label b))).
    { intros fa v _ Hit. cbn [Fuse.proofs_empty Fuse.by_q] in Hit.
      now rewrite nm_find_empty in Hit. }
    assert (Have : incl (word_spans root addr (facts_at (entries md f) (b_label b)))
                        (word_spans root addr (table (b_label b)))).
    { apply word_spans_incl, incl_appl, incl_refl. }
    assert (History : incl (word_spans root addr (history_at f (b_label b) []))
                           (word_spans root addr (table (b_label b)))).
    { rewrite history_start. apply word_spans_incl, incl_appr, incl_refl. }
    destruct (fused_suffix _ _ _ _ [] _ root addr _ (b_insts b) _ _ _ _ _ Valid Fn Sub Block
      eq_refl Sources Agree Have History Pass Run) as (rest & Eq & Rules).
    cbn [rev app] in Eq. now subst code.
Qed.
