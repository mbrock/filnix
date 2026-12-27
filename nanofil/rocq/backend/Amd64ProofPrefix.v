(** The [[validator]] and fusion both consume a check and its
    first access together. Fusion also discards source locations
    and prepares full checks. We follow the two traversals
    through any prefix of a block to relate the proof tables at
    the next access. *)

From Stdlib Require Import ZArith List Bool.
From Nanofil Require Import Term Maps Syntax Cfg Values Memory Semantics Validate
  Evidence Walk Sites Single Invariant.
From Backend Require Import Plan Amd64ProofSources Amd64ProofMaps Amd64ReusedEvidence.
From Backend Require Fuse.
From Backend Require Import Amd64FullCheck.
Import ListNotations.

(** ## How many instructions a step consumes

    A source location disappears before fusion. The second
    instruction of an accepted pair must be an access, a touch
    or a call, so preparation cannot discard it. *)

Definition location i :=
  match i with Loc _ _ => true | _ => false end.

Lemma prepared_cons i rest :
  Fuse.prepared_insts (i :: rest) =
    if location i then Fuse.prepared_insts rest
    else prepare_check i :: Fuse.prepared_insts rest.
Proof.
  destruct i; reflexivity.
Qed.

Definition remaining (take : bool) (rest : list inst) :=
  if take then tl rest else rest.

Local Lemma validation_suffix s i rest live rest' live' :
  checked_inst_rest s i rest live = Some (rest',live') ->
  remaining (pass_special i) (Fuse.prepared_insts rest) = Fuse.prepared_insts rest'.
Proof.
  intro Valid. destruct (pass_special i) eqn:Special.
  2: { rewrite checked_inst_rest_generic in Valid by exact Special.
       now destruct (generic_rest_shape _ _ _ _ _ _ Valid) as [-> _]. }
  cut (exists a, rest = a :: rest' /\ location a = false).
  { intros [a [-> Kept]]. rewrite prepared_cons, Kept. reflexivity. }
  destruct (check_fact i) as [fa|] eqn:Fact.
  - destruct (access_fact_some _ _ Fact) as [fb Access].
    destruct (checked_inst_rest_check _ _ _ _ _ _ _ _ Fact Access Valid)
      as [a [-> [Use _]]].
    exists a. split; [reflexivity|]. destruct a; try reflexivity; discriminate Use.
  - destruct (pass_special_cases _ Special Fact) as [Local|Function].
    + destruct i as [q k o args| | | | | | | | | | ]; try discriminate Local.
      destruct k; try discriminate Local. destruct o; try discriminate Local.
      destruct args; try discriminate Local.
      destruct (checked_inst_rest_local_cov _ _ _ _ _ _ _ _ _ _ _ Valid)
        as [a [-> [Use _]]].
      exists a. split; [reflexivity|]. destruct a; try reflexivity; discriminate Use.
    + destruct i as [q k o args| | | | | | | | | | ]; try discriminate Function.
      destruct k; try discriminate Function. destruct o; try discriminate Function.
      destruct (checked_inst_rest_function_rest _ _ _ _ _ _ _ Valid) as [_ [r [xs ->]]].
      eexists. split; reflexivity.
Qed.

(** The function check has a separate case. Its argument list
    must have the right shape for fusion. Otherwise the compiler
    leaves the raw call on its own and fails at the next step. *)
Local Lemma fused_width i rest fi take :
  Fuse.fused_inst i rest = Some (fi,take) ->
  take = pass_special i \/ (take = false /\ is_check_function i = true).
Proof.
  intro Run.
  assert (Plain : forall j, Fuse.fused_inst j rest = Some (fi,take) ->
    Fuse.fused_inst j rest = (if Fuse.not_emitted j then None else Some (FPlain j,false)) ->
    take = false).
  { intros j Result Case. rewrite Case in Result. destruct (Fuse.not_emitted j); congruence. }
  destruct i as [q k o args| | | | | | | | | | ];
    try (left; change (take = false); exact (Plain _ Run eq_refl)).
  destruct k; try (left; change (take = false); exact (Plain _ Run eq_refl)).
  - destruct o; try discriminate Run.
    all: destruct args as [|a1 [|a2 [|a3 tail]]]; try discriminate Run.
    all: try (destruct a1; try discriminate Run).
    all: destruct rest as [|h t]; [discriminate Run|].
    all: cbn [Fuse.fused_inst] in Run;
      destruct (Fuse.proven_access _ _ _ _) as [ac|] eqn:Found; [|discriminate Run].
    all: match type of Run with
         | context [if ?c then _ else _] => destruct c; [|discriminate Run]
         end.
    all: injection Run as _ <-; left; reflexivity.
  - destruct o; try (left; change (take = false); exact (Plain _ Run eq_refl)).
    destruct args as [|x [|y tail]]; try (right; split; [exact (Plain _ Run eq_refl)|reflexivity]).
    destruct rest as [|[] rest]; try discriminate Run.
    destruct callee; try discriminate Run.
    cbn [Fuse.fused_inst] in Run. destruct (name_eqb _ _) eqn:Eq; try discriminate Run.
    injection Run as _ <-. left. reflexivity.
Qed.

Local Lemma step_width single pr i rest fi take :
  Fuse.fused_step single pr (prepare_check i) rest = Some (fi,take) ->
  take = pass_special i \/ (take = false /\ is_check_function i = true).
Proof.
  assert (Regular : forall q off, Fuse.reusable (prepare_check i) = Some (q,off) ->
      pass_special i = false).
  { intros q off Reuse. unfold prepare_check in Reuse.
    destruct (prepared_cases i) as [Same|(d & lo & hi & r & al & args & Full & _)].
    - rewrite Same in Reuse.
      destruct i as [d k o args| | | | | | | | | | ]; try reflexivity.
      destruct o; try (destruct k; discriminate Reuse); destruct k; reflexivity.
    - rewrite Full in Reuse. discriminate. }
  assert (Plain : Fuse.fused_inst (prepare_check i) rest = Some (fi,take) ->
      take = pass_special i \/ (take = false /\ is_check_function i = true)).
  { intro Run. apply fused_width in Run. unfold prepare_check in Run.
    destruct (prepared_cases i) as [Same|(d & lo & hi & r & al & args & Full & Kind)].
    - now rewrite Same in Run.
    - rewrite Full in Run. destruct Kind; exact Run. }
  unfold Fuse.fused_step.
  destruct (Fuse.reusable (prepare_check i)) as [[q off]|] eqn:Reuse; [|exact Plain].
  rewrite (Regular q off eq_refl).
  destruct (nm_find q (Fuse.by_q pr)) as [p|]; [|destruct (nm_find q single) as [p|]].
  3: now rewrite (Regular q off eq_refl) in Plain.
  all: destruct ((_ <=? _)%Z && (_ <=? _)%Z); [|discriminate].
  all: destruct (Fuse.proven_access _ _ _ _); [|discriminate].
  all: intro H; injection H as _ <-; left; reflexivity.
Qed.

Lemma fused_cons single i rest pr acc :
  Fuse.fused_insts single (i :: rest) pr acc =
    match Fuse.fused_step single (before_inst i pr) i rest with
    | Some (fi,take) => Fuse.fused_insts single (remaining take rest)
                         (after_inst i fi pr) (fi :: acc)
    | None => None
    end.
Proof.
  cbn [Fuse.fused_insts]. unfold after_inst, before_inst.
  destruct (Fuse.fused_step _ _ _ _) as [[fi []]|]; try reflexivity.
  destruct rest; reflexivity.
Qed.

Local Lemma fusion_suffix s i rest live rest' live' single pr fi take pr' acc' out :
  checked_inst_rest s i rest live = Some (rest',live') ->
  Fuse.fused_step single pr (prepare_check i) (Fuse.prepared_insts rest) = Some (fi,take) ->
  Fuse.fused_insts single (remaining take (Fuse.prepared_insts rest)) pr' acc' = Some out ->
  remaining take (Fuse.prepared_insts rest) = Fuse.prepared_insts rest'.
Proof.
  intros Valid Step Run. destruct (step_width _ _ _ _ _ _ Step) as [->|[-> Function]].
  - exact (validation_suffix _ _ _ _ _ _ Valid).
  - destruct i as [q k o args| | | | | | | | | | ]; try discriminate Function.
    destruct k; try discriminate Function. destruct o; try discriminate Function.
    destruct (checked_inst_rest_function_rest _ _ _ _ _ _ _ Valid) as [_ [r [xs ->]]].
    discriminate Run.
Qed.

(** ## Reaching a later access

    Each traversal keeps a different accumulator. The evidence
    pass carries live facts and fusion carries proof tables and
    a reversed list of instructions. A successful fusion of the
    block lets us recover both accumulators at each step of the
    validator. *)

Inductive validation_prefix s ins entry : list inst -> list fact -> Prop :=
| ValidationStart : validation_prefix s ins entry ins entry
| ValidationNext i rest live rest' live' :
    validation_prefix s ins entry (i :: rest) live ->
    checked_inst_rest s i rest live = Some (rest',live') ->
    validation_prefix s ins entry rest' live'.

Inductive fusion_prefix single ins : list inst -> Fuse.proofs -> list finst -> Prop :=
| FusionStart : fusion_prefix single ins ins Fuse.proofs_empty []
| FusionNext i rest pr acc fi take :
    fusion_prefix single ins (i :: rest) pr acc ->
    Fuse.fused_step single (before_inst i pr) i rest = Some (fi,take) ->
    fusion_prefix single ins (remaining take rest) (after_inst i fi pr) (fi :: acc).

Theorem matching_prefix s f b entry tail live code :
  let single := single_table f in
  let ins := b_insts b in
  In b (fn_blocks f) -> sourced f entry ->
  Fuse.fused_insts single (Fuse.prepared_insts ins) Fuse.proofs_empty [] = Some code ->
  validation_prefix s ins entry tail live ->
  incl tail ins /\ sourced f live /\
  exists pr acc,
    fusion_prefix single (Fuse.prepared_insts ins) (Fuse.prepared_insts tail) pr acc /\
    Fuse.fused_insts single (Fuse.prepared_insts tail) pr acc = Some code /\
    local_agrees pr live.
Proof.
  intros single ins Block Sources Run Prefix. induction Prefix.
  - split; [apply incl_refl|]. split; [exact Sources|]. exists Fuse.proofs_empty, [].
    split; [constructor|]. split; [exact Run|].
    intros fa p _ Found. cbn [Fuse.proofs_empty Fuse.by_q] in Found.
    now rewrite nm_find_empty in Found.
  - destruct IHPrefix as [Sub [Old [pr [acc [Reach [Emit Agree]]]]]].
    split.
    + intros x X. apply Sub. right.
      destruct (proj1 (pass_live_after _ _ _ _ _ _ H)) as [<-|[a ->]]; [exact X|now right].
    + split; [exact (source_step _ _ b _ _ _ _ _ Block (Sub _ (or_introl eq_refl)) Old H)|].
      rewrite prepared_cons in Reach, Emit.
      destruct (location i) eqn:Loc.
      * destruct i; try discriminate Loc.
        pose proof (validation_suffix _ _ _ _ _ _ H) as Suffix.
        cbn [remaining pass_special check_fact] in Suffix.
        exists pr, acc. rewrite <- Suffix. split; [exact Reach|]. split; [exact Emit|].
        intros fa p Member Found.
        destruct (proj2 (pass_live_after _ _ _ _ _ _ H) _ Member) as [Earlier|Never].
        -- exact (Agree fa p Earlier Found).
        -- discriminate.
      * rewrite fused_cons in Emit.
        destruct (Fuse.fused_step _ _ _ _) as [[fi take]|] eqn:Step; [|discriminate].
        pose proof (fusion_suffix _ _ _ _ _ _ _ _ _ _ _ _ _ H Step Emit) as Suffix.
        exists (after_inst (prepare_check i) fi pr), (fi :: acc). rewrite <- Suffix.
        split; [exact (FusionNext _ _ _ _ _ _ _ _ Reach Step)|].
        split; [exact Emit|]. exact (local_agrees_step _ _ _ _ _ _ _ _ Agree H).
Qed.

(** ## The pointer selected by fusion

    The backend cannot emit a raw access on its own. If the
    remaining code compiles, the first instruction must reuse
    a proof. Its chosen pointer must agree with the live fact
    even when the destination invalidates a local lookup. *)

Local Lemma raw_shape i q x off need rest :
  raw_access i = Some (q,x,off,need) ->
  location i = false /\ prepare_check i = i /\ Fuse.fused_inst i rest = None /\
  (Fuse.reusable i = None \/ Fuse.reusable i = Some (q,off)).
Proof.
  destruct i as [d k o args| |w delta v a|delta v a es| | | | | | | ]; try discriminate.
  - destruct o; try discriminate. all: destruct args as [|[p| |] tail]; try discriminate.
    all: try (destruct tail; try discriminate).
    all: intro Raw; injection Raw as <- <- <- <-; destruct k.
    all: split; [reflexivity|split; [reflexivity|split; [reflexivity|]]].
    all: try (left; reflexivity); try (right; reflexivity).
    all: cbn [Fuse.reusable]; destruct (effects_eqb _ _); auto.
  - destruct a; try discriminate. intro Raw. injection Raw as <- <- <- <-.
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|now right].
  - destruct a; try discriminate. intros _. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|now left].
Qed.

Lemma emitted_operand single pr acc i rest code q x off need :
  let before := before_inst i pr in
  let tail := Fuse.prepared_insts rest in
  raw_access i = Some (q,x,off,need) ->
  Fuse.fused_insts single (Fuse.prepared_insts (i :: rest)) pr acc = Some code ->
  exists p ac,
    proof_operand single before q = Some p /\
    Fuse.proven_access Fuse.Heap i q (AtValue p) = Some ac /\
    Fuse.fused_step single before i tail = Some (FReused ac,false) /\
    Fuse.fused_insts single tail (after_inst i (FReused ac) pr) (FReused ac :: acc) = Some code.
Proof.
  intros before tail Raw Run.
  destruct (raw_shape _ _ _ _ _ tail Raw) as [Kept [Same [Plain Reuse]]].
  rewrite prepared_cons, Kept, Same, fused_cons in Run. fold before tail in Run.
  destruct (Fuse.fused_step single before i tail) as [[fi take]|] eqn:Step; [|discriminate].
  pose proof Step as Selected. unfold Fuse.fused_step in Step. rewrite Plain in Step.
  destruct Reuse as [No|Yes]; [rewrite No in Step; discriminate|rewrite Yes in Step].
  unfold proof_operand. destruct (nm_find q (Fuse.by_q before)) as [p|];
    [|destruct (nm_find q single) as [p|]; [|discriminate]].
  all: destruct ((_ <=? _)%Z && (_ <=? _)%Z) eqn:Range; [|discriminate].
  all: destruct (Fuse.proven_access _ _ _ _) as [ac|] eqn:Access; [|discriminate].
  all: injection Step as <- <-; exists p, ac; repeat split; assumption.
Qed.

(** The prefix comes from the evidence pass on the original
    block. The recovered fusion prefix reaches the access in
    the prepared block, and resuming it after the reused access
    gives the same compiled code. *)
Theorem compiled_reuse ge md fr m b k entry i rest live rest' live' code q x off need :
  let f := fr_fn fr in
  let single := single_table f in
  let ins := b_insts b in
  let tail := Fuse.prepared_insts rest in
  checked_module md -> In (IFunc f) md -> In b (fn_blocks f) ->
  is_reachable (fn_doms f) (b_label b) = true ->
  scope_plain ge fr m -> point_site f (fr_at fr) = Some (b_label b,k) ->
  facts_hold ge m (fr_env fr) live -> facts_dominate f (b_label b) k live ->
  sourced f entry ->
  validation_prefix (fn_src md f) ins entry (i :: rest) live ->
  raw_access i = Some (q,x,off,need) ->
  checked_inst_rest (fn_src md f) i rest live = Some (rest',live') ->
  Fuse.fused_insts single (Fuse.prepared_insts ins) Fuse.proofs_empty [] = Some code ->
  exists pr acc p ac pp,
    fusion_prefix single (Fuse.prepared_insts ins) (i :: tail) pr acc /\
    Fuse.proven_access Fuse.Heap i q (AtValue p) = Some ac /\
    Fuse.fused_step single (before_inst i pr) i tail = Some (FReused ac,false) /\
    Fuse.fused_insts single tail (after_inst i (FReused ac) pr) (FReused ac :: acc) = Some code /\
    lookup q (fr_env fr) = Some (WPtr pp) /\ value_x ge (fr_env fr) P p = Some (WPtr pp) /\
    reuse_evidence m pp i q /\
    exists fa, fact_of q live = Some fa /\ f_p fa = p.
Proof.
  intros f single ins tail Md Fn Block Reach Scope Site Live Dom Entry Prefix Raw Valid Run.
  destruct (matching_prefix _ _ _ _ _ _ _ Block Entry Run Prefix)
    as [_ [Sources [pr [acc [Here [Emit Agree]]]]]].
  destruct (emitted_operand _ _ _ _ _ _ _ _ _ _ Raw Emit)
    as [p [ac [Found [Access [Step Rest]]]]].
  destruct (validated_operand ge md fr m (b_label b) k i rest live rest' live' pr q p x off need
    Md Fn Reach Scope Site Live Dom Raw Valid Sources Agree Found) as [pp Evidence].
  destruct (raw_shape _ _ _ _ _ tail Raw) as [Kept [Same _]].
  rewrite prepared_cons, Kept, Same in Here.
  exists pr, acc, p, ac, pp. exact (conj Here (conj Access (conj Step (conj Rest Evidence)))).
Qed.
