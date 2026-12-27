(** A check and its raw access become one instruction of the
    plan. The allocator can also fold a preceding pointer
    calculation into that instruction. We identify both forms
    in the selected block. The second form carries the exact
    calculation from the preceding instruction and the computed
    number of reads that made the fold possible. *)

From Stdlib Require Import List ZArith Bool.
From Nanofil Require Import Term Maps Syntax Walk Dominance.
From Nanofil Require Validate.
From Backend Require Import Plan Layout Abi Regs EmitInst Amd64Lowering Amd64Layout Amd64Access Amd64Checks Amd64ReusedCheck
  Amd64Survives Amd64FlightPair Amd64CheckedPlan Amd64ProofMaps.
From Backend Require Fuse.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The two forms

    A plain instruction preserves the original check and access.
    A combined instruction must use a full check, read the
    result of the calculation once and make no helper calls. *)

Inductive access_choice (reads : nmap Z) (body : list pinst) (test : op) (ac : access)
    : einst -> Prop :=
| SeparateAccess i :
    access_choice reads body test ac (EPlain i (PInst (FFused test ac)))
| CombinedAccess i d o args lower n rights al before after :
    body = before ++ PInst (FPlain (Flight d o args lower)) ::
                     PInst (FFused test ac) :: after ->
    test = Check 0 n rights al ->
    access_place ac = AtValue (Tmp d) ->
    access_call ac = RCallNone ->
    single_flight_use reads d ->
    access_choice reads body test ac
      (EFlightFused i (i+1) d o args lower (mkKind n (rights_write rights) al) ac).

Local Lemma combined reads body before first test ac rest i ei :
  body = before ++ first :: PInst (FFused test ac) :: rest ->
  try_fuse_flight reads i first (i+1) (PInst (FFused test ac)) = Some ei ->
  access_choice reads body test ac ei.
Proof.
  intros Body. unfold try_fuse_flight.
  destruct first as [[ins| | |]|]; try discriminate.
  destruct ins; try discriminate. destruct test; try discriminate.
  match goal with
  | |- (match ?z with 0 => _ | _ => _ end) = _ -> _ => destruct z; try discriminate
  end.
  destruct (_ && _) eqn:OK; [|discriminate].
  repeat rewrite andb_true_iff in OK. destruct OK as [[[Same Call] Once] Plain].
  destruct (access_place ac) as [[p| |]|] eqn:Place; try discriminate.
  apply name_eqb_true in Same. subst p.
  apply negb_true_iff in Plain. apply Z.eqb_eq in Once.
  intro Found. injection Found as <-.
  eapply CombinedAccess; [exact Body|reflexivity|exact Place| |now split].
  destruct (access_call ac); discriminate || reflexivity.
Qed.

Local Definition picked reads body test ac es :=
  exists ei, access_choice reads body test ac ei /\ In ei es.

Local Lemma picked_cons reads body test ac ei es :
  picked reads body test ac es -> picked reads body test ac (ei :: es).
Proof.
  intros [old [Choice At]]. exists old. split; [exact Choice|now right].
Qed.

Local Lemma built_choice reads body test ac ps idx acc before :
  body = before ++ ps ->
  In (PInst (FFused test ac)) ps \/ picked reads body test ac acc ->
  picked reads body test ac (build_einsts_rev reads idx ps acc).
Proof.
  revert ps idx acc before. fix IH 1.
  intros [|first tail] idx acc before Whole Seen.
  - destruct Seen; [contradiction|assumption].
  - destruct tail as [|second rest] eqn:Tail.
    + destruct Seen as [[->|[]]|Prev].
      * exists (EPlain idx (PInst (FFused test ac))). split; [constructor|now left].
      * now apply picked_cons.
    + cbn [build_einsts_rev].
      destruct (try_fuse_flight _ _ _ _ _) as [ei|] eqn:Fused.
      * apply (IH rest _ _ (before ++ [first;second])).
        { now rewrite <- app_assoc. }
        destruct Seen as [[->|[->|Later]]|Prev]; [discriminate| |now left|].
        -- right. exists ei. split; [eapply combined; eassumption|now left].
        -- right. now apply picked_cons.
      * pose proof (IH tail (idx+1) (EPlain idx first :: acc) (before ++ [first])) as Next.
        rewrite Tail, <- app_assoc in Next. apply Next; [exact Whole|].
        destruct Seen as [[->|Later]|Prev]; [|now left|right; now apply picked_cons].
        right. exists (EPlain idx (PInst (FFused test ac))). split; [constructor|now left].
Qed.

(** The block terminator can absorb a comparison and the
    calculation that feeds it. Neither instruction can be one
    of the two kinds of checked access. *)
Local Lemma past_let reads body test ac ei idx d k o args rest :
  access_choice reads body test ac ei ->
  In ei (EPlain idx (PInst (FPlain (Let d k o args))) :: rest) -> In ei rest.
Proof. intros Choice [Eq|At]; [destruct Choice; discriminate|exact At]. Qed.

Theorem selected_choice reads b test ac :
  In (PInst (FFused test ac)) (pb_insts b) ->
  let eb := build_eblock reads b in
  eb_label eb = pb_label b /\
  exists ei, access_choice reads (pb_insts b) test ac ei /\ In ei (eb_insts eb).
Proof.
  intro At.
  destruct (built_choice reads (pb_insts b) test ac (pb_insts b) 0 [] []
              eq_refl (or_introl At)) as [ei [Choice Seen]].
  cbn zeta. unfold build_eblock.
  remember (build_einsts_rev reads 0 (pb_insts b) []) as eis.
  repeat match goal with
  | |- eb_label (match ?x with _ => _ end) = _ /\ _ => destruct x
  end.
  all: split; [reflexivity|]; exists ei; split; [exact Choice|];
       cbn [eb_insts]; unfold rev'; rewrite <- rev_alt, <- in_rev.
  all: first [exact Seen | exact (past_let _ _ _ _ _ _ _ _ _ _ _ Choice Seen) |
      eapply past_let; [exact Choice|eapply past_let; [exact Choice|exact Seen]]].
Qed.

(** ## Selection at a source position

    We start at the check in a validated block. The validator
    establishes coverage of the following access. Successful
    lowering determines the size and alignment of the emitted
    check, and the block selector determines its final form. *)

Definition plan_reads pl := plan_read_counts_acc (pl_blocks pl) nm_empty.

Theorem compiled_choice sy md f pl b k raw rest p q earlier side n rights al ac x need :
  let test := aligned_test p q earlier side n rights al in
  checked_module md -> In (IFunc f) md -> In b (fn_blocks f) ->
  skipn k (b_insts b) = test :: raw :: rest ->
  Validate.raw_access raw = Some (q,x,0,need) ->
  Fuse.proven_access Fuse.Heap raw q (AtValue (Tmp p)) = Some ac ->
  Fuse.access_offset ac = 0 ->
  lower_function sy f = Some pl ->
  locals_sized pl /\ supported_check n al /\ covers_operand x need n rights al /\
  exists pb ei,
    let eb := build_eblock (plan_reads pl) pb in
    In pb (pl_blocks pl) /\ pb_label pb = b_label b /\
    In (PInst (FFused (aligned_check side n rights al) ac)) (pb_insts pb) /\
    In eb (allocated_blocks pl) /\ eb_label eb = b_label b /\ In ei (eb_insts eb) /\
    access_choice (plan_reads pl) (pb_insts pb) (aligned_check side n rights al) ac ei.
Proof.
  intros test Md Fn Block At Raw Access Zero Lower.
  destruct (checked_plan sy md f pl b k test raw rest p q earlier side n rights al ac
    Md Fn Block At ltac:(destruct side; reflexivity) ltac:(destruct side; reflexivity)
    Access Zero Lower) as [Size [[live [out Valid]] [pb [InPlan [Label Inst]]]]].
  destruct (accepted_span _ p q earlier side n rights al raw rest live out x need
    Valid Raw Size) as [Span Cover].
  destruct (selected_choice (plan_reads pl) _ _ _ Inst)
    as [Same [ei [Choice Seen]]].
  split; [exact (validated_locals _ _ _ _ (proj1 Md) Fn Lower)|].
  split; [exact Span|]. split; [exact Cover|].
  exists pb, ei. cbn zeta.
  exact (conj InPlan (conj Label (conj Inst (conj (selected_block_in _ _ InPlan)
    (conj (eq_trans Same Label) (conj Seen Choice)))))).
Qed.

(** A half check, a helper call or a second use of the address
    excludes the combined form. We can then recover the selected
    index without an assumption about the allocated block. *)
Definition requires_separate reads p (side : option bound) ac :=
  side <> None \/ access_call ac <> RCallNone \/ ~ single_flight_use reads p.

Lemma separate_choice reads body p side n rights al ac ei :
  access_place ac = AtValue (Tmp p) ->
  requires_separate reads p side ac ->
  access_choice reads body (aligned_check side n rights al) ac ei ->
  exists i, ei = EPlain i (PInst (FFused (aligned_check side n rights al) ac)).
Proof.
  intros Place Required Choice.
  destruct Choice as [i|i d o args lower n' r' al' before after Pair Full Ptr Call Once].
  - now exists i.
  - destruct side; [discriminate|]. rewrite Place in Ptr. injection Ptr as <-.
    destruct Required as [Half|[Calls|Many]]; contradiction.
Qed.

Corollary compiled_separate sy md f pl b k raw rest p q earlier side n rights al ac x need :
  let test := aligned_test p q earlier side n rights al in
  let pi := PInst (FFused (aligned_check side n rights al) ac) in
  checked_module md -> In (IFunc f) md -> In b (fn_blocks f) ->
  skipn k (b_insts b) = test :: raw :: rest ->
  Validate.raw_access raw = Some (q,x,0,need) ->
  Fuse.proven_access Fuse.Heap raw q (AtValue (Tmp p)) = Some ac ->
  Fuse.access_offset ac = 0 -> access_place ac = AtValue (Tmp p) ->
  requires_separate (plan_reads pl) p side ac ->
  lower_function sy f = Some pl ->
  locals_sized pl /\ supported_check n al /\ covers_operand x need n rights al /\
  exists pb i,
    let eb := build_eblock (plan_reads pl) pb in
    In pb (pl_blocks pl) /\ In pi (pb_insts pb) /\
    In eb (allocated_blocks pl) /\ eb_label eb = b_label b /\
    In (EPlain i pi) (eb_insts eb).
Proof.
  intros test pi Md Fn Block At Raw Access Zero Place Keep Lower.
  destruct (compiled_choice sy md f pl b k raw rest p q earlier side n rights al ac x need
    Md Fn Block At Raw Access Zero Lower) as [Size [Span [Cover
      [pb [ei [InPlan [_ [Inst [Selected [Label [Seen Choice]]]]]]]]]]].
  destruct (separate_choice _ _ _ _ _ _ _ _ _ Place Keep Choice) as [i ->].
  split; [exact Size|]. split; [exact Span|]. split; [exact Cover|].
  exists pb, i. exact (conj InPlan (conj Inst (conj Selected (conj Label Seen)))).
Qed.
