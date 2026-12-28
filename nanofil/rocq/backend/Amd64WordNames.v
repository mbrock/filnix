(** A check can supply a use in a different block.
    Fusion records its pointer in a function-wide
    table when the proof and the pointer each have
    one definition. We relate the counts in that
    table to the source IR and prove that the pointer
    always meets its side of the condition. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg Values Memory Semantics Validate
  Evidence Walk Sites Single Invariant.
From Nanofil Require Dominance.
From Backend Require Import Plan Abi Regs RegsProof Amd64ProofSources Amd64ProofPrefix
  Amd64Lowering Amd64AllocatedClasses Amd64EmitAllocation Amd64EmitLiveness Amd64WordSubset
  Amd64Machine Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditAccess
  Amd64AuditWriteAccess Amd64NativeReusePolicy Amd64ReusedEvidence Amd64ProofMaps Amd64Checks
  Layout EmitInst Emit Amd64Survives Amd64AllocatedCollision Amd64WordEvidence Amd64EmitKinds
  Amd64WordSelection Amd64EmitEdges Amd64EmitScope Amd64EmitReads Amd64EmitSupply Amd64WordReads.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition defined_once f n :=
  (List.length (filter (name_eqb n) (map fst (temp_defs f))) <= 1)%nat.

Definition tally (m : nmap bool) n :=
  match nm_find n m with None => 0%nat | Some false => 1%nat | Some true => 2%nat end.

Lemma counted_limit xs n m :
  Fuse.multiple (fold_left (fun m x => nm_add x (nm_mem x m) m) xs m) n = false <->
  (List.length (filter (name_eqb n) xs) + tally m n <= 1)%nat.
Proof.
  revert m. induction xs as [|x xs IH]; intro m.
  - cbn [fold_left filter List.length]. unfold tally, Fuse.multiple.
    destruct (nm_find n m) as [[]|]; split; intro H; try reflexivity; try discriminate; lia.
  - cbn [fold_left filter]. rewrite IH. unfold tally. rewrite nm_find_add.
    destruct (name_eqb n x) eqn:Same; [|reflexivity].
    apply term_eqb_eq in Same. subst x. unfold nm_mem.
    destruct (nm_find n m) as [[]|]; cbn [List.length]; lia.
Qed.

Lemma source_names f :
  Fuse.defined_names (fn_params f) (fn_blocks f) = map fst (temp_defs f).
Proof.
  unfold Fuse.defined_names, temp_defs. rewrite map_app, map_map. f_equal.
  induction (fn_blocks f) as [|b bs IH]; [reflexivity|].
  cbn [flat_map]. rewrite map_app, <- IH, map_app. f_equal. f_equal.
  - rewrite map_map. apply map_ext. intros []; reflexivity.
  - induction (b_insts b) as [|i rest More]; [reflexivity|].
    cbn [flat_map]. now rewrite map_app, More.
Qed.

Lemma source_counts f q :
  Fuse.multiple (Fuse.counted (Fuse.defined_names (fn_params f) (fn_blocks f))) q = false
  <-> defined_once f q.
Proof.
  unfold Fuse.counted, defined_once. rewrite source_names, counted_limit.
  unfold tally. now rewrite nm_find_empty, Nat.add_0_r.
Qed.

Lemma prepared_words p ins :
  Forall (supported_inst p) ins -> Fuse.prepared_insts ins = map Fuse.prepared_check ins.
Proof.
  intro Sub. induction Sub as [|i rest Ok More IH]; [reflexivity|].
  now rewrite (word_cons _ _ _ Ok), IH.
Qed.

Lemma mapped_scan {A B C : Type} (f : A -> B) (step : C -> B -> C) xs init :
  fold_left step (map f xs) init = fold_left (fun m x => step m (f x)) xs init.
Proof. revert init. induction xs; intro init; [reflexivity|apply IHxs]. Qed.

Lemma body_pointer_free f p :
  supported_function p f ->
  forall b, In b (fn_blocks f) ->
  ~ In (p,P) (map (fun ph => match ph with Phi d k _ => (d,k) end) (b_phis b) ++
              flat_map inst_temp_defs (b_insts b)).
Proof.
  intros [_ [_ Blocks]] b Member.
  apply Forall_forall with (x := b) in Blocks; [|exact Member].
  destruct Blocks as [Empty [All _]]. rewrite Empty. cbn [map app].
  intro Def. apply in_flat_map in Def as (i & Here & Typed).
  apply Forall_forall with (x := i) in All; [|exact Here].
  destruct All as [| |d k t off q Int| |d k o vs Op]; cbn [inst_temp_defs In] in Typed; try solve [intuition discriminate].
  - destruct (integer_class _ _ Int) as [->| ->]; intuition discriminate.
  - destruct (plain_kind _ _ _ _ Op) as [->| ->]; intuition discriminate.
Qed.


Lemma pointer_once md f p :
  valid md = Some true -> In (IFunc f) md -> supported_function p f -> defined_once f p.
Proof.
  intros Valid Fn Sub. unfold defined_once, temp_defs. rewrite map_app, filter_app.
  assert (Empty : forall xs : list (name * class),
    incl xs (temp_defs f) -> ~ In (p,P) xs -> filter (name_eqb p) (map fst xs) = []).
  { intros xs Part Absent. destruct (filter _ _) as [|x rest] eqn:Test; [reflexivity|].
    assert (Here : In x (filter (name_eqb p) (map fst xs))) by (rewrite Test; now left).
    apply filter_In in Here as [Here Same]. apply term_eqb_eq in Same. subst x.
    apply in_map_iff in Here as ([x k] & Eq & Here). cbn [fst] in Eq. subst x.
    pose proof (Amd64AllocatedClasses.unique_class _ _ _ _
      (Amd64AllocatedClasses.classes_ok _ _ Valid Fn) (pointer_def _ _ Sub) (Part _ Here)) as Class.
    subst k. contradiction. }
  rewrite (Empty (flat_map _ (fn_blocks f))).
  - rewrite app_nil_r. destruct (proj1 Sub) as [->|[x Args]].
    + cbn [map filter fst snd]. rewrite term_eqb_refl. reflexivity.
    + assert (Distinct : name_eqb p x = false).
      { destruct (name_eqb p x) eqn:Same; [|reflexivity]. apply term_eqb_eq in Same.
        assert (Value : scalar f x) by (left; apply parameter_def; rewrite Args; right; now left).
        contradict Same. exact (not_eq_sym (scalar_different _ _ _ _ Valid Fn Sub Value)). }
      rewrite Args. cbn [map filter fst snd]. now rewrite term_eqb_refl, Distinct.
  - intros z Here. apply in_or_app. now right.
  - intro Here. apply in_flat_map in Here as (b & Member & Def).
    exact (body_pointer_free _ _ Sub _ Member Def).
Qed.


(** ## Populating the global table

    The lookup succeeds exactly for a check in
    the body whose name has at most one definition.
    No condition applies to the number of times a
    scalar name can be defined. *)

Definition tests_name q i :=
  exists o args, i = Let q A o args.

Definition tested q ins := exists i, In i ins /\ tests_name q i.
Definition anywhere f q := exists b, In b (fn_blocks f) /\ tested q (b_insts b).

Definition present q (m : nmap value) := exists v, nm_find q m = Some v.

Lemma present_empty q : ~ present q nm_empty.
Proof. intros [v Hit]. now rewrite nm_find_empty in Hit. Qed.

Lemma present_add q p v m :
  present q (nm_add p v m) <-> present q m \/ q = p.
Proof.
  unfold present. setoid_rewrite nm_find_add. destruct (name_eqb q p) eqn:Same.
  - apply term_eqb_eq in Same. split; [intros _; now right|intros _; now exists v].
  - assert (q <> p) by (intro Eq; subst p; now rewrite term_eqb_refl in Same). tauto.
Qed.

Lemma present_fold {A} q (step : nmap value -> A -> nmap value) xs m (P : A -> Prop) :
  (forall x u, In x xs -> (present q (step u x) <-> present q u \/ P x)) ->
  (present q (fold_left step xs m) <-> present q m \/ exists x, In x xs /\ P x).
Proof.
  revert m. induction xs as [|a xs IH]; intros m One.
  - split; [intro Here; now left|intros [Known|(x & [] & _)]; exact Known].
  - cbn [fold_left]. rewrite (IH _ (fun x u H => One x u (or_intror H))),
      (One a m (or_introl eq_refl)).
    split.
    + intros [[Known|Here]|(x & Later & ProofOf)].
      * now left.
      * right. exists a. split; [now left|exact Here].
      * right. exists x. split; [now right|exact ProofOf].
    + intros [Known|(x & [<-|Later] & ProofOf)].
      * left. now left.
      * left. now right.
      * right. now exists x.
Qed.

Theorem global_table md f p q :
  valid md = Some true -> In (IFunc f) md -> supported_function p f ->
  (present q (single_table f) <-> defined_once f q /\ anywhere f q).
Proof.
  intros Valid Fn Sub. unfold single_table, Fuse.single_proofs. rewrite block_names, mapped_scan.
  set (count := Fuse.counted _).
  assert (Single : Fuse.multiple count p = false).
  { apply source_counts. exact (pointer_once _ _ _ Valid Fn Sub). }
  rewrite (present_fold _ _ _ _ (fun b => defined_once f q /\ tested q (b_insts b))).
  - unfold anywhere. split.
    + intros [No|(b & Member & SingleQ & Here)]; [now destruct (present_empty q No)|].
      split; [exact SingleQ|now exists b].
    + intros [SingleQ (b & Member & Here)]. right. exists b. now repeat split.
  - intros b m Member.
    pose proof (proj2 (proj2 Sub)) as Blocks.
    apply Forall_forall with (x := b) in Blocks; [|exact Member].
    cbn [Fuse.prepared_block b_insts]. rewrite (prepared_words _ _ (proj1 (proj2 Blocks))), mapped_scan.
    rewrite (present_fold _ _ _ _ (fun i => defined_once f q /\ tests_name q i)).
    + unfold tested. split.
      * intros [Known|(i & MemberI & SingleQ & Here)]; [now left|].
        right. split; [exact SingleQ|now exists i].
      * intros [Known|[SingleQ (i & MemberI & Here)]]; [now left|].
        right. exists i. now repeat split.
    + intros i u Here. destruct (supported_member _ _ _ _ Sub Member Here)
        as [d n r al o args origin Test|d|d k t off x Int|w off v x Int|d k op vs Op].
      5: destruct Op.
      3: destruct (integer_class _ _ Int) as [->| ->].
      all: try solve [split; [intro H; now left|intros [H|[_ (op & vs & Eq)]]; [exact H|discriminate]]].
      * rewrite (prepared_test _ _ _ _ _ _ _ Test).
        enough (present q (if Fuse.multiple count d then u
          else if Fuse.multiple count p then u else nm_add d (Tmp p) u) <->
          present q u \/ defined_once f q /\ tests_name q (Let d A o args))
          as Same by (destruct origin as [[bd earlier]|]; exact Same).
        rewrite Single. destruct (Fuse.multiple count d) eqn:Many.
        -- split; [intro H; now left|]. intros [Known|[Once (op & vs & Eq)]].
           ++ exact Known.
           ++ injection Eq as -> _ _. apply source_counts in Once. unfold count in Many. congruence.
        -- rewrite present_add. split.
           ++ intros [Known|Same]; [now left|]. subst d. right. split; [now apply source_counts|].
              now exists o,args.
           ++ intros [Known|[_ (op & vs & Eq)]]; [now left|].
              injection Eq as -> _ _. now right.
Qed.
