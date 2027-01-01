(** Fusion reads a pointer from one of two tables. Both tables name
    the pointer that supplied the original [[check]], even when
    preparation replaced a renewal with a full check. This identifies
    the donor without assuming that its machine words are still live. *)
From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Semantics Validate Dominance Evidence Sites.
From Backend Require Import Asm Plan Fuse Abi Layout EmitInst Regs Amd64Survives
  Amd64StaticUsesLines Amd64EmitAllocation Amd64Lowering Amd64Compiled
  Amd64ProofSources Amd64ProofMaps Amd64ProofPrefix LocatedBranch LocatedFuse LocatedAllocation
  SelectDriver SelectLayout SelectAccessSource SelectForwardUse SelectForwardForm SelectForwardWindow.
From Backend Require CheckReuseProof LocatedTransfer LocatedForward SelectForwardItems
  SelectAccessItems SelectForwardTrace SelectObligations Amd64FullCheck.
Import ListNotations.
Local Open Scope nat_scope.

(** A validated function defines each temporary once. The lookup
    table therefore retains both the proof and its pointer. *)
Lemma once md f n k : valid md = Some true -> In (IFunc f) md -> In (n,k) (temp_defs f) ->
  once_has (single_definitions f) n = true.
Proof.
  intros V M D. rewrite CheckReuseProof.once_count,CheckReuseProof.rows_length,
    <- (filter_map_length _ _ (name_eqb n) fst (temp_defs f)).
  rewrite (LocatedTransfer.single_result n _ (valid_temp_names _ _ V M) (in_map fst _ _ D)). reflexivity.
Qed.

Lemma producer md f b i fa p : valid md = Some true -> In (IFunc f) md ->
  In b (fn_blocks f) -> In i (b_insts b) -> check_fact i = Some fa -> f_p fa = Tmp p ->
  lookup (f_q fa) (single_definitions f) = Some (DInst i) /\
  LocatedForward.source f (f_q fa) p = true /\
  starts_check p (f_q fa) i = match i with Let _ _ o _ => seed_op o | _ => false end.
Proof.
  intros V M B I Fact Ptr. pose proof (Amd64ProofSources.check_defines _ _ Fact) as D.
  assert (Q : In (f_q fa,A) (temp_defs f)).
  { apply in_or_app. right. apply in_flat_map. exists b. split; [exact B|].
    apply in_or_app. right. apply in_flat_map. now exists i. }
  assert (Def : In (DInst i) (CheckReuseProof.rows (f_q fa) (all_defs f))).
  { apply in_map_iff. exists (f_q fa,DInst i). split; [reflexivity|]. apply filter_In.
    split; [|apply name_eqb_true; reflexivity]. apply in_or_app. right. apply in_flat_map.
    exists b. split; [exact B|]. apply in_or_app. right. apply in_flat_map. exists i.
    split; [exact I|]. apply in_map_iff. now exists (f_q fa,A). }
  assert (Hit : lookup (f_q fa) (single_definitions f) = Some (DInst i)).
  { pose proof (once _ _ _ _ V M Q) as One. unfold once_has in One. rewrite CheckReuseProof.lookup_single in One |- *.
    destruct (CheckReuseProof.rows _ _) as [|d [|d' ds]]; try discriminate. now destruct Def as [<-|[]]. }
  split; [exact Hit|]. unfold LocatedForward.source. cbv zeta. rewrite Hit,Fact,Ptr.
  rewrite !andb_true_iff,!name_eqb_true. split; [repeat split|].
  - pose proof (validated_inst _ _ _ _ V M B I) as Good.
    apply (once md f p P V M), SelectAccessItems.argument; [now left|].
    destruct i; try discriminate Fact. destruct k; try discriminate Fact. destruct o; try discriminate Fact.
    all: destruct args as [|u [|v [|w [|z rest]]]]; try discriminate Fact; injection Fact as <-;
      cbn [f_p] in Ptr; subst; cbn [valid_inst op_arg_classes combine forallb fst snd] in Good;
      repeat rewrite andb_true_iff in Good; tauto.
  - pose proof (validated_inst _ _ _ _ V M B I) as Good.
    destruct i; try discriminate Fact. destruct k; try discriminate Fact.
    unfold starts_check. rewrite Fact,Ptr. destruct o; try reflexivity.
    all: destruct args as [|u [|v [|w [|z rest]]]]; try discriminate Fact; injection Fact as <-;
      cbn [seed_op f_q f_lo f_hi value_eqb]; rewrite !andb_true_iff, !name_eqb_true;
      cbn [valid_inst valid_op] in Good; unfold check_ok in Good; repeat rewrite andb_true_iff in Good; intuition.
Qed.

Definition table f (m : nmap value) := forall q p,
  nm_find q m = Some (Tmp p) -> LocatedForward.source f q p = true.

Lemma prepared md f b i fa p : valid md = Some true -> In (IFunc f) md ->
  In b (fn_blocks f) -> In i (prepared_insts (b_insts b)) -> check_fact i = Some fa ->
  f_p fa = Tmp p -> LocatedForward.source f (f_q fa) p = true.
Proof.
  intros V M B I Fact Ptr. apply in_flat_map in I as (raw & At & Here).
  assert (Eq : prepared_check raw = i) by (destruct raw; try contradiction; now destruct Here as [<-|[]]).
  subst i. rewrite Amd64FullCheck.prepared_fact in Fact. exact (proj1 (proj2 (producer _ _ _ _ _ _ V M B At Fact Ptr))).
Qed.

Lemma global md f : valid md = Some true -> In (IFunc f) md -> table f (single_table f).
Proof.
  intros V M q p Hit. set (g := mkFunc (fn_name f) (fn_linkage f) (fn_ret f) (fn_params f)
    (map prepared_block (fn_blocks f))).
  destruct (Amd64ProofSources.single_source g _ _ Hit) as (_ & fa & (b & i & B & I & Fact) & <- & Ptr).
  apply in_map_iff in B as (raw & <- & Block). exact (prepared _ _ _ _ _ _ V M Block I Fact Ptr).
Qed.

Lemma advance md f b i fi pr : valid md = Some true -> In (IFunc f) md ->
  In b (fn_blocks f) -> In i (prepared_insts (b_insts b)) -> table f (by_q pr) ->
  table f (by_q (after_inst i fi pr)).
Proof.
  intros V M B I Old q p Hit. destruct (Amd64ProofMaps.after_lookup _ _ _ _ _ Hit) as [K|(fa & Fact & <- & Ptr)].
  - exact (Old _ _ (before_lookup _ _ _ _ K)).
  - exact (prepared _ _ _ _ _ _ V M B I Fact Ptr).
Qed.

(** Each interval keeps the proof name from the raw access beside
    the pointer that fusion actually chose. A different access may
    read the same pointer through a different proof. *)
Definition donor f xs a := forall p, access_place a = AtValue (Tmp p) ->
  exists raw q kind off need, xs = [raw] /\ Validate.raw_access raw = Some (q,kind,off,need) /\
    LocatedForward.source f q p = true.

Lemma raw_use i q off : reusable i = Some (q,off) ->
  exists kind need, Validate.raw_access i = Some (q,kind,off,need).
Proof.
  unfold reusable. intro E. repeat match type of E with
  | (match ?v with _ => _ end) = _ => destruct v
  | (if ?b then _ else _) = _ => destruct b end; try discriminate;
    injection E as <- <-; do 2 eexists; reflexivity.
Qed.

Lemma selected f single pr i rest a take : table f single -> table f (by_q pr) ->
  fused_step single pr i rest = Some (FReused a,take) ->
  donor f (i :: (if take then firstn 1 rest else [])) a.
Proof.
  intros Global Local Step p Place. unfold fused_step in Step.
  match type of Step with (match ?found with _ => _ end) = _ => destruct found as [[[q off] v]|] eqn:Found end.
  2: { unfold fused_inst in Step. repeat match type of Step with
    | (if not_emitted ?v then _ else _) = _ => destruct (not_emitted v)
    | (match proven_access ?s ?j ?q ?v with _ => _ end) = _ => destruct (proven_access s j q v)
    | (match ?v with _ => _ end) = _ => destruct v end; discriminate. }
  destruct (_ && _) in Step; [|discriminate]. destruct (proven_access _ _ _ _) eqn:Access in Step; [|discriminate].
  injection Step as -> <-. pose proof (proven_place _ _ _ _ Access) as Same. rewrite Place in Same.
  injection Same as <-. destruct (reusable i) as [[u z]|] eqn:Use in Found; [|discriminate].
  destruct (raw_use _ _ _ Use) as (kind & need & Raw).
  exists i,u,kind,z,need. split; [reflexivity|]. split; [exact Raw|].
  destruct (nm_find _ (by_q pr)) eqn:Here in Found.
  - injection Found as _ _ ->. now apply Local.
  - destruct (nm_find _ single) eqn:There in Found; [|discriminate]. injection Found as _ _ ->. now apply Global.
Qed.

Definition fused_with f xs fi := fusion xs fi /\ forall a, fi = FReused a -> donor f xs a.
Definition plan_with f xs pi := planned xs pi /\ forall a, pi = PInst (FReused a) -> donor f xs a.
Definition chosen_with f xs e := selected_chunk xs e /\ forall idx a,
  e = EPlain idx (PInst (FReused a)) -> donor f xs a.

Lemma intervals md f b ins pr acc fis : valid md = Some true -> In (IFunc f) md -> In b (fn_blocks f) ->
  incl ins (prepared_insts (b_insts b)) -> table f (by_q pr) ->
  fused_insts (single_table f) ins pr acc = Some fis ->
  exists code, fis = rev acc ++ code /\ covers (fused_with f) ins code.
Proof.
  intros V M B. remember (length ins) as fuel. assert (Bound : length ins <= fuel) by lia.
  clear Heqfuel. revert ins pr acc Bound.
  induction fuel as [|fuel IH]; intros [|i rest] pr acc Bound Sub Local Done; cbn [length] in Bound; try lia.
  1,2: injection Done as <-; exists []; unfold rev'; rewrite <- rev_alt,app_nil_r; split; [reflexivity|constructor].
  rewrite fused_cons in Done. destruct (fused_step _ _ _ _) as [[fi take]|] eqn:Step; [|discriminate].
  assert (Chunk : fused_with f (i :: (if take then firstn 1 rest else [])) fi).
  { split; [exact (fused _ _ _ _ _ _ Step)|]. intros a ->. eapply selected; [exact (global _ _ V M)| |exact Step].
    intros q p H. exact (Local _ _ (before_lookup _ _ _ _ H)). }
  pose proof (advance _ _ _ _ fi _ V M B (Sub i (or_introl eq_refl)) Local) as Next.
  assert (Tail : incl (Amd64ProofPrefix.remaining take rest) (prepared_insts (b_insts b))).
  { intros x X. apply Sub. right. destruct take,rest; cbn [Amd64ProofPrefix.remaining tl] in X; auto. now right. }
  destruct (IH (Amd64ProofPrefix.remaining take rest) _ _ ltac:(destruct take,rest; cbn [Amd64ProofPrefix.remaining tl length] in *; lia)
    Tail Next Done) as (code & Eq & More).
  exists (fi::code). split; [rewrite Eq; cbn [rev]; now rewrite <- app_assoc|].
  destruct take,rest; exact (add_chunk _ _ _ _ _ Chunk More).
Qed.

Lemma lower f sy payload reads xs fis pis : covers (fused_with f) xs fis ->
  all_some (lower_inst sy payload reads) fis = Some pis -> covers (plan_with f) xs pis.
Proof.
  intro C. revert pis. induction C as [|chunk fi rest fs [F Keep] C IH]; intros pis Done.
  - injection Done as <-. constructor.
  - cbn [all_some] in Done. destruct (lower_inst _ _ _ _) as [pi|] eqn:P; [|discriminate].
    destruct (all_some _ _) as [ps|]; [|discriminate]. injection Done as <-.
    constructor; [|now apply IH]. split; [exists fi,sy,payload,reads; now split|].
    intros a ->. apply Keep. unfold lower_inst in P. repeat match type of P with
    | (match ?v with _ => _ end) = _ => destruct v end; try discriminate; injection P as <-; reflexivity.
Qed.

Lemma choose f reads xs pis idx acc : covers (plan_with f) xs pis ->
  exists es, build_einsts_rev reads idx pis acc = rev es ++ acc /\ covers (chosen_with f) xs es.
Proof.
  assert (Plain : forall chunk pi i, plan_with f chunk pi -> chosen_with f chunk (EPlain i pi)).
  { intros chunk pi i [P D]. split; [now constructor|]. intros j a Eq. injection Eq as _ Eq. now apply D. }
  revert xs pis idx acc. fix IH 5. intros xs pis idx acc C.
  destruct C as [|chunk pi rest ps P C].
  - exists []. split; [reflexivity|constructor].
  - pose proof (IH _ _ (idx+1)%Z (EPlain idx pi::acc) C) as Keep.
    destruct C as [|next q tail qs Q T].
    + exists [EPlain idx pi]. split; [reflexivity|]. constructor; [now apply Plain|constructor].
    + cbn [build_einsts_rev]. destruct (try_fuse_flight _ _ _ _ _) as [e|] eqn:Fuse.
      * destruct (IH _ _ (idx+2)%Z (e::acc) T) as (es & E & S).
        exists (e::es). split; [rewrite E; cbn [rev]; now rewrite <- app_assoc|].
        rewrite app_assoc. constructor; [|exact S]. split; [exact (flight _ _ _ _ _ _ _ (proj1 P) (proj1 Q) Fuse)|].
        intros j a ->. unfold try_fuse_flight in Fuse. repeat match type of Fuse with
        | (match ?v with _ => _ end) = _ => destruct v end; discriminate.
      * destruct Keep as (es & E & S).
        exists (EPlain idx pi::es). split; [cbn [rev]; rewrite <- app_assoc; exact E|].
        constructor; [now apply Plain|exact S].
Qed.

(** The branch can absorb the end of a block. The instructions before
    that suffix keep their indices and their original donors. *)
Lemma position f xs es off e : covers (chosen_with f) xs es -> nth_error es off = Some e ->
  chosen_with f (firstn (source_count e) (skipn (preceding (firstn off es)) xs)) e.
Proof.
  intro Cover. revert off. induction Cover as [|ys a rest more Pick Next IH]; intros [|off] At; try discriminate.
  - injection At as ->. cbn [firstn preceding fold_right skipn].
    rewrite <- (selected_length _ _ (proj1 Pick)),firstn_app,firstn_all,Nat.sub_diag,app_nil_r. exact Pick.
  - cbn [firstn]. unfold preceding. cbn [fold_right].
    rewrite <- (selected_length _ _ (proj1 Pick)),skipn_app,skipn_all2 by lia.
    rewrite Nat.add_comm,Nat.add_sub. exact (IH off At).
Qed.

Lemma window md sy f pl n eb off e : valid md = Some true -> In (IFunc f) md ->
  lower_function sy f = Some pl -> nth_error (allocated_blocks pl) n = Some eb ->
  nth_error (eb_insts eb) off = Some e -> exists b, nth_error (fn_blocks f) n = Some b /\
  chosen_with f (firstn (source_count e) (map prepared_check (forward_suffix b eb off))) e.
Proof.
  intros V M Low Block At. destruct (lowered_blocks _ _ _ Low) as (payload & reads & _ & Blocks).
  rewrite allocated_blocks_map,nth_error_map in Block. set (counts := plan_read_counts_acc _ _) in Block.
  destruct (nth_error (pl_blocks pl) n) as [pb|] eqn:PB; [|discriminate]. injection Block as <-.
  assert (Pair : exists b, nth_error (fn_blocks f) n = Some b /\ block_lowered sy f (pl_return pl) payload reads b pb).
  { clear At. revert n PB. induction Blocks as [|x y xs ys A Rest IH]; intros [|n] PB; try discriminate.
    - injection PB as ->. now exists x.
    - exact (IH n PB). }
  destruct Pair as (b & B & _ & _ & _ & fis & F & L). exists b. split; [exact B|].
  assert (Empty : table f (by_q proofs_empty)) by (intros q p; cbn [by_q proofs_empty]; rewrite nm_find_empty; discriminate).
  destruct (intervals _ _ _ _ _ _ _ V M (nth_error_In _ _ B) (incl_refl _) Empty F) as (code & -> & Chunks).
  pose proof (lower _ _ _ _ _ _ _ Chunks L) as Plan.
  destruct (choose _ counts _ _ 0%Z [] Plan) as (es & Built & Body).
  pose proof (branch_choice counts pb) as Branch. rewrite Built,app_nil_r in Branch.
  destruct (branch_suffix _ _ _ _ Branch) as (_ & hidden & Split & _).
  rewrite !rev_involutive in Split. rewrite Split in Body.
  assert (Bound : off < length (eb_insts (build_eblock counts pb))) by (apply nth_error_Some; congruence).
  eapply position in Body; [|rewrite nth_error_app1 by exact Bound; exact At].
  assert (Prep : forall xs, prepared_insts xs = map prepared_check (filter unlocated xs)).
  { induction xs as [|i xs IH]; [reflexivity|]. destruct i; cbn [filter unlocated map]; rewrite <- IH; reflexivity. }
  rewrite firstn_app in Body. replace (off - length (eb_insts (build_eblock counts pb))) with 0 in Body by lia.
  rewrite app_nil_r,Prep,skipn_map in Body. exact Body.
Qed.

(** The raw access names the proof. Validation and lowering identify
    its pointer, but the allocator can reuse that pointer's homes.
    A later read or an unbroken check window must protect them. *)
Definition lifetime x b eb off p q :=
  let pm := allocated_placement (fn x) (lowered x) (context x) in
  path_use (fn x) (b_label b) p (forward_suffix b eb off) (b_jump b) ||
  checked_since pm p q (incoming_check pm (fn x) (b_label b) p q)
    (rev (firstn (preceding (firstn off (eb_insts eb))) (filter unlocated (b_insts b)))).

Theorem enumerated md os x n eb off idx a p : valid md = Some true ->
  force_pieces (module_code_allocated md) = Some os -> In x (items md) ->
  action x = Instruction n eb off (EPlain idx (PInst (FReused a))) -> access_place a = AtValue (Tmp p) ->
  exists b i rest q kind z need, nth_error (fn_blocks (fn x)) n = Some b /\
    forward_suffix b eb off = i::rest /\ Validate.raw_access i = Some (q,kind,z,need) /\
    LocatedForward.source (fn x) q p = true /\ same_source x p = lifetime x b eb off p q.
Proof.
  intros V Built Member Act Place.
  assert (Facts : In (IFunc (fn x)) md /\ exists b, nth_error (fn_blocks (fn x)) n = Some b /\
    donor (fn x) (firstn 1 (map prepared_check (forward_suffix b eb off))) a).
  { apply (SelectObligations.enumerated Built) in Member as
      (j & f & pl & rc & code & op & At & _ & Low & C & _ & _ & -> & Need).
    cbn [action] in Act. subst op.
    destruct Need as [Eq|[[_ Eq]|(k & block & Block & [[_ Eq]|[(l & e & Op & Eq)|Eq]])]]; try discriminate.
    injection Eq as <- <- <- <-. split; [exact (nth_error_In _ _ At)|].
    destruct (window _ _ _ _ _ _ _ _ V (nth_error_In _ _ At) Low Block Op) as (b & B & _ & Keep).
    exists b. split; [exact B|exact (Keep _ _ eq_refl)]. }
  destruct Facts as (M & b & B & D). destruct (D p Place) as (raw & q & kind & z & need & Eq & Raw & Source).
  destruct (forward_suffix b eb off) as [|i rest] eqn:Tail; [discriminate|]. injection Eq as <-.
  destruct (Amd64FullCheck.prepared_cases i) as [->|(d & lo & hi & r & al & args & -> & _)] in Raw; [|discriminate].
  exists b,i,rest,q,kind,z,need. repeat split; try assumption; try reflexivity.
  unfold same_source,lifetime. rewrite Act,B,Tail,Raw,Source,(SelectForwardItems.held _ _ _ _ _ _ _ V M Source). reflexivity.
Qed.

(** Validation identifies the original pointer. The remaining test
    asks whether its address and [[lower]] survive until this access.
    It need not search the function for the definition of the proof. *)
Definition live x n eb off p :=
  match nth_error (fn_blocks (fn x)) n with
  | Some b => match forward_suffix b eb off with
    | i::_ => match Validate.raw_access i with
      | Some (q,_,_,_) => lifetime x b eb off p q
      | None => false end
    | [] => false end
  | None => false end.

Definition residual x := match action x with
  | Instruction n eb off e => SelectForwardItems.remaining (live x n eb off) e
  | _ => false end.

Theorem reduced md os x n eb off idx a : valid md = Some true ->
  force_pieces (module_code_allocated md) = Some os -> In x (items md) ->
  action x = Instruction n eb off (EPlain idx (PInst (FReused a))) ->
  (fam_forward x = true <-> residual x = true).
Proof.
  intros V Built Member Act. rewrite (SelectForwardItems.enumerated _ _ _ V Built Member).
  assert (Same : forall p, access_place a = AtValue (Tmp p) -> same_source x p = live x n eb off p).
  { intros p Place. destruct (enumerated _ _ _ _ _ _ _ _ _ V Built Member Act Place)
      as (b & i & rest & q & kind & z & need & B & Tail & Raw & _ & Eq).
    unfold live. now rewrite B,Tail,Raw. }
  unfold SelectForwardItems.residual,residual. rewrite Act.
  destruct a as [d k t z place|w z v place|d z es place| | |]; try reflexivity;
    destruct place as [[p| |]|]; try reflexivity; cbn [SelectForwardItems.remaining];
    now rewrite (Same p eq_refl).
Qed.

(** A predecessor can pass along a check only if some original
    instruction started it. Preparation cannot seed the window by
    rewriting a different operation into a full check. *)
Lemma arrival_member es l e : In e (arrivals (predecessors es) l) -> In e es.
Proof.
  unfold predecessors. revert l. induction es as [|[b t] es IH]; intro l.
  - unfold arrivals. cbn [fold_right]. now rewrite nm_find_empty.
  - cbn [fold_right snd]. unfold arrivals at 1. rewrite nm_find_add.
    destruct (name_eqb _ _); [intros [->|H]; [now left|right; exact (IH _ H)]|intro H; right; exact (IH l H)].
Qed.

Lemma no_incoming pm f p q l :
  (forall b i, In b (fn_blocks f) -> In i (b_insts b) -> starts_check p q i = false) ->
  incoming_check pm f l p q = false.
Proof.
  intros NoneHere. unfold incoming_check,incoming. destruct (fn_blocks f) as [|first bs] eqn:Blocks; [reflexivity|].
  assert (Reject : forall k, accepts pm p q (b_label first)
    (index_first (map (fun b => (b_label b,b)) (first::bs))) (predecessors (edges (first::bs))) nm_empty k = false).
  { intros k. unfold accepts. destruct (nm_find _ _) as [dst|]; [|reflexivity].
    destruct (arrivals _ _) as [|[b t] es] eqn:E; [reflexivity|].
    assert (InEdge : In (b,t) (edges (first::bs))) by (apply (arrival_member _ k); rewrite E; now left).
    apply in_flat_map in InEdge as (src & B & Edge). apply in_map_iff in Edge as (u & Eq & _). injection Eq as -> ->.
    assert (Fail : checked_since pm p q false (rev (b_insts b)) = false).
    { assert (Only : forall i, In i (rev (b_insts b)) -> starts_check p q i = false)
        by (intros i I; apply (NoneHere b i B); now apply in_rev).
      revert Only. generalize (rev (b_insts b)). intros xs. induction xs as [|i xs IH]; [reflexivity|].
      intro Only. cbn [checked_since]. rewrite (Only i (or_introl eq_refl)),IH by (intros j J; apply Only; now right).
      now rewrite andb_false_r. }
    cbn [forallb fst snd]. unfold nm_mem at 1. rewrite nm_find_empty,Fail. now rewrite !andb_false_r. }
  generalize (order (first::bs)). intros ks. induction ks as [|k ks IH].
  - cbn [fold_left]. unfold nm_mem. now rewrite nm_find_empty.
  - cbn [fold_left]. now rewrite Reject.
Qed.

(** CheckAhead, RenewIf and CheckLimit cannot start a window.
    Their reused accesses therefore need a read on a later path. *)
Theorem nonseed md x b eb off p q d : valid md = Some true -> In (IFunc (fn x)) md ->
  In b (fn_blocks (fn x)) -> lookup q (single_definitions (fn x)) = Some (DInst d) ->
  starts_check p q d = false ->
  lifetime x b eb off p q = path_use (fn x) (b_label b) p (forward_suffix b eb off) (b_jump b).
Proof.
  intros V M Block Hit No.
  assert (NoneHere : forall c i, In c (fn_blocks (fn x)) -> In i (b_insts c) -> starts_check p q i = false).
  { intros c i C I. destruct (starts_check p q i) eqn:S; [|reflexivity].
    exfalso. destruct i as [n k o args| | | | | | | | | | ]; try discriminate. destruct k; try discriminate.
    pose proof S as Start. unfold starts_check in S. destruct (check_fact _) as [fa|] eqn:Fact; [|discriminate].
    rewrite !andb_true_iff in S. destruct S as [[[_ Name] Ptr] _]. apply name_eqb_true in Name. subst n.
    destruct (f_p fa) eqn:P; try discriminate. cbn [value_eqb] in Ptr. apply name_eqb_true in Ptr. subst.
    pose proof (proj1 (producer _ _ _ _ _ _ V M C I Fact P)) as Same.
    destruct (Amd64ProofSources.check_defines _ _ Fact) as [Def|[]]. injection Def as Q. rewrite <- Q in Same. congruence. }
  unfold lifetime. rewrite (no_incoming _ _ _ _ _ NoneHere).
  set (xs := rev _). assert (Only : forall i, In i xs -> starts_check p q i = false).
  { intros i I. apply (NoneHere b i Block). unfold xs in I. rewrite <- in_rev in I.
    enough (H : In i (filter unlocated (b_insts b))) by (now apply filter_In in H as [H _]).
    rewrite <- (firstn_skipn (preceding (firstn off (eb_insts eb))) (filter unlocated (b_insts b))).
    apply in_or_app. now left. }
  revert Only. clearbody xs. induction xs as [|i xs IH]; intro Only; cbn [checked_since].
  - now rewrite orb_false_r.
  - rewrite (Only i (or_introl eq_refl)). specialize (IH (fun j J => Only j (or_intror J))).
    destruct (path_use _ _ _ _ _); [reflexivity|]. cbn in IH. rewrite IH. now rewrite andb_false_r.
Qed.
