(** Check reuse redirects a raw load or store to a proof established by an
    earlier heap check. The pass searches an index of live facts. The
    refinement checker looks up the proof named by the rewritten access.
    The checker accepts every output of the pass. When the input is valid
    and its raw accesses have fresh checks, the rewritten module remains
    valid and its executions cannot take an unchecked step. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Nanofil Require Import Term Maps Syntax Cfg Values Memory Runtime Ops Semantics Machine
  Validate ValidFast Transport Walk Dominance Coverage Evidence Sites Invariant Soundness.
From Backend Require Import CheckReuse PizlonateSoundness.
From Backend Require Pizlonate PizlonateEvidenceProof PizlonateProof IrTerm HalfCheckProof.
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

(** ## Indexing live facts

    The pass groups each fact with the other facts that share its root
    pointer. A second index records the names that a new definition can kill. *)

(** Each candidate in a root bucket names a live fact at the recorded displacement.
    The name index contains the proof and pointer temporaries of every live fact. *)
Local Definition st_wf (info : names_info) (st : facts_state) : Prop :=
  (forall fa, In fa (fs_facts st) ->
     nm_mem (f_q fa) (fs_names st) = true /\
     match f_p fa with Tmp x => nm_mem x (fs_names st) = true | _ => True end) /\
  (forall rk cs k fa, nm_find rk (fs_by_root st) = Some cs -> In (k, fa) cs ->
     In fa (fs_facts st) /\
     let '(r, k') := base_of info (f_p fa) in k' = k /\ root_key r = rk).

(** Both indices cover all facts in the empty state. *)
Local Lemma wf_empty info : st_wf info state_empty.
Proof.
  split; cbn [fs_facts fs_by_root state_empty]; intros; [contradiction|].
  rewrite nm_find_empty in *. discriminate.
Qed.

(** Adding a fact records its names and retains every name already indexed. *)
Local Lemma avail_names_spec m fa n :
  n = f_q fa \/ f_p fa = Tmp n \/ nm_mem n m = true ->
  nm_mem n (avail_names m fa) = true.
Proof.
  unfold avail_names. destruct (f_p fa) as [x| |]; intros [->|[E|H]];
    rewrite ?nm_mem_add, ?name_eqb_refl, ?orb_true_r, ?H, ?orb_true_r;
    try reflexivity; try discriminate.
  injection E as ->. rewrite name_eqb_refl. reflexivity.
Qed.

(** Adding a fact preserves the correspondence between the fact list and both indices. *)
Local Lemma wf_add info fa st : st_wf info st -> st_wf info (state_add info fa st).
Proof.
  intros [Names Buckets]. unfold state_add.
  destruct (base_of info (f_p fa)) as [r k] eqn:Base.
  split; cbn [fs_facts fs_names fs_by_root].
  - intros f [<-|Hin].
    + split; [apply avail_names_spec; auto|].
      destruct (f_p fa) eqn:P; auto. apply avail_names_spec; auto.
    + destruct (Names f Hin) as [Q P]. split; [apply avail_names_spec; auto|].
      destruct (f_p f); auto. apply avail_names_spec; auto.
  - intros rk cs j f E Hin. rewrite nm_find_add in E.
    destruct (name_eqb rk (root_key r)) eqn:K.
    + apply term_eqb_eq in K. subst rk. injection E as <-.
      destruct Hin as [Eq|Hin].
      * injection Eq as <- <-. rewrite Base. cbn [In]. auto.
      * destruct (nm_find (root_key r) (fs_by_root st)) as [old|] eqn:B;
          [|contradiction]. destruct (Buckets _ _ _ _ B Hin). cbn [In]. auto.
    + destruct (Buckets _ _ _ _ E Hin). cbn [In]. auto.
Qed.

(** Rebuilding the indices preserves the order of the supplied facts and indexes every entry. *)
Local Lemma wf_build info fs :
  fs_facts (build_facts_state info fs) = fs /\ st_wf info (build_facts_state info fs).
Proof.
  induction fs as [|fa fs [E W]]; cbn [build_facts_state fold_right].
  - split; [reflexivity|apply wf_empty].
  - split; [|apply wf_add; exact W].
    unfold state_add. destruct (base_of info (f_p fa)). cbn [fs_facts]. f_equal. exact E.
Qed.

(** Killing a name removes exactly the facts that mention it, including when the index
    lets the pass skip the list scan. *)
Local Lemma wf_kill info st d : st_wf info st ->
  fs_facts (state_kill info d st) = kill d (fs_facts st) /\ st_wf info (state_kill info d st).
Proof.
  intro W. unfold state_kill. destruct (nm_mem d (fs_names st)) eqn:M; [apply wf_build|].
  split; [|exact W]. symmetry. apply forallb_filter_id, forallb_forall. intros fa Hin.
  destruct (proj1 W _ Hin) as [Q P].
  unfold value_eqb. destruct (name_eqb (f_q fa) d) eqn:E.
  - apply term_eqb_eq in E. rewrite E, M in Q. discriminate.
  - destruct (f_p fa) as [n| |]; try reflexivity.
    destruct (name_eqb n d) eqn:N; [|reflexivity].
    apply term_eqb_eq in N. now rewrite N, M in P.
Qed.

(** Updating the indices after an instruction can only remove facts. *)
Local Lemma wf_after info i st : st_wf info st ->
  st_wf info (after_def info i st) /\ incl (fs_facts (after_def info i st)) (fs_facts st).
Proof.
  intro W. unfold after_def. destruct (inst_def_first i) as [d|]; [|split; auto using incl_refl].
  destruct (wf_kill _ _ d W) as [E K]. split; [exact K|]. rewrite E.
  intros fa H. apply filter_In in H. tauto.
Qed.

(** A root bucket identifies the displacement between its pointer and the requested pointer. *)
Local Lemma bucket_related info st p root k cs j fa :
  st_wf info st -> base_of info p = (root,k) ->
  nm_find (root_key root) (fs_by_root st) = Some cs -> In (j,fa) cs ->
  In fa (fs_facts st) /\ related info p (f_p fa) = Some (k-j).
Proof.
  intros [_ W] B F I. destruct (W _ _ _ _ F I) as [H G]. split; [exact H|].
  destruct (base_of info (f_p fa)) as [r u] eqn:B'. destruct G as [-> G].
  assert (r = root) as ->.
  { unfold root_key, IrTerm.enc_value, IrTerm.enc_tmp in G.
    destruct r, root; congruence. }
  unfold related. destruct (value_eqb p (f_p fa)) eqn:E.
  - assert (p = f_p fa) as ->.
    { destruct p, (f_p fa); cbn in E; try discriminate; f_equal;
        first [apply term_eqb_eq | apply Z.eqb_eq]; exact E. }
    rewrite B in B'. injection B' as ->. now rewrite Z.sub_diag.
  - rewrite B, B'. destruct root; cbn; rewrite ?name_eqb_refl, ?Z.eqb_refl; reflexivity.
Qed.

(** A successful single-fact search returns the displacement and the bounds of a subsuming fact. *)
Local Lemma subsuming_witness cs k lo hi r al q d :
  find_subsuming cs k lo hi r al = Some (q,d) ->
  exists j fa, In (j,fa) cs /\ f_q fa = q /\ d = k-j /\
    subsumes (f_lo fa) (f_hi fa) (f_r fa) (f_al fa) (lo+d) (hi+d) r al = true.
Proof.
  induction cs as [|[j fa] cs IH]; cbn [find_subsuming]; [discriminate|].
  destruct (subsumes _ _ _ _ _ _ _ _) eqn:S.
  - intro E. injection E as <- <-. exists j, fa. cbn [In]. auto.
  - intro E. destruct (IH E) as (j' & f & H & G).
    exists j', f. cbn [In]. auto.
Qed.

(** A left fold preserves a property of its accumulator if each member of the input preserves it. *)
Local Lemma fold_members {X Y : Type} (step : Y -> X -> Y) (P : Y -> Prop) xs y :
  P y -> (forall x, In x xs -> forall z, P z -> P (step z x)) -> P (fold_left step xs y).
Proof.
  revert y. induction xs as [|x xs IH]; intros y H S; cbn; auto.
  apply IH; [apply S; auto using in_eq|]. intros a I. apply S. now right.
Qed.

(** The hull search chooses a reader from the candidates and retains that reader's displacement. *)
Local Lemma reader_witness cs k lo al ad fa d :
  pick_hull_reader cs k lo al = Some (ad,fa,d) ->
  exists j, In (j,fa) cs /\ d = k-j.
Proof.
  unfold pick_hull_reader. destruct (negb (0 <? al)); [discriminate|].
  match goal with |- fold_left ?step _ _ = _ -> _ =>
    set (P := fun best : option (Z * fact * Z) =>
      match best with Some (_,f,e) => exists j, In (j,f) cs /\ e = k-j | None => True end);
    assert (Good : P (fold_left step cs None))
  end.
  { apply fold_members; [exact I|]. intros [j f] Hin best Hb. cbv beta iota zeta.
    destruct (negb (near_offset j)); [exact Hb|].
    match goal with |- P (if ?b then _ else _) => destruct b; [|exact Hb] end.
    destruct best as [[[old g] e]|]; [destruct (Z.abs (k-j) <? old)|];
      first [exact Hb | exists j; auto]. }
  intros E. rewrite E in Good. exact Good.
Qed.

(** A covering proof comes from the requested root bucket. It either subsumes the
    check directly or covers the access through the forward mode's hull rule. *)
Local Lemma covering_witness mode once cs k lo hi r al acc q d :
  covering mode once cs k lo hi r al acc = Some (q,d) ->
  exists j fa, In (j,fa) cs /\ f_q fa = q /\ d = k-j /\
    (subsumes (f_lo fa) (f_hi fa) (f_r fa) (f_al fa) (lo+d) (hi+d) r al = true \/
     mode = RForward /\ own_requirement acc lo hi r al = true /\
       hull_covered (renamed_access acc q d) q (f_p fa) (f_lo fa) (f_al fa)
         (map snd cs) once = true).
Proof.
  unfold covering. destruct (find_subsuming cs k lo hi r al) as [[n e]|] eqn:S.
  - intros E. injection E as -> ->. destruct (subsuming_witness _ _ _ _ _ _ _ _ S)
      as (j & fa & Hin & N & D & C). exists j, fa. auto.
  - destruct mode; [discriminate| |discriminate|discriminate].
    repeat match goal with |- (if ?b then _ else _) = _ -> _ => destruct b; try discriminate end.
    destruct (pick_hull_reader cs k lo al) as [[[ad fa] e]|] eqn:R; [|discriminate].
    destruct (_ && _) eqn:Both; [|discriminate]. intro E. injection E as <- <-.
    apply andb_true_iff in Both. destruct (reader_witness _ _ _ _ _ _ _ R) as (j & H & D).
    exists j, fa. tauto.
Qed.

(** ## Function-wide proof names

    A fact can cross a block boundary when its proof has a single definition.
    The refinement checker records that definition in a table shared by all blocks. *)

(** A heap check contributes its proof, pointer, bounds, rights, and alignment to the table. *)
Local Definition heap_fact (i : inst) : option fact :=
  match i with
  | Let q A (Check lo hi r al) [p] => Some (mkFact q p lo hi r al)
  | _ => None
  end.

(** The instruction that establishes a heap fact can be recovered from its fields. *)
Local Definition checking (fa : fact) : inst :=
  Let (f_q fa) A (Check (f_lo fa) (f_hi fa) (f_r fa) (f_al fa)) [f_p fa].

(** The instruction classifier returns the fields of its input check. *)
Local Lemma heap_fact_inv i fa : heap_fact i = Some fa -> i = checking fa.
Proof.
  destruct i; try discriminate. destruct k; try discriminate.
  destruct o; try discriminate. destruct args as [|p [|]]; try discriminate.
  intros E. injection E as <-. reflexivity.
Qed.

(** The list of check facts retains instruction order across the entire function. *)
Local Definition check_facts (bs : list block) : list fact :=
  flat_map (fun b => flat_map (fun i => match heap_fact i with Some fa => [fa] | None => [] end)
                     (b_insts b)) bs.

(** The pass counts definitions from the input parameter, phi, and instruction lists. *)
Local Lemma build_def_count f n :
  count_of (ni_defs (build_names_info f)) n =
    length (filter (fun d => name_eqb n (fst d)) (temp_defs f)).
Proof.
  unfold build_names_info. match goal with |- context [let '(_, _) := ?t in _] => destruct t end.
  cbn [ni_defs].
  assert (H : forall ds m, count_of (fold_left (fun m (dk : name * class) => inc_count m (fst dk)) ds m) n =
     (count_of m n + length (filter (fun d => name_eqb n (fst d)) ds))%nat).
  { induction ds as [|[x c] ds IH]; intro m; cbn [fold_left filter fst length]; [lia|].
    rewrite IH. unfold inc_count, count_of. rewrite nm_find_add.
    destruct (name_eqb n x) eqn:E; [apply term_eqb_eq in E; subst x|]; cbn [length];
      destruct (nm_find n m); lia. }
  rewrite H. unfold count_of. rewrite nm_find_empty. reflexivity.
Qed.

(** Counting elements in a concatenation adds the counts for its two parts. *)
Local Lemma count_append {X} (p : X -> bool) xs ys :
  length (filter p (xs ++ ys)) = (length (filter p xs) + length (filter p ys))%nat.
Proof. rewrite filter_app, length_app. reflexivity. Qed.

(** Only instructions that define a proof contribute a heap fact with that proof name. *)
Local Lemma check_count_bound f n :
  (length (filter (fun fa => name_eqb n (f_q fa)) (check_facts (fn_blocks f))) <=
   count_of (ni_defs (build_names_info f)) n)%nat.
Proof.
  rewrite build_def_count. unfold temp_defs, check_facts. rewrite count_append.
  match goal with |- (_ <= _ + ?z)%nat => apply Nat.le_trans with (m := z) end;
    [|apply Nat.le_add_l].
  induction (fn_blocks f) as [|b bs IH]; cbn [flat_map]; [reflexivity|].
  rewrite !count_append. apply Nat.add_le_mono; [|exact IH].
  match goal with |- (_ <= _ + ?z)%nat => apply Nat.le_trans with (m := z) end;
    [|apply Nat.le_add_l].
  induction (b_insts b) as [|i ins IH']; cbn [flat_map]; [reflexivity|].
  rewrite !count_append. apply Nat.add_le_mono; [|exact IH'].
  destruct (heap_fact i) as [fa|] eqn:E; [|apply Nat.le_0_l].
  apply heap_fact_inv in E. subst i. destruct fa as [q p lo hi r al]. cbn. destruct (name_eqb n q);
  reflexivity.
Qed.

(** Two members that satisfy a predicate must coincide if its filtered list has length at most one. *)
Local Lemma singleton_members {X} (p : X -> bool) xs x y :
  (length (filter p xs) <= 1)%nat -> In x xs -> In y xs -> p x = true -> p y = true -> x = y.
Proof.
  intros L X1 Y1 Px Py.
  assert (In x (filter p xs)) by (apply filter_In; auto).
  assert (In y (filter p xs)) by (apply filter_In; auto).
  destruct (filter p xs) as [|a [|a' rest]]; cbn in *; [tauto|intuition congruence|lia].
Qed.

(** The global map is the fold over the eligible heap checks in program order. *)
Local Lemma global_fold info bs m :
  fold_left (fun m b => fold_left
    (fun m1 i => match i with
     | Let q A (Check lo hi r al) [p] =>
         let fa := mkFact q p lo hi r al in if single_names info fa then nm_add q fa m1 else m1
     | _ => m1 end) (b_insts b) m) bs m =
  fold_left (fun m fa => if single_names info fa then nm_add (f_q fa) fa m else m)
    (check_facts bs) m.
Proof.
  revert m. induction bs as [|b bs IH]; intro m; [reflexivity|].
  cbn [fold_left check_facts flat_map]. rewrite fold_left_app. rewrite IH. f_equal.
  revert m. induction (b_insts b) as [|i ins J]; intro m; [reflexivity|].
  cbn [fold_left flat_map]. rewrite J, fold_left_app. f_equal.
  destruct i; try reflexivity. destruct k; try reflexivity. destruct o; try reflexivity.
  destruct args as [|p [|]]; reflexivity.
Qed.

(** The global map returns the unique eligible check with the requested proof name. *)
Local Lemma global_lookup f fa :
  let info := build_names_info f in
  In fa (check_facts (fn_blocks f)) -> single_names info fa = true ->
  nm_find (f_q fa) (global_checks info (fn_blocks f)) = Some fa.
Proof.
  intros info Hin S. assert (C := check_count_bound f (f_q fa)).
  assert (U : forall g, In g (check_facts (fn_blocks f)) -> name_eqb (f_q fa) (f_q g) = true -> fa = g).
  { intros g Hg E. eapply singleton_members with (p := fun a => name_eqb (f_q fa) (f_q a));
      [|exact Hin|exact Hg|apply name_eqb_refl|exact E].
    unfold single_names in S. apply andb_true_iff in S as [S _].
    apply Nat.eqb_eq in S. fold info in C. lia. }
  unfold global_checks. rewrite global_fold. apply in_split in Hin as (pre & post & H).
  rewrite H, fold_left_app. cbn [fold_left]. rewrite S.
  apply (fold_members _ (fun m => nm_find (f_q fa) m = Some fa)).
  - now rewrite nm_find_add, name_eqb_refl.
  - intros g G m M. destruct (single_names info g); [|exact M].
    rewrite nm_find_add. destruct (name_eqb (f_q fa) (f_q g)) eqn:E; [|exact M].
    rewrite <- (U g); [reflexivity|rewrite H; apply in_or_app; right; now right|exact E].
Qed.

(** ## Following the block scan

    The scan consumes one ordinary instruction or a heap check and its immediate
    use. Recording these steps lets the proof follow the pass without unfolding
    the coverage search at every instruction. *)

(** An ordinary instruction either clears the live facts or kills its destination. *)
Local Definition fall_state info rep i st :=
  if transparent i || is_rep_getter rep i then after_def info i st else state_empty.

(** Keeping a check installs its fact before the following access overwrites its destination. *)
Local Definition kept_state info fa acc st :=
  after_def info acc (state_add info fa (state_kill info (f_q fa) st)).

(** A block scan records each retained instruction, retained pair, or redirected access. *)
Inductive scan (mode : reuse_mode) (once : list (name * def)) (rep : nmap name)
  (info : names_info) : facts_state -> list inst -> list inst -> list fact -> Prop :=
| scan_end st : scan mode once rep info st [] [] (fs_facts st)
| scan_one st i ins outs fs :
    scan mode once rep info (fall_state info rep i st) ins outs fs ->
    scan mode once rep info st (i :: ins) (i :: outs) fs
| scan_pair st fa acc ins outs fs :
    (reuse_access mode acc (f_q fa) = true \/ acc = Touch (f_q fa)) ->
    scan mode once rep info (kept_state info fa acc st) ins outs fs ->
    scan mode once rep info st (checking fa :: acc :: ins) (checking fa :: acc :: outs) fs
| scan_redirect st fa acc ins outs fs root k cs q d :
    reuse_access mode acc (f_q fa) = true ->
    base_of info (f_p fa) = (root,k) ->
    nm_find (root_key root) (fs_by_root st) = Some cs ->
    covering mode once cs k (f_lo fa) (f_hi fa) (f_r fa) (f_al fa) acc = Some (q,d) ->
    single_proof info (f_q fa) = true ->
    scan mode once rep info (after_def info acc st) ins outs fs ->
    scan mode once rep info st (checking fa :: acc :: ins) (renamed_access acc q d :: outs) fs.

(** An empty bucket supplies neither a subsuming proof nor a hull reader. *)
Local Lemma covering_empty mode once k lo hi r al acc :
  covering mode once [] k lo hi r al acc = None.
Proof.
  destruct mode; cbn [covering find_subsuming flat_map existsb andb]; try reflexivity.
  destruct (negb (near_offset k)); reflexivity.
Qed.

(** A non-check instruction follows the ordinary single-instruction rule. *)
Local Lemma walk_noncheck mode once rep info st i ins :
  heap_fact i = None ->
  reused_insts mode once rep info st (i::ins) =
  let '(outs,fs) := reused_insts mode once rep info (fall_state info rep i st) ins in
  (i::outs,fs).
Proof.
  destruct i; try reflexivity. destruct k; try reflexivity. destruct o; try reflexivity.
  destruct args as [|p [|]]; try reflexivity. discriminate.
Qed.

Local Ltac finish_single IH E :=
  match goal with |- scan ?m ?once ?rep ?info ?st (?i :: ?tail) ?os ?ex =>
    change ((let '(o,f) := reused_insts m once rep info (fall_state info rep i st) tail in
             (i :: o,f)) = (os,ex)) in E;
    destruct (reused_insts m once rep info (fall_state info rep i st) tail) eqn:T;
    injection E as <- <-; apply scan_one; apply IH; [cbn [length] in *; lia|assumption]
  end.

(** The instruction pass produces a scan whose final facts are its returned exit facts. *)
Local Lemma walk_scan mode once rep info ins st outs fs :
  reused_insts mode once rep info st ins = (outs,fs) -> scan mode once rep info st ins outs fs.
Proof.
  remember (length ins) as n. assert (L : (length ins <= n)%nat) by lia. clear Heqn.
  revert ins st outs fs L. induction n as [|fuel IH]; intros [|i ins] st outs fs L E;
    try solve [injection E as <- <-; constructor | cbn [length] in L; lia].
  - destruct (heap_fact i) as [[q p lo hi r al]|] eqn:C.
    2: { rewrite walk_noncheck in E by exact C.
         destruct (reused_insts _ _ _ _ _ ins) as [os ex] eqn:Run.
         injection E as <- <-. constructor. apply IH; [cbn [length] in *; lia|assumption]. }
    apply heap_fact_inv in C. subst i. cbv beta iota zeta delta [checking f_q f_p f_lo f_hi f_r f_al] in E |- *.
    destruct ins as [|acc ins].
    + cbn [reused_insts] in E. injection E as <- <-. apply scan_one. constructor.
    + unfold reused_insts at 1 in E. fold reused_insts in E. cbv beta iota zeta in E.
      destruct (reuse_access mode acc q) eqn:A.
      * destruct (base_of info p) as [root k] eqn:B.
        destruct (nm_find (root_key root) (fs_by_root st)) as [cs|] eqn:F.
        -- destruct (covering mode once cs k lo hi r al acc) as [[n d]|] eqn:S.
           ++ destruct (single_proof info q) eqn:N.
              ** destruct (reused_insts _ _ _ _ _ ins) as [os ex] eqn:T.
                 injection E as <- <-. eapply scan_redirect with (fa := mkFact q p lo hi r al);
                   [exact A|exact B|exact F|exact S|exact N|apply IH; [cbn [length] in *; lia|assumption]].
              ** destruct (reused_insts _ _ _ _ _ ins) as [os ex] eqn:T.
                 injection E as <- <-. apply scan_pair with (fa := mkFact q p lo hi r al);
                   [now left|apply IH; [cbn [length] in *; lia|assumption]].
           ++ destruct (reused_insts _ _ _ _ _ ins) as [os ex] eqn:T.
              injection E as <- <-. apply scan_pair with (fa := mkFact q p lo hi r al);
                [now left|apply IH; [cbn [length] in *; lia|assumption]].
        -- rewrite covering_empty in E. destruct (reused_insts _ _ _ _ _ ins) as [os ex] eqn:T.
           injection E as <- <-. apply scan_pair with (fa := mkFact q p lo hi r al);
             [now left|apply IH; [cbn [length] in *; lia|assumption]].
      * destruct acc; try solve [finish_single IH E].
        match goal with |- scan _ _ _ _ _ (_ :: Touch ?x :: _) _ _ =>
          destruct (name_eqb x q) eqn:N end.
        -- apply term_eqb_eq in N. subst.
           destruct (reused_insts _ _ _ _ _ ins) as [os ex] eqn:T.
           injection E as <- <-. apply scan_pair with (fa := mkFact q p lo hi r al);
             [now right|apply IH; [cbn [length] in *; lia|assumption]].
        -- finish_single IH E.
Qed.

(** Each reusable instruction has one of the three shapes that the pass can rename. *)
Local Lemma reusable_shapes mode i q :
  reuse_access mode i q = true ->
  (exists d k t off, i = Let d k (RawLoad t off) [Tmp q]) \/
  (exists d off es, i = Let d P (RawLoadPointer off es) [Tmp q]) \/
  (exists w off v, i = RawStore w off v (Tmp q)).
Proof.
  unfold reuse_access. rewrite orb_true_iff. intros [E|E].
  - destruct i; cbn [scalar_access] in E; try discriminate.
    + destruct o; try discriminate. destruct args as [|[n| |] [|]]; try discriminate.
      apply term_eqb_eq in E. subst. left. eauto 7.
    + destruct a; try discriminate. destruct w; try discriminate;
        apply term_eqb_eq in E; subst; right; right; eauto.
  - destruct mode; try discriminate; destruct i; try discriminate;
      destruct k; try discriminate; destruct o; try discriminate;
      destruct args as [|[n| |] [|]]; try discriminate;
      apply andb_true_iff in E as [E _]; apply term_eqb_eq in E; subst; right; left; eauto.
Qed.

(** The checker sees the same class, width, value, and effects on either side of a rename. *)
Local Lemma renamed_diff mode i q n d :
  reuse_access mode i q = true -> renamed_access_diff i (renamed_access i n d) = Some (n,d).
Proof.
  intros H. destruct (reusable_shapes _ _ _ H) as
    [(dst & k & t & off & ->)|[(dst & off & es & ->)|(w & off & v & ->)]];
    cbn [renamed_access renamed_access_diff]; replace (off + d - off) with d by lia.
  - rewrite name_eqb_refl. destruct k, t; try reflexivity. all: destruct t; reflexivity.
  - rewrite name_eqb_refl. unfold effects_eqb. rewrite Nat.eqb_refl.
    assert (F : forallb (fun p => effect_eqb (fst p) (snd p)) (combine es es) = true).
    { clear H. induction es as [|e es IH]; [reflexivity|]. cbn. destruct e; exact IH. }
    rewrite F. reflexivity.
  - destruct v; cbn [value_eqb]; rewrite ?name_eqb_refl, ?Z.eqb_refl; destruct w; reflexivity.
Qed.

(** Neither the original access nor its replacement can define a heap-check fact. *)
Local Lemma reusable_noncheck mode i q n d fa :
  reuse_access mode i q = true ->
  heap_fact i = None /\ term_eqb (IrTerm.enc_inst (checking fa)) (IrTerm.enc_inst (renamed_access i n d)) = false.
Proof.
  intros H. destruct fa as [proof p lo hi r al].
  destruct (reusable_shapes _ _ _ H) as
    [(dst & k & t & off & ->)|[(dst & off & es & ->)|(w & off & v & ->)]];
    split; try (destruct k; reflexivity); try reflexivity;
    match goal with |- term_eqb ?a ?b = false =>
      destruct (term_eqb a b) eqn:E; [apply term_eqb_eq in E; discriminate E | reflexivity] end.
Qed.

(** The checker records the most recent retained heap check in the current block. *)
Local Definition record_check proofs i : nmap fact :=
  match heap_fact i with Some fa => nm_add (f_q fa) fa proofs | None => proofs end.

(** A lookup gives precedence to a local check before searching the function-wide table. *)
Local Definition read_proof (global proofs : nmap fact) q :=
  match nm_find q proofs with Some fa => Some fa | None => nm_find q global end.

(** An identical instruction advances the checker by one and records any heap check. *)
Local Lemma refines_same mode info global proofs i ins outs :
  reuse_refines_insts_b mode info global proofs (i::ins) (i::outs) =
  reuse_refines_insts_b mode info global (record_check proofs i) ins outs.
Proof.
  cbn [reuse_refines_insts_b]. rewrite term_eqb_refl. f_equal.
  destruct i; try reflexivity. destruct k; try reflexivity. destruct o; try reflexivity.
  destruct args as [|p [|]]; reflexivity.
Qed.

(** Killing a definition removes every fact whose proof bears that name. *)
Local Lemma kill_proof_other d fs fa :
  In fa (kill d fs) -> name_eqb (f_q fa) d = false /\ In fa fs.
Proof.
  intro H. apply filter_In in H as [I K]. apply negb_true_iff, orb_false_iff in K. tauto.
Qed.

(** Recording a check changes the lookup only for the name it defines. *)
Local Lemma read_record global proofs fa q :
  read_proof global (nm_add (f_q fa) fa proofs) q =
  if name_eqb q (f_q fa) then Some fa else read_proof global proofs q.
Proof. unfold read_proof. rewrite nm_find_add. destruct (name_eqb q (f_q fa)); reflexivity. Qed.

(** A kept check establishes a local binding for its own fact and retains every
    surviving older binding. *)
Local Lemma kept_agrees info st acc fa global proofs :
  st_wf info st ->
  (forall g, In g (fs_facts st) -> read_proof global proofs (f_q g) = Some g) ->
  let st' := kept_state info fa acc st in
  st_wf info st' /\
  (forall g, In g (fs_facts st') ->
     (g = fa \/ In g (fs_facts st)) /\
     read_proof global (nm_add (f_q fa) fa proofs) (f_q g) = Some g).
Proof.
  intros W G. unfold kept_state. destruct (wf_kill _ _ (f_q fa) W) as [K WK].
  destruct (wf_after _ acc _ (wf_add _ fa _ WK)) as [W' I]. split; [exact W'|].
  intros g Hin. apply I in Hin. unfold state_add in Hin.
  destruct (base_of info (f_p fa)); cbn [fs_facts] in Hin. rewrite K in Hin.
  rewrite read_record. destruct Hin as [<-|Hin]; [rewrite name_eqb_refl; auto|].
  apply kill_proof_other in Hin as [N H]. rewrite N. auto.
Qed.

(** Across a single instruction, every surviving fact keeps its binding after the
    checker has inspected the instruction. *)
Local Lemma fall_agrees info st rep i global proofs :
  st_wf info st ->
  (forall g, In g (fs_facts st) -> read_proof global proofs (f_q g) = Some g) ->
  let st' := fall_state info rep i st in
  st_wf info st' /\
  (forall g, In g (fs_facts st') ->
     In g (fs_facts st) /\ read_proof global (record_check proofs i) (f_q g) = Some g).
Proof.
  intros W G. unfold fall_state. destruct (_ || _); [|split; [apply wf_empty|contradiction]].
  destruct (wf_after _ i _ W) as [W' I]. split; [exact W'|].
  intros g H. split; [now apply I|]. unfold record_check.
  destruct (heap_fact i) as [fa|] eqn:E; [|apply G, I, H].
  apply heap_fact_inv in E. subst. destruct fa as [q p lo hi r al].
  change (In g (fs_facts (state_kill info q st))) in H. rewrite (proj1 (wf_kill _ _ _ W)) in H.
  apply kill_proof_other in H as [N H]. rewrite read_record. cbn [f_q]. rewrite N. auto.
Qed.

(** An effective mode permits only accesses and hulls that its refinement checker accepts. *)
Local Definition mode_agrees mode checker :=
  (forall i q, reuse_access mode i q = true -> reuse_access checker i q = true) /\
  (mode = RForward -> is_forward_mode checker = true).

(** Every exit fact resolves to a function-wide binding if its names qualify to cross an edge. *)
Local Definition indexed info (global : nmap fact) fa :=
  single_names info fa = true -> nm_find (f_q fa) global = Some fa.

(** A scan passes the refinement checker and exports facts with identifiable defining checks. *)
Local Lemma scan_refines mode once rep info st ins outs fs :
  scan mode once rep info st ins outs fs ->
  forall checker global proofs,
  mode_agrees mode checker -> st_wf info st ->
  (forall fa, In (checking fa) ins -> indexed info global fa) ->
  (forall fa, In fa (fs_facts st) ->
      indexed info global fa /\ read_proof global proofs (f_q fa) = Some fa) ->
  reuse_refines_insts_b checker info global proofs ins outs = true /\
  (forall fa, In fa fs -> indexed info global fa).
Proof.
  intros Trace. induction Trace; intros checker global proofs Modes W Orig Live.
  - split; [reflexivity|intros g I; exact (proj1 (Live g I))].
  - rewrite refines_same. destruct (fall_agrees _ _ rep i global proofs W (fun g H => proj2 (Live g H)))
      as [W' G]. apply IHTrace; auto.
    + intros fa H. apply Orig. now right.
    + intros g H. destruct (G g H) as [I L]. split; [apply Live; exact I|exact L].
  - assert (Non : heap_fact acc = None).
    { destruct H as [A| ->]; [exact (proj1 (reusable_noncheck _ _ _ (f_q fa) 0 fa A))|reflexivity]. }
    rewrite !refines_same. unfold record_check. rewrite Non.
    assert (K : heap_fact (checking fa) = Some fa) by (destruct fa; reflexivity).
    rewrite K. destruct (kept_agrees _ _ acc fa global proofs W (fun g H => proj2 (Live g H))) as [W' G].
    apply IHTrace; auto.
    + intros g I. apply Orig. right. now right.
    + intros g I. destruct (G g I) as [[->|J] L]; split; auto.
      * apply Orig. now left.
      * now apply Live.
  - destruct (covering_witness _ _ _ _ _ _ _ _ _ _ _ H2)
      as (j & g & B & Q & D & C).
    destruct (bucket_related _ _ _ _ _ _ _ _ W H0 H1 B) as [G Rel].
    destruct (Live _ G) as [_ Look]. destruct (wf_after _ acc _ W) as [W' I].
    destruct (IHTrace checker global proofs Modes W') as [Tail Exit].
    + intros f Hf. apply Orig. right. now right.
    + intros f Hf. apply Live, I, Hf.
    + split; [|exact Exit].
      pose proof (proj2 (reusable_noncheck _ _ _ q d fa H)) as Diff.
      destruct fa as [old p lo hi r al]. unfold checking in *. cbn [f_p f_q f_lo f_hi f_r f_al] in *.
      unfold reuse_refines_insts_b at 1. fold reuse_refines_insts_b. rewrite Diff.
      cbv beta iota zeta. rewrite (proj1 Modes _ _ H), (renamed_diff _ _ _ _ _ H).
      subst q. unfold read_proof in Look. rewrite Look, Rel, D, Z.eqb_refl.
      rewrite H3, Tail, !andb_true_r. cbn [andb].
      destruct C as [S|[M [O _]]]; [rewrite D in S; now rewrite S|].
      now rewrite (proj2 Modes M), O, orb_true_r.
Qed.

(** A phi can kill facts at block entry. Every surviving fact came from the incoming list. *)
Local Lemma phis_subset phs fs :
  incl (fold_left (fun live ph => match ph with Phi d _ _ => kill d live end) phs fs) fs.
Proof.
  apply (fold_members _ (fun live => incl live fs)); [apply incl_refl|].
  intros [d k ps] _ live I fa H. apply I. apply filter_In in H. tauto.
Qed.

(** A fact at block entry has single-definition names and came from a recorded exit. *)
Local Lemma entry_indexed info global exits edges phs :
  (forall l fs, nm_find l exits = Some fs -> forall fa, In fa fs -> indexed info global fa) ->
  forall fa, In fa (fold_left (fun live ph => match ph with Phi d _ _ => kill d live end) phs
           (filter (single_names info) (evidence_meet (map (edge_facts exits) edges)))) ->
  indexed info global fa /\ nm_find (f_q fa) global = Some fa.
Proof.
  intros Ex fa H. apply phis_subset in H. apply filter_In in H as [H S].
  enough (G : indexed info global fa) by auto.
  destruct edges as [|[l poll] es]; [contradiction|].
  cbn [map evidence_meet] in H. apply filter_In in H as [H _].
  unfold edge_facts in H. destruct poll; [contradiction|]. cbn in H.
  destruct (nm_find l exits) as [fs|] eqn:F; [exact (Ex _ _ F _ H)|contradiction].
Qed.

(** A pairwise boolean comparison accepts a list against itself when every element matches itself. *)
Local Lemma forall2_self {X} (p : X -> X -> bool) xs :
  (forall x, p x x = true) -> forall2b p xs xs = true.
Proof. intro H. induction xs; cbn [forall2b]; [reflexivity|now rewrite H, IHxs]. Qed.

(** Each block starts with facts from earlier exits and contributes its own exit for later blocks. *)
Local Lemma blocks_refine mode once rep info inc checker global bs exits :
  mode_agrees mode checker ->
  (forall b fa, In b bs -> In (checking fa) (b_insts b) -> indexed info global fa) ->
  (forall l fs, nm_find l exits = Some fs -> forall fa, In fa fs -> indexed info global fa) ->
  forall2b (reuse_refines_block_b checker info global) bs
    (reused_blocks mode once rep info inc exits bs) = true.
Proof.
  intro M. revert exits. induction bs as [|b bs IH]; intros exits Orig Ex; [reflexivity|].
  cbn [reused_blocks]. match goal with |- context [reused_insts _ _ _ _ (build_facts_state _ ?xs) _] =>
    set (entry := xs); destruct (reused_insts mode once rep info (build_facts_state info entry) (b_insts b))
        as [out facts] eqn:Run end.
  destruct (wf_build info entry) as [E W].
  destruct (scan_refines _ _ _ _ _ _ _ _ (walk_scan _ _ _ _ _ _ _ _ Run) checker global nm_empty M W)
    as [Check Exit].
  - intros fa I. apply (Orig b fa); [now left|exact I].
  - rewrite E. intros fa I. destruct (entry_indexed _ _ _ _ _ Ex fa I) as [Idx F].
    split; [exact Idx|unfold read_proof; now rewrite nm_find_empty].
  - cbn [forall2b]. apply andb_true_iff. split.
    + unfold reuse_refines_block_b. cbn [b_label b_phis b_insts b_jump].
      rewrite name_eqb_refl, term_eqb_refl, Check, forall2_self by (intro; apply term_eqb_refl).
      reflexivity.
    + apply IH.
      * intros bb fa I. apply Orig. now right.
      * intros l fs F. rewrite nm_find_add in F. destruct (name_eqb l (b_label b)).
        -- injection F as <-. exact Exit.
        -- exact (Ex _ _ F).
Qed.

(** Every heap check in a function contributes its fact to the function-wide list. *)
Local Lemma in_check_facts b fa bs :
  In b bs -> In (checking fa) (b_insts b) -> In fa (check_facts bs).
Proof.
  intros B I. apply in_flat_map. exists b. split; [exact B|].
  apply in_flat_map. exists (checking fa). split; [exact I|destruct fa; now left].
Qed.

(** All choices of effective mode preserve the block headers and satisfy the instruction checker. *)
Local Lemma func_refines md mode f :
  reuse_refines_item_b mode (IFunc f) (IFunc (reuse_checks_func md mode f)) = true.
Proof.
  unfold reuse_checks_func, reuse_refines_item_b.
  set (info := build_names_info f). set (inc := build_incoming (fn_blocks f)).
  set (global := global_checks info (fn_blocks f)).
  assert (B : forall m checker once rep, mode_agrees m checker ->
    forall2b (reuse_refines_block_b checker info global) (fn_blocks f)
             (reused_blocks m once rep info inc nm_empty (fn_blocks f)) = true).
  { intros. apply blocks_refine; auto.
    - intros bb fa I Check Single. apply (global_lookup f fa); [eapply in_check_facts; eauto|exact Single].
    - intros l fs E. rewrite nm_find_empty in E. discriminate. }
  assert (Ps : forall2b (fun a b : class * name =>
    class_eqb (fst a) (fst b) && name_eqb (snd a) (snd b)) (fn_params f) (fn_params f) = true).
  { apply forall2_self. intros [k n]. destruct k; cbn [fst snd class_eqb]; apply name_eqb_refl. }
  destruct mode; try destruct (setjmp_func f); cbn [fn_name fn_linkage fn_ret fn_params fn_blocks];
    rewrite name_eqb_refl, !term_eqb_refl, Ps; cbn [andb]; apply B;
    (split; [intros i n H; exact H|intro H; try discriminate; reflexivity]).
Qed.

(** The executable checker accepts every module produced by check reuse in every mode. *)
Theorem reuse_checks_refines_b : forall mode md,
  reuse_refines_module_b mode md (reuse_checks_module mode md) = true.
Proof.
  intros mode md. unfold reuse_checks_module, reuse_refines_module_b.
  generalize md at 1 3. intro items. induction items as [|it items IH]; [reflexivity|].
  cbn [map forall2b]. rewrite IH, andb_true_r. destruct it;
    first [apply func_refines|apply term_eqb_refl].
Qed.

(** ## Definitions after check reuse

    The validator collects the definitions of each temporary before it follows
    pointer flights. Deleting a check removes one definition. Redirecting a
    load retains its result name, class, and load type. *)

(** A load keeps its result and type when the pass redirects its access. *)
Inductive def_edit : def -> def -> Prop :=
| def_same x : def_edit x x
| def_scalar dst k t off old new shift :
    def_edit (DInst (Let dst k (RawLoad t off) [Tmp old]))
             (DInst (Let dst k (RawLoad t (off + shift)) [Tmp new]))
| def_pointer dst off es old new shift :
    def_edit (DInst (Let dst P (RawLoadPointer off es) [Tmp old]))
             (DInst (Let dst P (RawLoadPointer (off + shift) es) [Tmp new])).

(** Reading definitions for one name retains their order in the function. *)
Local Definition rows {X} (n : name) (xs : list (name * X)) :=
  map snd (filter (fun x => name_eqb n (fst x)) xs).

Local Lemma rows_app {X} n (xs ys : list (name * X)) :
  rows n (xs ++ ys) = rows n xs ++ rows n ys.
Proof. unfold rows. now rewrite filter_app, map_app. Qed.

(** Each row either keeps its definition, records a redirected load, or
    disappears when the pass deletes the check that defined the name. *)
Inductive row_edits (info : names_info) (n : name) : list def -> list def -> Prop :=
| rows_end : row_edits info n [] []
| rows_keep x y xs ys : def_edit x y -> row_edits info n xs ys ->
    row_edits info n (x :: xs) (y :: ys)
| rows_drop fa xs ys : f_q fa = n -> single_proof info n = true ->
    row_edits info n xs ys -> row_edits info n (DInst (checking fa) :: xs) ys.

Local Lemma rows_same info n xs : row_edits info n xs xs.
Proof. induction xs; constructor; auto using def_same. Qed.

Local Lemma rows_join info n xs ys xs' ys' :
  row_edits info n xs ys -> row_edits info n xs' ys' ->
  row_edits info n (xs ++ xs') (ys ++ ys').
Proof. intros H T. induction H; cbn [app]; eauto using rows_keep, rows_drop. Qed.

Local Definition inst_rows (i : inst) :=
  map (fun dk => (fst dk, DInst i)) (inst_temp_defs i).

Local Lemma scan_rows mode once rep info st ins outs exit_ n :
  scan mode once rep info st ins outs exit_ ->
  row_edits info n (rows n (flat_map inst_rows ins)) (rows n (flat_map inst_rows outs)).
Proof.
  intro T. induction T; cbn [flat_map]; rewrite ?rows_app.
  - constructor.
  - apply rows_join; auto using rows_same.
  - apply rows_join; [apply rows_same|]. apply rows_join; auto using rows_same.
  - assert (A : row_edits info n (rows n (inst_rows acc))
                                 (rows n (inst_rows (renamed_access acc q d)))).
    { destruct (reusable_shapes _ _ _ H) as
        [(dst & k0 & t & off & ->)|[(dst & off & es & ->)|(w & off & v & ->)]];
        unfold rows, inst_rows; cbn [inst_temp_defs renamed_access map filter fst snd];
        try destruct (name_eqb n dst); cbn [map snd]; repeat constructor. }
    change (rows n (inst_rows (checking fa))) with
      (map snd (if name_eqb n (f_q fa) then [(f_q fa,DInst (checking fa))] else [])).
    destruct (name_eqb n (f_q fa)) eqn:Eq; cbn [map snd app].
    + apply term_eqb_eq in Eq. subst n. apply rows_drop; auto.
      now apply rows_join.
    + now apply rows_join.
Qed.

Local Definition block_rows (b : block) :=
  map (fun ph => match ph with Phi d _ _ => (d, DPhi ph) end) (b_phis b)
  ++ flat_map inst_rows (b_insts b).

Local Lemma blocks_rows mode once rep info inc bs exits n :
  row_edits info n (rows n (flat_map block_rows bs))
    (rows n (flat_map block_rows (reused_blocks mode once rep info inc exits bs))).
Proof.
  revert exits. induction bs as [|b bs IH]; intro exits; [constructor|].
  cbn [reused_blocks]. destruct (reused_insts _ _ _ _ _ _) as [ins fs] eqn:E.
  cbn [flat_map]. rewrite !rows_app. apply rows_join; [|apply IH].
  unfold block_rows. cbn [b_phis b_insts]. rewrite !rows_app.
  apply rows_join; [apply rows_same|]. apply (scan_rows _ _ _ _ _ _ _ _ _ (walk_scan _ _ _ _ _ _ _ _ E)).
Qed.

(** The complete input and output definition tables follow the same edit
    rules as each block. Function parameters and phi nodes retain every row. *)
Local Lemma function_rows md mode f n :
  row_edits (build_names_info f) n (rows n (all_defs f))
    (rows n (all_defs (reuse_checks_func md mode f))).
Proof.
  unfold reuse_checks_func. destruct mode; try destruct (setjmp_func f);
    unfold all_defs; cbn [fn_params fn_blocks]; rewrite !rows_app;
    apply rows_join; first [apply rows_same | apply blocks_rows].
Qed.

Local Lemma rows_length {X} n (xs : list (name * X)) :
  length (rows n xs) = length (filter (fun x => name_eqb n (fst x)) xs).
Proof. unfold rows. apply length_map. Qed.

Local Lemma rows_length_keys {X Y} n (xs : list (name * X)) (ys : list (name * Y)) :
  map fst xs = map fst ys -> length (rows n xs) = length (rows n ys).
Proof.
  revert ys. induction xs as [|[k x] xs IH]; intros [|[j y] ys] E;
    cbn [map fst] in E; try discriminate; [reflexivity|].
  injection E as <- E. unfold rows. cbn [filter fst].
  destruct (name_eqb n k); cbn [map length]; [f_equal|]; exact (IH ys E).
Qed.

Local Lemma definition_keys f : map fst (all_defs f) = map fst (temp_defs f).
Proof.
  unfold all_defs, temp_defs. rewrite !map_app, !map_map. f_equal.
  induction (fn_blocks f) as [|b bs IH]; [reflexivity|].
  cbn [flat_map]. rewrite !map_app, IH, !map_map. f_equal. f_equal.
  - apply map_ext. intros [d k ps]. reflexivity.
  - induction (b_insts b) as [|i ins J]; [reflexivity|].
    cbn [flat_map]. rewrite !map_app, J, map_map. reflexivity.
Qed.

(** Reuse may drop a check, but can never increase the number of rows
    for any name. Thus it preserves the [[ssa]] definition count. *)
Local Lemma reuse_unique md mode f :
  fresh_temps nm_empty (map fst (temp_defs f)) = true ->
  fresh_temps nm_empty (map fst (temp_defs (reuse_checks_func md mode f))) = true.
Proof.
  assert (dec : forall x y : name, {x = y} + {x <> y}).
  { intros x y. destruct (name_eqb x y) eqn:E; [left; now apply term_eqb_eq|].
    right. intro Eq. subst. now rewrite name_eqb_refl in E. }
  assert (Count : forall n (ds : list (name * def)),
    count_occ dec (map fst ds) n = length (rows n ds)).
  { intros n ds. induction ds as [|[x d] ds IH]; [reflexivity|].
    unfold rows in *. cbn [map filter fst count_occ]. destruct (dec x n) as [->|Ne].
    - rewrite name_eqb_refl. cbn [map length]. now rewrite IH.
    - rewrite (proj2 (name_eqb_false n x) (not_eq_sym Ne)). exact IH. }
  rewrite !fresh_temps_spec, <- !definition_keys, !(NoDup_count_occ dec).
  intros H n. specialize (H n). rewrite Count in H |- *.
  eapply Nat.le_trans; [|exact H]. pose proof (function_rows md mode f n) as Edits.
  clear H. induction Edits; cbn [length]; lia.
Qed.

(** A deleted check accounts for the only row of its proof name in the
    original function, including definitions in other blocks. *)
Local Lemma single_rows f n : single_proof (build_names_info f) n = true ->
  length (rows n (all_defs f)) = 1%nat.
Proof.
  unfold single_proof. rewrite andb_true_iff, Nat.eqb_eq, build_def_count.
  intros [H _]. rewrite (rows_length_keys _ _ _ (definition_keys f)), rows_length. exact H.
Qed.

Local Definition only_row {X} (xs : list X) :=
  match xs with [x] => Some x | _ => None end.

Local Lemma lookup_single_rows n (ds : list (name * def)) :
  lookup n (filter (fun d => (length (rows (fst d) ds) =? 1)%nat) ds) =
  only_row (rows n ds).
Proof.
  assert (Q : forall xs : list (name * def), lookup n (filter (fun d => (length (rows (fst d) ds) =? 1)%nat) xs) =
    if (length (rows n ds) =? 1)%nat then hd_error (rows n xs) else None).
  { induction xs as [|[k d] xs IH]; [destruct (Nat.eqb _ 1); reflexivity|].
    assert (R : rows n ((k,d)::xs) = if name_eqb n k then d :: rows n xs else rows n xs).
    { unfold rows. cbn [filter fst]. destruct (name_eqb n k); reflexivity. }
    rewrite R.
    cbn [filter fst].
    destruct (name_eqb n k) eqn:E.
    - apply term_eqb_eq in E. subst k. destruct (Nat.eqb _ 1) eqn:C;
        cbn [lookup map snd hd_error]; rewrite ?name_eqb_refl; first [reflexivity | exact IH].
    - destruct (Nat.eqb (length (rows k ds)) 1); cbn [lookup]; rewrite ?E; exact IH. }
  rewrite Q. destruct (rows n ds) as [|x [|y xs]]; reflexivity.
Qed.

Local Lemma lookup_single f n :
  lookup n (single_definitions f) = only_row (rows n (all_defs f)).
Proof.
  unfold single_definitions. rewrite <- lookup_single_rows.
  f_equal. apply filter_ext. intro d. now rewrite rows_length.
Qed.

(** A deleted definition can only be a heap check. When a name survives,
    its unique definition changes only if the pass redirects its load. *)
Inductive lookup_edit (n : name) : option def -> option def -> Prop :=
| lookup_kept x y : def_edit x y -> lookup_edit n (Some x) (Some y)
| lookup_absent : lookup_edit n None None
| lookup_deleted fa : f_q fa = n -> lookup_edit n (Some (DInst (checking fa))) None.

Local Lemma rows_lookup info n xs ys : row_edits info n xs ys ->
  (single_proof info n = true -> length xs = 1%nat) ->
  lookup_edit n (only_row xs) (only_row ys).
Proof.
  intros E C. destruct (single_proof info n) eqn:S.
  - specialize (C eq_refl). destruct xs as [|x [|u xs]]; try discriminate.
    inversion E; subst; match goal with H : row_edits _ _ [] _ |- _ => inversion H; subst end;
      constructor; auto.
  - assert (K : Forall2 def_edit xs ys).
    { clear C. induction E; try congruence; constructor; auto. }
    destruct K; [constructor|]. destruct K; constructor; auto.
Qed.

(** The validator sees a change in a unique definition only when the pass
    redirects its defining load or deletes its defining check. *)
Local Lemma function_lookup md mode f n :
  lookup_edit n (lookup n (single_definitions f))
    (lookup n (single_definitions (reuse_checks_func md mode f))).
Proof.
  rewrite !lookup_single. apply (rows_lookup _ _ _ _ (function_rows md mode f n)).
  apply single_rows.
Qed.

(** The defining instruction of a unique temporary occurs in the function body. *)
Local Lemma once_instruction f n i : lookup n (single_definitions f) = Some (DInst i) ->
  exists b, In b (fn_blocks f) /\ In i (b_insts b).
Proof.
  intro Lk. apply lookup_some_in in Lk as (x & _ & H).
  unfold single_definitions in H. apply filter_In in H as [H _].
  unfold all_defs in H. apply in_app_or in H as [H|H].
  - apply in_map_iff in H as (p & E & _). discriminate.
  - apply in_flat_map in H as (b & B & H). exists b. split; [exact B|].
    apply in_app_or in H as [H|H].
    + apply in_map_iff in H as ([dst k ps] & E & _). discriminate.
    + apply in_flat_map in H as (ins & I & H).
      apply in_map_iff in H as (dk & E & _). congruence.
Qed.

(** ## Interval and pointer queries

    A redirected narrow load gives the same interval for its result. The
    validator follows pointer flights through the same base pointers on both
    sides of an edit because each flight reads its lower bound at class P. *)
Section Queries.
Variables (once once' : list (name * def)).
Hypothesis edits : forall n, lookup_edit n (lookup n once) (lookup n once').

Local Lemma edit_oi fuel v k dep m : oi once' fuel v k dep m = oi once fuel v k dep m.
Proof.
  revert v k dep m. induction fuel as [|fuel IH]; intros [n|c|g] k dep m;
    cbn [oi]; try reflexivity.
  destruct (memo_lookup n k m); [reflexivity|].
  destruct (dep <? 32); [|reflexivity].
  destruct (edits n) as [a b E| |fa F]; [destruct E|reflexivity|].
  - destruct x as [|ph|[dst cls o args| | | | | | | | | |]]; try reflexivity.
    destruct (name_eqb dst n && class_eqb cls k); [|reflexivity].
    rewrite (HalfCheckProof.op_interval_ext _ _ o args k m (fun v k m => IH v k (dep+1) m)).
    reflexivity.
  - destruct t; reflexivity.
  - reflexivity.
  - unfold checking. destruct (name_eqb (f_q fa) n && class_eqb A k); reflexivity.
Qed.

Local Lemma edit_interval v k : offset_interval once' v k = offset_interval once v k.
Proof. unfold offset_interval. now rewrite edit_oi. Qed.

Local Lemma edit_chain_go fuel p lo hi :
  guard_chain_go once' fuel p lo hi = guard_chain_go once fuel p lo hi.
Proof.
  revert p lo hi. induction fuel as [|fuel IH]; intros [n|c|g] lo hi;
    cbn [guard_chain_go]; try reflexivity. f_equal.
  destruct (edits n) as [a b E| |fa F]; [destruct E|reflexivity|reflexivity];
    try reflexivity. destruct x as [|ph|[|dst o args lw| | | | | | | | |]]; try reflexivity.
  destruct lw as [|base]; [reflexivity|]. destruct (flight_term o args base) as [[ov sg]|];
    [|reflexivity]. rewrite edit_interval. destruct (offset_interval once ov L) as [[l h]|];
    [|reflexivity]. destruct (sg =? 1); apply IH.
Qed.

Local Lemma edit_guard_chain p : guard_chain once' p = guard_chain once p.
Proof. unfold guard_chain. apply edit_chain_go. Qed.

Local Lemma edit_lower_chain fuel p base :
  lower_chain once' fuel p base = lower_chain once fuel p base.
Proof.
  revert p. induction fuel as [|fuel IH]; intros [n|c|g]; unfold lower_chain; fold lower_chain;
    try reflexivity. f_equal. destruct (edits n) as [a b E| |fa F];
    [destruct E|reflexivity|reflexivity]; try reflexivity.
  destruct x as [|ph|[|dst o args lw| | | | | | | | |]]; try reflexivity.
  destruct lw; [reflexivity|apply IH].
Qed.

Variable ptr : value -> Prop.
Hypothesis ptr_kept : forall n, ptr (Tmp n) -> once_has once' n = once_has once n.
Hypothesis flight_ptr : forall n dst o args base,
  lookup n once = Some (DInst (Flight dst o args (LowerOf base))) -> ptr base.

Local Lemma chain_pointers fuel p lo hi e :
  ptr p -> In e (guard_chain_go once fuel p lo hi) -> ptr (fst e).
Proof.
  revert p lo hi. induction fuel as [|fuel IH]; intros p lo hi P H;
    cbn [guard_chain_go] in H; destruct H as [<-|H]; auto; try contradiction.
  destruct p as [n| |]; try contradiction.
  destruct (lookup n once) as [[|ph|[|dst o args lw| | | | | | | | |]]|] eqn:Q;
    try contradiction. destruct lw as [|base]; [contradiction|].
  destruct (flight_term o args base) as [[ov sg]|]; [|contradiction].
  destruct (offset_interval once ov L) as [[l h]|]; [|contradiction].
  destruct (sg =? 1); eapply IH; [eapply flight_ptr; exact Q|exact H|eapply flight_ptr; exact Q|exact H].
Qed.

Local Lemma edit_exact_base e : ptr (fst e) -> exact_base once' e = exact_base once e.
Proof.
  destruct e as [[n| |] [lo hi]]; intro P; try reflexivity.
  unfold exact_base. now rewrite (ptr_kept n P).
Qed.

Local Opaque guard_chain_go.

Local Lemma edit_distance p base : ptr p ->
  pointer_distance once' p base = pointer_distance once p base.
Proof.
  intro P. unfold pointer_distance. rewrite !edit_guard_chain.
  assert (W : forall e, In e (guard_chain once p) -> ptr (fst e))
    by (intros e H; exact (chain_pointers 64 p 0 0 e P H)).
  revert W. generalize (guard_chain once p). intros xs W.
  induction xs as [|e xs IH]; [reflexivity|]. cbn [first_some].
  rewrite (edit_exact_base e) by (apply W; auto using in_eq).
  rewrite IH; [reflexivity|]. intros e0 H. apply W; auto using in_cons.
Qed.

Hypothesis span_ptr : forall n dst l h base,
  lookup n once = Some (DInst (Let dst W (SpanTest l h) [Tmp base])) -> ptr (Tmp base).
Hypothesis limit_ptr : forall n dst size base,
  lookup n once = Some (DInst (Let dst L (Limit size) [Tmp base])) -> ptr (Tmp base).

Local Ltac query_refl := cbv beta iota zeta; match goal with |- ?x = ?x => reflexivity end.

Local Lemma edit_guard p g lo hi :
  guard_covers once' p g lo hi = guard_covers once p g lo hi.
Proof.
  destruct g as [n| |]; [|reflexivity|reflexivity]. unfold guard_covers.
  pose proof (edits n) as E. remember (lookup n once) as a eqn:Q in E |- *.
  remember (lookup n once') as b in E |- *. destruct E as [x y D| |fa F];
    [destruct D|reflexivity|reflexivity]; try query_refl; try (destruct k; reflexivity). destruct x as [|ph|[dst k o args| | | | | | | | | |]]; try query_refl.
  destruct k; try query_refl. destruct o; try query_refl.
  destruct args as [|[base| |] [|]]; try query_refl.
  rewrite (ptr_kept base), edit_guard_chain; [reflexivity|eapply span_ptr; eauto].
Qed.

Local Lemma edit_limit p u lo hi :
  limit_covers once' p u lo hi = limit_covers once p u lo hi.
Proof.
  destruct u as [n| |]; [|reflexivity|reflexivity]. unfold limit_covers.
  pose proof (edits n) as E. remember (lookup n once) as a eqn:Q in E |- *.
  remember (lookup n once') as b in E |- *. destruct E as [x y D| |fa F];
    [destruct D|reflexivity|reflexivity]; try query_refl; try (destruct k; reflexivity). destruct x as [|ph|[dst k o args| | | | | | | | | |]]; try query_refl.
  destruct k; try query_refl. destruct o; try query_refl.
  destruct args as [|[base| |] [|]]; try query_refl.
  rewrite (ptr_kept base), edit_lower_chain; [reflexivity|eapply limit_ptr; eauto].
Qed.

(** Adding live facts can only add witnesses to the hull. Each original
    span has the same endpoints after the validator follows the edited flights. *)
Local Lemma edit_hull i q p lo al live live' :
  incl live live' -> (forall fa, In fa live -> ptr (f_p fa)) ->
  hull_covered i q p lo al live once = true ->
  hull_covered i q p lo al live' once' = true.
Proof.
  intros Sub P. unfold hull_covered.
  destruct (raw_access i) as [[[[proof x] off] need]|]; [|discriminate].
  destruct (access_size_align x) as [size aa].
  match goal with |- context [flat_map ?g live] =>
    match goal with |- context [flat_map ?g' live'] =>
      assert (S : incl (flat_map g live) (flat_map g' live'))
    end
  end.
  { intros span I. apply in_flat_map in I as (fa & F & I).
    apply in_flat_map. exists fa. split; [auto|].
    rewrite (edit_distance _ _ (P fa F)). exact I. }
  assert (Ex : forall (test : Z * Z * rights -> bool) xs ys,
    incl xs ys -> existsb test xs = true -> existsb test ys = true).
  { intros test xs ys Inc E. apply existsb_exists in E as (s & H & T).
    apply existsb_exists. exists s. auto. }
  destruct need; repeat rewrite andb_true_iff; intuition eauto.
Qed.

Local Lemma edit_renewable renews p lo hi al ql qh : ptr p ->
  hull_renewable renews once' p lo hi al ql qh =
  hull_renewable renews once p lo hi al ql qh.
Proof.
  intro P. unfold hull_renewable.
  destruct ql as [nl| |], qh as [nh| |]; try query_refl.
  destruct (lookup nl renews) as [[[[pl lol] hil] all]|]; try query_refl.
  destruct (lookup nh renews) as [[[[ph loh] hih] alh]|]; try query_refl.
  rewrite !(edit_distance p _ P). reflexivity.
Qed.

End Queries.
Local Opaque guard_chain pointer_distance offset_interval lower_chain guard_covers limit_covers
  hull_covered hull_renewable.

(** ## Block structure

    Reuse removes an instruction only when it redirects the access that
    follows it. Block labels, phi nodes and jumps keep their positions
    in the list of blocks. *)

Local Definition edited_block (source target : block) : Prop :=
  b_label target = b_label source /\ b_phis target = b_phis source /\
  b_jump target = b_jump source /\ exists mode once rep info st fs,
    scan mode once rep info st (b_insts source) (b_insts target) fs.

Local Definition edited_func (source target : func) : Prop :=
  fn_name target = fn_name source /\ fn_linkage target = fn_linkage source /\
  fn_ret target = fn_ret source /\ fn_params target = fn_params source /\
  Forall2 edited_block (fn_blocks source) (fn_blocks target).

Local Lemma block_layout mode once rep info inc bs exits :
  Forall2 edited_block bs (reused_blocks mode once rep info inc exits bs).
Proof.
  revert exits. induction bs as [|b bs IH]; intro exits; [constructor|].
  cbn [reused_blocks]. destruct (reused_insts _ _ _ _ _ _) as [ins fs] eqn:E.
  constructor; [|apply IH]. repeat split.
  eexists _, _, _, _, _, _. eapply walk_scan; exact E.
Qed.

Local Lemma function_layout md mode f : edited_func f (reuse_checks_func md mode f).
Proof.
  unfold reuse_checks_func. destruct mode; try destruct (setjmp_func f);
    repeat split; apply block_layout.
Qed.

Local Definition edited_item (a b : item) :=
  match a, b with IFunc f, IFunc g => edited_func f g | _, _ => a = b end.

Local Lemma module_layout md mode : Forall2 edited_item md (reuse_checks_module mode md).
Proof.
  unfold reuse_checks_module. generalize md at 1 3. intro xs. induction xs as [|it xs IH];
    constructor; auto. destruct it; first [apply function_layout|reflexivity].
Qed.

Local Lemma scan_existsb mode once rep info st ins outs exit_ test :
  scan mode once rep info st ins outs exit_ ->
  (forall fa acc q d, reuse_access mode acc (f_q fa) = true ->
    test (renamed_access acc q d) = (test (checking fa) || test acc)) ->
  existsb test outs = existsb test ins.
Proof.
  intros T Obs. induction T; cbn [existsb]; rewrite ?IHT; try reflexivity.
  rewrite (Obs _ _ _ _ H), orb_assoc. reflexivity.
Qed.

Local Lemma scan_forallb mode once rep info st ins outs exit_ test :
  scan mode once rep info st ins outs exit_ ->
  (forall fa acc q d, reuse_access mode acc (f_q fa) = true ->
    test (renamed_access acc q d) = (test (checking fa) && test acc)) ->
  forallb test outs = forallb test ins.
Proof.
  intros T Obs. induction T; cbn [forallb]; rewrite ?IHT; try reflexivity.
  rewrite (Obs _ _ _ _ H), andb_assoc. reflexivity.
Qed.

Local Lemma scan_flat_map {X} mode once rep info st ins outs exit_ (test : inst -> list X) :
  scan mode once rep info st ins outs exit_ ->
  (forall fa acc q d, reuse_access mode acc (f_q fa) = true ->
    test (renamed_access acc q d) = test (checking fa) ++ test acc) ->
  flat_map test outs = flat_map test ins.
Proof.
  intros T Obs. induction T; cbn [flat_map]; rewrite ?IHT; try reflexivity.
  rewrite (Obs _ _ _ _ H), app_assoc. reflexivity.
Qed.

Local Ltac inspect_access :=
  intros fa acc q shift Haccess; destruct (reusable_shapes _ _ _ Haccess) as
    [(dst & cls & t & off & ->)|[(dst & off & eff & ->)|(w & off & v & ->)]];
    first [reflexivity | destruct cls; reflexivity].

Local Ltac block_observation :=
  match goal with
  | H : exists mode once rep info st fs, scan mode once rep info st _ _ fs |- _ =>
    destruct H as (mode0 & once0 & rep0 & info0 & st0 & fs0 & T);
    first [eapply scan_existsb | eapply scan_forallb | eapply scan_flat_map];
    [exact T | inspect_access]
  end.

Local Lemma layout_variadic f g : edited_func f g -> variadic_func g = variadic_func f.
Proof.
  intros (_ & _ & Hr & _ & B). unfold variadic_func. rewrite Hr. f_equal.
  induction B as [|b c bs cs (_ & _ & _ & T) _ IH]; cbn [existsb]; [reflexivity|].
  rewrite IH. f_equal. block_observation.
Qed.

Local Lemma layout_setjmp f g : edited_func f g -> setjmp_func g = setjmp_func f.
Proof.
  intros (_ & _ & _ & _ & B). unfold setjmp_func.
  induction B as [|b c bs cs (_ & _ & _ & T) _ IH]; cbn [existsb]; [reflexivity|].
  rewrite IH. f_equal. block_observation.
Qed.

Local Lemma layout_extended f g : edited_func f g -> extended_crosses g = extended_crosses f.
Proof.
  intros (_ & _ & R & Ps & B). unfold extended_crosses. rewrite R, Ps. f_equal.
  induction B as [|b c bs cs (_ & Ph & _ & T) _ IH]; cbn [existsb]; [reflexivity|].
  rewrite IH, Ph. f_equal. f_equal. block_observation.
Qed.

Local Lemma layout_proof_classes f g : edited_func f g -> proof_class_defs g = proof_class_defs f.
Proof.
  intros (_ & _ & _ & Ps & B). unfold proof_class_defs. rewrite Ps. f_equal.
  induction B as [|b c bs cs (_ & Ph & _ & T) _ IH]; cbn [forallb]; [reflexivity|].
  rewrite IH, Ph. f_equal. f_equal. block_observation.
Qed.

Local Lemma layout_local_objects f g : edited_func f g -> local_objects g = local_objects f.
Proof.
  intros (_ & _ & _ & _ & B). unfold local_objects.
  induction B as [|b c bs cs (_ & _ & _ & T) _ IH]; cbn [flat_map]; [reflexivity|].
  rewrite IH. f_equal. block_observation.
Qed.

Local Lemma headers_map {X} (g : name -> jump -> X) bs cs : Forall2 edited_block bs cs ->
  map (fun b => g (b_label b) (b_jump b)) cs = map (fun b => g (b_label b) (b_jump b)) bs.
Proof.
  intro B. induction B as [|b c bs cs (L0 & _ & J & _) _ IH]; cbn [map]; congruence.
Qed.

Local Lemma layout_intervals bs cs : Forall2 edited_block bs cs ->
  block_intervals cs = block_intervals bs.
Proof.
  intro B. unfold block_intervals. enough (E : func_cfg cs = func_cfg bs) by now rewrite E.
  unfold func_cfg. destruct B as [|b c bs cs F B]; [reflexivity|].
  pose proof (Forall2_cons _ _ F B) as All. destruct F as (Lb & _).
  rewrite (headers_map (fun l j => (l,jump_succs j)) _ _ All).
  rewrite (headers_map (fun l _ => (l,@nil name)) _ _ All).
  rewrite !flat_map_concat_map,
    (headers_map (fun l j => map (fun s => (s,l)) (jump_succs j)) _ _ All), Lb.
  reflexivity.
Qed.

Local Lemma layout_polls f g : edited_func f g -> polls_every_cycle g = polls_every_cycle f.
Proof.
  intros (_ & _ & _ & _ & B). unfold polls_every_cycle.
  now rewrite (headers_map (fun l j => (l,map edge_label (filter (fun t => negb (is_poll t))
                                                        (jump_targets j)))) _ _ B).
Qed.

Local Lemma layout_incoming bs cs l : Forall2 edited_block bs cs -> incoming cs l = incoming bs l.
Proof.
  intro B. unfold incoming. rewrite !flat_map_concat_map.
  induction B as [|b c bs cs (Lb & _ & J & _) _ IH]; [reflexivity|].
  cbn [map concat]. rewrite !rev_app_distr, Lb, J, IH. reflexivity.
Qed.

Local Lemma layout_preds bs cs l : Forall2 edited_block bs cs -> preds_of cs l = preds_of bs l.
Proof.
  intro B. unfold preds_of. induction B as [|b c bs cs (Lb & _ & J & _) _ IH]; [reflexivity|].
  cbn [filter]. rewrite J. destruct (mem _ _); cbn [map]; congruence.
Qed.

Local Lemma layout_module_queries : forall md0 md1,
  Forall2 edited_item md0 md1 ->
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
    pose proof (layout_variadic f0 f1 Hit) as Hv.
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
    block_observation.
Qed.

Local Lemma layout_local_global : forall md0 md1 g,
  Forall2 edited_item md0 md1 -> local_global md1 g = local_global md0 g.
Proof.
  intros md0 md1 g H. destruct (layout_module_queries _ _ H) as (_ & _ & Hf & Hd & _).
  unfold local_global. rewrite Hf, Hd. reflexivity.
Qed.

Local Lemma layout_valid_data : forall md0 md1 n lk al its,
  Forall2 edited_item md0 md1 -> valid_data md1 n lk al its = valid_data md0 n lk al its.
Proof.
  intros md0 md1 n lk al its H.
  destruct (layout_module_queries _ _ H) as (_ & Hi & Hf & _ & _).
  unfold valid_data, data_names_ok, func_named.
  f_equal. f_equal.
  - destruct lk; try reflexivity.
    + destruct its as [|[| |f0| |] [|]]; try reflexivity. rewrite Hf. reflexivity.
    + rewrite (layout_local_global _ _ n H). reflexivity.
  - induction its as [|it rest IH]; simpl; [reflexivity|].
    destruct it; simpl; rewrite ?Hi, IH; reflexivity.
Qed.

Local Lemma layout_valid_alias : forall md0 md1 n lk tg,
  Forall2 edited_item md0 md1 -> valid_alias md1 n lk tg = valid_alias md0 n lk tg.
Proof.
  intros md0 md1 n lk tg H.
  destruct (layout_module_queries _ _ H) as (_ & _ & Hf & Hd & _).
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
    destruct (mem (fn_name f1) seen); [apply IH|].
    simpl. rewrite <- Hn, IH. f_equal. f_equal.
    induction Hbs as [|b0 b1 xs ys (_ & _ & _ & His) _ IHb]; simpl; [reflexivity|].
    rewrite IHb. f_equal. block_observation. }
  rewrite Hff. reflexivity.
Qed.

(** ## Instruction positions

    A retained instruction occupies one position in both blocks. A redirected
    access occupies one output position and comes from a pair of consecutive
    input instructions. The length of the input prefix therefore gives an
    order-preserving map from output positions to input positions. *)

Inductive slot :=
| Retain (i : inst)
| Redirect (fa : fact) (acc : inst) (q : name) (shift : Z).

Local Definition original s :=
  match s with Retain i => [i] | Redirect fa acc _ _ => [checking fa; acc] end.
Local Definition emitted s :=
  match s with Retain i => i | Redirect _ acc q d => renamed_access acc q d end.
Local Definition slot_ok info s :=
  match s with Retain _ => True | Redirect fa acc _ _ =>
    single_proof info (f_q fa) = true /\ exists m, reuse_access m acc (f_q fa) = true end.

Local Definition located_block := (block * list slot)%type.
Local Definition source_block (b : located_block) :=
  mkBlock (b_label (fst b)) (b_phis (fst b)) (flat_map original (snd b)) (b_jump (fst b)).
Local Definition target_block (b : located_block) :=
  mkBlock (b_label (fst b)) (b_phis (fst b)) (map emitted (snd b)) (b_jump (fst b)).
Local Definition slot_label (b : located_block) := b_label (fst b).

(** A temporary use count records each instruction once, even when two
    operands in the instruction read the same name. *)
Local Lemma inc_lookup n x m :
  count_of (inc_count m x) n = ((if name_eqb n x then 1 else 0) + count_of m n)%nat.
Proof.
  unfold inc_count, count_of. rewrite nm_find_add. destruct (name_eqb n x) eqn:E;
    [apply term_eqb_eq in E; subst x|]; destruct (nm_find n m); reflexivity.
Qed.

Local Lemma dedup_reads n ns seen m :
  count_of (fold_left inc_count (dedup_names seen ns) m) n =
    ((if negb (mem n seen) && mem n ns then 1 else 0) + count_of m n)%nat.
Proof.
  revert seen m. induction ns as [|x ns IH]; intros seen m.
  - cbn [dedup_names fold_left mem existsb]. now rewrite andb_false_r.
  - cbn [dedup_names]. destruct (mem x seen) eqn:S.
    + rewrite IH. change (mem n (x::ns)) with (name_eqb n x || mem n ns).
      destruct (name_eqb n x) eqn:E; [apply term_eqb_eq in E; subst x; now rewrite S|reflexivity].
    + cbn [fold_left]. rewrite IH, inc_lookup. change (mem n (x::ns)) with (name_eqb n x || mem n ns).
      change (mem n (x::seen)) with (name_eqb n x || mem n seen). destruct (name_eqb n x) eqn:E;
        [apply term_eqb_eq in E; subst x; now rewrite S|].
      destruct (negb (mem n seen) && mem n ns); reflexivity.
Qed.

Local Definition readers n (bs : list block) :=
  filter (fun i => mem n (inst_uses i)) (flat_map b_insts bs).

Local Lemma build_use_count f n :
  count_of (ni_uses (build_names_info f)) n = length (readers n (fn_blocks f)).
Proof.
  unfold build_names_info. destruct (fold_left _ _ (_,0%nat)). cbn [ni_uses].
  enough (B : forall bs m, count_of
    (fold_left (fun m b => fold_left (fun m i => fold_left inc_count
       (dedup_names [] (inst_uses i)) m) (b_insts b) m) bs m) n =
    (length (readers n bs) + count_of m n)%nat).
  { rewrite B. unfold count_of. now rewrite nm_find_empty, Nat.add_0_r. }
  induction bs as [|b bs IH]; intro m; [reflexivity|]. cbn [fold_left]. rewrite IH.
  unfold readers. cbn [flat_map]. rewrite filter_app,length_app.
  enough (K : forall ins m, count_of (fold_left (fun m i =>
    fold_left inc_count (dedup_names [] (inst_uses i)) m) ins m) n =
    (length (filter (fun i => mem n (inst_uses i)) ins) + count_of m n)%nat) by (rewrite K; lia).
  induction ins as [|i ins J]; intro m0; [reflexivity|].
  cbn [fold_left filter]. rewrite J, dedup_reads. cbn [mem existsb negb andb].
  destruct (mem n (inst_uses i)); cbn [length]; lia.
Qed.

(** A raw access names its proof among its temporary operands. *)
Local Lemma reusable_read m acc n : reuse_access m acc n = true -> mem n (inst_uses acc) = true.
Proof.
  intro H. apply mem_in. destruct (reusable_shapes _ _ _ H) as
    [(dst & k & t & off & ->)|[(dst & off & eff & ->)|(w & off & v & ->)]];
    cbn [inst_uses value_temps flat_map In app]; try tauto. destruct v; cbn; auto.
Qed.

Local Definition all_slots (ls : list located_block) := flat_map (@snd block (list slot)) ls.
Local Definition slot_member ls s := In s (all_slots ls).
Local Definition kept_name ls n :=
  forall fa acc q d, slot_member ls (Redirect fa acc q d) -> f_q fa <> n.

Local Lemma slot_in ls b s : In b ls -> In s (snd b) -> slot_member ls s.
Proof. intros B S. unfold slot_member, all_slots. apply in_flat_map. eauto. Qed.

Local Lemma slot_originals ls :
  flat_map b_insts (map source_block ls) = flat_map original (all_slots ls).
Proof.
  induction ls as [|[b ss] ls IH]; [reflexivity|].
  cbn [flat_map all_slots map snd source_block b_insts fst] in *.
  rewrite flat_map_app, IH. reflexivity.
Qed.

(** Counting rows that read a name gives a lower bound on the number of
    individual instructions that read it. *)
Local Lemma count_reading_slots test ss :
  (length (filter (fun s => existsb test (original s)) ss) <=
   length (filter test (flat_map original ss)))%nat.
Proof.
  induction ss as [|s ss IH]; [reflexivity|]. cbn [filter flat_map].
  rewrite filter_app, length_app. destruct (existsb test (original s)) eqn:E; cbn [length]; [|lia].
  apply existsb_exists in E as (i & B & T).
  assert (I : In i (filter test (original s))) by (apply filter_In; auto).
  destruct (filter test (original s)); [contradiction|cbn [length]; lia].
Qed.

Local Lemma read_slot_kept f ls s n :
  fn_blocks f = map source_block ls ->
  (forall z, slot_member ls z -> slot_ok (build_names_info f) z) ->
  slot_member ls s ->
  existsb (fun i => mem n (inst_uses i)) (original s) = true ->
  (forall fa acc q d, s = Redirect fa acc q d -> f_q fa <> n) ->
  kept_name ls n.
Proof.
  intros Layout Valid S Read Own fa acc q d Cut Eq. subst n.
  destruct (Valid _ Cut) as [Single [m Access]].
  assert (Other : existsb (fun i => mem (f_q fa) (inst_uses i)) (original (Redirect fa acc q d)) = true).
  { cbn [original existsb]. now rewrite (reusable_read _ _ _ Access), !orb_true_r. }
  assert (B := count_reading_slots (fun i => mem (f_q fa) (inst_uses i)) (all_slots ls)).
  unfold single_proof in Single. apply andb_true_iff in Single as [_ C].
  apply Nat.eqb_eq in C. rewrite build_use_count, Layout in C. unfold readers in C.
  rewrite slot_originals in C. rewrite C in B.
  exact (Own _ _ _ _ (singleton_members _ _ _ _ B S Cut Read Other) eq_refl).
Qed.

Local Lemma old_def_class f ls fa acc q d :
  fn_blocks f = map source_block ls -> slot_member ls (Redirect fa acc q d) ->
  In (f_q fa,A) (temp_defs f).
Proof.
  intros E H. apply in_flat_map in H as (b & B & Z0).
  eapply HalfCheckProof.inst_in_temp_defs with (blk := source_block b) (i := checking fa).
  - rewrite E. now apply in_map.
  - cbn [source_block b_insts]. apply in_flat_map. exists (Redirect fa acc q d). split; [exact Z0|now left].
  - reflexivity.
Qed.

Local Lemma ordinary_name f ls n k : fn_blocks f = map source_block ls ->
  temp_classes_ok (temp_defs f) = true -> k <> A ->
  valid_use (temp_defs f) k (Tmp n) = true -> kept_name ls n.
Proof.
  intros E C N Use fa acc q d Slot Eq. subst n.
  pose proof (HalfCheckProof.temp_classes_ok_lookup _ _ _ C (old_def_class _ _ _ _ _ _ E Slot)) as K.
  unfold valid_use in Use. rewrite K in Use. destruct k; cbn in Use; congruence.
Qed.

(** The output retains each input binding of a surviving name. It can
    remove bindings only from the proof class. *)
Local Lemma slot_definitions info n ss :
  (forall s, In s ss -> slot_ok info s) ->
  (forall fa acc q d, In (Redirect fa acc q d) ss -> f_q fa <> n) ->
  rows n (flat_map inst_temp_defs (map emitted ss)) =
  rows n (flat_map inst_temp_defs (flat_map original ss)).
Proof.
  induction ss as [|s ss IH]; intros K N; [reflexivity|].
  assert (T := IH (fun s H => K s (or_intror H)) (fun fa acc q d H => N fa acc q d (or_intror H))).
  destruct s as [i|fa acc q d]; cbn [map flat_map emitted original app]; rewrite !rows_app,T;
    [reflexivity|]. destruct (K _ (or_introl eq_refl)) as [_ [m X]].
  assert (F : name_eqb n (f_q fa) = false) by
    (apply name_eqb_false; intro Eq; exact (N _ _ _ _ (or_introl eq_refl) (eq_sym Eq))).
  change (rows n (inst_temp_defs (checking fa))) with
    (map snd (if name_eqb n (f_q fa) then [(f_q fa,A)] else [])).
  rewrite F. cbn [map app]. f_equal. destruct (reusable_shapes _ _ _ X) as
    [(dst & k & t & off & ->)|[(dst & off & eff & ->)|(w & off & v & ->)]]; reflexivity.
Qed.

Local Lemma slot_defs_in info ss :
  (forall s, In s ss -> slot_ok info s) ->
  incl (flat_map inst_temp_defs (map emitted ss)) (flat_map inst_temp_defs (flat_map original ss)).
Proof.
  intros K dk H. apply in_flat_map in H as (i & I & D).
  apply in_map_iff in I as (s & <- & I). apply in_flat_map.
  destruct s as [i|fa acc q d].
  - exists i. split; [apply in_flat_map; exists (Retain i); split; [exact I|now left]|exact D].
  - exists acc. split; [apply in_flat_map; exists (Redirect fa acc q d); split; [exact I|right; now left]|].
    destruct (K _ I) as [_ [m X]]. destruct (reusable_shapes _ _ _ X) as
      [(dst & k & t & off & ->)|[(dst & off & eff & ->)|(w & off & v & ->)]]; exact D.
Qed.

Local Lemma layout_classes f g ls :
  fn_blocks f = map source_block ls -> fn_blocks g = map target_block ls ->
  fn_params g = fn_params f -> (forall z, slot_member ls z -> slot_ok (build_names_info f) z) ->
  incl (temp_defs g) (temp_defs f) /\
  forall n, kept_name ls n -> rows n (temp_defs g) = rows n (temp_defs f).
Proof.
  intros E F P K. unfold temp_defs. rewrite E,F,P. split.
  - apply incl_app; [apply incl_appl, incl_refl|]. apply incl_appr.
    intros dk H. apply in_flat_map in H as (b & B & H). apply in_map_iff in B as (s & <- & B).
    apply in_flat_map. exists (source_block s); split; [now apply in_map|].
    apply in_app_or in H as [H|H]; apply in_or_app; [now left|right].
    eapply slot_defs_in; [intros z Z0; apply K; eapply slot_in; eauto|exact H].
  - intros n N. rewrite !rows_app. f_equal.
    assert (G : forall bs, incl bs ls ->
       rows n (flat_map (fun b => map (fun ph => match ph with Phi d k _ => (d,k) end) (b_phis b) ++
                     flat_map inst_temp_defs (b_insts b)) (map target_block bs)) =
       rows n (flat_map (fun b => map (fun ph => match ph with Phi d k _ => (d,k) end) (b_phis b) ++
                     flat_map inst_temp_defs (b_insts b)) (map source_block bs))).
    { induction bs as [|b bs IH]; intro I; [reflexivity|]. cbn [flat_map map].
      rewrite !rows_app, IH by (intros c C; apply I; now right).
      cbn [source_block target_block b_phis b_insts]. f_equal. f_equal.
      apply slot_definitions with (info := build_names_info f).
      - intros z Z0; apply K. eapply slot_in; [apply I; now left|exact Z0].
      - intros fa acc q d Z0; apply (N fa acc q d). eapply slot_in; [apply I; now left|exact Z0]. }
    apply G, incl_refl.
Qed.

Local Lemma lookup_rows {X} n (xs : list (name * X)) : lookup n xs = hd_error (rows n xs).
Proof.
  induction xs as [|[k x] xs IH]; [reflexivity|]. unfold rows in *. cbn [lookup filter fst].
  destruct (name_eqb n k); auto.
Qed.

Local Lemma once_count f n : once_has (single_definitions f) n =
  (length (rows n (temp_defs f)) =? 1)%nat.
Proof.
  unfold once_has. rewrite lookup_single, <- (rows_length_keys _ _ _ (definition_keys f)).
  destruct (rows n (all_defs f)) as [|d [|d' ds]]; reflexivity.
Qed.

(** Each queried instruction has valid operands at the classes of the
    input function. This supplies the pointer premises for the chain walks. *)
Local Definition body_types md f :=
  forall b i, In b (fn_blocks f) -> In i (b_insts b) -> valid_inst md (temp_defs f) i = true.

Local Lemma lookup_typed md f n i : body_types md f ->
  lookup n (single_definitions f) = Some (DInst i) -> valid_inst md (temp_defs f) i = true.
Proof. intros V E. destruct (once_instruction _ _ _ E) as (b & B & I). eapply V; eauto. Qed.

Local Lemma ptr_has md mode f :
  temp_classes_ok (temp_defs f) = true ->
  forall n, valid_use (temp_defs f) P (Tmp n) = true ->
  once_has (single_definitions (reuse_checks_func md mode f)) n = once_has (single_definitions f) n.
Proof.
  intros TC n Use. unfold once_has. pose proof (function_lookup md mode f n) as E.
  remember (lookup n (single_definitions f)) as a eqn:Old in E |- *.
  destruct E; try reflexivity.
  destruct (once_instruction _ _ _ (eq_sym Old)) as (b & B & I).
  pose proof (HalfCheckProof.inst_in_temp_defs _ _ _ _ _ _ _ B I eq_refl) as D.
  subst n. unfold valid_use in Use. rewrite (HalfCheckProof.temp_classes_ok_lookup _ _ _ TC D) in Use.
  discriminate.
Qed.

Local Lemma query_flight md f : body_types md f -> forall n dst o args p,
  lookup n (single_definitions f) = Some (DInst (Flight dst o args (LowerOf p))) ->
  valid_use (temp_defs f) P p = true.
Proof.
  intros V n dst o args p E. apply (lookup_typed md f) in E; auto.
  apply andb_true_iff in E. tauto.
Qed.

Local Lemma query_span md f : body_types md f -> forall n dst l h base,
  lookup n (single_definitions f) = Some (DInst (Let dst W (SpanTest l h) [Tmp base])) ->
  valid_use (temp_defs f) P (Tmp base) = true.
Proof.
  intros V n dst l h base E. apply (lookup_typed md f) in E; auto.
  cbn [valid_inst op_arg_classes combine forallb snd fst length andb] in E.
  repeat rewrite andb_true_iff in E. tauto.
Qed.

Local Lemma query_limit md f : body_types md f -> forall n dst size base,
  lookup n (single_definitions f) = Some (DInst (Let dst L (Limit size) [Tmp base])) ->
  valid_use (temp_defs f) P (Tmp base) = true.
Proof.
  intros V n dst size base E. apply (lookup_typed md f) in E; auto.
  cbn [valid_inst op_arg_classes combine forallb snd fst length andb] in E.
  repeat rewrite andb_true_iff in E. tauto.
Qed.

(** The incoming-edge index records every edge in the order the validator
    uses when it intersects the predecessors' exit facts. *)
Local Definition index_edges (m : nmap (list (name * bool))) l :=
  match nm_find l m with Some edges => edges | None => [] end.

Local Lemma incoming_index bs l : index_edges (build_incoming bs) l = incoming bs l.
Proof.
  unfold build_incoming, incoming.
  match goal with |- index_edges (fold_left ?step _ _) _ = rev (flat_map ?edges _) =>
    assert (H : forall xs m, index_edges (fold_left step xs m) l =
       rev (flat_map edges xs) ++ index_edges m l)
  end.
  { induction xs as [|b xs IH]; intro m; [reflexivity|].
    cbn [fold_left flat_map]. rewrite IH, rev_app_distr, <- app_assoc. f_equal.
    revert m. induction (jump_targets (b_jump b)) as [|e es J]; intro m; [reflexivity|].
    cbn [fold_left flat_map]. rewrite J, rev_app_distr, <- app_assoc. f_equal.
    unfold index_edges. rewrite nm_find_add, (name_eqb_sym l (edge_label e)).
    destruct (name_eqb (edge_label e) l) eqn:E; [apply term_eqb_eq in E; subst l|reflexivity].
    reflexivity. }
  rewrite H. unfold index_edges. now rewrite nm_find_empty, app_nil_r.
Qed.

(** A containing span preserves the access size, rights and alignment when
    its proof replaces the adjacent check. *)
Local Lemma subsumed_access mode acc fa g d :
  reuse_access mode acc (f_q fa) = true ->
  proof_use acc (f_q fa) (f_lo fa) (f_hi fa) (f_r fa) (f_al fa) = true ->
  subsumes (f_lo g) (f_hi g) (f_r g) (f_al g)
     (f_lo fa + d) (f_hi fa + d) (f_r fa) (f_al fa) = true ->
  covered_access (renamed_access acc (f_q g) d) (f_q g)
     (f_lo g) (f_hi g) (f_r g) (f_al g) = true.
Proof.
  intros X Pr S.
  assert (Shape : exists x off need,
      raw_access acc = Some (f_q fa,x,off,need) /\
      raw_access (renamed_access acc (f_q g) d) = Some (f_q g,x,off+d,need) /\
      covered_access acc (f_q fa) (f_lo fa) (f_hi fa) (f_r fa) (f_al fa) = true).
  { destruct (reusable_shapes _ _ _ X) as
      [(dst & k & t & off & ->)|[(dst & off & es & ->)|(w & off & v & ->)]];
      cbn [proof_use] in Pr; apply andb_true_iff in Pr as [C _];
      do 3 eexists; repeat split; first [reflexivity|exact C]. }
  destruct Shape as (x & off & need & Old & New & C).
  unfold covered_access in C |- *. rewrite Old in C. rewrite New.
  pose proof (proj2 (access_size_align_pos x)) as Pos. destruct (access_size_align x) as [sz aa].
  cbn [snd] in Pos. rewrite name_eqb_refl in C |- *. unfold subsumes in S.
  repeat rewrite andb_true_iff in S,C |- *.
  destruct S as (((((Al & Lo) & Hi) & Allow) & Div) & Delta).
  destruct C as ((((( _ & L0) & H0) & A0) & D0) & Rights).
  apply Z.ltb_lt in Al. apply Z.leb_le in Lo,Hi,L0,H0.
  apply Z.eqb_eq in Div,Delta,A0,D0.
  apply Z.mod_divide in Div,Delta,A0,D0; try lia.
  repeat split; try (apply Z.leb_le; lia).
  - apply Z.eqb_eq, Z.mod_divide; [lia|]. exact (Z.divide_trans _ _ _ A0 Div).
  - apply Z.eqb_eq, Z.mod_divide; [lia|].
    replace (off + d - f_lo g) with ((off - f_lo fa) + (f_lo fa + d - f_lo g)) by lia.
    apply Z.divide_add_r; [exact D0|]. exact (Z.divide_trans _ _ _ A0 Delta).
  - destruct (f_r g), (f_r fa), need; cbn [rights_allow] in *; congruence.
Qed.

(** ## Comparing positions within a block

    The validator compares instruction positions when it accepts a repeated
    getter or a stack-local access. Expanding each output slot to its input
    instructions preserves the order of every such comparison. *)

Local Fixpoint input_index (ss : list slot) (j : Z) : Z :=
  match ss with [] => j | s::tail =>
    if j <=? 0 then j else PizlonateProof.pos (original s) + input_index tail (j-1)
  end.

Local Lemma index_zero ss : input_index ss 0 = 0.
Proof. destruct ss; reflexivity. Qed.

Local Lemma index_nonnegative ss j : 0 <= j -> 0 <= input_index ss j.
Proof.
  revert j. induction ss as [|s ss IH]; intros j J; [exact J|].
  cbn [input_index]. destruct (j <=? 0) eqn:E; [exact J|].
  apply Z.leb_gt in E. specialize (IH (j-1) ltac:(lia)). pose proof (PizlonateProof.pos_nonneg (original s)). lia.
Qed.

Local Lemma index_strict ss j k : j < k -> input_index ss j < input_index ss k.
Proof.
  revert j k. induction ss as [|s ss IH]; intros j k Lt; [exact Lt|].
  cbn [input_index]. destruct (j <=? 0) eqn:J, (k <=? 0) eqn:K;
    first [apply Z.leb_le in J|apply Z.leb_gt in J];
    first [apply Z.leb_le in K|apply Z.leb_gt in K]; try lia.
  - pose proof (index_nonnegative ss (k-1) ltac:(lia)).
    assert (Z0 : 0 < PizlonateProof.pos (original s)) by (destruct s; compute; reflexivity).
    lia.
  - specialize (IH (j-1) (k-1) ltac:(lia)); lia.
Qed.

Local Lemma index_ltb ss j k : (input_index ss j <? input_index ss k) = (j <? k).
Proof.
  destruct (j <? k) eqn:E; [apply Z.ltb_lt in E; now apply Z.ltb_lt,index_strict|].
  apply Z.ltb_ge in E. apply Z.ltb_ge. destruct (Z.eq_dec j k) as [->|Ne]; [lia|].
  pose proof (index_strict ss k j ltac:(lia)); lia.
Qed.

Local Lemma index_prefix pre tail :
  input_index (pre ++ tail) (PizlonateProof.pos pre) = PizlonateProof.pos (flat_map original pre).
Proof.
  induction pre as [|s pre IH]; [apply index_zero|].
  cbn [app flat_map input_index]. rewrite PizlonateProof.pos_cons,PizlonateProof.pos_app.
  pose proof (PizlonateProof.pos_nonneg pre).
  rewrite (proj2 (Z.leb_gt (1 + PizlonateProof.pos pre) 0) ltac:(lia)). replace (1 + PizlonateProof.pos pre - 1)
    with (PizlonateProof.pos pre) by lia. now rewrite IH.
Qed.

Local Definition index_for (ls : list located_block) l :=
  match lookup l (map (fun b => (slot_label b,snd b)) ls) with
  | Some ss => input_index ss | None => fun z => z end.

Local Lemma index_block ls b : no_dups (map slot_label ls) = true -> In b ls ->
  index_for ls (slot_label b) = input_index (snd b).
Proof.
  intros ND B. unfold index_for. rewrite (PizlonateProof.lookup_unique _ _ (snd b)).
  - reflexivity.
  - rewrite map_map. now apply PizlonateProof.nodup_names.
  - apply in_map_iff. exists b. auto.
Qed.

Local Lemma index_for_lt ls l i j : (index_for ls l i <? index_for ls l j) = (i <? j).
Proof.
  unfold index_for. destruct (lookup l _) as [ss|]; [apply index_ltb|reflexivity].
Qed.

Local Definition getter_site := (name * Z * name * name)%type.
Local Definition move_getter ls (s : getter_site) : getter_site :=
  let '(l,j,d,g) := s in (l,index_for ls l j,d,g).

Local Definition getter md i : option (name * name) :=
  match i with Let d P Copy [Global g] => if local_global md g then Some (d,g) else None | _ => None end.

Local Fixpoint getters_at md l j (ins : list inst) : list getter_site :=
  match ins with [] => [] | i::tail =>
    let rest := getters_at md l (j+1) tail in
    match getter md i with Some (d,g) => (l,j,d,g)::rest | None => rest end
  end.

Local Definition getter_sites md f :=
  flat_map (fun b => getters_at md (b_label b) 0 (b_insts b)) (fn_blocks f).

Local Definition getter_filter doms once (sites : list getter_site) s :=
  let '(l,j,d,g) := s in
  if once_has once d && is_reachable doms l &&
     existsb (fun z => let '(l1,j1,_,g1) := z in name_eqb g1 g &&
       (if name_eqb l1 l then j1 <? j else dominates doms l1 l)) sites
  then [(d,g)] else [].

Local Lemma getters_form md f doms once :
  repeated_getters md f doms once =
  flat_map (getter_filter doms once (getter_sites md f)) (getter_sites md f).
Proof.
  unfold repeated_getters, getter_sites.
  match goal with |- context [flat_map ?g (fn_blocks f)] =>
    let Y := constr:(fun b => getters_at md (b_label b) 0 (b_insts b)) in
    enough (E : flat_map g (fn_blocks f) = flat_map Y (fn_blocks f)) by now rewrite E
  end.
  apply HalfCheckProof.flat_map_ext. intro b.
  match goal with |- snd (fold_left ?step ?xs _) = _ =>
    assert (K : forall ins j acc, snd (fold_left step ins (j,acc)) = acc ++ getters_at md (b_label b) j ins)
  end.
  { induction ins as [|i ins IH]; intros j acc; [now rewrite app_nil_r|].
    cbn [fold_left getters_at]. rewrite IH.
    destruct i as [dst cls o args| | | | | | | | | |]; try reflexivity.
    destruct cls; try reflexivity. destruct o; try reflexivity.
    destruct args as [|[| |g] [|]]; try reflexivity.
    unfold getter. destruct (local_global md g); [rewrite <- app_assoc|]; reflexivity. }
  apply (K _ 0 []).
Qed.

Local Lemma getter_rewrite md md' i : Forall2 edited_item md md' -> getter md' i = getter md i.
Proof.
  intro H. destruct i as [d k o args| | | | | | | | | |]; try reflexivity.
  destruct k; try reflexivity. destruct o; try reflexivity.
  destruct args as [|[| |g] [|]]; try reflexivity. unfold getter.
  now rewrite (layout_local_global _ _ _ H).
Qed.

Local Lemma getter_positions md md' ls info b pre ss :
  Forall2 edited_item md md' -> no_dups (map slot_label ls) = true -> In b ls ->
  snd b = pre ++ ss -> Forall (slot_ok info) ss ->
  getters_at md (slot_label b) (PizlonateProof.pos (flat_map original pre)) (flat_map original ss) =
  map (move_getter ls) (getters_at md' (slot_label b) (PizlonateProof.pos pre) (map emitted ss)).
Proof.
  intros Modules ND B. revert pre. induction ss as [|s ss IH]; intros pre Split K; [reflexivity|].
  inversion K as [|? ? Good Ks]; subst. specialize (IH (pre ++ [s])).
  rewrite <- app_assoc in IH. specialize (IH Split Ks).
  rewrite flat_map_app, !PizlonateProof.pos_app in IH.
  change (PizlonateProof.pos [s]) with 1 in IH.
  cbn [flat_map] in IH. rewrite app_nil_r in IH.
  destruct s as [i|fa acc q d].
  - cbn [flat_map original map app emitted getters_at] in IH |- *.
    change (PizlonateProof.pos [i]) with 1 in IH.
    rewrite IH, (getter_rewrite md md' i Modules).
    destruct (getter md i) as [[dst g]|]; [|reflexivity]. cbn [map move_getter].
    rewrite (index_block _ _ ND B), Split,index_prefix. reflexivity.
  - destruct Good as [_ [m X]]. change (PizlonateProof.pos (original (Redirect fa acc q d))) with 2 in IH.
    cbn [flat_map original map app emitted getters_at].
    replace (PizlonateProof.pos (flat_map original pre)+1+1) with
            (PizlonateProof.pos (flat_map original pre)+2) by lia.
    destruct (reusable_shapes _ _ _ X) as
      [(dst & k & t & off & ->)|[(dst & off & eff & ->)|(w & off & v & ->)]];
      try destruct k; exact IH.
Qed.

Local Lemma getter_origin md f l i d g : In (l,i,d,g) (getter_sites md f) ->
  exists b, In b (fn_blocks f) /\ In (Let d P Copy [Global g]) (b_insts b).
Proof.
  intro H. apply in_flat_map in H as (b & B & H).
  assert (K : forall ins j, In (l,i,d,g) (getters_at md (b_label b) j ins) ->
    In (Let d P Copy [Global g]) ins).
  { induction ins as [|x ins IH]; intros j I; [contradiction|]. cbn [getters_at] in I.
    destruct (getter md x) as [[dst sym]|] eqn:G; [destruct I as [E|I]|]; try (right; eapply IH; exact I).
    injection E as _ _ -> ->. left. unfold getter in G.
    destruct x; try discriminate. destruct k; try discriminate. destruct o; try discriminate.
    destruct args as [|[| |sym] [|]]; try discriminate.
    destruct (local_global md sym); congruence. }
  exists b. split; [exact B|eapply K; exact H].
Qed.

Local Lemma getter_destination md f l i d g : In (l,i,d,g) (getter_sites md f) ->
  In (d,P) (temp_defs f).
Proof.
  intro H. destruct (getter_origin _ _ _ _ _ _ H) as (b & B & I).
  eapply HalfCheckProof.inst_in_temp_defs; [exact B|exact I|reflexivity].
Qed.

Local Lemma flat_map_project {X Y Z0} (f : Y -> list Z0) (g : X -> Y) xs :
  flat_map f (map g xs) = flat_map (fun x => f (g x)) xs.
Proof. induction xs; cbn [flat_map map]; congruence. Qed.

Local Lemma flat_map_members {X Y} (p q : X -> list Y) xs :
  (forall x, In x xs -> p x = q x) -> flat_map p xs = flat_map q xs.
Proof.
  induction xs as [|x xs IH]; intro M; [reflexivity|]. cbn [flat_map].
  rewrite M by now left. rewrite IH; [reflexivity|intros; apply M; now right].
Qed.

(** A getter qualifies when another copy of the same global dominates it.
    Moving each instruction to its position in the input preserves the
    dominance test and the order of copies within a block. *)
Local Lemma layout_getters md md' f g ls doms :
  Forall2 edited_item md md' -> no_dups (map slot_label ls) = true ->
  fn_blocks f = map source_block ls -> fn_blocks g = map target_block ls ->
  (forall b, In b ls -> Forall (slot_ok (build_names_info f)) (snd b)) ->
  (forall d, In (d,P) (temp_defs f) -> once_has (single_definitions g) d = once_has (single_definitions f) d) ->
  repeated_getters md' g doms (single_definitions g) = repeated_getters md f doms (single_definitions f).
Proof.
  intros Modules ND F G K Once.
  assert (E : getter_sites md f = map (move_getter ls) (getter_sites md' g)).
  { unfold getter_sites. rewrite F,G.
    match goal with |- flat_map ?t (map source_block _) = map ?h (flat_map ?u (map target_block _)) =>
      enough (S : forall bs, incl bs ls -> flat_map t (map source_block bs) =
        map h (flat_map u (map target_block bs))) by apply (S ls (incl_refl ls)) end.
    induction bs as [|b bs IH]; intro H; [reflexivity|]. cbn [map flat_map]. rewrite map_app.
    f_equal; [|apply IH; intros z Z0; apply H; now right].
    apply (getter_positions md md' ls (build_names_info f) b [] (snd b) Modules ND
           (H b (in_eq _ _)) eq_refl (K b (H b (in_eq _ _)))). }
  rewrite !getters_form,E. rewrite flat_map_project.
  apply flat_map_members. intros [[[l j] dst] sym] I. unfold getter_filter.
  cbn [move_getter]. rewrite (Once dst).
  - rewrite PizlonateProof.exists_map'. f_equal.
    match goal with |- (if ?x then _ else _) = (if ?y then _ else _) =>
      enough (X : x = y) by now rewrite X end.
    f_equal. apply PizlonateProof.same_exists. intros [[[l1 j1] d1] g1] _.
    cbn [move_getter]. destruct (name_eqb l1 l) eqn:L1; [|reflexivity].
    apply term_eqb_eq in L1. subst l1. now rewrite index_for_lt.
  - eapply getter_destination. rewrite E. exact (in_map (move_getter ls) _ _ I).
Qed.

Local Definition pos {X} := @PizlonateProof.pos X.

Local Lemma slot_ok_member f ls :
  (forall b, In b ls -> Forall (slot_ok (build_names_info f)) (snd b)) ->
  forall z, slot_member ls z -> slot_ok (build_names_info f) z.
Proof.
  intros K z I. apply in_flat_map in I as (b & B & I).
  now apply (proj1 (Forall_forall _ _) (K b B)).
Qed.

Local Lemma slot_at ls b pre s tail : In b ls -> snd b = pre ++ s :: tail -> slot_member ls s.
Proof. intros B E. apply (slot_in _ _ _ B). rewrite E. apply in_or_app. right; now left. Qed.

(** Expanding a prefix gives the input index of a retained instruction. *)
Local Lemma before_slot ls b pre s tail : no_dups (map slot_label ls) = true ->
  In b ls -> snd b = pre ++ s::tail ->
  index_for ls (slot_label b) (pos pre) = pos (flat_map original pre).
Proof. intros ND B E. rewrite (index_block _ _ ND B), E. apply index_prefix. Qed.

Local Definition decl_at j ins :=
  flat_map (fun z => map (fun dk => (fst dk,fst z)) (PizlonateProof.alloc (snd z)))
    (PizlonateProof.numbered j ins).

Local Lemma decl_positions ls info b pre ss :
  no_dups (map slot_label ls) = true -> In b ls -> snd b = pre ++ ss -> Forall (slot_ok info) ss ->
  decl_at (pos (flat_map original pre)) (flat_map original ss) =
    map (fun e => (fst e,index_for ls (slot_label b) (snd e)))
        (decl_at (pos pre) (map emitted ss)).
Proof.
  intros ND B. revert pre. induction ss as [|s ss IH]; intros pre E K; [reflexivity|].
  inversion K as [|? ? Good Ks]; subst. specialize (IH (pre++[s])).
  rewrite <- app_assoc in IH. specialize (IH E Ks). unfold pos in IH.
  rewrite flat_map_app,!PizlonateProof.pos_app in IH.
  cbn [flat_map] in IH. rewrite app_nil_r in IH.
  change (PizlonateProof.pos [s]) with 1 in IH.
  destruct s as [i|fa acc q d].
  - change (PizlonateProof.pos (original (Retain i))) with 1 in IH.
    unfold decl_at in *. cbn [map flat_map original emitted app PizlonateProof.numbered].
    rewrite map_app. f_equal; [|exact IH]. destruct i; try reflexivity.
    cbn [PizlonateProof.alloc map fst snd]. now rewrite (before_slot _ _ _ _ _ ND B E).
  - destruct Good as [_ [m X]]. change (PizlonateProof.pos (original (Redirect fa acc q d))) with 2 in IH.
    unfold decl_at in *. cbn [map flat_map original emitted app PizlonateProof.numbered fst snd].
    replace (pos (flat_map original pre)+1+1) with (pos (flat_map original pre)+2) by lia.
    destruct (reusable_shapes _ _ _ X) as
      [(dst & k & t & off & ->)|[(dst & off & eff & ->)|(w & off & v & ->)]]; exact IH.
Qed.

Local Lemma lookup_move {X Y} (mv : X -> Y) n xs :
  lookup n (map (fun e => (fst e,mv (snd e))) xs) = option_map mv (lookup n xs).
Proof. induction xs as [|[k x] xs IH]; cbn [map fst snd lookup]; [reflexivity|].
  destruct (name_eqb n k); [reflexivity|exact IH]. Qed.

Local Lemma layout_locals md mode f ls :
  fn_blocks f = map source_block ls -> fn_blocks (reuse_checks_func md mode f) = map target_block ls ->
  (forall b, In b ls -> Forall (slot_ok (build_names_info f)) (snd b)) ->
  no_dups (map slot_label ls) = true -> valid_locals f = true -> valid_locals (reuse_checks_func md mode f) = true.
Proof.
  intros F G Good ND V. pose proof (function_layout md mode f) as L0.
  rewrite PizlonateProof.checked_locals_form in V |- *.
  unfold PizlonateProof.locals_for in *. rewrite (layout_local_objects _ _ L0),(layout_setjmp _ _ L0).
  rewrite F in V. rewrite G. destruct ls as [|entry ls]; [exact V|].
  cbn [map] in V |- *. repeat rewrite andb_true_iff in V |- *.
  destruct V as [[H1 H2] [Len V]]. split; [auto|].
  set (layout := entry::ls) in *. assert (B0 : In entry layout) by now left.
  pose proof (decl_positions layout (build_names_info f) entry [] _ ND B0 eq_refl (Good entry B0)) as Ds.
  change (PizlonateProof.declares PizlonateProof.alloc (b_insts (source_block entry)) =
    map (fun e => (fst e,index_for layout (slot_label entry) (snd e)))
      (PizlonateProof.declares PizlonateProof.alloc (b_insts (target_block entry)))) in Ds.
  rewrite Ds,length_map in Len. split; [exact Len|].
  rewrite forallb_forall in V |- *. intros c C.
  change (In c (map target_block layout)) in C. apply in_map_iff in C as (b & <- & B).
  specialize (V _ (in_map source_block _ _ B)).
  apply PizlonateProof.check_each_index. intros pre i rest Eq.
  destruct (PizlonateProof.local_target i) as [x|] eqn:Target; [|reflexivity].
  cbn [target_block b_insts] in Eq.
  destruct (PizlonateProof.map_split _ _ _ _ _ Eq) as (a & s & tail & Slots & -> & ->).
  assert (Z0 := slot_ok_member f layout Good _ (slot_at layout b a s tail B Slots)).
  destruct s as [i|fa acc q d].
  - cbn [emitted] in Target. change (PizlonateProof.declared_before
      (name_eqb (slot_label b) (slot_label entry))
      (PizlonateProof.declares PizlonateProof.alloc (b_insts (target_block entry))) (pos (map emitted a)) (Some x) = true).
    pose proof (proj1 (PizlonateProof.check_each_index _ _) V
      (flat_map original a) i (flat_map original tail) ltac:(cbn [source_block b_insts];
          rewrite Slots,flat_map_app; reflexivity)) as Old.
    cbv beta in Old. rewrite Target, Ds in Old. unfold PizlonateProof.declared_before in *.
    rewrite lookup_move in Old. destruct (lookup x _) as [j|]; [|discriminate].
    change (negb (name_eqb (slot_label b) (slot_label entry)) ||
      (index_for layout (slot_label entry) j <? pos (flat_map original a)) = true) in Old.
    rewrite (before_slot _ _ _ _ _ ND B Slots) in Old || rewrite <- (before_slot _ _ _ _ _ ND B Slots) in Old.
    rewrite PizlonateProof.pos_map. destruct (name_eqb (slot_label b) (slot_label entry)) eqn:L;
      [apply term_eqb_eq in L; rewrite L,index_for_lt in Old; exact Old|reflexivity].
  - destruct Z0 as [_ [m X]]. destruct (reusable_shapes _ _ _ X) as
      [(dst & k & t & off & ->)|[(dst & off & eff & ->)|(w & off & v & ->)]]; discriminate Target.
Qed.

(** ## Dominance of a reused proof

    Within a block, a retained check defines its proof before the access
    that reuses it. At a block boundary, the index admits a proof only
    when its name has a single definition and every predecessor carries
    the same fact. *)

Local Definition check_site f g fa l j :=
  (exists k, In (f_q fa,SAt l k,DInst (checking fa)) (def_positions f)) /\
  PizlonateProof.has_site (f_q fa) (SAt l j) (temp_sites g) /\ In (f_q fa,A) (temp_defs g).

Local Definition available_at f g doms l j fa :=
  exists src k, check_site f g fa src k /\
    (is_reachable doms l = true -> site_dominates doms l j (SAt src k) = true).

Local Lemma available_later f g doms l j k fa : j <= k ->
  available_at f g doms l j fa -> available_at f g doms l k fa.
Proof.
  intros Le (src & a & S & D). exists src,a. split; auto. intro R. specialize (D R).
  cbn [site_dominates] in D |- *. destruct (name_eqb src l); auto. apply Z.ltb_lt in D. apply Z.ltb_lt; lia.
Qed.

Local Definition use_bound g doms l j s :=
  match s with Retain _ => True | Redirect _ _ q _ =>
    In (q,A) (temp_defs g) /\ (is_reachable doms l = true ->
      dominated_use (temp_sites g) doms l j q = true) end.

Local Lemma available_use f g doms l j fa acc d old : available_at f g doms l j fa ->
  use_bound g doms l j (Redirect old acc (f_q fa) d).
Proof.
  intros (label0 & k & (_ & (ss & Find & Site) & C) & D). split; auto.
  intro R. unfold dominated_use. rewrite Find. apply existsb_exists; eauto.
Qed.

Local Definition placement f g l j ins outs :=
  forall fa pre tail pre' tail', ins = pre ++ checking fa :: tail ->
    outs = pre' ++ checking fa :: tail' -> check_site f g fa l (j+pos pre').

Local Lemma place_tail f g l j xs ys ins outs :
  placement f g l j (xs++ins) (ys++outs) -> placement f g l (j+pos ys) ins outs.
Proof.
  intros P fa pre tail pre' tail' -> ->.
  specialize (P fa (xs++pre) tail (ys++pre') tail' ltac:(now rewrite <- app_assoc)
                                                 ltac:(now rewrite <- app_assoc)).
  unfold pos in *. rewrite PizlonateProof.pos_app in P. now rewrite <- Z.add_assoc.
Qed.

Local Lemma fall_subset info rep i st : st_wf info st ->
  st_wf info (fall_state info rep i st) /\ incl (fs_facts (fall_state info rep i st)) (fs_facts st).
Proof.
  intro W. unfold fall_state. destruct (_ || _); [apply wf_after; exact W|].
  split; [apply wf_empty|intros fa H; contradiction].
Qed.

Local Lemma kept_subset info fa acc st : st_wf info st ->
  st_wf info (kept_state info fa acc st) /\ incl (fs_facts (kept_state info fa acc st)) (fa :: fs_facts st).
Proof.
  intros W. unfold kept_state. destruct (wf_kill _ _ (f_q fa) W) as [K Wk].
  destruct (wf_after _ acc _ (wf_add _ fa _ Wk)) as [Wa Incl]. split; auto.
  intros x H. apply Incl in H. unfold state_add in H. destruct (base_of _ _). cbn [fs_facts] in H.
  rewrite K in H. destruct H as [<-|H]; [now left|right; exact (proj2 (kill_proof_other _ _ _ H))].
Qed.

Local Definition bound_slots g doms l start ss :=
  forall pre s tail, ss = pre ++ s :: tail -> use_bound g doms l (start+pos pre) s.

Local Lemma bound_cons g doms l j s ss : use_bound g doms l j s ->
  bound_slots g doms l (j+1) ss -> bound_slots g doms l j (s::ss).
Proof.
  intros U K [|x pre] t tail E; injection E as <- E.
  - now rewrite Z.add_0_r.
  - unfold pos. rewrite PizlonateProof.pos_cons. replace (j+(1+PizlonateProof.pos pre))
      with ((j+1)+pos pre) by (unfold pos; lia). now apply (K pre _ tail).
Qed.

Local Lemma scan_sites f g doms l mode once rep info st ins outs fs :
  scan mode once rep info st ins outs fs -> forall j,
  st_wf info st -> placement f g l j ins outs ->
  (forall fa, In fa (fs_facts st) -> available_at f g doms l j fa) ->
  (exists ss, ins = flat_map original ss /\ outs = map emitted ss /\
              Forall (slot_ok info) ss /\ bound_slots g doms l j ss) /\
  (forall fa, In fa fs -> available_at f g doms l (j+pos outs) fa).
Proof.
  intro T. induction T; intros j W Place Live.
  - split; [exists []; repeat split; try constructor; intros [|x pre] s tail E; discriminate|].
    now rewrite Z.add_0_r.
  - destruct (fall_subset _ rep i _ W) as [W' Sub].
    destruct (IHT (j+1) W' (place_tail _ _ _ _ [i] [i] _ _ Place)) as [(ss & InS & OutS & K & Bound) Exit].
    + intros a I. eapply available_later; [|apply Live,Sub,I]; lia.
    + split; [exists (Retain i::ss); rewrite InS,OutS; repeat split; auto using bound_cons;
               try (constructor; [exact I|exact K]); apply bound_cons; [exact I|exact Bound]|].
      unfold pos. rewrite PizlonateProof.pos_cons. replace (j+(1+PizlonateProof.pos outs))
        with (j+1+pos outs) by (unfold pos; lia). exact Exit.
  - destruct (kept_subset _ fa acc _ W) as [W' Sub].
    pose proof (Place fa [] (acc::ins) [] (acc::outs) eq_refl eq_refl) as New.
    rewrite Z.add_0_r in New.
    destruct (IHT (j+2) W' (place_tail _ _ _ _ [checking fa;acc] [checking fa;acc] _ _ Place))
      as [(ss & InS & OutS & K & Bound) Exit].
    + intros a I. destruct (Sub _ I) as [<-|A0].
      * exists l,j. split; auto. intro R. cbn [site_dominates]. rewrite name_eqb_refl. apply Z.ltb_lt; lia.
      * eapply available_later; [|apply Live,A0]; lia.
    + split.
      * exists (Retain (checking fa)::Retain acc::ss). rewrite InS,OutS. split; [reflexivity|].
        split; [reflexivity|]. split; [repeat constructor; assumption|].
        apply bound_cons; [exact I|]. apply bound_cons; [exact I|]. replace (j+1+1) with (j+2) by lia. exact Bound.
      * unfold pos. rewrite !PizlonateProof.pos_cons. replace (j+(1+(1+PizlonateProof.pos outs)))
          with (j+2+pos outs) by (unfold pos; lia). exact Exit.
  - destruct (wf_after _ acc _ W) as [W' Sub].
    destruct (IHT (j+1) W' (place_tail _ _ _ _ [checking fa;acc] [renamed_access acc q d] _ _ Place))
      as [(ss & InS & OutS & K & Bound) Exit].
    + intros a I. eapply available_later; [|apply Live,Sub,I]; lia.
    + destruct (covering_witness _ _ _ _ _ _ _ _ _ _ _ H2) as (u & a & Bin & Q & _).
      destruct (bucket_related _ _ _ _ _ _ _ _ W H0 H1 Bin) as [A0 _].
      split.
      * exists (Redirect fa acc q d :: ss). rewrite InS,OutS. split; [reflexivity|].
        split; [reflexivity|]. split; [constructor; [split; eauto|exact K]|].
        apply bound_cons; [rewrite <- Q; eapply available_use,Live,A0|exact Bound].
      * unfold pos. rewrite PizlonateProof.pos_cons. replace (j+(1+PizlonateProof.pos outs))
          with (j+1+pos outs) by (unfold pos; lia). exact Exit.
Qed.

Local Lemma place_block f g b c : In b (fn_blocks f) -> In c (fn_blocks g) ->
  b_label c = b_label b -> placement f g (b_label b) 0 (b_insts b) (b_insts c).
Proof.
  intros B C L fa pre tail pre' tail' Eq Eq'. rewrite Z.add_0_l.
  assert (N : nth_error (b_insts b) (length pre) = Some (checking fa))
    by (rewrite Eq,nth_error_app2 by lia; now rewrite Nat.sub_diag).
  assert (N' : nth_error (b_insts c) (length pre') = Some (checking fa))
    by (rewrite Eq',nth_error_app2 by lia; now rewrite Nat.sub_diag).
  split; [exists (pos pre); apply (inst_position f b _ _ (f_q fa,A) B N (in_eq _ _))|].
  split.
  - rewrite <- L. exact (HalfCheckProof.temp_sites_has_inst _ _ _ _ _ _ _ C N').
  - eapply HalfCheckProof.inst_in_temp_defs; [exact C|exact (nth_error_In _ _ N')|reflexivity].
Qed.

Local Lemma single_site_block f g fa l j l' j' :
  single_names (build_names_info f) fa = true ->
  check_site f g fa l j -> check_site f g fa l' j' -> l=l'.
Proof.
  intros S [[k H] _] [[k' H'] _]. unfold single_names in S. apply andb_true_iff in S as [S _].
  rewrite build_def_count in S. apply Nat.eqb_eq in S.
  assert (One : length (rows (f_q fa) (all_defs f)) = 1%nat).
  { rewrite (rows_length_keys _ _ _ (definition_keys f)),rows_length. exact S. }
  assert (U : exists D, lookup (f_q fa) (single_definitions f) = Some D).
  { rewrite lookup_single. destruct (rows (f_q fa) (all_defs f)) as [|v [|v' vs]]; try discriminate; now exists v. }
  destruct U as (D & U). destruct (once_position _ _ _ U) as (s & _ & Unique).
  destruct (Unique _ _ H), (Unique _ _ H'). congruence.
Qed.

Local Definition exits_sites f g doms (ex : nmap (list fact)) :=
  forall l fs, nm_find l ex = Some fs -> forall fa, In fa fs ->
    exists src j, check_site f g fa src j /\
      (is_reachable doms l = true -> dominates doms src l = true).

Local Definition start_facts info ex (edges : list (name * bool)) (phs : list phi) :=
  fold_left (fun fs ph => match ph with Phi d _ _ => kill d fs end) phs
    (filter (single_names info) (evidence_meet (map (edge_facts ex) edges))).

Local Lemma entry_sites f g b0 bs doms b ex :
  fn_blocks f = b0::bs -> block_intervals (b0::bs) = Some doms ->
  no_dups (map b_label (b0::bs)) = true ->
  existsb (fun b => mem (b_label b0) (succ_labels (b_jump b))) (b0::bs) = false ->
  exits_sites f g doms ex -> forall fa, In fa (start_facts (build_names_info f) ex
    (incoming (b0::bs) (b_label b)) (b_phis b)) -> available_at f g doms (b_label b) 0 fa.
Proof.
  intros Blocks Inter ND NoIn Ex fa H. unfold start_facts in H. apply phis_subset in H.
  apply filter_In in H as [Meet Single].
  assert (All : forall pred poll, In (pred,poll) (incoming (b0::bs) (b_label b)) ->
    exists fs, nm_find pred ex = Some fs /\ In fa fs).
  { intros pred poll I. pose proof (evidence_meet_in _ _ _ Meet (in_map (edge_facts ex) _ _ I)) as F.
    unfold edge_facts in F. destruct poll; [contradiction|]. cbn [fst snd] in F.
    destruct (nm_find pred ex) as [fs|]; [eauto|contradiction]. }
  assert (Any : exists src j, check_site f g fa src j).
  { destruct (incoming (b0::bs) (b_label b)) as [|[p poll] es]; [contradiction|].
    destruct (All _ _ (in_eq _ _)) as (fs & E & I).
    destruct (Ex _ _ E _ I) as (src & k & Site & _). eauto. }
  destruct Any as (src & k & Site). exists src,k. split; auto. intro R.
  assert (Ne : b_label b <> b_label b0) by (intros E; rewrite E,(incoming_nil _ _ NoIn) in Meet; contradiction).
  destruct (dom_meet _ _ _ Inter _ src ND R Ne) as [D NotSelf].
  - intros p (bp & B & Label & Edge) Reach.
    destruct (jump_succs_target _ _ Edge) as (t & T & Et).
    pose proof (incoming_in _ _ _ B T) as Incoming. rewrite Et,Label in Incoming.
    destruct (All _ _ Incoming) as (fs & E & I).
    destruct (Ex _ _ E _ I) as (src' & k' & Site' & D).
    rewrite (single_site_block _ _ _ _ _ _ _ Single Site Site'). auto.
  - cbn [site_dominates]. now rewrite (proj2 (name_eqb_false _ _) NotSelf).
Qed.

Local Lemma blocks_sites mode once rep f g b0 bs doms :
  fn_blocks f = b0::bs -> block_intervals (b0::bs) = Some doms ->
  no_dups (map b_label (b0::bs)) = true ->
  existsb (fun b => mem (b_label b0) (succ_labels (b_jump b))) (b0::bs) = false ->
  forall todo ex, incl todo (fn_blocks f) -> exits_sites f g doms ex ->
  let outs := reused_blocks mode once rep (build_names_info f) (build_incoming (fn_blocks f)) ex todo in
  incl outs (fn_blocks g) ->
  exists ls, todo = map source_block ls /\ outs = map target_block ls /\
    (forall b, In b ls -> Forall (slot_ok (build_names_info f)) (snd b) /\
                        bound_slots g doms (slot_label b) 0 (snd b)).
Proof.
  intros Blocks Inter ND NoIn todo. induction todo as [|b todo IH]; intros ex Orig Ex.
  - intros outs Out. exists []; repeat split; contradiction.
  - cbn [reused_blocks]. set (info := build_names_info f). set (inc := build_incoming (fn_blocks f)).
    change (match nm_find (b_label b) inc with Some es => es | None => [] end) with (index_edges inc (b_label b)).
    fold (start_facts info ex (index_edges inc (b_label b)) (b_phis b)).
    set (entry := start_facts info ex (index_edges inc (b_label b)) (b_phis b)).
    destruct (reused_insts mode once rep info (build_facts_state info entry) (b_insts b)) as [ins fs] eqn:E.
    intro Out. set (c := mkBlock (b_label b) (b_phis b) ins (b_jump b)).
    assert (B : In b (fn_blocks f)) by (apply Orig; now left).
    assert (C : In c (fn_blocks g)) by (apply Out; now left).
    destruct (wf_build info entry) as [Fs W].
    destruct (scan_sites f g doms (b_label b) _ _ _ _ _ _ _ _ (walk_scan _ _ _ _ _ _ _ _ E)
      0 W (place_block f g b c B C eq_refl)) as [(ss & S0 & S1 & Ok & Bound) Exit].
    + rewrite Fs. unfold entry,inc,info. rewrite incoming_index,Blocks.
      apply (entry_sites _ _ _ _ _ _ _ Blocks Inter ND NoIn Ex).
    + destruct (IH (nm_add (b_label b) fs ex)) as (tail & T0 & T1 & Good).
      * intros h H. apply Orig. now right.
      * intros l fs' Find fa InF. rewrite nm_find_add in Find. destruct (name_eqb l (b_label b)) eqn:L0.
        -- apply term_eqb_eq in L0. subst l. injection Find as <-.
           destruct (Exit _ InF) as (src & k & Site & D). exists src,k. split; auto.
           intro R. specialize (D R). cbn [site_dominates] in D.
           destruct (name_eqb src (b_label b)) eqn:X; [apply term_eqb_eq in X; subst src|exact D].
           exact (dominates_refl _ _ _ Inter _ R).
        -- eapply Ex; eauto.
      * intros h H. apply Out. now right.
      * exists ((b,ss)::tail). split.
        -- cbn [map]. rewrite T0 at 1. f_equal. destruct b as [lbl ph insts j].
           cbn [source_block fst snd b_insts b_label b_phis b_jump] in *. now rewrite S0.
        -- split; [cbn [map]; rewrite <- T1; unfold target_block; cbn [fst snd]; unfold c; now rewrite S1|].
           intros z [<-|Z0]; [split; assumption|now apply Good].
Qed.

Local Lemma function_sites md mode f entry bs doms :
  fn_blocks f = entry::bs -> block_intervals (entry::bs) = Some doms ->
  no_dups (map b_label (entry::bs)) = true ->
  existsb (fun b => mem (b_label entry) (succ_labels (b_jump b))) (entry::bs) = false ->
  let g := reuse_checks_func md mode f in
  exists ls, fn_blocks f = map source_block ls /\ fn_blocks g = map target_block ls /\
    (forall b, In b ls -> Forall (slot_ok (build_names_info f)) (snd b) /\ bound_slots g doms (slot_label b) 0 (snd b)).
Proof.
  intros B I N E g.
  match goal with |- ?result => assert (K : forall m once rep, fn_blocks g =
    reused_blocks m once rep (build_names_info f) (build_incoming (fn_blocks f)) nm_empty (fn_blocks f) -> result) end.
  { intros m once rep G. destruct (blocks_sites m once rep _ g _ _ _ B I N E (fn_blocks f) nm_empty (incl_refl _))
      as (ls & L & Out & K).
    - intros l fs Find. rewrite nm_find_empty in Find; discriminate.
    - rewrite <- G. apply incl_refl.
    - exists ls. now rewrite G. }
  unfold g, reuse_checks_func in K |- *. destruct mode; try destruct (setjmp_func f);
    eapply K; reflexivity.
Qed.

(** The last instruction of a slot defines any result that survives.
    This index also sends the end of the output block to the end of the
    input block and sends the phi index to itself. *)
Local Definition source_index ls l j := index_for ls l (j+1)-1.
Local Definition source_site ls s :=
  match s with SParam => SParam | SAt l j => SAt l (source_index ls l j) end.

Local Lemma source_before ls doms l j s :
  site_dominates doms l (source_index ls l j) (source_site ls s) =
  site_dominates doms l j s.
Proof.
  destruct s as [|d k]; [reflexivity|]. cbn [site_dominates source_site].
  destruct (name_eqb d l) eqn:E; [apply term_eqb_eq in E; subst d|reflexivity].
  unfold source_index. generalize (index_for_lt ls l (k+1) (j+1)).
  destruct (_ - 1 <? _ - 1) eqn:A0, (k <? j) eqn:B; auto;
    destruct (index_for ls l (k+1) <? index_for ls l (j+1)) eqn:C, (k+1 <? j+1) eqn:D;
    try discriminate; repeat match goal with
    | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
    | H : (_ <? _) = false |- _ => apply Z.ltb_ge in H end; lia.
Qed.

Local Lemma slot_index ls b pre s tail : no_dups (map slot_label ls) = true ->
  In b ls -> snd b = pre ++ s::tail -> source_index ls (slot_label b) (pos pre) =
     pos (flat_map original pre) + pos (original s) - 1.
Proof.
  intros ND B E. unfold source_index.
  replace (pos pre+1) with (pos (pre++[s])) by (unfold pos; rewrite PizlonateProof.pos_app; reflexivity).
  rewrite (index_block _ _ ND B),E.
  replace (pre ++ s::tail) with ((pre++[s])++tail) by now rewrite <- app_assoc.
  rewrite index_prefix,flat_map_app. cbn [flat_map]. rewrite app_nil_r. unfold pos.
  now rewrite PizlonateProof.pos_app.
Qed.

Local Lemma end_index ls b : no_dups (map slot_label ls) = true -> In b ls ->
  source_index ls (slot_label b) (pos (snd b)) = pos (flat_map original (snd b)).
Proof.
  intros ND B. unfold source_index. rewrite (index_block _ _ ND B).
  match goal with |- ?x - 1 = ?y => enough (E : x = y+1) by lia end.
  induction (snd b) as [|s ss IH]; [reflexivity|].
  cbn [input_index flat_map]. unfold pos in *. rewrite PizlonateProof.pos_cons,PizlonateProof.pos_app.
  pose proof (PizlonateProof.pos_nonneg ss).
  rewrite (proj2 (Z.leb_gt (1+PizlonateProof.pos ss+1) 0) ltac:(lia)).
  replace (1+PizlonateProof.pos ss+1-1) with (PizlonateProof.pos ss+1) by lia. lia.
Qed.

Local Lemma transfer_site f g ls n s :
  fn_blocks f = map source_block ls -> fn_blocks g = map target_block ls ->
  fn_params g = fn_params f -> no_dups (map slot_label ls) = true ->
  (forall z, slot_member ls z -> slot_ok (build_names_info f) z) ->
  kept_name ls n -> PizlonateProof.has_site n s (temp_sites f) ->
  exists s', s = source_site ls s' /\ PizlonateProof.has_site n s' (temp_sites g).
Proof.
  intros F G Params ND K Kept Old.
  change (PizlonateProof.has_site n s (PizlonateProof.sites_for b_label b_phis b_insts inst_temp_defs
                                             (fn_params f) (fn_blocks f))) in Old.
  apply PizlonateProof.site_members in Old. unfold PizlonateProof.located in Old.
  enough (Y : exists s', s = source_site ls s' /\ PizlonateProof.located b_label b_phis b_insts
                            inst_temp_defs (fn_params g) (fn_blocks g) n s').
  { destruct Y as (s' & -> & Y). exists s'. split; [reflexivity|now apply PizlonateProof.site_members in Y]. }
  unfold PizlonateProof.located. rewrite Params,G. rewrite F in Old.
  destruct Old as [[-> H]|(x & B & S)].
  - exists SParam; auto.
  - apply in_map_iff in B as (b & <- & B).
    assert (B' := in_map target_block _ _ B).
    destruct S as [[-> Ph]|(pre & i & rest & k & E & Def & ->)].
    + exists (SAt (slot_label b) (-1)). split; [|right; exists (target_block b); auto].
      cbn [source_site]. unfold source_index. rewrite (index_block _ _ ND B),index_zero. reflexivity.
    + cbn [source_block b_insts] in E.
      destruct (PizlonateProof.flat_split _ _ _ _ _ E) as (a & z & tail & left0 & right0 & S & R & ->).
      assert (Z0 := slot_at _ _ _ _ _ B S). specialize (K _ Z0).
      exists (SAt (slot_label b) (pos a)). cbn [source_site].
      rewrite (slot_index _ _ _ _ _ ND B S).
      assert (D : In (n,k) (inst_temp_defs (emitted z)) /\
        pos (flat_map original a ++ left0) = pos (flat_map original a) + pos (original z) - 1).
      { destruct z as [u|fa acc q shift].
        - destruct left0 as [|v [|v' vs]]; try discriminate. injection R as -> _.
          split; [exact Def|rewrite app_nil_r; change (pos (original (Retain i))) with 1; lia].
        - destruct left0 as [|v [|v' [|v'' vs]]]; try discriminate.
          + injection R as <- _. destruct Def as [Eq|[]]. injection Eq as Eq _.
            exfalso; exact (Kept _ _ _ _ Z0 Eq).
          + injection R as <- <- _. split.
            * destruct K as [_ [m X]]. destruct (reusable_shapes _ _ _ X) as
                [(dst & cls & t & off & ->)|[(dst & off & eff & ->)|(w & off & v0 & ->)]]; exact Def.
            * unfold pos. rewrite PizlonateProof.pos_app. change (PizlonateProof.pos [checking fa]) with 1.
              change (PizlonateProof.pos (original (Redirect fa acc q shift))) with 2. lia. }
      destruct D as [D Index]. split; [apply f_equal; exact Index|]. right. exists (target_block b). split; auto. right.
      exists (map emitted a),(emitted z),(map emitted tail),k. cbn [target_block b_insts b_label].
      rewrite S,map_app. cbn [map]. rewrite PizlonateProof.pos_map. auto.
Qed.

Local Lemma inherited_use f g ls doms l j n :
  fn_blocks f = map source_block ls -> fn_blocks g = map target_block ls ->
  fn_params g = fn_params f -> no_dups (map slot_label ls) = true ->
  (forall z, slot_member ls z -> slot_ok (build_names_info f) z) ->
  kept_name ls n ->
  dominated_use (temp_sites f) doms l (source_index ls l j) n = true ->
  dominated_use (temp_sites g) doms l j n = true.
Proof.
  intros F G P N K Kept D. unfold dominated_use in D |- *.
  destruct (nm_find n (temp_sites f)) as [ss|] eqn:E; [|discriminate].
  apply existsb_exists in D as (s & S & D).
  destruct (transfer_site _ _ _ _ _ F G P N K Kept (ex_intro _ ss (conj E S))) as (s' & -> & (ss' & -> & I)).
  apply existsb_exists. exists s'. now rewrite source_before in D.
Qed.

(** A jump or a phi reads an ordinary value in a valid function. Its
    operands therefore keep their definitions when the pass deletes a proof. *)
Local Lemma combine_nth {X Y} (xs : list X) (ys : list Y) ix x y :
  nth_error xs ix = Some x -> nth_error ys ix = Some y -> In (x,y) (combine xs ys).
Proof.
  revert xs ys. induction ix; intros [|a xs] [|b ys] E F;
    cbn [nth_error] in E,F; try discriminate; cbn [combine In]; intuition congruence || eauto.
Qed.

Local Lemma jump_kept f ls b :
  fn_blocks f = map source_block ls -> temp_classes_ok (temp_defs f) = true ->
  (match fn_ret f with RTuple ks => (length ks =? 2)%nat &&
      forallb (fun k => existsb (class_eqb k) [L;P;Single;Double]) ks
     | RClass k => any_class k | RVoid => true | RData => true end) = true ->
  valid_jump f (temp_defs f) (b_jump b) = true -> forall n, In n (jump_uses (b_jump b)) -> kept_name ls n.
Proof.
  intros F TC R V n U. destruct (b_jump b) as [|v t u|v|vs| |]; try contradiction.
  - destruct v as [x| |]; try contradiction. destruct U as [<-|[]].
    apply andb_true_iff in V as [V _]. apply andb_true_iff in V as [V _].
    apply (ordinary_name _ _ _ W F TC); [discriminate|exact V].
  - destruct v as [x| |]; try contradiction. destruct U as [<-|[]].
    cbn [valid_jump] in V. destruct (fn_ret f) as [k| |ks|]; try discriminate.
    + eapply ordinary_name; [exact F|exact TC| |exact V]. intros ->; discriminate.
    + eapply ordinary_name; [exact F|exact TC| |exact V]. discriminate.
  - cbn [valid_jump] in V. destruct (fn_ret f) as [k| |ks|]; try discriminate.
    apply andb_true_iff in V as [Len V]. apply Nat.eqb_eq in Len.
    apply andb_true_iff in R as [_ R]. cbn [jump_uses] in U.
    apply in_flat_map in U as ([x| |] & Use & H); try contradiction. destruct H as [<-|[]].
    apply In_nth_error in Use as (ix & X).
    destruct (nth_error ks ix) as [cls|] eqn:C.
    + rewrite forallb_forall in V,R. pose proof (R _ (nth_error_In _ _ C)) as T.
      apply (ordinary_name _ _ _ cls F TC); [intros ->; discriminate|].
      apply (V (cls,Tmp x)).
      eapply combine_nth; eauto.
    + apply nth_error_None in C. apply nth_error_Some in X || assert (ix < length vs)%nat by
          (apply nth_error_Some; congruence). lia.
Qed.

Local Definition last_input s := match s with Retain i => i | Redirect _ acc _ _ => acc end.
Local Definition leading s := match s with Retain _ => [] | Redirect fa _ _ _ => [checking fa] end.
Local Lemma input_split s : original s = leading s ++ [last_input s].
Proof. destruct s; reflexivity. Qed.

Local Lemma input_position ls b pre s tail : no_dups (map slot_label ls) = true -> In b ls ->
  snd b = pre ++ s::tail -> source_index ls (slot_label b) (pos pre) = pos (flat_map original pre ++ leading s).
Proof.
  intros ND B E. rewrite (slot_index _ _ _ _ _ ND B E). unfold pos.
  rewrite PizlonateProof.pos_app,input_split,PizlonateProof.pos_app.
  change (PizlonateProof.pos [last_input s]) with 1. lia.
Qed.

Local Lemma input_member f ls s i : fn_blocks f = map source_block ls ->
  slot_member ls s -> In i (original s) -> exists b, In b (fn_blocks f) /\ In i (b_insts b).
Proof.
  intros E S I. apply in_flat_map in S as (b & B & S). exists (source_block b).
  split; [rewrite E; now apply in_map|apply in_flat_map; eauto].
Qed.

Local Lemma typed_slot_reads md f ls s n :
  fn_blocks f = map source_block ls -> temp_classes_ok (temp_defs f) = true -> body_types md f ->
  (forall z, slot_member ls z -> slot_ok (build_names_info f) z) -> slot_member ls s ->
  In n (inst_uses (emitted s)) ->
  (kept_name ls n /\ In n (inst_uses (last_input s))) \/
  match s with Redirect _ _ q _ => n = q | _ => False end.
Proof.
  intros F TC V K S U. destruct s as [i|fa acc q d].
  - left. split; auto. eapply read_slot_kept; [exact F|exact K|exact S| |discriminate].
    cbn [original existsb]. rewrite orb_false_r. now apply mem_in.
  - destruct (K _ S) as [_ [m X]]. cbn [emitted last_input] in *.
    destruct (reusable_shapes _ _ _ X) as
      [(dst & cls & t & off & ->)|[(dst & off & eff & ->)|(w & off & v & ->)]].
    + destruct U as [<-|[]]. auto.
    + destruct U as [<-|[]]. auto.
    + destruct v as [x| |]; cbn [renamed_access inst_uses value_temps flat_map app In] in U;
        intuition subst; auto.
      left. split; [|now left].
      destruct (input_member f ls _ _ F S (in_cons _ _ _ (in_eq _ _))) as (b & B & I).
      specialize (V _ _ B I). cbn [valid_inst] in V.
      destruct (width_value_ok w) as [cls|] eqn:W; [|discriminate].
      apply andb_true_iff in V as [V _]. apply (ordinary_name _ _ _ cls F TC); auto.
      destruct w; try discriminate W; injection W as <-; discriminate.
Qed.

Local Lemma phi_kept f ls b d k pairs p n :
  fn_blocks f = map source_block ls -> temp_classes_ok (temp_defs f) = true ->
  proof_class_defs f = true -> In b (fn_blocks f) -> In (Phi d k pairs) (b_phis b) ->
  valid_phi (temp_defs f) (preds_of (fn_blocks f) (b_label b)) (Phi d k pairs) = true ->
  In (p,Tmp n) pairs -> kept_name ls n.
Proof.
  intros F TC Cl B Ph V Pair. unfold proof_class_defs in Cl. apply andb_true_iff in Cl as [_ Cl].
  rewrite forallb_forall in Cl. specialize (Cl _ B). apply andb_true_iff in Cl as [Cl _].
  rewrite forallb_forall in Cl. specialize (Cl _ Ph). apply andb_true_iff in V as [_ V].
  rewrite forallb_forall in V. apply (ordinary_name _ _ _ k F TC); [intros ->; discriminate|exact (V _ Pair)].
Qed.

Local Definition ret_ok f :=
  match fn_ret f with RTuple ks => (length ks =? 2)%nat &&
    forallb (fun k => existsb (class_eqb k) [L;P;Single;Double]) ks
  | RClass k => any_class k | RVoid => true | RData => true end.

Local Lemma block_input_types md f :
  forallb (valid_block md f (temp_defs f)) (fn_blocks f) = true -> body_types md f.
Proof.
  intros V b i B I. rewrite forallb_forall in V. specialize (V _ B).
  unfold valid_block in V. repeat rewrite andb_true_iff in V.
  destruct V as [[[Ph Inst] J] _]. now apply (proj1 (forallb_forall _ _) Inst).
Qed.

(** Each output use either inherits the dominance of its input use or names
    the earlier check selected by the pass. Phi inputs use the exit position
    of their predecessor block. *)
Local Lemma layout_domination md f g doms ls :
  fn_blocks f = map source_block ls -> fn_blocks g = map target_block ls -> fn_params g = fn_params f ->
  no_dups (map slot_label ls) = true -> temp_classes_ok (temp_defs f) = true -> proof_class_defs f = true ->
  ret_ok f = true -> forallb (valid_block md f (temp_defs f)) (fn_blocks f) = true ->
  (forall b, In b ls -> Forall (slot_ok (build_names_info f)) (snd b) /\ bound_slots g doms (slot_label b) 0 (snd b)) ->
  definitions_dominate f doms = true -> definitions_dominate g doms = true.
Proof.
  intros F G Params ND TC Cl Ret V Good Old.
  pose proof (block_input_types _ _ V) as Types.
  assert (K : forall z, slot_member ls z -> slot_ok (build_names_info f) z)
    by (apply slot_ok_member; intros; now apply Good).
  pose proof (inherited_use f g ls doms) as Transfer.
  change (PizlonateProof.dom_check b_label b_phis b_insts b_jump inst_uses (temp_sites f) doms (fn_blocks f) = true) in Old.
  change (PizlonateProof.dom_check b_label b_phis b_insts b_jump inst_uses (temp_sites g) doms (fn_blocks g) = true).
  unfold PizlonateProof.dom_check in *. rewrite F,map_map,forallb_forall in Old.
  rewrite G,map_map,forallb_forall. intros y Y. apply in_map_iff in Y as (b & <- & B).
  specialize (Old _ (in_map source_block _ _ B)).
  assert (B0 : In (source_block b) (fn_blocks f)) by (rewrite F; now apply in_map).
  rewrite forallb_forall in V. specialize (V _ B0). unfold valid_block in V.
  repeat rewrite andb_true_iff in V. destruct V as [[[Ph Inst] Jump] _].
  change (b_label (source_block b)) with (slot_label b) in *. change (b_label (target_block b)) with (slot_label b).
  destruct (negb (is_reachable doms (slot_label b))) eqn:R; [reflexivity|].
  apply negb_false_iff in R. apply andb_true_iff in Old as [Uses Phis]. apply andb_true_iff. split.
  - apply PizlonateProof.scan_spec in Uses as [At End]. apply PizlonateProof.scan_spec. split.
    + intros pre i rest n E Read. cbn [target_block b_insts] in E.
      destruct (PizlonateProof.map_split _ _ _ _ _ E) as (a & s & tail & S & -> & ->).
      rewrite PizlonateProof.pos_map,Z.add_0_l.
      destruct (typed_slot_reads _ _ _ _ _ F TC Types K (slot_at ls b a s tail B S) Read) as [[Kept Input]|New].
      * apply Transfer; auto. change (PizlonateProof.pos a) with (pos a). rewrite (input_position _ _ _ _ _ ND B S).
        specialize (At (flat_map original a ++ leading s) (last_input s) (flat_map original tail) n).
        rewrite Z.add_0_l in At. apply At; auto. cbn [source_block b_insts].
        rewrite S,flat_map_app. cbn [flat_map]. rewrite input_split,!app_assoc.
        now rewrite <- app_assoc.
      * pose proof (proj2 (Good _ B) _ _ _ S) as U. destruct s; [contradiction|].
        subst. rewrite Z.add_0_l in U. now apply U.
    + intros n J. rewrite Z.add_0_l. cbn [target_block b_insts]. rewrite PizlonateProof.pos_map.
      apply Transfer; auto.
      * eapply jump_kept; [exact F|exact TC|exact Ret|exact Jump|exact J].
      * change (PizlonateProof.pos (snd b)) with (pos (snd b)). rewrite (end_index _ _ ND B). exact (End _ J).
  - rewrite forallb_forall in Phis,Ph |- *. intros [d k pairs] Hph.
    specialize (Phis _ Hph). specialize (Ph _ Hph).
    unfold PizlonateProof.phi_uses_ok in *. rewrite forallb_forall in Phis |- *.
    intros [p v] Hpair. specialize (Phis _ Hpair). cbn [fst snd] in Phis |- *.
    destruct v as [n| |]; try reflexivity. destruct (is_reachable doms p); [|reflexivity].
    pose proof (PizlonateProof.ends_pair slot_label
      (fun z => PizlonateProof.pos (b_insts (source_block z)))
      (fun z => PizlonateProof.pos (b_insts (target_block z))) ls p) as Ends.
    cbv zeta beta in Ends.
    match type of Phis with context [nm_find p ?m0] =>
      match goal with |- context [nm_find p ?m1] =>
        change (match nm_find p m0, nm_find p m1 with
          | None,None => True
          | Some x,Some y => exists z, In z ls /\ slot_label z=p /\
             x=PizlonateProof.pos (b_insts (source_block z)) /\ y=PizlonateProof.pos (b_insts (target_block z))
          | _,_ => False end) in Ends;
        destruct (nm_find p m0) as [oldend|], (nm_find p m1) as [newend|]; try contradiction; try reflexivity end end.
    destruct Ends as (z & Z0 & <- & -> & ->). cbn [target_block b_insts].
    rewrite PizlonateProof.pos_map. apply Transfer; auto.
    + eapply phi_kept; eauto.
    + change (PizlonateProof.pos (snd z)) with (pos (snd z)). now rewrite (end_index _ _ ND Z0).
Qed.

(** ## Operand classes

    A retained instruction keeps the classes of the temporaries it reads.
    A redirected access reads the proof supplied by its retained check.
    The original and output functions assign that proof class A. *)

Local Lemma temps_operand vs n : In n (value_temps vs) <-> In (Tmp n) vs.
Proof.
  unfold value_temps. induction vs as [|[x|c|g] vs IH]; cbn [flat_map app In];
    intuition congruence.
Qed.

Local Lemma use_agrees ds es k v :
  (forall n, v = Tmp n -> lookup n es = lookup n ds) -> valid_use es k v = valid_use ds k v.
Proof. intro L0. destruct v; [unfold valid_use; now rewrite L0|reflexivity|reflexivity]. Qed.

Local Lemma paired_uses ds es ks vs :
  (forall n, In (Tmp n) vs -> lookup n es = lookup n ds) ->
  forallb (fun kv => valid_use es (fst kv) (snd kv)) (combine ks vs) =
  forallb (fun kv => valid_use ds (fst kv) (snd kv)) (combine ks vs).
Proof.
  intro L0. apply PizlonateProof.forallb_same. intros [k v] I. cbn [fst snd]. apply use_agrees.
  intros n ->. apply L0. now apply in_combine_r in I.
Qed.

Local Lemma inst_same_classes md md' ds es i :
  Forall2 edited_item md md' -> (forall n, In n (inst_uses i) -> lookup n es = lookup n ds) ->
  valid_inst md' es i = valid_inst md ds i.
Proof.
  intros Modules L0. destruct (layout_module_queries _ _ Modules) as [Sig [Init _]].
  destruct i as [d k o vs|d o args lw|w off v a|off v a eff|r cl args|r cl args| | |q| |];
    try reflexivity.
  - assert (P : forall ks, forallb (fun kv => valid_use es (fst kv) (snd kv)) (combine ks vs) =
                  forallb (fun kv => valid_use ds (fst kv) (snd kv)) (combine ks vs)).
    { intro ks; apply paired_uses. intros n U. apply L0,temps_operand,U. }
    cbn [valid_inst]. destruct k; try solve [destruct (op_arg_classes o _); rewrite ?P; reflexivity].
    destruct o; try solve [destruct (op_arg_classes _ _); rewrite ?P; reflexivity].
    destruct vs as [|[| |g] [|]]; try solve [cbn [op_arg_classes]; rewrite ?P; reflexivity].
    now rewrite Init.
  - cbn [valid_inst]. f_equal.
    + f_equal. apply PizlonateProof.forallb_same. intros fa I. destruct fa;
        apply use_agrees; intros n Eq; apply L0,temps_operand,in_or_app; left;
        rewrite <- Eq; apply in_map_iff; match type of I with In ?x _ => exists x; split; [reflexivity|exact I] end.
    + destruct lw as [|p]; [reflexivity|]. apply use_agrees; intros n Eq.
      apply L0,temps_operand,in_or_app; right; left; exact Eq.
  - cbn [valid_inst]. destruct (width_value_ok w); [|reflexivity]. f_equal; apply use_agrees;
      intros n Eq; apply L0,temps_operand; cbn [In]; auto.
  - cbn [valid_inst]. f_equal; [f_equal|]; apply use_agrees;
      intros n Eq; apply L0,temps_operand; cbn [In]; auto.
  - assert (Arg : forallb (fun x => valid_use es (arg_class x) (arg_value x)) args =
                  forallb (fun x => valid_use ds (arg_class x) (arg_value x)) args).
    { apply PizlonateProof.forallb_same. intros a I. apply use_agrees. intros n Eq.
      apply L0,temps_operand. right. rewrite <- Eq. now apply in_map. }
    destruct cl as [n| |sym]; cbn [valid_inst]; rewrite ?Arg,?Init,?Sig; try reflexivity.
    f_equal. apply use_agrees. intros n' E. apply L0,temps_operand. left; exact E.
  - cbn [valid_inst]. f_equal.
    + apply use_agrees. intros n E. apply L0,temps_operand. left; exact E.
    + apply PizlonateProof.forallb_same. intros a I. apply use_agrees. intros n Eq.
      apply L0,temps_operand. right. rewrite <- Eq. now apply in_map.
  - apply use_agrees. intros n E. injection E as <-. apply L0. now left.
  - cbn [valid_inst]. unfold valid_fixed. destruct (fixed_regs _) as [reads writes].
    f_equal. apply PizlonateProof.forallb_same. intros [r v] I. cbn [snd].
    assert (Lv : forall n, v = Tmp n -> lookup n es = lookup n ds).
    { intros n ->. apply L0. cbn [inst_uses]. apply temps_operand.
      apply in_map_iff. exists (r, Tmp n). split; [reflexivity|exact I]. }
    f_equal; [apply use_agrees; exact Lv|].
    destruct v as [n| |]; try reflexivity. rewrite (Lv n eq_refl). reflexivity.
Qed.

Local Lemma jump_same_classes f g ds es j :
  labels g = labels f -> fn_ret g = fn_ret f ->
  (forall n, In n (jump_uses j) -> lookup n es = lookup n ds) ->
  valid_jump g es j = valid_jump f ds j.
Proof.
  intros Labels Ret K. destruct j; cbn [valid_jump]; rewrite ?Labels,?Ret; try reflexivity.
  - f_equal. f_equal. apply use_agrees. intros n Eq. apply K,temps_operand. now left.
  - destruct (fn_ret f); try reflexivity; apply use_agrees; intros n Eq; apply K,temps_operand; now left.
  - destruct (fn_ret f); try reflexivity. f_equal. apply paired_uses.
    intros n H; apply K,temps_operand,H.
Qed.

Local Lemma store_value_type w v a off md ds :
  valid_inst md ds (RawStore w off v a) = true ->
  exists k, width_value_ok w = Some k /\ k <> A /\ valid_use ds k v = true.
Proof.
  cbn [valid_inst]. destruct (width_value_ok w) as [k|] eqn:E; [|discriminate].
  intros H. exists k. apply andb_true_iff in H. split; auto. split; [|tauto].
  destruct w; try discriminate; injection E as <-; discriminate.
Qed.

Local Lemma redirect_valid md md' ds es mode acc old q shift :
  reuse_access mode acc old = true -> valid_inst md ds acc = true ->
  valid_use es A (Tmp q) = true ->
  (forall k v off w, acc = RawStore w off v (Tmp old) -> width_value_ok w = Some k ->
    valid_use ds k v = true -> valid_use es k v = true) ->
  valid_inst md' es (renamed_access acc q shift) = true.
Proof.
  intros X V P0 Store. destruct (reusable_shapes _ _ _ X) as
    [(dst & k & t & off & ->)|[(dst & off & eff & ->)|(w & off & v & ->)]].
  - destruct k; cbn [valid_inst renamed_access valid_op op_arg_classes combine forallb fst snd length andb]
      in V |- *; rewrite ?P0,?andb_true_r; repeat rewrite andb_true_iff in V; tauto.
  - cbn [valid_inst renamed_access valid_op op_arg_classes combine forallb fst snd length andb]
      in V |- *; rewrite P0; repeat rewrite andb_true_iff in V |- *; tauto.
  - destruct (store_value_type _ _ _ _ _ _ V) as (k & E & _ & Vk).
    cbn [valid_inst renamed_access]. rewrite E,P0,(Store _ _ _ _ eq_refl E Vk). reflexivity.
Qed.

(** Removing a check preserves the classes of surviving definitions. The
    new proof operand has class A, and each retained operand is valid at its
    original class. *)
Local Lemma layout_blocks_valid md md' f g ls doms :
  Forall2 edited_item md md' -> edited_func f g ->
  fn_blocks f = map source_block ls -> fn_blocks g = map target_block ls ->
  (forall b, In b ls -> Forall (slot_ok (build_names_info f)) (snd b) /\ bound_slots g doms (slot_label b) 0 (snd b)) ->
  temp_classes_ok (temp_defs f) = true -> proof_class_defs f = true -> ret_ok f = true ->
  forallb (valid_block md f (temp_defs f)) (fn_blocks f) = true ->
  temp_classes_ok (temp_defs g) = true /\ forallb (valid_block md' g (temp_defs g)) (fn_blocks g) = true.
Proof.
  intros Modules (_ & _ & Ret & Params & Layout) F G Good TC Cl R V.
  assert (K : forall z, slot_member ls z -> slot_ok (build_names_info f) z)
    by (apply slot_ok_member; intros; now apply Good).
  destruct (layout_classes _ _ _ F G Params K) as [Incl Rows].
  assert (TC' : temp_classes_ok (temp_defs g) = true).
  { apply PizlonateProof.agree_classes.
    { intros n k H. exact (PizlonateProof.classes_allowed _ n k TC (Incl (n,k) H)). }
    apply PizlonateProof.classes_agree in TC.
    intros n k h A0 B. apply (TC n); now apply Incl. }
  assert (Kept : forall n, kept_name ls n -> lookup n (temp_defs g) = lookup n (temp_defs f))
    by (intros n H; rewrite !lookup_rows; now rewrite Rows).
  split; auto. rewrite G,forallb_forall. intros y Y. apply in_map_iff in Y as (b & <- & B).
  assert (B0 : In (source_block b) (fn_blocks f)) by (rewrite F; now apply in_map).
  rewrite forallb_forall in V. specialize (V _ B0). unfold valid_block in V |- *.
  rewrite (layout_preds _ _ _ Layout). change (b_label (target_block b)) with (b_label (source_block b)).
  change (b_phis (target_block b)) with (b_phis (source_block b)).
  repeat rewrite andb_true_iff in V |- *. destruct V as [[[Ph Inst] Jump] PhOK].
  repeat split; auto.
  - rewrite forallb_forall in Ph |- *. intros [d k vs] Iph. specialize (Ph _ Iph). pose proof Ph as Full.
    apply andb_true_iff in Ph as [Sets Values]. apply andb_true_iff. split; auto.
    rewrite forallb_forall in Values |- *. intros [pred v] Pair. specialize (Values _ Pair).
    cbn [fst snd] in *. destruct v as [n| |]; try exact Values.
    unfold valid_use. rewrite Kept; [exact Values|]. eapply phi_kept; eauto.
  - rewrite forallb_forall in Inst |- *. intros i I. apply in_map_iff in I as (s & <- & S).
    assert (Z0 := slot_in _ _ _ B S). assert (Old : forall i, In i (original s) -> valid_inst md (temp_defs f) i = true).
    { intros x H; apply Inst,in_flat_map; eauto. }
    destruct s as [i|fa acc q d].
    + rewrite (inst_same_classes md md' (temp_defs f) _ _ Modules); [apply Old; now left|].
      intros n U. apply Kept. eapply read_slot_kept; [exact F|exact K|exact Z0| |discriminate].
      cbn [original existsb]. rewrite orb_false_r. now apply mem_in.
    + destruct (K _ Z0) as [_ [m X]]. apply in_split in S as (pre & tail & S).
      destruct (proj2 (Good _ B) _ _ _ S) as [C _].
      eapply redirect_valid; [exact X|apply Old; right; now left| |].
      * unfold valid_use. now rewrite (HalfCheckProof.temp_classes_ok_lookup _ _ _ TC' C).
      * intros k v off w -> W H. destruct v as [n| |]; try exact H.
        unfold valid_use. rewrite Kept; [exact H|]. apply (ordinary_name _ _ _ k F TC); auto.
        destruct w; try discriminate; injection W as <-; discriminate.
  - rewrite (jump_same_classes f g (temp_defs f)); [exact Jump| |exact Ret|].
    + unfold labels. apply (headers_map (fun l _ => l) _ _ Layout).
    + intros n U. apply Kept. eapply jump_kept; eauto.
Qed.

(** Only a limit instruction can introduce a limit temporary. The typing
    judgment assigns it class L, so a replacement proof of class A cannot
    introduce a new read of a limit. *)
Local Definition limit_names f := flat_map (fun b => flat_map
  (fun i => match i with Let n _ (Limit _) _ => [n] | _ => [] end)
  (b_insts b)) (fn_blocks f).

Local Lemma layout_limit_names f g : edited_func f g -> limit_names g = limit_names f.
Proof.
  intros (_ & _ & _ & _ & B). unfold limit_names.
  induction B as [|b c bs cs (_ & _ & _ & T) _ IH]; cbn [flat_map]; [reflexivity|].
  rewrite IH. f_equal. block_observation.
Qed.

Local Lemma limit_class md f n : body_types md f -> In n (limit_names f) -> In (n,L) (temp_defs f).
Proof.
  intros V H. apply in_flat_map in H as (b & B & H). apply in_flat_map in H as (i & I & H).
  destruct i as [d k o vs| | | | | | | | | |]; try contradiction. destruct o; try contradiction.
  destruct H as [<-|[]]. specialize (V _ _ B I).
  assert (C : k = L).
  { destruct k; try reflexivity; cbn [valid_inst op_result_ok class_eqb] in V;
      rewrite ?andb_false_r in V; discriminate. }
  subst k. exact (HalfCheckProof.inst_in_temp_defs _ _ _ _ _ _ _ B I eq_refl).
Qed.

Local Lemma layout_limit_reads md f g ls doms :
  edited_func f g -> fn_blocks f = map source_block ls -> fn_blocks g = map target_block ls ->
  (forall b, In b ls -> Forall (slot_ok (build_names_info f)) (snd b) /\ bound_slots g doms (slot_label b) 0 (snd b)) ->
  temp_classes_ok (temp_defs f) = true -> body_types md f -> limit_reads f = true -> limit_reads g = true.
Proof.
  intros Layout F G Good TC V Limit.
  assert (K : forall z, slot_member ls z -> slot_ok (build_names_info f) z)
    by (apply slot_ok_member; intros; now apply Good).
  pose proof (layout_limit_names _ _ Layout) as N. destruct Layout as (_ & _ & _ & Params & _).
  destruct (layout_classes _ _ _ F G Params K) as [Incl _].
  unfold limit_reads in Limit |- *. fold (limit_names g) (limit_names f) in *. rewrite N.
  destruct (limit_names f) as [|x xs] eqn:Names; [reflexivity|].
  rewrite G,forallb_forall. intros b' B'. apply in_map_iff in B' as (b & <- & B).
  rewrite forallb_forall in Limit. specialize (Limit (source_block b) ltac:(rewrite F; now apply in_map)).
  repeat rewrite andb_true_iff in Limit |- *. destruct Limit as [[Inst J] Ph]. repeat split; auto.
  rewrite forallb_forall in Inst |- *. intros i I. apply in_map_iff in I as (s & <- & S).
  pose proof (slot_in _ _ _ B S) as Member.
  assert (Old : forall i, In i (original s) -> _)
    by (intros i H; apply (Inst i), in_flat_map; eauto).
  destruct s as [i|fa acc q d]; [apply Old; now left|].
  specialize (Old acc (in_cons _ _ _ (in_eq _ _))).
  destruct (K _ Member) as [_ [m X]].
  assert (No : ~ In q (x::xs)).
  { rewrite <- Names. intro H. apply in_split in S as (pre & tail & S).
    pose proof (Incl _ (proj1 (proj2 (Good _ B) _ _ _ S))) as Q.
    pose proof (limit_class md f q V H) as L0. apply PizlonateProof.classes_agree in TC.
    discriminate (TC q _ _ Q L0). }
  pose proof (typed_slot_reads md f ls (Redirect fa acc q d)) as Reads.

  destruct (reusable_shapes _ _ _ X) as
    [(dst & cls & t & off & ->)|[(dst & off & es & ->)|(w & off & v & ->)]];
    cbn [emitted renamed_access] in Old |- *;
    rewrite negb_true_iff in Old |- *;
    match goal with |- ?test = false => destruct test eqn:E end; try reflexivity;
    apply existsb_exists in E as (n & U & M); apply mem_in in M;
    destruct (Reads n F TC V K Member U) as [[_ R]| ->]; try contradiction;
    exfalso; revert Old; rewrite <- not_true_iff_false; intro H; apply H,existsb_exists;
    exists n; split; first [exact R | now apply mem_in].
Qed.

(** ## Sources for retained checks

    A renewal reads a proof name in a separate table of checks. The pass
    deletes a check only when the following access is its sole reader.
    Every source named by a retained renewal therefore survives. *)
Local Definition renew_args (o : op) (args : list value) :=
  match o,args with
  | Check lo hi _ al,[Tmp p] | CheckAhead lo hi _ al _,[Tmp p]
  | RenewIf lo hi _ al,[Tmp p;_] | CheckLimit lo hi _ al,[Tmp p;_]
  | HalfCheck _ lo hi _ al,[_;Tmp p] => Some (p,lo,hi,al)
  | _,_ => None end.

Local Lemma renew_args_typed md ds q o vs p lo hi al :
  renew_args o vs = Some (p,lo,hi,al) -> valid_inst md ds (Let q A o vs) = true ->
  valid_use ds P (Tmp p) = true.
Proof.
  destruct o; try discriminate; destruct vs as [|aa [|bb [|cc tl]]]; try discriminate;
    destruct aa; try discriminate; try (destruct bb; try discriminate); intro E; injection E as <- <- <- <-;
    cbn [valid_inst op_arg_classes combine forallb fst snd length andb];
    repeat rewrite andb_true_iff; tauto.
Qed.

Local Definition sources_for n once i :=
  match renew_source once i with Some (k,s) => if name_eqb n k then [s] else [] | None => [] end.

Local Lemma sources_once md ds n once once' i :
  valid_inst md ds i = true -> once_has once' n = once_has once n ->
  (forall p, valid_use ds P (Tmp p) = true -> once_has once' p = once_has once p) ->
  sources_for n once' i = sources_for n once i.
Proof.
  intros V H P0. destruct i as [q k o vs| | | | | | | | | |]; try reflexivity.
  destruct k; try reflexivity. unfold sources_for,renew_source.
  fold (renew_args o vs). destruct (renew_args o vs) as [[[[p lo] hi] al]|] eqn:E; [|reflexivity].
  rewrite (P0 _ (renew_args_typed _ _ _ _ _ _ _ _ _ E V)).
  destruct (name_eqb n q) eqn:N.
  - apply term_eqb_eq in N. subst q. now rewrite H.
  - destruct (once_has once' q && _), (once_has once q && _); now rewrite ?N.
Qed.

Local Definition renews_for once bs := flat_map (fun b => flat_map
  (fun i => match renew_source once i with Some s => [s] | None => [] end) (b_insts b)) bs.

Local Lemma rows_flat {X Y} n (f : X -> list (name * Y)) xs :
  rows n (flat_map f xs) = flat_map (fun x => rows n (f x)) xs.
Proof. induction xs; cbn [flat_map]; [reflexivity|]. now rewrite rows_app,IHxs. Qed.

Local Lemma source_rows n once bs : rows n (renews_for once bs) =
  flat_map (fun b => flat_map (sources_for n once) (b_insts b)) bs.
Proof.
  unfold renews_for. rewrite rows_flat. apply flat_map_members. intros b B.
  rewrite rows_flat. apply flat_map_members. intros i I. unfold sources_for.
  destruct (renew_source once i) as [[k src0]|]; [|reflexivity].
  unfold rows. cbn [filter fst]. destruct (name_eqb n k); reflexivity.
Qed.

Local Lemma flatten_twice {X Y Z0} (p : X -> list Y) (q : Y -> list Z0) xs :
  flat_map q (flat_map p xs) = flat_map (fun x => flat_map q (p x)) xs.
Proof. induction xs; cbn [flat_map]; [reflexivity|now rewrite flat_map_app,IHxs]. Qed.

(** Filtering the two renewal tables by a surviving name gives the same
    sequence of entries. Lookup therefore finds the same first source. *)
Local Lemma layout_renews md mode f ls n :
  let g := reuse_checks_func md mode f in
  fn_blocks f = map source_block ls -> fn_blocks g = map target_block ls ->
  (forall z, slot_member ls z -> slot_ok (build_names_info f) z) ->
  body_types md f -> temp_classes_ok (temp_defs f) = true -> kept_name ls n ->
  lookup n (renews_for (single_definitions g) (fn_blocks g)) =
  lookup n (renews_for (single_definitions f) (fn_blocks f)).
Proof.
  intros g F G K V TC N. destruct (function_layout md mode f) as (_ & _ & _ & Params & _).
  pose proof (proj2 (layout_classes f g ls F G Params K) _ N) as Eq.
  assert (Once : once_has (single_definitions g) n = once_has (single_definitions f) n)
    by now rewrite !once_count,Eq.
  rewrite !lookup_rows,!source_rows,F,G,!flat_map_project. f_equal. apply flat_map_members.
  intros b B. cbn [target_block source_block b_insts]. rewrite flat_map_project,flatten_twice. apply flat_map_members. intros s S. pose proof (slot_in _ _ _ B S) as Z0.
  destruct s as [i|fa acc q d].
  - cbn [emitted original flat_map]. rewrite app_nil_r.
    apply (sources_once md (temp_defs f)); [|exact Once|exact (ptr_has md mode f TC)].
    destruct (input_member f ls _ _ F Z0 (in_eq _ _)) as (blk & BI & II). exact (V _ _ BI II).
  - destruct (K _ Z0) as [_ [m X]].
    assert (D : name_eqb n (f_q fa) = false).
    { destruct (name_eqb n (f_q fa)) eqn:E; auto. apply term_eqb_eq in E. exfalso; now apply (N _ _ _ _ Z0). }
    destruct fa as [old p lo hi r al]. cbn [f_q] in *.
    destruct (reusable_shapes _ _ _ X) as
      [(dst & cls & t & off & ->)|[(dst & off & es & ->)|(w & off & v & ->)]];
      cbn [emitted original flat_map checking renamed_access sources_for renew_source f_p f_lo f_hi f_r f_al f_q];
      try destruct cls; destruct p; try reflexivity;
      unfold sources_for; cbn [checking renew_source f_p f_lo f_hi f_r f_al f_q];
      try reflexivity; destruct (once_has (single_definitions f) old && once_has (single_definitions f) n0); now rewrite ?D.
Qed.

Local Lemma getter_binding md f doms d g :
  In (d,g) (repeated_getters md f doms (single_definitions f)) ->
  lookup d (single_definitions f) = Some (DInst (Let d P Copy [Global g])).
Proof.
  rewrite getters_form. intro H. apply in_flat_map in H as ([[[l j] dst] sym] & Site & H).
  unfold getter_filter in H. destruct (_ && _) eqn:Accept; [|contradiction].
  destruct H as [E|[]]. injection E as -> ->.
  repeat rewrite andb_true_iff in Accept. destruct Accept as [[Once _] _].
  destruct (getter_origin _ _ _ _ _ _ Site) as (b & B & I).
  assert (D : In (d,DInst (Let d P Copy [Global g])) (all_defs f)).
  { apply in_or_app. right. apply in_flat_map. exists b. split; auto.
    apply in_or_app. right. apply in_flat_map. exists (Let d P Copy [Global g]). split; auto. now left. }
  assert (In (DInst (Let d P Copy [Global g])) (rows d (all_defs f))) as R.
  { unfold rows. apply in_map_iff. exists (d,DInst (Let d P Copy [Global g])). split; auto.
    apply filter_In. split; auto. apply name_eqb_refl. }
  unfold once_has in Once. rewrite lookup_single in Once |- *.
  destruct (rows d (all_defs f)) as [|x [|y xs]]; try discriminate; destruct R as [<-|[]]; reflexivity.
Qed.

Local Lemma getter_index md f doms :
  let gs := repeated_getters md f doms (single_definitions f) in
  forall d, nm_find d (nm_of_list gs) = lookup d gs.
Proof.
  intros gs d. unfold nm_of_list. rewrite nm_find_fold_add,nm_find_empty.
  destruct (lookup d (rev gs)) as [x|] eqn:R, (lookup d gs) as [y|] eqn:F; auto.
  - apply PizlonateProof.lookup_member in R,F. apply (proj2 (in_rev _ _)) in R.
    pose proof (getter_binding _ _ _ _ _ F). apply getter_binding in R. congruence.
  - apply PizlonateProof.lookup_member in R. apply (proj2 (in_rev _ _)) in R.
    destruct (PizlonateProof.member_lookup _ _ _ R); congruence.
  - apply PizlonateProof.lookup_member in F. apply (proj1 (in_rev _ _)) in F.
    destruct (PizlonateProof.member_lookup _ _ _ F); congruence.
Qed.

Local Lemma nonraw_reader f ls i n :
  fn_blocks f = map source_block ls ->
  (forall z, slot_member ls z -> slot_ok (build_names_info f) z) ->
  In i (flat_map b_insts (fn_blocks f)) -> raw_access i = None ->
  In n (inst_uses i) -> kept_name ls n.
Proof.
  intros F K I Raw Read fa acc q d Cut Eq. subst n.
  destruct (K _ Cut) as [Single [m X]]. apply andb_true_iff in Single as [_ Single].
  apply Nat.eqb_eq in Single. rewrite build_use_count in Single.
  destruct (input_member f ls _ _ F Cut (in_cons _ _ _ (in_eq _ _))) as (b & B & A0).
  assert (I' : In acc (flat_map b_insts (fn_blocks f))) by (apply in_flat_map; eauto).
  assert (i = acc) as ->.
  { eapply singleton_members with (p:= fun i => mem (f_q fa) (inst_uses i));
      [unfold readers in Single; rewrite Single; lia|exact I|exact I'|now apply mem_in|eapply reusable_read; exact X]. }
  destruct (reusable_shapes _ _ _ X) as [(dst & cls & t & off & ->)|[(dst & off & es & ->)|(w & off & v & ->)]];
    discriminate Raw.
Qed.

(** The validator uses the operation on a bounds check to decide which
    earlier proof, guard, or limit it needs before it can accept the access. *)
Inductive justification :=
| Immediate
| RenewFrom (q : value)
| HalfFrom (bd : bound) (q : value)
| HullFrom (ql qh : value)
| GuardedBy (v : value)
| LimitedBy (v : value).

Inductive instruction_form :=
| Ordinary
| Scheduled
| Bounds (fa : fact) (how : justification)
| StackBounds (q : name) (bytes : Z) (r : rights) (al : Z)
| FunctionBounds (q : name).

Local Definition form i :=
  match i with
  | Let q A (Check lo hi r al) [p] => Bounds (mkFact q p lo hi r al) Immediate
  | Let _ A (CheckAhead _ _ _ _ _) _ => Scheduled
  | Let q A (Renew lo hi r al) [v;p] => Bounds (mkFact q p lo hi r al) (RenewFrom v)
  | Let q A (HalfCheck bd lo hi r al) [v;p] => Bounds (mkFact q p lo hi r al) (HalfFrom bd v)
  | Let q A (RenewHull lo hi r al) [v;w;p] => Bounds (mkFact q p lo hi r al) (HullFrom v w)
  | Let q A (RenewIf lo hi r al) [p;v] => Bounds (mkFact q p lo hi r al) (GuardedBy v)
  | Let q A (CheckLimit lo hi r al) [p;v] => Bounds (mkFact q p lo hi r al) (LimitedBy v)
  | Let q A (CheckLocal _ _ bytes r al) [] => StackBounds q bytes r al
  | Let q F CheckFunction _ => FunctionBounds q
  | _ => Ordinary end.

Local Definition justified s fa how :=
  let p := f_p fa in let lo := f_lo fa in let hi := f_hi fa in let al := f_al fa in
  let distance v k :=
    match v with Tmp n =>
      match lookup n (s_renews s) with Some (p1,lo1,hi1,al1) =>
        match pointer_distance (s_once s) p (Tmp p1) with Some d => k lo1 hi1 al1 d | None => false end
      | None => false end | _ => false end in
  match how with
  | Immediate => true
  | RenewFrom v => distance v (fun lo1 hi1 al1 d =>
      (lo1 <=? lo+d) && (hi+d <=? hi1) && (al1 mod al =? 0) && ((lo+d-lo1) mod al =? 0))
  | HalfFrom bd v => distance v (fun lo1 hi1 _ d => half_known bd lo hi d lo1 hi1)
  | HullFrom vl vh => hull_renewable (s_renews s) (s_once s) p lo hi al vl vh
  | GuardedBy v => guard_covers (s_once s) p v lo hi
  | LimitedBy v => limit_covers (s_once s) p v lo hi end.

Local Definition following (kind : instruction_form) (acc : inst) :=
  match kind with
  | Bounds fa _ => proof_use acc (f_q fa) (f_lo fa) (f_hi fa) (f_r fa) (f_al fa)
  | StackBounds q bytes r al =>
    match raw_access acc with Some (n,_,0,_) =>
      name_eqb n q && covered_access acc q 0 bytes r al && storage_effects acc Local' | _ => false end
  | FunctionBounds q => match acc with RawCall _ (Tmp n) _ => name_eqb n q | _ => false end
  | _ => false end.

Local Definition added (kind : instruction_form) acc live :=
  match kind with
  | Bounds fa _ => evidence_after acc (fa :: kill (f_q fa) live)
  | StackBounds q _ _ _ => evidence_after acc (kill q live)
  | _ => [] end.

Local Definition allowed s kind :=
  match kind with Bounds fa how => justified s fa how | _ => true end.

Local Definition paired_rest s kind rest live :=
  match rest with acc::tail =>
    if allowed s kind && following kind acc then Some (tail,added kind acc live) else None
  | [] => None end.

Local Ltac form_cases i :=
  destruct i as [dst cls o args| | | | | | | | | |]; try solve [reflexivity|discriminate];
  destruct cls; try solve [reflexivity|discriminate]; destruct o; try solve [reflexivity|discriminate];
  destruct args as [|v1 [|v2 [|v3 [|v4 vs]]]]; try solve [reflexivity|discriminate].

Local Lemma ordinary_generic i : form i = Ordinary -> pass_special i = false.
Proof. intro H. form_cases i. Qed.

Local Lemma following_form k acc : following k acc = true -> form acc = Ordinary.
Proof.
  destruct k as [| |fa how|q sz r al|q]; try discriminate.
  - destruct acc as [dst cls o args| | | | | | | | | |]; try reflexivity. destruct o; try reflexivity;
      intro H; try discriminate H; destruct cls; reflexivity.
  - unfold following. destruct (raw_access acc) as [[[[n x] off] need]|] eqn:E; [|discriminate].
    destruct acc as [dst cls o args| | | | | | | | | |]; try reflexivity.
    destruct o; try discriminate E; destruct cls; reflexivity.
  - destruct acc; try discriminate; reflexivity.
Qed.

Local Ltac same_sides := cbv beta iota zeta; lazymatch goal with |- ?x = ?x => reflexivity end.
Local Opaque half_known.

(** A paired check consumes exactly one following instruction. Its verdict
    depends on the check's sources and that instruction, and its exit facts
    also depend on the live facts at entry. *)
Local Lemma form_pair s i rest live : form i <> Ordinary -> form i <> Scheduled ->
  checked_inst_rest s i rest live = paired_rest s (form i) rest live.
Proof.
  intros N A0. destruct i as [q cls o args| | | | | | | | | |]; try solve [elim N; reflexivity].
  destruct cls; try solve [elim N; reflexivity]. all: destruct o; try solve [elim N; reflexivity | elim A0; reflexivity].
  all: try (destruct args as [|v1 [|v2 [|v3 [|v4 vs]]]]; try solve [elim N; reflexivity | elim A0; reflexivity]).
  all: cbn [form]; unfold paired_rest,allowed,following,added,justified,checked_inst_rest;
    cbn [f_q f_p f_lo f_hi f_r f_al negb andb]; unfold after_check;
    cbv beta iota zeta; destruct rest as [|acc tail]; cbv beta iota zeta; try same_sides.
  all: repeat (cbn [andb negb]; match goal with
    | |- context [match ?v with Tmp _ => _ | _ => _ end] => is_var v; destruct v
    | |- context [match lookup ?n ?src with Some _ => _ | None => _ end] =>
        destruct (lookup n src) as [[[[p1 l1] h1] a1]|]
    | |- context [match pointer_distance ?once ?p ?p1 with Some _ => _ | None => _ end] =>
        destruct (pointer_distance once p p1)
    | |- context [if negb ?b then _ else _] => destruct b
    end); cbn [andb negb]; try same_sides; try reflexivity.
  all: try (destruct acc; try reflexivity; destruct callee; reflexivity).
  all: destruct (raw_access acc) as [[[[nn typ] offset] need]|]; try reflexivity; destruct offset; reflexivity.
Qed.

Local Lemma fresh_step md ds i rest : valid_inst md ds i = true ->
  PizlonateEvidenceProof.fresh_checks_insts (i::rest) =
  match form i with
  | Ordinary => match raw_access i with Some _ => false | None => PizlonateEvidenceProof.fresh_checks_insts rest end
  | Scheduled => false
  | _ => match rest with [] => true | _::tail => PizlonateEvidenceProof.fresh_checks_insts tail end end.
Proof.
  intro V. destruct i as [q cls o args| | | | | | | | | |]; try reflexivity.
  destruct cls; try reflexivity; destruct o; try reflexivity.
  all: destruct rest as [|acc tail]; try reflexivity;
    destruct args as [|v1 [|v2 [|v3 [|v4 vs]]]]; try reflexivity;
    cbn [valid_inst op_arg_classes length Nat.eqb andb] in V; rewrite ?andb_false_r in V; discriminate.
Qed.

Local Lemma form_check fa : form (checking fa) = Bounds fa Immediate.
Proof. destruct fa; reflexivity. Qed.

Local Lemma form_raw i : raw_access i <> None -> form i = Ordinary.
Proof.
  intro R. destruct i as [d cls o args| | | | | | | | | |]; try reflexivity.
  destruct o; try solve [elim R; reflexivity]; destruct cls; reflexivity.
Qed.

Local Lemma generic_update s i tail live :
  pass_special i = false -> raw_access i = None ->
  forall s0 tl0 l0 rem out, checked_inst_rest s0 i tl0 l0 = Some (rem,out) ->
  rem = tl0 /\ checked_inst_rest s i tail live = Some (tail,
    if repeated_getter s i then match inst_def_first i with Some d => kill d live | None => live end
    else evidence_after i live).
Proof.
  intros H R s0 tl0 l0 rem out E.
  rewrite (checked_inst_rest_generic _ _ _ _ H) in E. rewrite (checked_inst_rest_generic _ _ _ _ H). unfold generic_rest in E |- *.
  rewrite R in E |- *. match type of E with (if ?ok then _ else _) = _ => destruct ok; [|discriminate] end.
  injection E as <- _. split; auto. f_equal. f_equal.
  destruct i as [d cls o args| | | | | | | | | |]; try reflexivity.
  destruct cls; try reflexivity; destruct o; try reflexivity.
  destruct args as [|[| |g] [|]]; try reflexivity. unfold repeated_getter.
  destruct (lookup d (s_getters s)); [destruct (name_eqb _ _)|]; reflexivity.
Qed.

(** ## Live evidence in the output

    The validator can retain more facts than the pass indexes. Each
    indexed fact occurs in the validator's list, and its proof name
    identifies that fact uniquely there. *)
Local Definition consistent (live : list fact) :=
  forall a b, In a live -> In b live -> f_q a = f_q b -> a = b.

Local Definition tracks (ptr : value -> Prop) (fs live : list fact) :=
  consistent live /\ incl fs live /\ forall fa, In fa fs -> ptr (f_p fa).

Local Lemma tracks_nil ptr : tracks ptr [] [].
Proof. split; [intros a b []|split; intros a []]. Qed.

Local Lemma tracks_empty ptr fs live : tracks ptr fs live -> tracks ptr [] live.
Proof. intros [U _]. split; [exact U|split; intros a []]. Qed.

Local Lemma unique_lookup live fa : consistent live -> In fa live -> fact_of (f_q fa) live = Some fa.
Proof.
  induction live as [|g gs IH]; intros U I; [contradiction|]. cbn [fact_of].
  destruct (name_eqb (f_q g) (f_q fa)) eqn:N.
  - apply term_eqb_eq in N. rewrite (U g fa (in_eq _ _) I N). reflexivity.
  - destruct I as [<-|I]; [now rewrite name_eqb_refl in N|]. apply IH; auto.
    intros a b A0 B0. apply U; now right.
Qed.

Local Lemma tracks_filter ptr f fs live : tracks ptr fs live -> tracks ptr (filter f fs) (filter f live).
Proof.
  intros [U [Inc P0]]. split.
  - intros a b A0 B0. apply U; apply filter_In in A0,B0; tauto.
  - split; intros a I; apply filter_In in I as [I E]; [apply filter_In; auto|auto].
Qed.

Local Lemma tracks_sub ptr xs ys live : tracks ptr ys live -> incl xs ys -> tracks ptr xs live.
Proof. intros [U [Inc P0]] Incl. split; [exact U|split; eauto using incl_tran]. Qed.

Local Lemma tracks_add ptr fa fs live : ptr (f_p fa) -> tracks ptr fs live ->
  tracks ptr (fa::kill (f_q fa) fs) (fa::kill (f_q fa) live).
Proof.
  intros P0 T. assert (K : tracks ptr (kill (f_q fa) fs) (kill (f_q fa) live)) by (apply tracks_filter; exact T).
  destruct K as [U [Inc P1]].
  assert (Diff : forall b, In b (kill (f_q fa) live) -> f_q b <> f_q fa).
  { intros b H E. apply filter_In in H as [_ H]. rewrite E,name_eqb_refl in H. discriminate. }
  split.
  - intros a b [<-|A0] [<-|B0] EQ; auto; first [now apply U | exfalso; eapply Diff; eauto].
  - split; intros a [<-|A0]; cbn [In]; auto.
Qed.

Local Definition overwrote i (fs : list fact) :=
  match inst_def_first i with Some d => kill d fs | None => fs end.

Local Lemma after_facts info i st : st_wf info st ->
  fs_facts (after_def info i st) = overwrote i (fs_facts st).
Proof.
  intro W. unfold after_def,overwrote. destruct (inst_def_first i) as [d|]; auto.
  exact (proj1 (wf_kill _ _ _ W)).
Qed.

Local Lemma overwrite_tracks ptr i fs live : tracks ptr fs live -> tracks ptr (overwrote i fs) (overwrote i live).
Proof. unfold overwrote. destruct (inst_def_first i); [apply tracks_filter|auto]. Qed.

Local Lemma ordinary_preserves md ds i :
  valid_inst md ds i = true -> form i = Ordinary -> transparent i = true -> evidence_preserving i = true.
Proof.
  intros V Fm T. destruct i as [dst cls o args| | | | | | | | | |]; try exact T.
  destruct cls; destruct o; try exact T; try discriminate T; try reflexivity;
    cbn [valid_inst op_result_ok class_eqb] in V; rewrite ?andb_false_r in V; try discriminate V.
  destruct args; [discriminate Fm|]. cbn [valid_inst op_arg_classes length Nat.eqb andb] in V.
  now rewrite ?andb_false_r in V.
Qed.

Local Lemma fall_tracks ptr md ds info rep s i st live :
  valid_inst md ds i = true -> form i = Ordinary ->
  (is_rep_getter rep i = true -> repeated_getter s i = true) ->
  st_wf info st -> tracks ptr (fs_facts st) live ->
  tracks ptr (fs_facts (fall_state info rep i st))
    (if repeated_getter s i then overwrote i live else evidence_after i live).
Proof.
  intros V Fm Getter W T. unfold fall_state,evidence_after. fold (overwrote i live).
  destruct (transparent i) eqn:A0, (is_rep_getter rep i) eqn:B0; cbn [orb];
    rewrite ?(Getter eq_refl), ?(after_facts _ _ _ W);
    try rewrite (ordinary_preserves _ _ _ V Fm A0);
    try destruct (repeated_getter s i); try apply overwrite_tracks; auto.
  all: try (destruct (evidence_preserving i); [apply tracks_empty with (fs:=overwrote i (fs_facts st)),overwrite_tracks; exact T|apply tracks_nil]).
  apply tracks_empty with (fs:=overwrote i (fs_facts st)),overwrite_tracks; exact T.
Qed.

Local Definition middle k live :=
  match k with Bounds fa _ => fa :: kill (f_q fa) live | StackBounds q _ _ _ => kill q live | _ => [] end.

Local Lemma form_dest i : match form i with
  | Bounds fa _ => inst_def_first i = Some (f_q fa)
  | StackBounds q _ _ _ => inst_def_first i = Some q
  | FunctionBounds _ => transparent i = false /\ forall rep, is_rep_getter rep i = false
  | _ => True end.
Proof.
  destruct i as [dst cls o args| | | | | | | | | |]; try exact I.
  destruct cls; destruct o; try exact I; try (split; reflexivity);
    destruct args as [|v1 [|v2 [|v3 [|v4 vs]]]]; first [exact I|reflexivity].
Qed.

Local Lemma form_typed md ds i fa how : valid_inst md ds i = true -> form i = Bounds fa how ->
  valid_use ds P (f_p fa) = true.
Proof.
  intros V E. destruct i as [q cls o args| | | | | | | | | |]; try discriminate E.
  destruct cls; try discriminate E; destruct o; try discriminate E;
    destruct args as [|v1 [|v2 [|v3 [|v4 vs]]]]; try discriminate E;
    injection E as <- <-; cbn [f_p]; cbn [valid_inst op_arg_classes length combine forallb fst snd andb] in V;
    repeat rewrite andb_true_iff in V; tauto.
Qed.

Local Lemma middle_tracks ptr info rep i k st live : form i = k -> k <> Ordinary -> k <> Scheduled ->
  (forall fa h, k = Bounds fa h -> ptr (f_p fa)) ->
  st_wf info st -> tracks ptr (fs_facts st) live ->
  tracks ptr (fs_facts (fall_state info rep i st)) (middle k live).
Proof.
  intros E N A0 P0 W T. pose proof (form_dest i) as D. rewrite E in D.
  unfold fall_state. destruct k as [| |fa h|q sz r al|q]; try contradiction.
  - assert (Add := tracks_add _ _ _ _ (P0 fa h eq_refl) T).
    destruct (_ || _); [|eapply tracks_empty; exact Add]. rewrite (after_facts _ _ _ W).
    unfold overwrote. rewrite D. eapply tracks_sub; [exact Add|intros a H; now right].
  - assert (K : tracks ptr (kill q (fs_facts st)) (kill q live)) by (apply tracks_filter; exact T).
    destruct (_ || _); [|eapply tracks_empty; exact K]. rewrite (after_facts _ _ _ W).
    unfold overwrote. now rewrite D.
  - destruct D as [D G]. rewrite D,G. exact (tracks_nil ptr).
Qed.

Local Lemma following_update k acc live : following k acc = true ->
  added k acc live = evidence_after acc (middle k live).
Proof.
  destruct k; try discriminate; try reflexivity. destruct acc; try discriminate; reflexivity.
Qed.

Local Lemma following_no_getter s acc k : following k acc = true -> repeated_getter s acc = false.
Proof.
  destruct acc as [d cls o vs| | | | | | | | | |]; try reflexivity.
  destruct cls; try reflexivity. destruct o; try reflexivity.
  destruct vs as [|[| |g] [|]]; try reflexivity. destruct k; discriminate.
Qed.

Local Lemma fall_follower ptr md ds info rep s k acc st live :
  valid_inst md ds acc = true -> following k acc = true ->
  (is_rep_getter rep acc = true -> repeated_getter s acc = true) ->
  st_wf info st -> tracks ptr (fs_facts st) (middle k live) ->
  tracks ptr (fs_facts (fall_state info rep acc st)) (added k acc live).
Proof.
  intros V Fm G W T. rewrite (following_update _ _ _ Fm).
  pose proof (fall_tracks ptr _ _ _ _ _ _ _ _ V (following_form _ _ Fm) G W T) as R.
  now rewrite (following_no_getter _ _ _ Fm) in R.
Qed.

Local Lemma reusable_update mode acc q n d : reuse_access mode acc q = true ->
  evidence_preserving acc = true /\ evidence_preserving (renamed_access acc n d) = true /\
  inst_def_first (renamed_access acc n d) = inst_def_first acc /\
  exists x off need, raw_access (renamed_access acc n d) = Some (n,x,off,need) /\
    reusing_access (renamed_access acc n d) x = true.
Proof.
  intro X. destruct (reusable_shapes _ _ _ X) as
    [(dst & cls & t & off & ->)|[(dst & off & es & ->)|(w & off & v & ->)]].
  - repeat split; try (destruct cls; reflexivity). do 3 eexists; split; reflexivity.
  - destruct mode; cbn [reuse_access scalar_access orb] in X; try discriminate;
      apply andb_true_iff in X as [_ E]; cbn [renamed_access evidence_preserving]; rewrite E;
      repeat split; do 3 eexists; split; first [reflexivity|exact E].
  - destruct w; try (destruct mode; discriminate X); repeat split; do 3 eexists; split; reflexivity.
Qed.

Local Lemma kept_tracks ptr info fa acc st live mode :
  (reuse_access mode acc (f_q fa) = true \/ acc = Touch (f_q fa)) ->
  ptr (f_p fa) -> st_wf info st -> tracks ptr (fs_facts st) live ->
  tracks ptr (fs_facts (kept_state info fa acc st)) (added (Bounds fa Immediate) acc live).
Proof.
  intros X P0 W T. assert (EP : evidence_preserving acc = true).
  { destruct X as [X| ->]; [exact (proj1 (reusable_update _ _ _ (f_q fa) 0 X))|reflexivity]. }
  destruct (wf_kill _ _ (f_q fa) W) as [E K]. unfold kept_state. rewrite (after_facts _ _ _ (wf_add _ _ _ K)).
  cbn [added]. unfold evidence_after. rewrite EP. apply overwrite_tracks.
  unfold state_add. destruct (base_of info (f_p fa)). cbn [fs_facts]. rewrite E. now apply tracks_add.
Qed.

Local Definition proof_args how :=
  match how with RenewFrom v | HalfFrom _ v => [v] | HullFrom v w => [v;w] | _ => [] end.

Local Lemma form_reads i fa how v : form i = Bounds fa how ->
  In v (proof_args how) -> In v (match i with Let _ _ _ vs => vs | _ => [] end).
Proof.
  intro E. destruct i as [q cls o args| | | | | | | | | |]; try discriminate E.
  destruct cls; try discriminate E; destruct o; try discriminate E;
    destruct args as [|v1 [|v2 [|v3 [|v4 vs]]]]; try discriminate E;
    injection E as <- <-; cbn [proof_args In]; tauto.
Qed.

Local Lemma form_proof_reads i fa how n : form i = Bounds fa how ->
  In (Tmp n) (proof_args how) -> raw_access i = None /\ In n (inst_uses i).
Proof.
  intros E Read. destruct i as [q cls o vs| | | | | | | | | |]; try discriminate E.
  split.
  - destruct (raw_access _) eqn:R; auto. pose proof (form_raw (Let q cls o vs) ltac:(congruence)); congruence.
  - apply temps_operand. exact (form_reads _ _ _ _ E Read).
Qed.

Local Transparent hull_renewable.
Local Lemma hull_sources old new once p lo hi al vl vh :
  (forall n, In (Tmp n) [vl;vh] -> lookup n new = lookup n old) ->
  hull_renewable new once p lo hi al vl vh = hull_renewable old once p lo hi al vl vh.
Proof.
  intro Eq. destruct vl as [l| |],vh as [h| |]; try reflexivity. unfold hull_renewable.
  now rewrite (Eq l (in_eq _ _)),(Eq h (in_cons _ _ _ (in_eq _ _))).
Qed.
Local Opaque hull_renewable.

Local Lemma stage_allowed md md' mode f ls doms i :
  let g := reuse_checks_func md mode f in
  fn_blocks f = map source_block ls -> fn_blocks g = map target_block ls ->
  (forall z, slot_member ls z -> slot_ok (build_names_info f) z) ->
  temp_classes_ok (temp_defs f) = true -> body_types md f ->
  In i (flat_map b_insts (fn_blocks f)) ->
  allowed (stage_sources md' g doms) (form i) = allowed (stage_sources md f doms) (form i).
Proof.
  intros g F G K TC V I. unfold stage_sources.
  assert (J : setjmp_func g = setjmp_func f) by exact (layout_setjmp _ _ (function_layout md mode f)). rewrite J.
  destruct (setjmp_func f); [reflexivity|]. destruct (form i) as [| |fa how| |] eqn:Form; [reflexivity|reflexivity| |reflexivity|reflexivity].
  set (ptr := fun v => valid_use (temp_defs f) P v = true).
  assert (P0 : ptr (f_p fa)).
  { apply (form_typed md _ i fa how); auto. apply in_flat_map in I as (b & B & I); eauto. }
  pose proof (function_lookup md mode f) as D. pose proof (ptr_has md mode f TC) as H.
  pose proof (query_flight _ _ V) as Fl.
  assert (E : forall n, In (Tmp n) (proof_args how) ->
      lookup n (renews_for (single_definitions g) (fn_blocks g)) =
      lookup n (renews_for (single_definitions f) (fn_blocks f))).
  { intros n R. destruct (form_proof_reads _ _ _ _ Form R) as [Raw Use].
    apply (layout_renews md mode f ls n F G K V TC). eapply nonraw_reader; eauto. }
  unfold allowed,justified. cbn [s_renews s_once]. fold (renews_for (single_definitions f) (fn_blocks f)).
  fold (renews_for (single_definitions g) (fn_blocks g)).
  destruct how as [|v|bd v|vl vh|v|v]; [reflexivity| | | | |].
  - destruct v as [n| |]; [|reflexivity|reflexivity]. rewrite (E n (in_eq _ _)).
    destruct (lookup n _) as [[[[p1 l1] h1] a1]|]; [|reflexivity]. now rewrite (edit_distance _ _ D ptr H Fl _ _ P0).
  - destruct v as [n| |]; [|reflexivity|reflexivity]. rewrite (E n (in_eq _ _)).
    destruct (lookup n _) as [[[[p1 l1] h1] a1]|]; [|reflexivity]. now rewrite (edit_distance _ _ D ptr H Fl _ _ P0).
  - rewrite (hull_sources _ _ _ _ _ _ _ _ _ E). apply (edit_renewable _ _ D ptr H Fl); exact P0.
  - apply (edit_guard _ _ D ptr H (query_span _ _ V)).
  - apply (edit_limit _ _ D ptr H (query_limit _ _ V)).
Qed.

Local Definition hull_transfer ptr once once' :=
  forall i q p lo al fs live, incl fs live -> (forall fa, In fa fs -> ptr (f_p fa)) ->
    hull_covered i q p lo al fs once = true -> hull_covered i q p lo al live once' = true.

Local Lemma redirect_step ptr s mode once info st live fa acc root k cs q d tail :
  st_wf info st -> tracks ptr (fs_facts st) live ->
  (mode = RForward -> hull_transfer ptr once (s_once s)) ->
  reuse_access mode acc (f_q fa) = true -> base_of info (f_p fa) = (root,k) ->
  nm_find (root_key root) (fs_by_root st) = Some cs ->
  covering mode once cs k (f_lo fa) (f_hi fa) (f_r fa) (f_al fa) acc = Some (q,d) ->
  proof_use acc (f_q fa) (f_lo fa) (f_hi fa) (f_r fa) (f_al fa) = true ->
  exists live', checked_inst_rest s (renamed_access acc q d) tail live = Some (tail,live') /\
    tracks ptr (fs_facts (after_def info acc st)) live'.
Proof.
  intros W T Hull X B Bucket Cov Pr.
  destruct (covering_witness _ _ _ _ _ _ _ _ _ _ _ Cov) as (j & a & InC & <- & _ & Covers).
  destruct (reusable_update _ _ _ (f_q a) d X) as [_ [EP [Defs (typ & off & need & Raw & Reuse)]]].
  set (i := renamed_access acc (f_q a) d) in *. pose proof (form_raw i ltac:(congruence)) as Kind.
  rewrite (checked_inst_rest_generic _ _ _ _ (ordinary_generic _ Kind)).
  assert (I : In a (fs_facts st)) by exact (proj1 (bucket_related _ _ _ _ _ _ _ _ W B Bucket InC)).
  destruct T as [U [Inc P0]]. pose proof (unique_lookup _ _ U (Inc _ I)) as Look.
  assert (Cover : covered_access i (f_q a) (f_lo a) (f_hi a) (f_r a) (f_al a) ||
    hull_covered i (f_q a) (f_p a) (f_lo a) (f_al a) live (s_once s) = true).
  { apply orb_true_iff. destruct Covers as [Sub|[M [_ H]]].
    - left. exact (subsumed_access _ _ _ _ _ X Pr Sub).
    - right. assert (C : incl (map snd cs) (fs_facts st)).
      { intros z Z0. apply in_map_iff in Z0 as ([ix a0] & <- & A0).
        exact (proj1 (bucket_related _ _ _ _ _ _ _ _ W B Bucket A0)). }
      apply (Hull M _ _ _ _ _ (map snd cs) live); [intros z Z0; apply Inc,C,Z0|intros z Z0; apply P0,C,Z0|exact H]. }
  unfold generic_rest. rewrite Raw,Reuse,Look,Cover. cbn [andb].
  exists (evidence_after i live). split.
  - destruct (reusable_shapes _ _ _ X) as [(dst & cls & t & ofs & ->)|[(dst & ofs & es & ->)|(w & ofs & v & ->)]];
      unfold i; first [reflexivity|destruct cls; reflexivity].
  - unfold evidence_after. rewrite EP,Defs,(after_facts _ _ _ W).
    apply overwrite_tracks. split; auto.
Qed.

Local Lemma scan_ordinary m once rep info st i rest outs fs : form i = Ordinary ->
  scan m once rep info st (i::rest) outs fs -> exists tail, outs = i::tail /\
    scan m once rep info (fall_state info rep i st) rest tail fs.
Proof.
  intros Fm S. inversion S; subst; try rewrite form_check in Fm; try discriminate. eauto.
Qed.

Local Lemma wf_fall info rep i st : st_wf info st -> st_wf info (fall_state info rep i st).
Proof. intro W. unfold fall_state. destruct (_ || _); auto using wf_empty. exact (proj1 (wf_after _ _ _ W)). Qed.

Local Lemma wf_kept info fa acc st : st_wf info st -> st_wf info (kept_state info fa acc st).
Proof. intro W. exact (proj1 (wf_after _ _ _ (wf_add _ _ _ (proj2 (wf_kill _ _ _ W))))). Qed.

Local Lemma form_split i : form i = Ordinary \/ form i = Scheduled \/
  (form i <> Ordinary /\ form i <> Scheduled).
Proof. destruct (form i); intuition discriminate. Qed.

Local Lemma pair_input s i tl l0 out :
  form i <> Ordinary -> form i <> Scheduled -> walks s (i::tl) l0 out ->
  exists acc rest l1, tl = acc::rest /\ allowed s (form i) = true /\
    following (form i) acc = true /\ walks s rest l1 out.
Proof.
  intros N A0 Walk. destruct (walks_cons _ _ _ _ _ Walk) as (r & l1 & Step & W).
  rewrite (form_pair _ _ _ _ N A0) in Step. destruct tl as [|acc tl]; [discriminate|].
  unfold paired_rest in Step. destruct (_ && _) eqn:E; [|discriminate].
  injection Step as <- <-. apply andb_true_iff in E as [OK Follow]. do 3 eexists. repeat split; eassumption || reflexivity.
Qed.

Local Lemma pair_output s i acc tail live : form i <> Ordinary -> form i <> Scheduled ->
  allowed s (form i) = true -> following (form i) acc = true ->
  checked_inst_rest s i (acc::tail) live = Some (tail,added (form i) acc live).
Proof. intros N A0 P0 F0. rewrite (form_pair _ _ _ _ N A0). unfold paired_rest. now rewrite P0,F0. Qed.

Local Lemma fresh_pair md ds i acc ins : valid_inst md ds i = true -> form i <> Ordinary ->
  form i <> Scheduled -> PizlonateEvidenceProof.fresh_checks_insts (i::acc::ins) = true ->
  PizlonateEvidenceProof.fresh_checks_insts ins = true.
Proof. intros V N A0. rewrite (fresh_step _ _ _ _ V). destruct (form i); intuition congruence. Qed.

Local Definition inst_condition md ds s0 s i :=
  valid_inst md ds i = true /\ allowed s (form i) = allowed s0 (form i).

(** The scan and the validator can consume different numbers of input
    instructions. A deleted check and its access become one validator step.
    After that step the surviving index still agrees with the live evidence. *)
Local Lemma scan_evidence md ds s0 s mode once rep info :
  let ptr := fun v => valid_use ds P v = true in
  (forall i, is_rep_getter rep i = true -> repeated_getter s i = true) ->
  (mode = RForward -> hull_transfer ptr once (s_once s)) ->
  forall fuel st ins outs fs live l0 out,
    (length outs < fuel)%nat -> scan mode once rep info st ins outs fs ->
    Forall (inst_condition md ds s0 s) ins ->
    PizlonateEvidenceProof.fresh_checks_insts ins = true -> walks s0 ins l0 out ->
    st_wf info st -> tracks ptr (fs_facts st) live ->
    exists exit_, checked_insts s fuel outs live = Some exit_ /\ tracks ptr fs exit_.
Proof.
  intros ptr Getter Hull fuel. induction fuel as [|fuel IH]; intros st ins outs fs live l0 out Len Sc Cond Fresh Input W T;
    [lia|]. destruct Sc as [st|st i ins outs fs Sc|st fa acc ins outs fs X Sc|
    st fa acc ins outs fs root k cs q d X Base Bucket Cov Single Sc].
  - exists live; split; auto.
  - inversion Cond as [|? ? [V Eq] Good]; subst. cbn [length] in Len.
    destruct (form_split i) as [Fm|[Fm|[N A0]]].
    + rewrite (fresh_step _ _ _ _ V),Fm in Fresh. destruct (raw_access i) eqn:Raw; [discriminate Fresh|].
      destruct (walks_cons _ _ _ _ _ Input) as (rem & l1 & Step & Tail).
      destruct (generic_update s i outs live (ordinary_generic _ Fm) Raw _ _ _ _ _ Step) as [-> E].
      cbn [checked_insts]. rewrite E. cbn [fst snd]. eapply IH; try eassumption; try lia.
      * apply wf_fall; exact W.
      * exact (fall_tracks ptr _ _ _ _ _ _ _ _ V Fm (Getter i) W T).
    + rewrite (fresh_step _ _ _ _ V),Fm in Fresh. discriminate Fresh.
    + destruct (pair_input _ _ _ _ _ N A0 Input) as (acc & rest & l1 & -> & OK & Follow & Tail).
      destruct (scan_ordinary _ _ _ _ _ _ _ _ _ (following_form _ _ Follow) Sc) as (ys & -> & Next).
      inversion Good as [|? ? [Vacc _] Good']; subst.
      cbn [checked_insts]. rewrite (pair_output s _ _ _ _ N A0 ltac:(now rewrite Eq) Follow). cbn [fst snd].
      eapply IH; [cbn [length] in Len; lia|exact Next|exact Good'|exact (fresh_pair md ds i acc rest V N A0 Fresh)|exact Tail| |].
      * apply wf_fall,wf_fall,W.
      * apply (fall_follower ptr md ds info rep s (form i) acc _ live Vacc Follow (Getter acc) (wf_fall _ _ _ _ W)).
        eapply middle_tracks; [reflexivity|exact N|exact A0| |exact W|exact T].
        intros a how Fm. exact (form_typed _ _ _ _ _ V Fm).
  - inversion Cond as [|? ? [V Eq] Good]; subst. inversion Good as [|? ? _ Good']; subst.
    assert (N : form (checking fa) <> Ordinary) by (rewrite form_check; discriminate).
    assert (A0 : form (checking fa) <> Scheduled) by (rewrite form_check; discriminate).
    destruct (pair_input _ _ _ _ _ N A0 Input) as (acc' & rest & l1 & E & OK & Follow & Tail).
    injection E as <- <-. cbn [checked_insts]. rewrite (pair_output s _ _ _ _ N A0 ltac:(now rewrite Eq) Follow).
    cbn [fst snd]. rewrite form_check. eapply IH;
      [cbn [length] in Len; lia|exact Sc|exact Good'|exact (fresh_pair md ds (checking fa) acc ins V N A0 Fresh)|exact Tail|apply wf_kept,W|].
    eapply kept_tracks; [exact X|exact (form_typed _ _ _ _ _ V (form_check fa))|exact W|exact T].
  - inversion Cond as [|? ? [V Eq] Good]; subst. inversion Good as [|? ? _ Good']; subst.
    assert (N : form (checking fa) <> Ordinary) by (rewrite form_check; discriminate).
    assert (A0 : form (checking fa) <> Scheduled) by (rewrite form_check; discriminate).
    destruct (pair_input _ _ _ _ _ N A0 Input) as (acc' & rest & l1 & E & OK & Follow & Tail).
    injection E as <- <-. rewrite form_check in Follow.
    destruct (redirect_step ptr s mode once info st live fa acc root k cs q d outs W T Hull X Base Bucket Cov Follow)
      as (next & Step & Tr).
    cbn [checked_insts]. rewrite Step. cbn [fst snd].
    eapply IH; [cbn [length] in Len; lia|exact Sc|exact Good'|exact (fresh_pair md ds (checking fa) acc ins V N A0 Fresh)|exact Tail|
      exact (proj1 (wf_after _ _ _ W))|exact Tr].
Qed.

Local Lemma meet_tracks {X} ptr (a b : X -> list fact) edges :
  (forall e, In e edges -> tracks ptr (a e) (b e)) ->
  tracks ptr (evidence_meet (map a edges)) (evidence_meet (map b edges)).
Proof.
  intros Edge. destruct edges as [|e es]; [apply tracks_nil|].
  destruct (Edge e (in_eq _ _)) as [U [Inc P0]]. cbn [map evidence_meet]. split.
  - intros x y X0 Y0. apply filter_In in X0,Y0. apply U; tauto.
  - split; intros x H; apply filter_In in H as [I All]; auto.
    apply filter_In; split; auto. rewrite forallb_forall in All |- *.
    intros l L0. apply in_map_iff in L0 as (z & <- & Z0). apply existsb_exists.
    destruct (Edge z (in_cons _ _ _ Z0)) as [_ [Incl _]].
    specialize (All _ (in_map a _ _ Z0)). apply existsb_exists in All as (y & Y0 & E).
    exists y. split; auto.
Qed.

Local Definition exits_track ptr ex dest :=
  forall e, tracks ptr (edge_facts ex e) (edge_set dest e).

Local Lemma exits_empty ptr : exits_track ptr nm_empty [].
Proof. intros [l poll]. unfold edge_facts,edge_set. destruct poll; cbn [fst snd]; rewrite ?nm_find_empty; apply tracks_nil. Qed.

Local Lemma exits_extend ptr ex dest l fs live : exits_track ptr ex dest -> tracks ptr fs live ->
  exits_track ptr (nm_add l fs ex) (put l live dest).
Proof.
  intros Ex T [n poll]. unfold edge_facts,edge_set. cbn [snd fst]. destruct poll; [apply tracks_nil|].
  rewrite nm_find_add. destruct (name_eqb n l) eqn:E.
  - apply term_eqb_eq in E; subst n. now rewrite lookup_put_same.
  - rewrite lookup_put_other by exact E. exact (Ex (n,false)).
Qed.

Local Lemma entry_tracks ptr info ex dest edges phs : exits_track ptr ex dest ->
  tracks ptr (start_facts info ex edges phs) (entry_kill phs (evidence_meet (map (edge_set dest) edges))).
Proof.
  intro Ex. pose proof (meet_tracks ptr (edge_facts ex) (edge_set dest) edges (fun e _ => Ex e)) as M.
  unfold start_facts,entry_kill.
  assert (Filtered : tracks ptr (filter (single_names info) (evidence_meet (map (edge_facts ex) edges)))
     (evidence_meet (map (edge_set dest) edges))).
  { eapply tracks_sub; [exact M|intros a H; now apply filter_In in H as [H _]]. }
  revert Filtered. generalize (filter (single_names info) (evidence_meet (map (edge_facts ex) edges))),
    (evidence_meet (map (edge_set dest) edges)).
  induction phs as [|[d cls pairs] ps IH]; intros xs ys T; cbn [fold_left]; [exact T|].
  apply IH,tracks_filter,T.
Qed.

(** The block walk relates the pass's indexed exits to the validator's exit
    table. Every incoming edge supplies related facts, so intersecting them
    and applying the phi definitions gives a valid starting point for the
    next block. *)
Local Lemma blocks_evidence md f g s0 s mode once rep :
  let info := build_names_info f in let inc := build_incoming (fn_blocks f) in
  let ptr := fun v => valid_use (temp_defs f) P v = true in
  (forall l, incoming (fn_blocks g) l = incoming (fn_blocks f) l) ->
  (forall b, In b (fn_blocks f) -> Forall (inst_condition md (temp_defs f) s0 s) (b_insts b)) ->
  PizlonateEvidenceProof.fresh_checks_func f = true ->
  (forall i, is_rep_getter rep i = true -> repeated_getter s i = true) ->
  (mode = RForward -> hull_transfer ptr once (s_once s)) ->
  forall todo ex dest orig final, incl todo (fn_blocks f) -> exits_track ptr ex dest ->
    fold_left (pass_block s0 f) todo (Some orig) = Some final ->
    exists final', fold_left (pass_block s g) (reused_blocks mode once rep info inc ex todo) (Some dest) = Some final'.
Proof.
  intros info inc ptr Incoming Types Fresh Getter Hull todo. unfold PizlonateEvidenceProof.fresh_checks_func in Fresh.
  rewrite forallb_forall in Fresh. induction todo as [|b todo IH]; intros ex dest orig final Inc Tr Run.
  - now exists dest.
  - cbn [fold_left] in Run. rewrite pass_block_some in Run.
    destruct (checked_insts s0 _ _ _) as [old|] eqn:Input;
      [|rewrite pass_fold_none in Run; discriminate Run].
    cbn [reused_blocks]. change (match nm_find (b_label b) inc with Some es => es | None => [] end)
      with (index_edges inc (b_label b)).
    fold (start_facts info ex (index_edges inc (b_label b)) (b_phis b)).
    set (entry := start_facts info ex (index_edges inc (b_label b)) (b_phis b)).
    destruct (reused_insts mode once rep info (build_facts_state info entry) (b_insts b)) as [ins fs] eqn:E.
    set (c := mkBlock (b_label b) (b_phis b) ins (b_jump b)). cbn [fold_left]. rewrite pass_block_some.
    pose proof (Inc b (in_eq _ _)) as B. destruct (wf_build info entry) as [Fs W].
    assert (T : tracks ptr (fs_facts (build_facts_state info entry)) (entry_live g dest c)).
    { rewrite Fs. unfold entry,inc,entry_live,c. cbn [b_label b_phis]. rewrite Incoming,incoming_index.
      apply entry_tracks,Tr. }
    destruct (scan_evidence md (temp_defs f) s0 s mode once rep info Getter Hull
      (S (length ins)) (build_facts_state info entry) (b_insts b) ins fs (entry_live g dest c) (entry_live f orig b) old (Nat.lt_succ_diag_r _) (walk_scan _ _ _ _ _ _ _ _ E)
      (Types _ B) (Fresh _ B) ltac:(eexists; exact Input) W T) as (live & Step & Next).
    change (b_insts c) with ins. rewrite Step. cbn [b_label]. eapply IH;
      [intros z Z0; apply Inc; now right|apply exits_extend; eassumption|exact Run].
Qed.

Local Lemma empty_getter i : is_rep_getter nm_empty i = false.
Proof.
  destruct i as [d cls o args| | | | | | | | | |]; try reflexivity.
  destruct cls; try reflexivity; destruct o; try reflexivity.
  destruct args as [|[| |g] [|]]; reflexivity.
Qed.

Local Lemma stage_getter md f doms s i :
  let gs := repeated_getters md f doms (single_definitions f) in
  s_getters s = gs -> is_rep_getter (nm_of_list gs) i = repeated_getter s i.
Proof.
  intros gs E. destruct i as [d cls o args| | | | | | | | | |]; try reflexivity.
  destruct cls; try reflexivity. destruct o; try reflexivity.
  destruct args as [|[| |sym] [|]]; [reflexivity|reflexivity|reflexivity|reflexivity|reflexivity| |reflexivity].
  unfold repeated_getter,is_rep_getter. rewrite E. apply f_equal with (f:=fun x =>
    match x with Some g1 => name_eqb g1 sym | None => false end). exact (getter_index md f doms d).
Qed.

Local Lemma effective_mode md mode f doms : block_intervals (fn_blocks f) = Some doms ->
  exists m once rep,
    fn_blocks (reuse_checks_func md mode f) =
      reused_blocks m once rep (build_names_info f) (build_incoming (fn_blocks f)) nm_empty (fn_blocks f) /\
    (m = RForward -> setjmp_func f = false /\ once = single_definitions f) /\
    (rep = nm_empty \/ (setjmp_func f = false /\ rep = nm_of_list (repeated_getters md f doms (single_definitions f)))).
Proof.
  intro Dom. unfold reuse_checks_func. destruct mode; try destruct (setjmp_func f) eqn:J;
    rewrite ?Dom,?single_definitions_fast_eq; do 3 eexists. all: split; [reflexivity|].
  all: split; [intros E; try discriminate E; auto|auto].
Qed.

Local Lemma function_evidence md md' mode f ls doms :
  let g := reuse_checks_func md mode f in
  Forall2 edited_item md md' -> fn_blocks f = map source_block ls -> fn_blocks g = map target_block ls ->
  (forall b, In b ls -> Forall (slot_ok (build_names_info f)) (snd b)) ->
  no_dups (map slot_label ls) = true -> block_intervals (fn_blocks f) = Some doms ->
  temp_classes_ok (temp_defs f) = true -> body_types md f ->
  PizlonateEvidenceProof.fresh_checks_func f = true ->
  evidence_pass (stage_sources md f doms) f = true -> evidence_pass (stage_sources md' g doms) g = true.
Proof.
  intros g Mod F G Good ND Dom TC V Fresh Input.
  set (s := stage_sources md' g doms). set (s0 := stage_sources md f doms) in *.
  set (ptr := fun v => valid_use (temp_defs f) P v = true).
  pose proof (function_layout md mode f) as Layout. fold g in Layout.
  pose proof (layout_setjmp _ _ Layout) as J. destruct Layout as (_ & _ & _ & _ & Bs).
  pose proof (slot_ok_member _ _ Good) as K.
  assert (Types : forall b, In b (fn_blocks f) -> Forall (inst_condition md (temp_defs f) s0 s) (b_insts b)).
  { intros b B. apply Forall_forall. intros i I. split; [eauto|].
    apply (stage_allowed md md' mode f ls doms i F G K TC V). apply in_flat_map; eauto. }
  destruct (effective_mode md mode f doms Dom) as (m & once & rep & Out & Forward & Rep). fold g in Out.
  assert (Getter : forall i, is_rep_getter rep i = true -> repeated_getter s i = true).
  { intros i. destruct Rep as [->|[NoJump ->]]; [rewrite empty_getter; discriminate|].
    rewrite (stage_getter md f doms s i); [auto|].
    unfold s,stage_sources. rewrite J,NoJump. cbn [s_getters].
    eapply layout_getters; try eassumption.
    intros d C. apply (ptr_has md mode f TC). unfold valid_use.
    now rewrite (HalfCheckProof.temp_classes_ok_lookup _ _ _ TC C). }
  assert (Hull : m = RForward -> hull_transfer ptr once (s_once s)).
  { intros M. destruct (Forward M) as [NoJump ->]. unfold s,stage_sources. rewrite J,NoJump.
    cbn [s_once]. exact (edit_hull _ _ (function_lookup md mode f) ptr (ptr_has md mode f TC) (query_flight md f V)). }
  rewrite evidence_pass_exits in Input |- *. destruct (pass_exits s0 f) as [old|] eqn:E; [|discriminate Input].
  unfold pass_exits in E |- *. fold s. rewrite Out.
  destruct (blocks_evidence md f g s0 s m once rep (fun l => layout_incoming _ _ l Bs) Types Fresh Getter Hull
    (fn_blocks f) nm_empty [] [] old (incl_refl _) (exits_empty ptr) E) as [new ->]. reflexivity.
Qed.

(** ## Module validity

    The validator checks block structure, operand types, dominance and
    stack locals in each function. In checked modules it also checks
    live evidence, uses of limits, and polls on cycles. *)
Local Lemma function_valid md mode f :
  valid_func md f = true -> PizlonateEvidenceProof.fresh_checks_func f = true ->
  valid_func (reuse_checks_module mode md) (reuse_checks_func md mode f) = true.
Proof.
  intros Valid Fresh. set (g := reuse_checks_func md mode f). set (md' := reuse_checks_module mode md).
  pose proof (module_layout md mode) as Modules. fold md' in Modules.
  pose proof (function_layout md mode f) as Layout. fold g in Layout.
  destruct (layout_module_queries _ _ Modules) as (_ & _ & _ & _ & Stage).
  destruct Layout as (Name & Link & Ret & Params & Blocks).
  pose proof (function_layout md mode f) as Layout. fold g in Layout.
  assert (Labels : map b_label (fn_blocks g) = map b_label (fn_blocks f))
    by exact (headers_map (fun l _ => l) _ _ Blocks).
  assert (Incoming : forall l, existsb (fun b => mem l (succ_labels (b_jump b))) (fn_blocks g) =
                               existsb (fun b => mem l (succ_labels (b_jump b))) (fn_blocks f)).
  { clear -Blocks. intro l. induction Blocks as [|b c bs cs (_ & _ & J & _) _ IH]; cbn [existsb]; congruence. }
  pose proof (layout_intervals _ _ Blocks) as Inter.
  unfold valid_func in Valid |- *. rewrite Link,Ret,(layout_extended _ _ Layout),
    (layout_proof_classes _ _ Layout),Stage,Labels.
  destruct (fn_blocks f) as [|entry bs] eqn:B; [discriminate Valid|].
  destruct (fn_blocks g) as [|c cs] eqn:C; [discriminate Labels|].
  injection Labels as Label _. rewrite Label,Incoming,Inter.
  destruct (block_intervals (entry::bs)) as [doms|] eqn:D; [|discriminate Valid].
  repeat rewrite andb_true_iff in Valid |- *.
  destruct Valid as [[[[[[[[[[[SSA LinkOK] RetOK] Ext] ND] TC] NoIn] Cl] Dom] Local] BV] Stg].
  apply negb_true_iff in NoIn as No.
  destruct (function_sites md mode f entry bs doms B D ND No) as (ls & F0 & G0 & Good). fold g in G0,Good.
  assert (ND' : no_dups (map slot_label ls) = true).
  { rewrite <- B,F0,map_map in ND. exact ND. }
  assert (K : forall b, In b ls -> Forall (slot_ok (build_names_info f)) (snd b))
    by (intros; now apply Good).
  assert (Ty : body_types md f) by (apply block_input_types; now rewrite B).
  change (ret_ok f = true) in RetOK. rewrite <- B in BV. rewrite <- C.
  destruct (layout_blocks_valid md md' f g ls doms Modules Layout F0 G0 Good TC Cl RetOK BV) as [TC' BV'].
  repeat split; try assumption.
  - now apply reuse_unique.
  - exact (layout_domination _ _ _ _ _ F0 G0 Params ND' TC Cl RetOK BV Good Dom).
  - exact (layout_locals md mode f ls F0 G0 K ND' Local).
  - apply orb_true_iff in Stg as [Off|On]; apply orb_true_iff; [now left|right].
    unfold stage_func in On |- *. repeat rewrite andb_true_iff in On |- *.
    destruct On as [[Pass Limits] Poll]. repeat split.
    + apply (function_evidence md md' mode f ls doms Modules F0 G0 K ND'); auto. now rewrite B.
    + exact (layout_limit_reads md f g ls doms Layout F0 G0 Good TC Ty Limits).
    + now rewrite (layout_polls _ _ Layout).
Qed.

Local Lemma layout_name a b : edited_item a b -> Validate.defined_name b = Validate.defined_name a.
Proof.
  destruct a as [f| | |], b as [g| | |]; cbn [edited_item]; intro H; try discriminate H; try congruence.
  cbn [Validate.defined_name]. now rewrite (proj1 H).
Qed.

Local Lemma layout_unique md md' : Forall2 edited_item md md' -> unique_names md' = unique_names md.
Proof.
  intro L0. unfold unique_names. match goal with |- context [fold_left ?step md' ?start] =>
    assert (E : forall acc, fold_left step md' acc = fold_left step md acc)
  end.
  { induction L0 as [|a b xs ys H L0 IH]; intros acc; cbn [fold_left]; auto.
    rewrite (layout_name _ _ H). apply IH. }
  now rewrite E.
Qed.

(** Check reuse preserves validation when every input raw access is
    paired with its own check. *)
Theorem reuse_checks_preserves_valid : forall mode md,
  Validate.valid md = Some true ->
  PizlonateEvidenceProof.fresh_checks_module md = true ->
  Validate.valid (reuse_checks_module mode md) = Some true.
Proof.
  intros mode md V Fresh. unfold Validate.valid in V |- *.
  assert (Outside : forall items, existsb (fun it => match it with IOutside _ _ => true | _ => false end)
    (map (reuse_checks_item md mode) items) =
    existsb (fun it => match it with IOutside _ _ => true | _ => false end) items).
  { induction items as [|it items IH]; cbn [map existsb]; [reflexivity|]. rewrite IH. destruct it; reflexivity. }
  unfold reuse_checks_module at 1. rewrite Outside. destruct (existsb _ md); [discriminate V|].
  injection V as V. f_equal. unfold valid_items in V |- *. apply andb_true_iff in V as [Unique Valid].
  pose proof (module_layout md mode) as Layout. apply andb_true_iff. split; [now rewrite (layout_unique _ _ Layout)|].
  unfold PizlonateEvidenceProof.fresh_checks_module in Fresh. rewrite forallb_forall in Valid,Fresh |- *.
  intros it I. apply in_map_iff in I as (x & <- & X). specialize (Valid _ X). specialize (Fresh _ X).
  destruct x as [f| | |]; cbn [reuse_checks_item] in *.
  - now apply function_valid.
  - reflexivity.
  - now rewrite (layout_valid_data _ _ _ _ _ _ Layout).
  - now rewrite (layout_valid_alias _ _ _ _ _ Layout).
Qed.

(** ## Runtime soundness

    The runtime soundness theorem accepts any module that passes
    validation. Check reuse supplies that premise for a fresh input,
    and pizlonation supplies both validity and freshness. *)
Module CheckReuseSound (R : Runtime).

  Module PS := PizlonateSound R.

  (** A run of a function in the rewritten module cannot take an
      unchecked step from a reachable configuration. *)
  Theorem valid_reuse_checks_no_unchecked : forall mode md ge f xs fr m fuel s0 c s w,
    Validate.valid md = Some true ->
    PizlonateEvidenceProof.fresh_checks_module md = true ->
    ge_module ge = reuse_checks_module mode md -> ge_free ge = R.free ->
    In (IFunc f) (reuse_checks_module mode md) -> call_frame f xs = Some fr -> R.ready s0 m ->
    PS.S.GD.G.H.P.I.RM.mreachable ge (mkConfig fr [] m fuel, s0) (c,s) ->
    step ge c <> Done (Unchecked w).
  Proof.
    intros mode md ge f xs fr m fuel s0 c s w V Fresh.
    exact (PS.valid_module_no_unchecked ge _ f xs fr m fuel s0 c s w
             (reuse_checks_preserves_valid mode md V Fresh)).
  Qed.

  (** Pizlonation establishes the hypotheses for running check reuse on
      decoded instructions. *)
  Theorem pizlonate_reuse_checks_no_unchecked : forall mode m_in m_out md ge f xs fr m fuel s0 c s w,
    PizlonateEvidenceProof.valid_unchecked_module m_in ->
    Pizlonate.pizlonate_module m_in = Some m_out -> Transport.decode_module m_out = Some md ->
    ge_module ge = reuse_checks_module mode md -> ge_free ge = R.free ->
    In (IFunc f) (reuse_checks_module mode md) -> call_frame f xs = Some fr -> R.ready s0 m ->
    PS.S.GD.G.H.P.I.RM.mreachable ge (mkConfig fr [] m fuel, s0) (c,s) ->
    step ge c <> Done (Unchecked w).
  Proof.
    intros mode m_in m_out md ge f xs fr m fuel s0 c s w Hin Run Dec.
    destruct (PizlonateProof.pizlonate_module_valid _ _ Hin Run) as (md' & Dec' & V).
    rewrite Dec in Dec'. injection Dec' as <-.
    exact (valid_reuse_checks_no_unchecked mode md ge f xs fr m fuel s0 c s w V
             (PizlonateProof.pizlonate_module_fresh_checks _ _ _ Hin Run Dec)).
  Qed.

End CheckReuseSound.

Module InterpCheckReuseSound := CheckReuseSound InterpRuntime.

(** The interpreter executes the rewritten module with its own implementation
    of the runtime's free operation. *)
Corollary interp_reuse_checks_no_unchecked : forall mode md globals f xs fr m fuel s0 c s w,
  let md' := reuse_checks_module mode md in
  let ge := mkGenv md' globals InterpRuntime.free in
  Validate.valid md = Some true -> PizlonateEvidenceProof.fresh_checks_module md = true ->
  In (IFunc f) md' -> call_frame f xs = Some fr -> InterpRuntime.ready s0 m ->
  InterpCheckReuseSound.PS.S.GD.G.H.P.I.RM.mreachable ge (mkConfig fr [] m fuel, s0) (c,s) ->
  step ge c <> Done (Unchecked w).
Proof.
  intros mode md globals f xs fr m fuel s0 c s w md' ge V Fresh.
  exact (InterpCheckReuseSound.valid_reuse_checks_no_unchecked mode md ge f xs fr m fuel s0 c s w
           V Fresh eq_refl eq_refl).
Qed.

(** Pizlonation followed by check reuse produces code that the interpreter
    can execute without an unchecked step. *)
Corollary interp_pizlonate_reuse_checks_no_unchecked : forall mode m_in m_out md globals f xs fr m fuel s0 c s w,
  let md' := reuse_checks_module mode md in
  let ge := mkGenv md' globals InterpRuntime.free in
  PizlonateEvidenceProof.valid_unchecked_module m_in ->
  Pizlonate.pizlonate_module m_in = Some m_out -> Transport.decode_module m_out = Some md ->
  In (IFunc f) md' -> call_frame f xs = Some fr -> InterpRuntime.ready s0 m ->
  InterpCheckReuseSound.PS.S.GD.G.H.P.I.RM.mreachable ge (mkConfig fr [] m fuel, s0) (c,s) ->
  step ge c <> Done (Unchecked w).
Proof.
  intros mode m_in m_out md globals f xs fr m fuel s0 c s w md' ge Hin Run Dec.
  exact (InterpCheckReuseSound.pizlonate_reuse_checks_no_unchecked mode m_in m_out md ge f xs fr m fuel s0 c s w
           Hin Run Dec eq_refl eq_refl).
Qed.

(** ## Interpreter examples

    The three example modules exercise scalar reuse, forward hull coverage, and
    repeated getters. Each input passes the validator and the freshness check,
    so the same soundness theorem applies to all three outputs. *)

(** The scalar example reads its second word through the first check's proof. *)
Example example_reuse_plain_no_unchecked : forall globals xs fr m fuel s0 c s w,
  let md := [IFunc example_reuse_plain_output] in
  let ge := mkGenv md globals InterpRuntime.free in
  call_frame example_reuse_plain_output xs = Some fr -> InterpRuntime.ready s0 m ->
  InterpCheckReuseSound.PS.S.GD.G.H.P.I.RM.mreachable ge (mkConfig fr [] m fuel, s0) (c,s) ->
  step ge c <> Done (Unchecked w).
Proof.
  intros globals xs fr m fuel s0 c s w md ge.
  apply (InterpCheckReuseSound.valid_reuse_checks_no_unchecked RPlain [IFunc example_reuse_plain_input]
           ge example_reuse_plain_output xs fr m fuel s0 c s w);
    first [vm_compute; reflexivity | left; reflexivity].
Qed.

(** The forward example reuses evidence from two checks to read a word between them. *)
Example example_reuse_forward_no_unchecked : forall globals xs fr m fuel s0 c s w,
  let md := [IFunc example_reuse_forward_output] in
  let ge := mkGenv md globals InterpRuntime.free in
  call_frame example_reuse_forward_output xs = Some fr -> InterpRuntime.ready s0 m ->
  InterpCheckReuseSound.PS.S.GD.G.H.P.I.RM.mreachable ge (mkConfig fr [] m fuel, s0) (c,s) ->
  step ge c <> Done (Unchecked w).
Proof.
  intros globals xs fr m fuel s0 c s w md ge.
  apply (InterpCheckReuseSound.valid_reuse_checks_no_unchecked RForward [IFunc example_reuse_forward_input]
           ge example_reuse_forward_output xs fr m fuel s0 c s w);
    first [vm_compute; reflexivity | left; reflexivity].
Qed.

(** The getter example keeps the first proof across the second copy of the local data symbol. *)
Example example_reuse_getter_no_unchecked : forall globals f xs fr m fuel s0 c s w,
  let ge := mkGenv example_reuse_getter_output globals InterpRuntime.free in
  In (IFunc f) example_reuse_getter_output ->
  call_frame f xs = Some fr -> InterpRuntime.ready s0 m ->
  InterpCheckReuseSound.PS.S.GD.G.H.P.I.RM.mreachable ge (mkConfig fr [] m fuel, s0) (c,s) ->
  step ge c <> Done (Unchecked w).
Proof.
  intros globals f xs fr m fuel s0 c s w ge Hin.
  apply (InterpCheckReuseSound.valid_reuse_checks_no_unchecked RGetter example_reuse_getter_input
           ge f xs fr m fuel s0 c s w); try exact Hin; vm_compute; reflexivity.
Qed.
