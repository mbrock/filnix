(** The [[validator]] can authorize a later access from one live
    [[check]] or from several checks on the same object. The
    compiler then reloads the original pointer and adds the byte
    offset of the new access. We show why the resulting address
    still passes the IR check, including the case where the
    addition wraps. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Nanofil Require Import Term Maps Syntax Cfg Values Memory Runtime Ops Semantics
  Validate Coverage Walk Sites Single Evidence Chain.
From Backend Require Import Plan.
From Backend Require Fuse.
Import ListNotations.
Local Open Scope Z_scope.

(** ## The evidence for a later access

    One live fact can establish the full range of the access. The
    validator can also use the lower end of one range and the upper
    end of another. It translates these ranges to offsets from the
    pointer named by the access. *)

(** If the validator can compute a distance from an operand
    to itself, the two offsets cancel. *)
Lemma self_distance once p :
  pointer_distance once (Tmp p) (Tmp p) = None \/
  pointer_distance once (Tmp p) (Tmp p) = Some 0.
Proof.
  unfold pointer_distance, guard_chain, exact_base, once_has.
  generalize 63%nat. intro fuel.
  cbn [guard_chain_go first_some].
  destruct (lookup p once) as [d|] eqn:Def.
  - right. cbn [Z.eqb andb]. unfold name_eqb. now rewrite term_eqb_refl.
  - now left.
Qed.

(** Each translated range comes from a live pointer with a known
    distance from the pointer that the compiler will reload. *)
Definition translated_spans p live once :=
  flat_map (fun f =>
    match pointer_distance once (f_p f) p with
    | Some d =>
        let lo := f_lo f + d in
        let hi := f_hi f + d in
        if near_offset d && near_offset lo && near_offset hi
        then [(lo, hi, f_r f)] else []
    | None => []
    end) live.

(** The first fact supplies alignment even if the bounds and the
    right to write come from other checks. *)
Inductive reuse_evidence (m : Memory.mem) (pp : ptr) (i : inst) (q : name) : Prop :=
| SingleRange lo hi r al :
    check_passes m pp lo hi r al ->
    covered_access i q lo hi r al = true ->
    reuse_evidence m pp i q
| HullRange lo hi r al p live once :
    check_passes m pp lo hi r al ->
    hull_covered i q p lo al live once = true ->
    (forall l h rights, In (l,h,rights) (translated_spans p live once) ->
       near_offset l = true /\ near_offset h = true /\
       exists align, check_passes m pp l h rights align) ->
    reuse_evidence m pp i q.

(** A successful validator step selects a live proof. Its value
    and the value of its pointer agree. For a hull we use the
    dominance and scope of each source to justify every translated
    check at the current program point. *)
Theorem validated_reuse ge md fr m l k i rest live rest' live' q x off need :
  checked_module md -> In (IFunc (fr_fn fr)) md ->
  is_reachable (fn_doms (fr_fn fr)) l = true ->
  scope_plain ge fr m -> point_site (fr_fn fr) (fr_at fr) = Some (l,k) ->
  facts_hold ge m (fr_env fr) live ->
  (forall fa y, In fa live -> f_p fa = Tmp y ->
    once_has (single_definitions (fr_fn fr)) y = true -> dominating (fr_fn fr) l k y) ->
  raw_access i = Some (q,x,off,need) ->
  checked_inst_rest (fn_src md (fr_fn fr)) i rest live = Some (rest',live') ->
  exists fa pp, fact_of q live = Some fa /\
    lookup q (fr_env fr) = Some (WPtr pp) /\
    value_x ge (fr_env fr) P (f_p fa) = Some (WPtr pp) /\
    reuse_evidence m pp i q.
Proof.
  intros Md Fn Reach Scope Site Live Dom Raw Valid.
  assert (Ordinary : pass_special i = false).
  { destruct i as [d cls o args| | | | | | | | | | ]; try discriminate Raw; try reflexivity.
    destruct o; try discriminate Raw; destruct cls; reflexivity. }
  rewrite checked_inst_rest_generic in Valid by exact Ordinary.
  destruct (generic_rest_shape _ _ _ _ _ _ Valid) as [_ [_ Shape]].
  destruct (Shape q x off need Raw) as [fa [Fact Cover]].
  destruct (fact_of_in _ _ _ Fact) as [InLive Q].
  destruct (Live _ InLive) as [pp [Proof [Pointer Pass]]]. rewrite Q in Proof.
  exists fa, pp. split; [exact Fact|]. split; [exact Proof|]. split; [exact Pointer|].
  destruct Cover as [Single|Hull].
  - exact (SingleRange _ _ _ _ _ _ _ _ Pass Single).
  - destruct (fn_src_cases md (fr_fn fr)) as [[_ E]|[_ E]]; rewrite E in Hull;
      cbn [s_once] in Hull.
    + rewrite hull_covered_nil in Hull. discriminate.
    + eapply HullRange; [exact Pass|exact Hull|]. intros lo hi r Span.
      exact (hull_span_passes ge md fr m l k Md Fn Reach Scope Site
        live (f_p fa) pp lo hi r Live Dom Pointer (fun y => Dom fa y InLive) Span).
Qed.

(** ## Checking the actual address

    A translated offset is a signed distance. The raw address
    reduces the sum modulo the machine word size. The hull rule
    uses the size of the address space and the distance limits
    to rule out wrapping between the two proven bounds. *)

Theorem reused_access_ok m pp i q x off need :
  objects_fit (m_regions m) ->
  raw_access i = Some (q,x,off,need) -> reuse_evidence m pp i q ->
  let a := raw_address (ptr_addr pp) off in
  let sz := access_size_align x in
  access_res m a (ptr_cap pp) (fst sz) need (snd sz) = Some ok.
Proof.
  intros Fit Raw Evidence a sz. unfold a, sz.
  destruct Evidence as [lo hi r al Pass Cover | lo hi r al p live once Pass Hull Spans].
  - destruct (covered_access_checked _ _ _ _ _ _ _ _ Fit Cover Pass)
      as [y [delta [rights [Access Valid]]]].
    rewrite Raw in Access. now inversion Access; subst.
  - unfold hull_covered in Hull. rewrite Raw in Hull.
    pose proof (access_size_align_pos x) as [Size Align].
    pose proof (access_align_divides x) as Div.
    destruct (access_size_align x) as [n aa]. cbn in Size, Align, Div |- *.
    cbv zeta in Hull. fold (translated_spans p live once) in Hull.
    repeat rewrite andb_true_iff in Hull.
    destruct Hull as [[[[[[[_ Al] Delta] _] _] Below] Above] Writeable].
    apply Z.eqb_eq in Al, Delta.
    apply existsb_exists in Below as [[[l1 h1] r1] [In1 Left]].
    apply existsb_exists in Above as [[[l2 h2] r2] [In2 Right]].
    apply Z.leb_le in Left, Right.
    destruct (Spans _ _ _ In1) as [_ [H1 [al1 Check1]]].
    destruct (Spans _ _ _ In2) as [L2 [_ [al2 Check2]]].
    unfold near_offset in H1, L2.
    apply andb_true_iff in H1 as [Near1 _], L2 as [_ Near2].
    apply Z.leb_le in Near1, Near2.
    refine (cap_access_hull _ _ _ l1 (h1-l1) r1 al1 l2 (h2-l2) r2 al2 off n need aa
      Fit Check1 Check2 _ Near2 Left _ Size _ _); [lia|lia| |].
    + unfold check_passes, access_res in Pass. apply cap_access_aligned in Pass.
      unfold raw_address in Pass |- *.
      rewrite (Z.mod_mod_divide _ _ _ Div).
      replace (ptr_addr pp + off) with ((ptr_addr pp + lo) + (off - lo)) by lia.
      apply aligned_add; [exact Align| |exact Delta].
      rewrite <- (Z.mod_mod_divide _ _ _ Div).
      exact (aligned_divisor _ _ _ Align Pass Al).
    + destruct need; [now left|right].
      apply existsb_exists in Writeable as [[[l3 h3] r3] [In3 Write3]].
      destruct r3; [discriminate|].
      destruct (Spans _ _ _ In3) as [_ [_ [al3 Check3]]].
      exists (raw_address (ptr_addr pp) l3), (h3-l3), al3. exact Check3.
Qed.

(** ## Which accesses the compiler reuses

    Fusion searches the current block first. If the proof is
    absent there, it looks up the function's single definitions.
    The offset must fit a signed 32-bit immediate even though the
    address calculation uses a 64-bit register. *)

Definition proof_operand single pr q :=
  match nm_find q (Fuse.by_q pr) with
  | Some v => Some v
  | None => nm_find q single
  end.

Definition reuse_choice single pr q p off :=
  proof_operand single pr q = Some p /\ -2147483648 <= off <= 2147483647.

Local Lemma reuse_step single pr i rest q p off a :
  Fuse.reusable i = Some (q,off) ->
  Fuse.fused_inst i rest = None ->
  (forall v, Fuse.proven_access Fuse.Heap i q (AtValue v) = Some (a v)) ->
  (forall v, a v = a p -> v = p) ->
  (Fuse.fused_step single pr i rest = Some (FReused (a p),false) <->
    reuse_choice single pr q p off).
Proof.
  intros Reuse Skip Access Inj.
  unfold Fuse.fused_step, reuse_choice, proof_operand. rewrite Reuse, Skip.
  assert (Range : (-2147483648 <=? off) && (off <=? 2147483647) = true <->
                  -2147483648 <= off <= 2147483647).
  { now rewrite andb_true_iff, !Z.leb_le. }
  destruct (nm_find q (Fuse.by_q pr)) as [v|]; [|destruct (nm_find q single) as [v|]].
  3: split; [discriminate|intros [H _]; discriminate].
  all: rewrite Access, <- Range;
    destruct ((-2147483648 <=? off) && (off <=? 2147483647));
    [split; [intro H; injection H as H; apply Inj in H; now subst|
             intros [H _]; injection H as H; now subst]
    |split; [discriminate|intros [_ H]; discriminate]].
Qed.

Lemma fuse_reused_load single pr d k t off q p rest :
  Fuse.fused_step single pr (Let d k (RawLoad t off) [Tmp q]) rest =
    Some (FReused (ALoad d k t off (AtValue p)),false) <->
  reuse_choice single pr q p off.
Proof.
  apply (reuse_step _ _ _ _ _ _ _ (fun v => ALoad d k t off (AtValue v))).
  - destruct k; reflexivity.
  - destruct k; reflexivity.
  - intro v. destruct k; cbn [Fuse.proven_access]; unfold name_eqb;
      rewrite term_eqb_refl; reflexivity.
  - congruence.
Qed.

Lemma fuse_reused_store single pr w off v q p rest :
  Fuse.fused_step single pr (RawStore w off v (Tmp q)) rest =
    Some (FReused (AStore w off v (AtValue p)),false) <->
  reuse_choice single pr q p off.
Proof.
  apply (reuse_step _ _ _ _ _ _ _ (fun x => AStore w off v (AtValue x)));
    try reflexivity; [|congruence].
  intro x. cbn [Fuse.proven_access]. unfold name_eqb. now rewrite term_eqb_refl.
Qed.

Lemma fuse_reused_pointer_load single pr d off q p rest :
  Fuse.fused_step single pr (Let d P (RawLoadPointer off load_effects) [Tmp q]) rest =
    Some (FReused (ALoadPointer d off load_effects (AtValue p)),false) <->
  reuse_choice single pr q p off.
Proof.
  apply (reuse_step _ _ _ _ _ _ _ (fun x => ALoadPointer d off load_effects (AtValue x)));
    try reflexivity; [|congruence].
  intro x. cbn [Fuse.proven_access]. unfold name_eqb. rewrite term_eqb_refl. reflexivity.
Qed.

(** The atomic load protocol needs its own adjacent check. Neither
    the validator nor fusion accepts a stand-alone atomic load. *)
Lemma atomic_load_not_reused single pr d off q rest :
  let i := Let d P (RawLoadPointer off atomic_load_effects) [Tmp q] in
  reusing_access i XPtr = false /\ Fuse.fused_step single pr i rest = None.
Proof. split; reflexivity. Qed.
