(** Replacing a full heap check with a [[half_check|half check]] omits either
    the lower-bound test or the upper-bound test on the strength of a
    dominating earlier check. To guarantee that this transformation never
    introduces an [[unchecked]] runtime fault, we prove that
    [HalfCheck.half_checks_module] preserves every structural, typing,
    dominance, and evidence requirement of [Validate.valid].

    Because [PizlonateSoundness](PizlonateSoundness.v) proves that every
    module accepted by [Validate.valid] never steps to an [[unchecked]]
    outcome under any [Runtime], validity preservation immediately yields
    end-to-end runtime soundness for [half_checks_module] alone and in
    composition with [Pizlonate.pizlonate_module]. The general soundness
    proof uses the laws supplied by its [Runtime] argument. The top-level
    results and the [InterpRuntime] instance are closed under the global
    context. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Nanofil Require Import Term Maps Syntax Cfg Values Memory Runtime Ops Semantics Machine
  Validate ValidFast Transport Walk Soundness.
From Backend Require Import PizlonateSoundness HalfCheck.
From Backend Require Pizlonate PizlonateEvidenceProof PizlonateProof IrTerm Nfb.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Arguments guard_chain : simpl never.
Local Arguments offset_interval : simpl never.
Local Arguments pointer_distance : simpl never.

(** ## Structural refinement of the half-check pass

    Every instruction produced by [half_insts] is either unchanged or a
    `Check` rewritten in place into a `HalfCheck` with the same
    destination, pointer, bounds, rights, and alignment. Establishing this
    refinement relation first lets the later validity proofs reuse
    generic invariance lemmas across every check that does not inspect
    the `Check` versus `HalfCheck` constructor. *)

(** Rewriting one block's instruction list with [half_insts] refines the
    original instructions pairwise under [half_refines_inst]. *)
Local Lemma half_insts_refines : forall once doms sources l idx ins,
  Forall2 half_refines_inst ins (half_insts once doms sources l idx ins).
Proof.
  intros once doms sources l idx ins. revert idx.
  induction ins as [|i rest IH]; intros idx; simpl; constructor; [|apply IH].
  destruct i as [q k o args | | | | | | | | | | ]; try (left; reflexivity).
  destruct k; try (left; reflexivity).
  destruct o; try (left; reflexivity).
  destruct args as [|p [|]]; try (left; reflexivity).
  destruct rest as [|nxt rest']; try (left; reflexivity).
  destruct (find_half_source once doms sources l idx p lo hi) as [[q1 bd]|]; [|left; reflexivity].
  right. do 8 eexists. split; reflexivity.
Qed.

(** Rewriting a whole function with [half_checks_func] preserves its header
    and refines every block pairwise under [half_refines_block]. *)
Local Lemma half_checks_func_refines : forall f,
  half_refines_item (IFunc f) (IFunc (half_checks_func f)).
Proof.
  intros f. unfold half_checks_func.
  destruct (setjmp_func f).
  - repeat split; auto. induction (fn_blocks f); constructor; auto.
    repeat split; auto. induction (b_insts a); constructor; [left|]; auto.
  - destruct (block_intervals (fn_blocks f)) as [doms|].
    + repeat split; auto.
      induction (fn_blocks f) as [|b bs IH]; simpl; constructor; [|exact IH].
      destruct (is_reachable doms (b_label b)); repeat split; auto.
      * apply half_insts_refines.
      * induction (b_insts b); constructor; [left|]; auto.
    + repeat split; auto. induction (fn_blocks f); constructor; auto.
      repeat split; auto. induction (b_insts a); constructor; [left|]; auto.
Qed.

(** Every module transformed by [half_checks_module] satisfies
    [half_refines_module] against its input. *)
Theorem half_checks_refines : forall md,
  half_refines_module md (half_checks_module md).
Proof.
  intros md. induction md as [|it rest IH]; simpl; constructor; [|exact IH].
  destruct it as [f | | |]; simpl; [apply half_checks_func_refines | reflexivity | reflexivity | reflexivity].
Qed.

(** Boolean equality on pairs of equal lists satisfies [forall2b] whenever
    the element test is reflexive. *)
Local Lemma forall2b_refl {X : Type} (p : X -> X -> bool) :
  (forall x, p x x = true) -> forall xs, forall2b p xs xs = true.
Proof.
  intros Hp xs. induction xs as [|x xs IH]; simpl; [reflexivity|].
  rewrite Hp, IH. reflexivity.
Qed.

(** Lifting propositional [Forall2] into executable [forall2b] succeeds
    whenever the pointwise relation implies the boolean test. *)
Local Lemma forall2_to_forall2b {X : Type} (R : X -> X -> Prop) (p : X -> X -> bool) :
  (forall x y, R x y -> p x y = true) ->
  forall xs ys, Forall2 R xs ys -> forall2b p xs ys = true.
Proof.
  intros Hp xs ys H. induction H; simpl; [reflexivity|].
  rewrite (Hp _ _ H), IHForall2. reflexivity.
Qed.

(** Structural refinement [half_refines_inst] implies the executable check
    [half_refines_inst_b]. *)
Local Lemma half_refines_inst_to_b : forall i0 i1,
  half_refines_inst i0 i1 -> half_refines_inst_b i0 i1 = true.
Proof.
  intros i0 i1 [<- | (q & bd & lo & hi & r & al & q1 & p & -> & ->)];
    unfold half_refines_inst_b.
  - rewrite term_eqb_refl. reflexivity.
  - apply orb_true_iff. right.
    rewrite name_eqb_refl, !Z.eqb_refl.
    destruct r; simpl; [|];
      destruct p; simpl; rewrite ?name_eqb_refl, ?term_eqb_refl, ?Z.eqb_refl; reflexivity.
Qed.

(** Every module transformed by [half_checks_module] satisfies the
    executable refinement predicate [half_refines_module_b]. *)
Theorem half_checks_refines_b : forall md,
  half_refines_module_b md (half_checks_module md) = true.
Proof.
  intros md. unfold half_refines_module_b.
  eapply forall2_to_forall2b; [|apply half_checks_refines].
  intros it0 it1 H. destruct it0 as [f0 | | |], it1 as [f1 | | |];
    cbn [half_refines_item_b half_refines_item] in *;
    try discriminate H; try (inversion H; subst; apply term_eqb_refl).
  destruct H as (Hn & Hlk & Hr & Hps & Hbs).
  rewrite Hn, Hlk, Hr, Hps, name_eqb_refl, !term_eqb_refl.
  rewrite (forall2b_refl (fun a b => class_eqb (fst a) (fst b) && name_eqb (snd a) (snd b)))
    by (intros [k n]; simpl; rewrite name_eqb_refl; destruct k; reflexivity).
  simpl. eapply forall2_to_forall2b; [|exact Hbs].
  intros b0 b1 (Hl & Hph & Hj & His). unfold half_refines_block_b.
  rewrite Hl, Hph, Hj, name_eqb_refl, !term_eqb_refl.
  rewrite (forall2b_refl (fun x y => term_eqb (IrTerm.enc_phi x) (IrTerm.enc_phi y))) by (intros; apply term_eqb_refl).
  rewrite (forall2_to_forall2b _ _ half_refines_inst_to_b _ _ His).
  reflexivity.
Qed.

(** ## Structural invariants preserved by refinement

    Because [half_refines_module] alters only `Check` instructions into
    `HalfCheck` instructions with the same temporary destination, class,
    and pointer operand, almost every static property computed by
    [Validate](Validate.v)—including symbol tables, control-flow intervals,
    temporary classes, definition sites, guard chains, renew sources,
    scheduled checks, and repeated getters—remains completely unchanged. *)

(** Helper predicate [half_refines_def] lifts [half_refines_inst] to the
    [def] entries stored in [all_defs] and [single_definitions]. *)
Local Definition half_refines_def (d0 d1 : def) : Prop :=
  match d0, d1 with
  | DInst i0, DInst i1 => half_refines_inst i0 i1
  | _, _ => d0 = d1
  end.

(** Helper predicate [half_refines_func] unpacks [half_refines_item] on
    two core-subset functions. *)
Local Definition half_refines_func (f0 f1 : func) : Prop :=
  fn_name f0 = fn_name f1 /\
  fn_linkage f0 = fn_linkage f1 /\
  fn_ret f0 = fn_ret f1 /\
  fn_params f0 = fn_params f1 /\
  Forall2 half_refines_block (fn_blocks f0) (fn_blocks f1).

(** Transforming a module with [half_checks_module] never introduces or
    removes [IOutside] items. *)
Local Lemma half_checks_exists_outside : forall md,
  existsb (fun it => match it with IOutside _ _ => true | _ => false end) (half_checks_module md) =
  existsb (fun it => match it with IOutside _ _ => true | _ => false end) md.
Proof.
  induction md as [|it rest IH]; simpl; [reflexivity|].
  destruct it; simpl; rewrite ?IH; reflexivity.
Qed.

(** Every item keeps the same [Validate.defined_name] under [half_refines_item]. *)
Local Lemma refines_defined_name : forall it0 it1,
  half_refines_item it0 it1 -> Validate.defined_name it1 = Validate.defined_name it0.
Proof.
  intros it0 it1 H. destruct it0 as [f0 | | |], it1 as [f1 | | |]; simpl in *;
    try (inversion H; reflexivity).
  destruct H as (Hn & _). rewrite Hn. reflexivity.
Qed.

(** Pairwise module refinement preserves [unique_names]. *)
Local Lemma refines_unique_names : forall md0 md1,
  half_refines_module md0 md1 -> unique_names md1 = unique_names md0.
Proof.
  intros md0 md1 H. unfold unique_names.
  assert (Hf : forall acc,
            fold_left (fun acc it =>
                         let* seen := acc in
                         match Validate.defined_name it with
                         | Some n => if nm_mem n seen then None else Some (nm_add n tt seen)
                         | None => Some seen
                         end) md1 acc =
            fold_left (fun acc it =>
                         let* seen := acc in
                         match Validate.defined_name it with
                         | Some n => if nm_mem n seen then None else Some (nm_add n tt seen)
                         | None => Some seen
                         end) md0 acc).
  { induction H as [|it0 it1 r0 r1 Hit Hrest IH]; intros acc; simpl; [reflexivity|].
    rewrite (refines_defined_name _ _ Hit). apply IH. }
  rewrite Hf. reflexivity.
Qed.

(** Pairwise instruction refinement preserves any predicate that takes the
    same value on `Check` and `HalfCheck`. *)
Local Lemma refines_inst_existsb : forall (p : inst -> bool) is0 is1,
  (forall q bd lo hi r al q1 v,
     p (Let q A (HalfCheck bd lo hi r al) [Tmp q1; v]) = p (Let q A (Check lo hi r al) [v])) ->
  Forall2 half_refines_inst is0 is1 ->
  existsb p is1 = existsb p is0.
Proof.
  intros p is0 is1 Hp H. induction H as [|i0 i1 r0 r1 Hi Hr IH]; simpl; [reflexivity|].
  rewrite IH. f_equal.
  destruct Hi as [<- | (q & bd & lo & hi & r & al & q1 & v & -> & ->)]; [reflexivity | apply Hp].
Qed.

(** Pairwise instruction refinement preserves [forallb] when the predicate
    agrees on `Check` and `HalfCheck`. *)
Local Lemma refines_inst_forallb : forall (p : inst -> bool) is0 is1,
  (forall q bd lo hi r al q1 v,
     p (Let q A (HalfCheck bd lo hi r al) [Tmp q1; v]) = p (Let q A (Check lo hi r al) [v])) ->
  Forall2 half_refines_inst is0 is1 ->
  forallb p is1 = forallb p is0.
Proof.
  intros p is0 is1 Hp H. induction H as [|i0 i1 r0 r1 Hi Hr IH]; simpl; [reflexivity|].
  rewrite IH. f_equal.
  destruct Hi as [<- | (q & bd & lo & hi & r & al & q1 & v & -> & ->)]; [reflexivity | apply Hp].
Qed.

(** Pairwise instruction refinement preserves [flat_map] when the mapped
    list agrees on `Check` and `HalfCheck`. *)
Local Lemma refines_inst_flat_map {X : Type} : forall (g : inst -> list X) is0 is1,
  (forall q bd lo hi r al q1 v,
     g (Let q A (HalfCheck bd lo hi r al) [Tmp q1; v]) = g (Let q A (Check lo hi r al) [v])) ->
  Forall2 half_refines_inst is0 is1 ->
  flat_map g is1 = flat_map g is0.
Proof.
  intros g is0 is1 Hg H. induction H as [|i0 i1 r0 r1 Hi Hr IH]; simpl; [reflexivity|].
  rewrite IH. f_equal.
  destruct Hi as [<- | (q & bd & lo & hi & r & al & q1 & v & -> & ->)]; [reflexivity | apply Hg].
Qed.

(** Pairwise block refinement preserves block labels, phis, and jumps. *)
Local Lemma refines_blocks_labels : forall bs0 bs1,
  Forall2 half_refines_block bs0 bs1 -> map b_label bs1 = map b_label bs0.
Proof.
  intros bs0 bs1 H. induction H as [|b0 b1 r0 r1 (Hl & _) _ IH]; simpl; congruence.
Qed.

Local Lemma refines_blocks_succs : forall bs0 bs1,
  Forall2 half_refines_block bs0 bs1 ->
  map (fun b => (b_label b, jump_succs (b_jump b))) bs1 =
  map (fun b => (b_label b, jump_succs (b_jump b))) bs0.
Proof.
  intros bs0 bs1 H. induction H as [|b0 b1 r0 r1 (Hl & _ & Hj & _) _ IH]; simpl; congruence.
Qed.

Local Lemma refines_blocks_edges : forall bs0 bs1,
  Forall2 half_refines_block bs0 bs1 ->
  flat_map (fun b => map (fun s => (s, b_label b)) (jump_succs (b_jump b))) bs1 =
  flat_map (fun b => map (fun s => (s, b_label b)) (jump_succs (b_jump b))) bs0.
Proof.
  intros bs0 bs1 H. induction H as [|b0 b1 r0 r1 (Hl & _ & Hj & _) _ IH]; simpl; [reflexivity|].
  rewrite Hl, Hj, IH. reflexivity.
Qed.

(** Pairwise block refinement preserves [func_cfg] and [block_intervals]. *)
Local Lemma refines_block_intervals : forall bs0 bs1,
  Forall2 half_refines_block bs0 bs1 ->
  block_intervals bs1 = block_intervals bs0.
Proof.
  intros bs0 bs1 H. unfold block_intervals.
  assert (Hg : func_cfg bs1 = func_cfg bs0).
  { unfold func_cfg. destruct H as [|b0 b1 r0 r1 Hb Hrest]; [reflexivity|].
    pose proof (Forall2_cons _ _ Hb Hrest) as Hall.
    destruct Hb as (Hl & _ & _ & _).
    rewrite (refines_blocks_succs _ _ Hall), (refines_blocks_edges _ _ Hall).
    assert (Hnil : map (fun b => (b_label b, @nil name)) (b1 :: r1) =
                   map (fun b => (b_label b, @nil name)) (b0 :: r0)).
    { clear -Hall. induction Hall as [|x y xs ys (Hxl & _) _ IH]; simpl; congruence. }
    rewrite Hnil, Hl. reflexivity. }
  rewrite Hg. reflexivity.
Qed.

(** Pairwise function refinement preserves [variadic_func], [setjmp_func],
    [extended_crosses], [proof_class_defs], [polls_every_cycle],
    [valid_locals], [temp_defs], and [temp_sites]. *)
Local Lemma refines_variadic_func : forall f0 f1,
  half_refines_func f0 f1 -> variadic_func f1 = variadic_func f0.
Proof.
  intros f0 f1 (_ & _ & Hr & _ & Hbs). unfold variadic_func. rewrite <- Hr. f_equal.
  induction Hbs as [|b0 b1 r0 r1 (_ & _ & _ & His) _ IH]; simpl; [reflexivity|].
  rewrite IH. f_equal. eapply refines_inst_existsb; [|exact His]. reflexivity.
Qed.

Local Lemma refines_setjmp_func : forall f0 f1,
  half_refines_func f0 f1 -> setjmp_func f1 = setjmp_func f0.
Proof.
  intros f0 f1 (_ & _ & _ & _ & Hbs). unfold setjmp_func.
  induction Hbs as [|b0 b1 r0 r1 (_ & _ & _ & His) _ IH]; simpl; [reflexivity|].
  rewrite IH. f_equal. eapply refines_inst_existsb; [|exact His]. reflexivity.
Qed.

Local Lemma refines_extended_crosses : forall f0 f1,
  half_refines_func f0 f1 -> extended_crosses f1 = extended_crosses f0.
Proof.
  intros f0 f1 (_ & _ & Hr & Hps & Hbs). unfold extended_crosses.
  rewrite Hr, Hps. f_equal.
  induction Hbs as [|b0 b1 r0 r1 (_ & Hph & _ & His) _ IH]; simpl; [reflexivity|].
  rewrite Hph, IH. f_equal. f_equal.
  eapply refines_inst_existsb; [|exact His]. reflexivity.
Qed.

Local Lemma refines_proof_class_defs : forall f0 f1,
  half_refines_func f0 f1 -> proof_class_defs f1 = proof_class_defs f0.
Proof.
  intros f0 f1 (_ & _ & _ & Hps & Hbs). unfold proof_class_defs.
  rewrite Hps. f_equal.
  induction Hbs as [|b0 b1 r0 r1 (_ & Hph & _ & His) _ IH]; simpl; [reflexivity|].
  rewrite Hph, IH. f_equal. f_equal.
  eapply refines_inst_forallb; [|exact His]. reflexivity.
Qed.

Local Lemma refines_polls_every_cycle : forall f0 f1,
  half_refines_func f0 f1 -> polls_every_cycle f1 = polls_every_cycle f0.
Proof.
  intros f0 f1 (_ & _ & _ & _ & Hbs). unfold polls_every_cycle.
  assert (Hg : map (fun b => (b_label b, map edge_label (filter (fun t => negb (is_poll t))
                                                                (jump_targets (b_jump b))))) (fn_blocks f1) =
               map (fun b => (b_label b, map edge_label (filter (fun t => negb (is_poll t))
                                                                (jump_targets (b_jump b))))) (fn_blocks f0)).
  { induction Hbs as [|b0 b1 r0 r1 (Hl & _ & Hj & _) _ IH]; simpl; congruence. }
  rewrite Hg. reflexivity.
Qed.

Local Lemma refines_local_objects : forall f0 f1,
  half_refines_func f0 f1 -> local_objects f1 = local_objects f0.
Proof.
  intros f0 f1 (_ & _ & _ & _ & Hbs). unfold local_objects.
  induction Hbs as [|b0 b1 r0 r1 (_ & _ & _ & His) _ IH]; simpl; [reflexivity|].
  rewrite IH. f_equal. eapply refines_inst_flat_map; [|exact His]. reflexivity.
Qed.

Local Lemma refines_valid_locals : forall f0 f1,
  half_refines_func f0 f1 -> valid_locals f1 = valid_locals f0.
Proof.
  intros f0 f1 Hf.
  pose proof (refines_local_objects _ _ Hf) as Hlo.
  pose proof (refines_setjmp_func _ _ Hf) as Hsj.
  destruct Hf as (_ & _ & _ & _ & Hbs).
  unfold valid_locals. rewrite Hlo, Hsj.
  destruct Hbs as [|e0 e1 r0 r1 He Hr]; [reflexivity|].
  pose proof (Forall2_cons _ _ He Hr) as Hall.
  destruct He as (Hel & _ & _ & Heis).
  assert (Hdecl : forall acc,
            fold_left (fun (acc : list (name * Z) * Z) (i : inst) =>
                         let (ds, j) := acc in
                         match i with
                         | LocalAlloc x _ => (ds ++ [(x, j)], j + 1)
                         | _ => (ds, j + 1)
                         end) (b_insts e1) acc =
            fold_left (fun (acc : list (name * Z) * Z) (i : inst) =>
                         let (ds, j) := acc in
                         match i with
                         | LocalAlloc x _ => (ds ++ [(x, j)], j + 1)
                         | _ => (ds, j + 1)
                         end) (b_insts e0) acc).
  { induction Heis as [|i0 i1 xs ys Hi _ IH]; intros [ds j]; simpl; [reflexivity|].
    destruct Hi as [<- | (q & bd & lo & hi & r & al & q1 & v & -> & ->)]; apply IH. }
  rewrite Hdecl, <- Hel. f_equal. f_equal.
  induction Hall as [|b0 b1 bs0 bs1 (Hl & _ & _ & His) _ IH]; simpl; [reflexivity|].
  rewrite IH. f_equal.
  assert (Hchk : forall acc,
            fold_left (fun (acc : bool * Z) (i : inst) =>
                         let (ok, j) := acc in
                         (ok && match i with
                                | Let _ _ (CheckLocal x _ _ _ _) _ =>
                                    match lookup x (fst (fold_left (fun (acc0 : list (name * Z) * Z) (i0 : inst) =>
                                                                      let (ds, j0) := acc0 in
                                                                      match i0 with
                                                                      | LocalAlloc x0 _ => (ds ++ [(x0, j0)], j0 + 1)
                                                                      | _ => (ds, j0 + 1)
                                                                      end) (b_insts e0) ([], 0))) with
                                    | Some at_ => negb (name_eqb (b_label b1) (b_label e0)) || (at_ <? j)
                                    | None => false
                                    end
                                | _ => true
                                end, j + 1)) (b_insts b1) acc =
            fold_left (fun (acc : bool * Z) (i : inst) =>
                         let (ok, j) := acc in
                         (ok && match i with
                                | Let _ _ (CheckLocal x _ _ _ _) _ =>
                                    match lookup x (fst (fold_left (fun (acc0 : list (name * Z) * Z) (i0 : inst) =>
                                                                      let (ds, j0) := acc0 in
                                                                      match i0 with
                                                                      | LocalAlloc x0 _ => (ds ++ [(x0, j0)], j0 + 1)
                                                                      | _ => (ds, j0 + 1)
                                                                      end) (b_insts e0) ([], 0))) with
                                    | Some at_ => negb (name_eqb (b_label b0) (b_label e0)) || (at_ <? j)
                                    | None => false
                                    end
                                | _ => true
                                end, j + 1)) (b_insts b0) acc).
  { rewrite Hl. induction His as [|i0 i1 xs ys Hi _ IHi]; intros [ok j]; simpl; [reflexivity|].
    destruct Hi as [<- | (q & bd & lo & hi & r & al & q1 & v & -> & ->)]; apply IHi. }
  rewrite Hchk. reflexivity.
Qed.

Local Lemma refines_temp_defs : forall f0 f1,
  half_refines_func f0 f1 -> temp_defs f1 = temp_defs f0.
Proof.
  intros f0 f1 (_ & _ & _ & Hps & Hbs). unfold temp_defs.
  rewrite Hps. f_equal.
  induction Hbs as [|b0 b1 r0 r1 (_ & Hph & _ & His) _ IH]; simpl; [reflexivity|].
  rewrite Hph, IH. f_equal. f_equal.
  eapply refines_inst_flat_map; [|exact His]. reflexivity.
Qed.

Local Lemma refines_temp_sites : forall f0 f1,
  half_refines_func f0 f1 -> temp_sites f1 = temp_sites f0.
Proof.
  intros f0 f1 (_ & _ & _ & Hps & Hbs). unfold temp_sites.
  rewrite Hps.
  set (add := fun (m : nmap (list site)) (n : name) (s : site) =>
                nm_add n (s :: match nm_find n m with Some ss => ss | None => [] end) m).
  assert (Hf : forall m,
            fold_left (fun m b =>
                         let m1 := fold_left (fun m ph => match ph with Phi d _ _ => add m d (SAt (b_label b) (-1)) end)
                                             (b_phis b) m in
                         fst (fold_left (fun (acc : nmap (list site) * Z) ins =>
                                           let (m, j) := acc in
                                           (fold_left (fun m dk => add m (fst dk) (SAt (b_label b) j))
                                                      (inst_temp_defs ins) m, j + 1))
                                        (b_insts b) (m1, 0))) (fn_blocks f1) m =
            fold_left (fun m b =>
                         let m1 := fold_left (fun m ph => match ph with Phi d _ _ => add m d (SAt (b_label b) (-1)) end)
                                             (b_phis b) m in
                         fst (fold_left (fun (acc : nmap (list site) * Z) ins =>
                                           let (m, j) := acc in
                                           (fold_left (fun m dk => add m (fst dk) (SAt (b_label b) j))
                                                      (inst_temp_defs ins) m, j + 1))
                                        (b_insts b) (m1, 0))) (fn_blocks f0) m).
  { induction Hbs as [|b0 b1 r0 r1 (Hl & Hph & _ & His) _ IH]; intros m; simpl; [reflexivity|].
    rewrite <- Hl, Hph.
    assert (Hi : forall acc,
              fold_left (fun (acc : nmap (list site) * Z) ins =>
                           let (m, j) := acc in
                           (fold_left (fun m dk => add m (fst dk) (SAt (b_label b0) j))
                                      (inst_temp_defs ins) m, j + 1)) (b_insts b1) acc =
              fold_left (fun (acc : nmap (list site) * Z) ins =>
                           let (m, j) := acc in
                           (fold_left (fun m dk => add m (fst dk) (SAt (b_label b0) j))
                                      (inst_temp_defs ins) m, j + 1)) (b_insts b0) acc).
    { induction His as [|i0 i1 xs ys Hii _ IHi]; intros [m' j]; simpl; [reflexivity|].
      destruct Hii as [<- | (q & bd & lo & hi & r & al & q1 & v & -> & ->)]; apply IHi. }
    rewrite Hi. apply IH. }
  apply Hf.
Qed.

Local Lemma refines_incoming : forall bs0 bs1 l,
  Forall2 half_refines_block bs0 bs1 -> incoming bs1 l = incoming bs0 l.
Proof.
  intros bs0 bs1 l H. unfold incoming. f_equal.
  induction H as [|b0 b1 r0 r1 (Hl & _ & Hj & _) _ IH]; simpl; [reflexivity|].
  rewrite Hl, Hj, IH. reflexivity.
Qed.

Local Lemma refines_preds_of : forall bs0 bs1 l,
  Forall2 half_refines_block bs0 bs1 -> preds_of bs1 l = preds_of bs0 l.
Proof.
  intros bs0 bs1 l H. unfold preds_of.
  induction H as [|b0 b1 r0 r1 (Hl & _ & Hj & _) _ IH]; simpl; [reflexivity|].
  rewrite <- Hj. destruct (mem l (succ_labels (b_jump b0))); simpl; congruence.
Qed.

(** Pairwise module refinement preserves all cross-item module queries
    used by [valid_inst], [valid_data], [valid_alias], [repeated_getters],
    and [module_checked]. *)
Local Lemma refines_module_queries : forall md0 md1,
  half_refines_module md0 md1 ->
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
    pose proof (refines_variadic_func f0 f1 Hit) as Hv.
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
    eapply refines_inst_existsb; [|exact His]. reflexivity.
Qed.

Local Lemma refines_local_global : forall md0 md1 g,
  half_refines_module md0 md1 -> local_global md1 g = local_global md0 g.
Proof.
  intros md0 md1 g H. destruct (refines_module_queries _ _ H) as (_ & _ & Hf & Hd & _).
  unfold local_global. rewrite Hf, Hd. reflexivity.
Qed.

Local Lemma refines_valid_data : forall md0 md1 n lk al its,
  half_refines_module md0 md1 -> valid_data md1 n lk al its = valid_data md0 n lk al its.
Proof.
  intros md0 md1 n lk al its H.
  destruct (refines_module_queries _ _ H) as (_ & Hi & Hf & _ & _).
  unfold valid_data, data_names_ok, func_named.
  f_equal. f_equal.
  - destruct lk; try reflexivity.
    + destruct its as [|[| |f0| |] [|]]; try reflexivity. rewrite Hf. reflexivity.
    + rewrite (refines_local_global _ _ n H). reflexivity.
  - induction its as [|it rest IH]; simpl; [reflexivity|].
    destruct it; simpl; rewrite ?Hi, IH; reflexivity.
Qed.

Local Lemma refines_valid_alias : forall md0 md1 n lk tg,
  half_refines_module md0 md1 -> valid_alias md1 n lk tg = valid_alias md0 n lk tg.
Proof.
  intros md0 md1 n lk tg H.
  destruct (refines_module_queries _ _ H) as (_ & _ & Hf & Hd & _).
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
    destruct (mem (fn_name f0) seen); [apply IH|].
    simpl. rewrite <- Hn, IH. f_equal. f_equal.
    induction Hbs as [|b0 b1 xs ys (_ & _ & _ & His) _ IHb]; simpl; [reflexivity|].
    rewrite IHb. f_equal. eapply refines_inst_existsb; [|exact His]. reflexivity. }
  rewrite Hff. reflexivity.
Qed.

(** ## Single definitions and stage sources under refinement

    Replacing a `Check` with a `HalfCheck` keeps every temporary's
    definition count unchanged and produces identical [offset_interval],
    [guard_chain], [pointer_distance], [renew_source], [ahead_justified],
    and [repeated_getters] tables. *)

Local Lemma Forall2_refl {X : Type} (R : X -> X -> Prop) :
  (forall x, R x x) -> forall xs, Forall2 R xs xs.
Proof. intros HR xs. induction xs; [apply Forall2_nil | apply Forall2_cons; auto]. Qed.

Local Lemma Forall2_rev {X Y : Type} (R : X -> Y -> Prop) :
  forall xs ys, Forall2 R xs ys -> Forall2 R (rev xs) (rev ys).
Proof.
  intros xs ys H. induction H; simpl; [apply Forall2_nil | apply Forall2_app; [exact IHForall2 | constructor; auto]].
Qed.

Local Lemma existsb_ext {X : Type} (f g : X -> bool) :
  (forall x, f x = g x) -> forall xs, existsb f xs = existsb g xs.
Proof. intros H xs. induction xs as [|x xs IH]; simpl; [reflexivity | rewrite H, IH; reflexivity]. Qed.

Local Lemma flat_map_ext {X Y : Type} (f g : X -> list Y) :
  (forall x, f x = g x) -> forall xs, flat_map f xs = flat_map g xs.
Proof. intros H xs. induction xs as [|x xs IH]; simpl; [reflexivity | rewrite H, IH; reflexivity]. Qed.

(** Pairwise function refinement induces pairwise [half_refines_def]
    correspondence on [all_defs] with identical keys. *)
Local Lemma refines_all_defs : forall f0 f1,
  half_refines_func f0 f1 ->
  Forall2 (fun x y => fst x = fst y /\ half_refines_def (snd x) (snd y))
          (all_defs f0) (all_defs f1).
Proof.
  intros f0 f1 (_ & _ & _ & Hps & Hbs). unfold all_defs.
  rewrite <- Hps. apply Forall2_app.
  - apply Forall2_refl. intros [k d]. split; [reflexivity | destruct d; try reflexivity; left; reflexivity].
  - induction Hbs as [|b0 b1 r0 r1 (_ & Hph & _ & His) _ IH]; simpl; [constructor|].
    apply Forall2_app; [|exact IH].
    rewrite <- Hph. apply Forall2_app.
    + apply Forall2_refl. intros [k d]. split; [reflexivity | destruct d; try reflexivity; left; reflexivity].
    + induction His as [|i0 i1 xs ys Hi _ IHi]; simpl; [constructor|].
      apply Forall2_app; [|exact IHi].
      destruct Hi as [<- | (q & bd & lo & hi & r & al & q1 & v & -> & ->)].
      * apply Forall2_refl. intros [k d]. split; [reflexivity | destruct d; try reflexivity; left; reflexivity].
      * simpl. constructor; [split; [reflexivity | right; exists q, bd, lo, hi, r, al, q1, v; auto] | constructor].
Qed.

(** Two lists with the same key sequence give identical occurrence counts
    for every key. *)
Local Lemma key_count_eq {X Y : Type} : forall (xs : list (name * X)) (ys : list (name * Y)) n,
  map fst xs = map fst ys ->
  length (filter (fun d' => name_eqb n (fst d')) ys) =
  length (filter (fun d' => name_eqb n (fst d')) xs).
Proof.
  induction xs as [|x xs IH]; intros [|y ys] n H; simpl in *; try discriminate H; [reflexivity|].
  injection H as Hxy Hrest. rewrite Hxy.
  destruct (name_eqb n (fst y)); simpl; [f_equal|]; apply IH; exact Hrest.
Qed.

(** Pairwise function refinement preserves [single_definitions] key-for-key
    with pairwise [half_refines_def] definitions. *)
Local Lemma refines_single_definitions : forall f0 f1,
  half_refines_func f0 f1 ->
  Forall2 (fun x y => fst x = fst y /\ half_refines_def (snd x) (snd y))
          (single_definitions f0) (single_definitions f1).
Proof.
  intros f0 f1 Hf.
  pose proof (refines_all_defs _ _ Hf) as Hall.
  assert (Hkeys : map fst (all_defs f0) = map fst (all_defs f1)).
  { clear -Hall. induction Hall as [|x y xs ys [Hxy _] _ IH]; simpl; congruence. }
  unfold single_definitions.
  assert (Hfilt : forall l0 l1,
            Forall2 (fun x y => fst x = fst y /\ half_refines_def (snd x) (snd y)) l0 l1 ->
            Forall2 (fun x y => fst x = fst y /\ half_refines_def (snd x) (snd y))
                    (filter (fun d => (length (filter (fun d' => name_eqb (fst d) (fst d')) (all_defs f0)) =? 1)%nat) l0)
                    (filter (fun d => (length (filter (fun d' => name_eqb (fst d) (fst d')) (all_defs f1)) =? 1)%nat) l1)).
  { induction 1 as [|x y xs ys [Hxy Hd] _ IH]; simpl; [constructor|].
    rewrite Hxy, (key_count_eq _ _ (fst y) Hkeys).
    destruct (length (filter (fun d' => name_eqb (fst y) (fst d')) (all_defs f0)) =? 1)%nat;
      [constructor; [split; auto | exact IH] | exact IH]. }
  apply Hfilt. exact Hall.
Qed.

(** Pairwise [half_refines_def] lookup agrees on presence and refines the
    returned definition. *)
Local Lemma refines_lookup_once : forall once0 once1 n,
  Forall2 (fun x y => fst x = fst y /\ half_refines_def (snd x) (snd y)) once0 once1 ->
  match lookup n once0, lookup n once1 with
  | None, None => True
  | Some d0, Some d1 => half_refines_def d0 d1
  | _, _ => False
  end.
Proof.
  intros once0 once1 n H. induction H as [|[k0 d0] [k1 d1] r0 r1 [Hk Hd] _ IH]; simpl in *; [exact I|].
  rewrite <- Hk. destruct (name_eqb n k0); [exact Hd | exact IH].
Qed.

Local Lemma refines_once_has : forall once0 once1 n,
  Forall2 (fun x y => fst x = fst y /\ half_refines_def (snd x) (snd y)) once0 once1 ->
  once_has once1 n = once_has once0 n.
Proof.
  intros once0 once1 n H. pose proof (refines_lookup_once _ _ n H) as Hl.
  unfold once_has. destruct (lookup n once0), (lookup n once1); try contradiction; reflexivity.
Qed.

(** Operation interval evaluation depends on its recursive operand evaluator
    only extensionally. *)
Local Lemma op_interval_ext : forall r1 r2 o args k m,
  (forall v k' m', r1 v k' m' = r2 v k' m') ->
  op_interval r1 o args k m = op_interval r2 o args k m.
Proof.
  intros r1 r2 o args k m Hr. unfold op_interval.
  destruct o; try reflexivity.
  - destruct args as [|a [|b [|]]]; try reflexivity.
    rewrite Hr. destruct (r2 a k m) as [[[lo1 hi1]|] m1]; [rewrite Hr |]; reflexivity.
  - destruct args as [|a [|[|c|] [|]]]; try reflexivity.
    destruct (signed_value k c); [rewrite Hr |]; reflexivity.
  - destruct args as [|a [|b [|]]]; try reflexivity;
      destruct a, b; try reflexivity;
      simpl; destruct (signed_value k _); try reflexivity; rewrite Hr; reflexivity.
  - destruct args as [|a [|[|s|] [|]]]; try reflexivity.
    destruct (class_bits k); [destruct ((0 <=? s) && (s <? _)); [rewrite Hr |] |]; reflexivity.
  - destruct args as [|a [|]]; [reflexivity | apply Hr | reflexivity].
  - destruct t; simpl; try reflexivity;
      destruct args as [|a [|]]; try reflexivity; rewrite Hr; reflexivity.
Qed.

(** Because [op_interval] returns `None` for both `Check` and `HalfCheck`,
    [oi] and [offset_interval] return the exact same result under refined
    single-definition tables. *)
Local Lemma refines_oi : forall once0 once1,
  Forall2 (fun x y => fst x = fst y /\ half_refines_def (snd x) (snd y)) once0 once1 ->
  forall fuel v k depth m, oi once1 fuel v k depth m = oi once0 fuel v k depth m.
Proof.
  intros once0 once1 Honce. induction fuel as [|f IH]; intros v k depth m; simpl.
  - destruct v; reflexivity.
  - destruct v as [n | c | g]; [|reflexivity | reflexivity].
    destruct (memo_lookup n k m); [reflexivity|].
    destruct (depth <? 32); [|reflexivity].
    pose proof (refines_lookup_once _ _ n Honce) as Hl.
    destruct (lookup n once0) as [d0|], (lookup n once1) as [d1|]; try contradiction; [|reflexivity].
    destruct d0 as [| |i0], d1 as [| |i1]; simpl in Hl; try discriminate; [reflexivity | reflexivity |].
    destruct Hl as [<- | (q & bd & lo & hi & r & al & q1 & p & -> & ->)].
    + destruct i0 as [n' k' o args | | | | | | | | | | ]; [|reflexivity..].
      destruct (name_eqb n' n && class_eqb k' k); [|reflexivity].
      rewrite (op_interval_ext _ _ o args k m (fun v0 k0 m0 => IH v0 k0 (depth + 1) m0)).
      reflexivity.
    + destruct (name_eqb q n && class_eqb A k); reflexivity.
Qed.

Local Lemma refines_offset_interval : forall once0 once1 v k,
  Forall2 (fun x y => fst x = fst y /\ half_refines_def (snd x) (snd y)) once0 once1 ->
  offset_interval once1 v k = offset_interval once0 v k.
Proof.
  intros once0 once1 v k Honce. unfold offset_interval. rewrite (refines_oi _ _ Honce). reflexivity.
Qed.

(** Because [guard_chain_go] inspects only [Flight] definitions,
    [guard_chain] and [pointer_distance] are invariant under refinement. *)
Local Lemma refines_guard_chain_go : forall once0 once1,
  Forall2 (fun x y => fst x = fst y /\ half_refines_def (snd x) (snd y)) once0 once1 ->
  forall fuel p lo hi, guard_chain_go once1 fuel p lo hi = guard_chain_go once0 fuel p lo hi.
Proof.
  intros once0 once1 Honce. induction fuel as [|f IH]; intros p lo hi; simpl; [reflexivity|].
  destruct p as [x | c | g]; [|reflexivity | reflexivity]. f_equal.
  pose proof (refines_lookup_once _ _ x Honce) as Hl.
  destruct (lookup x once0) as [d0|], (lookup x once1) as [d1|]; try contradiction; [|reflexivity].
  destruct d0 as [| |i0], d1 as [| |i1]; simpl in Hl; try discriminate; [reflexivity | reflexivity |].
  destruct Hl as [<- | (q & bd & lo0 & hi0 & r & al & q1 & p0 & -> & ->)]; [|reflexivity].
  destruct i0 as [| d o args lw | | | | | | | | | ]; try reflexivity.
  destruct lw as [|b]; [reflexivity|].
  destruct (flight_term o args b) as [[ov sg]|]; [|reflexivity].
  rewrite (refines_offset_interval _ _ ov L Honce).
  destruct (offset_interval once0 ov L) as [[olo ohi]|]; [|reflexivity].
  destruct (sg =? 1); apply IH.
Qed.

Local Lemma refines_guard_chain : forall once0 once1 p,
  Forall2 (fun x y => fst x = fst y /\ half_refines_def (snd x) (snd y)) once0 once1 ->
  guard_chain once1 p = guard_chain once0 p.
Proof.
  intros once0 once1 p Honce. unfold guard_chain. apply refines_guard_chain_go; exact Honce.
Qed.

Local Lemma refines_pointer_distance : forall once0 once1 p p1,
  Forall2 (fun x y => fst x = fst y /\ half_refines_def (snd x) (snd y)) once0 once1 ->
  pointer_distance once1 p p1 = pointer_distance once0 p p1.
Proof.
  intros once0 once1 p p1 Honce. unfold pointer_distance.
  rewrite !(refines_guard_chain _ _ _ Honce).
  assert (Hext : forall xs,
            first_some (fun e => match exact_base once1 e with
                                 | Some (n, k) =>
                                     first_some (fun e1 => match e1 with
                                                           | (Tmp n1, (k1, k1')) =>
                                                               if name_eqb n1 n && (k1 =? k1') then Some (k - k1) else None
                                                           | _ => None
                                                           end) (guard_chain once0 p1)
                                 | None => None
                                 end) xs =
            first_some (fun e => match exact_base once0 e with
                                 | Some (n, k) =>
                                     first_some (fun e1 => match e1 with
                                                           | (Tmp n1, (k1, k1')) =>
                                                               if name_eqb n1 n && (k1 =? k1') then Some (k - k1) else None
                                                           | _ => None
                                                           end) (guard_chain once0 p1)
                                 | None => None
                                 end) xs).
  { induction xs as [|e xs IH]; cbn [first_some]; [reflexivity|].
    assert (Heb : exact_base once1 e = exact_base once0 e).
    { unfold exact_base. destruct e as [[n|c|g] [k k']]; try reflexivity.
      rewrite (refines_once_has _ _ n Honce). reflexivity. }
    rewrite Heb, IH. reflexivity. }
  apply Hext.
Qed.

(** Guards, limits, hulls, renew sources, scheduled checks, and repeated
    getters are all invariant under function refinement. *)
Local Ltac fast_refl :=
  cbn; match goal with |- ?x = ?x => reflexivity end.

Local Lemma refines_guard_covers : forall once0 once1 p g lo hi,
  Forall2 (fun x y => fst x = fst y /\ half_refines_def (snd x) (snd y)) once0 once1 ->
  guard_covers once1 p g lo hi = guard_covers once0 p g lo hi.
Proof.
  intros once0 once1 p g lo hi Honce. unfold guard_covers.
  destruct g as [gn | |]; [|reflexivity | reflexivity].
  pose proof (refines_lookup_once _ _ gn Honce) as Hl.
  destruct (lookup gn once0) as [d0|], (lookup gn once1) as [d1|]; try contradiction; [|reflexivity].
  destruct d0 as [| |i0], d1 as [| |i1]; simpl in Hl; try discriminate; [reflexivity | reflexivity |].
  destruct Hl as [<- | (q & bd & lo0 & hi0 & r & al & q1 & p0 & -> & ->)]; [|reflexivity].
  destruct i0 as [| | | | | | | | | |]; try fast_refl.
  destruct o; try fast_refl. destruct args as [|v [|]]; try fast_refl.
  destruct v as [n0 | |]; try fast_refl.
  rewrite (refines_once_has _ _ n0 Honce), (refines_guard_chain _ _ p Honce). reflexivity.
Qed.

Local Lemma refines_lower_chain : forall once0 once1 fuel p b,
  Forall2 (fun x y => fst x = fst y /\ half_refines_def (snd x) (snd y)) once0 once1 ->
  lower_chain once1 fuel p b = lower_chain once0 fuel p b.
Proof.
  intros once0 once1 fuel p b Honce. revert p.
  induction fuel as [|f IH]; intros p; simpl; [reflexivity|].
  destruct p as [x | |]; [|reflexivity | reflexivity].
  pose proof (refines_lookup_once _ _ x Honce) as Hl.
  destruct (lookup x once0) as [d0|], (lookup x once1) as [d1|]; try contradiction; [|reflexivity].
  destruct d0 as [| |i0], d1 as [| |i1]; simpl in Hl; try discriminate; [reflexivity | reflexivity |].
  destruct Hl as [<- | (q & bd & lo0 & hi0 & r & al & q1 & p0 & -> & ->)]; [|reflexivity].
  destruct i0 as [| ? ? ? fl | | | | | | | | | ]; try fast_refl.
  destruct fl as [|d']; [reflexivity | rewrite IH; reflexivity].
Qed.

Local Arguments lower_chain : simpl never.

Local Lemma refines_limit_covers : forall once0 once1 p u lo hi,
  Forall2 (fun x y => fst x = fst y /\ half_refines_def (snd x) (snd y)) once0 once1 ->
  limit_covers once1 p u lo hi = limit_covers once0 p u lo hi.
Proof.
  intros once0 once1 p u lo hi Honce. unfold limit_covers.
  destruct u as [un | |]; [|reflexivity | reflexivity].
  pose proof (refines_lookup_once _ _ un Honce) as Hl.
  destruct (lookup un once0) as [d0|], (lookup un once1) as [d1|]; try contradiction; [|reflexivity].
  destruct d0 as [| |i0], d1 as [| |i1]; simpl in Hl; try discriminate; [reflexivity | reflexivity |].
  destruct Hl as [<- | (q & bd & lo0 & hi0 & r & al & q1 & p0 & -> & ->)]; [|reflexivity].
  destruct i0 as [un' k o args | | | | | | | | | |]; try fast_refl.
  destruct k; try fast_refl. destruct o; try fast_refl.
  destruct args as [|v [|]]; try fast_refl.
  destruct v as [n0 | |]; try fast_refl.
  rewrite (refines_once_has _ _ n0 Honce), (refines_lower_chain _ _ 64 p (Tmp n0) Honce). reflexivity.
Qed.

Local Arguments guard_covers : simpl never.
Local Arguments limit_covers : simpl never.
Local Arguments hull_covered : simpl never.
Local Arguments hull_renewable : simpl never.
Local Opaque guard_chain pointer_distance offset_interval lower_chain guard_covers limit_covers.

Local Lemma refines_hull_covered : forall once0 once1 i0 i1 q p lo al live,
  Forall2 (fun x y => fst x = fst y /\ half_refines_def (snd x) (snd y)) once0 once1 ->
  half_refines_inst i0 i1 ->
  hull_covered i1 q p lo al live once1 = hull_covered i0 q p lo al live once0.
Proof.
  intros once0 once1 i0 i1 q p lo al live Honce Hri. unfold hull_covered.
  assert (Hraw : raw_access i1 = raw_access i0)
    by (destruct Hri as [<- | (? & ? & ? & ? & ? & ? & ? & ? & -> & ->)]; reflexivity).
  rewrite Hraw. destruct (raw_access i0) as [[[[q' x] off] need]|]; [|reflexivity].
  destruct (access_size_align x) as [size aa].
  replace (flat_map (fun f : fact =>
                       match pointer_distance once1 (f_p f) p with
                       | Some d =>
                           if near_offset d && near_offset (f_lo f + d) && near_offset (f_hi f + d)
                           then [(f_lo f + d, f_hi f + d, f_r f)] else []
                       | None => [] end) live)
     with (flat_map (fun f : fact =>
                       match pointer_distance once0 (f_p f) p with
                       | Some d =>
                           if near_offset d && near_offset (f_lo f + d) && near_offset (f_hi f + d)
                           then [(f_lo f + d, f_hi f + d, f_r f)] else []
                       | None => [] end) live).
  - reflexivity.
  - apply flat_map_ext. intros fa. rewrite (refines_pointer_distance _ _ (f_p fa) p Honce). reflexivity.
Qed.

Local Lemma refines_hull_renewable : forall renews once0 once1 p lo hi al ql qh,
  Forall2 (fun x y => fst x = fst y /\ half_refines_def (snd x) (snd y)) once0 once1 ->
  hull_renewable renews once1 p lo hi al ql qh =
  hull_renewable renews once0 p lo hi al ql qh.
Proof.
  intros renews once0 once1 p lo hi al ql qh Honce. unfold hull_renewable.
  destruct ql as [nl| |], qh as [nh| |]; try fast_refl.
  destruct (lookup nl renews) as [[[[pl lol] ?] all]|]; try fast_refl.
  destruct (lookup nh renews) as [[[[ph loh] hih] alh]|]; try fast_refl.
  rewrite !(refines_pointer_distance _ _ p _ Honce). reflexivity.
Qed.

Local Opaque hull_covered hull_renewable.

Local Lemma refines_renew_source : forall once0 once1 i0 i1,
  Forall2 (fun x y => fst x = fst y /\ half_refines_def (snd x) (snd y)) once0 once1 ->
  half_refines_inst i0 i1 ->
  renew_source once1 i1 = renew_source once0 i0.
Proof.
  intros once0 once1 i0 i1 Honce Hi. unfold renew_source.
  destruct Hi as [<- | (q & bd & lo & hi & r & al & q1 & p & -> & ->)].
  - destruct i0 as [q k o args | | | | | | | | | |]; try reflexivity.
    destruct k; try reflexivity.
    destruct (match o, args with
              | Check lo hi _ al, [Tmp p] | CheckAhead lo hi _ al _, [Tmp p]
              | RenewIf lo hi _ al, [Tmp p; _] | CheckLimit lo hi _ al, [Tmp p; _]
              | HalfCheck _ lo hi _ al, [_; Tmp p] => Some (p, lo, hi, al)
              | _, _ => None
              end) as [[[[p lo] hi] al]|]; [|reflexivity].
    rewrite !(refines_once_has _ _ _ Honce). reflexivity.
  - destruct p as [pn | |]; simpl; [|reflexivity | reflexivity].
    rewrite !(refines_once_has _ _ _ Honce). reflexivity.
Qed.

Local Lemma refines_stage_sources : forall md0 md1 f0 f1 doms,
  half_refines_module md0 md1 ->
  half_refines_func f0 f1 ->
  let s0 := stage_sources md0 f0 doms in
  let s1 := stage_sources md1 f1 doms in
  s_renews s1 = s_renews s0 /\
  Forall2 (fun x y => fst x = fst y /\ half_refines_def (snd x) (snd y)) (s_once s0) (s_once s1) /\
  s_ahead s1 = s_ahead s0 /\
  s_getters s1 = s_getters s0.
Proof.
  intros md0 md1 f0 f1 doms Hmd Hf. unfold stage_sources.
  rewrite (refines_setjmp_func _ _ Hf).
  destruct (setjmp_func f0); simpl; [repeat split; constructor |].
  pose proof (refines_single_definitions _ _ Hf) as Honce.
  destruct Hf as (Hn & Hlk & Hr & Hps & Hbs).
  repeat split; [| exact Honce | |].
  - induction Hbs as [|b0 b1 r0 r1 (_ & _ & _ & His) _ IH]; simpl; [reflexivity|].
    rewrite IH. f_equal.
    induction His as [|i0 i1 xs ys Hi _ IHi]; simpl; [reflexivity|].
    rewrite (refines_renew_source _ _ _ _ Honce Hi), IHi. reflexivity.
  - unfold ahead_justified, ahead_fold.
    assert (Hptrs : proof_pointers f1 (single_definitions f1) = proof_pointers f0 (single_definitions f0)).
    { unfold proof_pointers.
      induction Hbs as [|b0 b1 r0 r1 (_ & _ & _ & His) _ IH]; simpl; [reflexivity|].
      rewrite IH. f_equal.
      induction His as [|i0 i1 xs ys Hi _ IHi]; simpl; [reflexivity|].
      rewrite IHi. f_equal.
      destruct Hi as [<- | (q & bd & lo & hi & r & al & q1 & p & -> & ->)].
      - destruct i0 as [q k o args | | | | | | | | | |]; try reflexivity.
        destruct k; try reflexivity. destruct (proof_pointer o args); [|reflexivity].
        rewrite (refines_once_has _ _ q Honce). reflexivity.
      - simpl. rewrite (refines_once_has _ _ q Honce). reflexivity. }
    rewrite Hptrs, (refines_blocks_labels _ _ Hbs).
    assert (Hrev : Forall2 half_refines_block (rev (fn_blocks f0)) (rev (fn_blocks f1)))
      by (apply Forall2_rev; exact Hbs).
    f_equal.
    assert (Hfold : forall st,
              fold_left (ahead_block (map b_label (fn_blocks f0)) (single_definitions f1)
                                     (proof_pointers f0 (single_definitions f0))) (rev (fn_blocks f1)) st =
              fold_left (ahead_block (map b_label (fn_blocks f0)) (single_definitions f0)
                                     (proof_pointers f0 (single_definitions f0))) (rev (fn_blocks f0)) st).
    { induction Hrev as [|b0 b1 r0 r1 (Hl & Hph & Hj & His) _ IH]; intros [ins js]; simpl; [reflexivity|].
      unfold ahead_block. rewrite Hl, Hph, Hj.
      assert (Hris : Forall2 half_refines_inst (rev (b_insts b0)) (rev (b_insts b1)))
        by (apply Forall2_rev; exact His).
      assert (Hai : forall after next js0,
                ahead_insts (single_definitions f1) (proof_pointers f0 (single_definitions f0))
                            (rev (b_insts b1)) after next js0 =
                ahead_insts (single_definitions f0) (proof_pointers f0 (single_definitions f0))
                            (rev (b_insts b0)) after next js0).
      { induction Hris as [|i0 i1 xs ys Hi _ IHi]; intros after next js0; simpl; [reflexivity|].
        assert (Hacc : ahead_accepts (single_definitions f1) next i1 = ahead_accepts (single_definitions f0) next i0).
        { destruct Hi as [<- | (q & bd & lo & hi & r & al & q1 & p & -> & ->)]; [|reflexivity].
          unfold ahead_accepts. destruct i0 as [q k o args | | | | | | | | | |]; try fast_refl.
          destruct k; try fast_refl. destruct o; try fast_refl.
          destruct args as [|p [|]]; try fast_refl.
          rewrite (refines_once_has _ _ q Honce), (refines_guard_chain _ _ p Honce).
          erewrite existsb_ext; [reflexivity|]. intros e.
          unfold exact_base. destruct e as [[n|c|g] [k0 k1]]; try reflexivity.
          rewrite (refines_once_has _ _ n Honce). reflexivity. }
        assert (Hstep : ahead_step (single_definitions f1) (proof_pointers f0 (single_definitions f0)) i1 after =
                        ahead_step (single_definitions f0) (proof_pointers f0 (single_definitions f0)) i0 after).
        { destruct Hi as [<- | (q & bd & lo & hi & r & al & q1 & p & -> & ->)].
          - unfold ahead_step. destruct (ahead_transparent i0); [|reflexivity].
            destruct (raw_access i0) as [[[[q x] off] r']|]; [|reflexivity].
            destruct (lookup q (proof_pointers f0 (single_definitions f0))) as [p|]; [|reflexivity].
            rewrite (refines_guard_chain _ _ p Honce).
            assert (Hrn : forall es fs0,
                      fold_left (raise_need (single_definitions f1) off (fst (access_size_align x))) es fs0 =
                      fold_left (raise_need (single_definitions f0) off (fst (access_size_align x))) es fs0).
            { induction es as [|e es IHe]; intros fs0; simpl; [reflexivity|].
              unfold raise_need, exact_base. destruct e as [[n|c|g] [k0 k1]]; try apply IHe.
              rewrite (refines_once_has _ _ n Honce). apply IHe. }
            apply Hrn.
          - reflexivity. }
        rewrite Hacc, Hstep. apply IHi. }
      rewrite Hai. destruct (ahead_insts _ _ _ _ _ _) as [entry0 js']. apply IH. }
    apply Hfold.
  - unfold repeated_getters.
    assert (Hsites :
              flat_map (fun b =>
                          snd (fold_left (fun (acc : Z * list (name * Z * name * name)) (i : inst) =>
                                            let (j, ss) := acc in
                                            (j + 1, match i with
                                                    | Let d P Copy [Global g] =>
                                                        if local_global md1 g then ss ++ [(b_label b, j, d, g)] else ss
                                                    | _ => ss
                                                    end)) (b_insts b) (0, []))) (fn_blocks f1) =
              flat_map (fun b =>
                          snd (fold_left (fun (acc : Z * list (name * Z * name * name)) (i : inst) =>
                                            let (j, ss) := acc in
                                            (j + 1, match i with
                                                    | Let d P Copy [Global g] =>
                                                        if local_global md0 g then ss ++ [(b_label b, j, d, g)] else ss
                                                    | _ => ss
                                                    end)) (b_insts b) (0, []))) (fn_blocks f0)).
    { induction Hbs as [|b0 b1 r0 r1 (Hl & _ & _ & His) _ IH]; simpl; [reflexivity|].
      rewrite IH. f_equal. f_equal. rewrite <- Hl.
      assert (Hfi : forall acc,
                fold_left (fun (acc : Z * list (name * Z * name * name)) (i : inst) =>
                             let (j, ss) := acc in
                             (j + 1, match i with
                                     | Let d P Copy [Global g] =>
                                         if local_global md1 g then ss ++ [(b_label b0, j, d, g)] else ss
                                     | _ => ss
                                     end)) (b_insts b1) acc =
                fold_left (fun (acc : Z * list (name * Z * name * name)) (i : inst) =>
                             let (j, ss) := acc in
                             (j + 1, match i with
                                     | Let d P Copy [Global g] =>
                                         if local_global md0 g then ss ++ [(b_label b0, j, d, g)] else ss
                                     | _ => ss
                                     end)) (b_insts b0) acc).
      { induction His as [|i0 i1 xs ys Hi _ IHi]; intros [j ss]; simpl; [reflexivity|].
        destruct Hi as [<- | (q & bd & lo & hi & r & al & q1 & p & -> & ->)]; [|apply IHi].
        destruct i0 as [d k o args | | | | | | | | | |]; try apply IHi.
        destruct k; try apply IHi. destruct o; try apply IHi.
        destruct args as [|[| | g] [|]]; try apply IHi.
        rewrite (refines_local_global _ _ g Hmd). apply IHi. }
      apply Hfi. }
    rewrite Hsites.
    set (all_sites := flat_map (fun b =>
                          snd (fold_left (fun (acc : Z * list (name * Z * name * name)) (i : inst) =>
                                            let (j, ss) := acc in
                                            (j + 1, match i with
                                                    | Let d P Copy [Global g] =>
                                                        if local_global md0 g then ss ++ [(b_label b, j, d, g)] else ss
                                                    | _ => ss
                                                    end)) (b_insts b) (0, []))) (fn_blocks f0)).
    generalize all_sites at 2 4.
    intros xs. induction xs as [|[[[l i] d] g] rest IH]; simpl; [reflexivity|].
    rewrite (refines_once_has _ _ d Honce), IH. reflexivity.
Qed.

(** ## Soundness of the half-check source table

    Every entry returned by [half_sources] comes from a real qualifying
    check instruction at a reachable block and index in the original
    function. That provenance discharges the four validator checks
    introduced by a `HalfCheck`: temporary class `A`, strict SSA
    dominance, absence from `limit_reads`, and the `half_known` check in
    [checked_inst_rest]. *)

(** Membership in [once_set] coincides with [once_has]. *)
Local Lemma nm_mem_once_set : forall once n,
  nm_mem n (once_set once) = once_has once n.
Proof.
  intros once n. unfold once_set, once_has.
  assert (Hf : forall m, nm_mem n (fold_left (fun m d => nm_add (fst d) tt m) once m) =
                         match lookup n once with Some _ => true | None => nm_mem n m end).
  { induction once as [|[k d] rest IH]; intros m; simpl; [reflexivity|].
    rewrite IH, nm_mem_add. destruct (name_eqb n k) eqn:E.
    - destruct (lookup n rest); reflexivity.
    - reflexivity. }
  rewrite Hf. unfold nm_mem. rewrite nm_find_empty. destruct (lookup n once); reflexivity.
Qed.

(** Bottom-up merge sort never invents candidate sources. *)
Local Lemma merge_srcs_in : forall fuel xs ys s,
  In s (merge_srcs fuel xs ys) -> In s xs \/ In s ys.
Proof.
  induction fuel as [|f IH]; intros xs ys s H; simpl in H.
  - exact (in_app_or _ _ _ H).
  - destruct xs as [|x xs']; [right; exact H|].
    destruct ys as [|y ys']; [left; exact H|].
    destruct (src_leb x y); simpl in H; destruct H as [<- | H].
    + left. left. reflexivity.
    + destruct (IH _ _ _ H); [left; right | right]; assumption.
    + right. left. reflexivity.
    + destruct (IH _ _ _ H); [left | right; right]; assumption.
Qed.

Local Lemma merge_pairs_in : forall runs s,
  (exists r, In r (merge_pairs runs) /\ In s r) -> exists r, In r runs /\ In s r.
Proof.
  fix IH 1. intros runs s [r [Hr Hs]].
  destruct runs as [|x [|y rest]]; simpl in Hr.
  - contradiction.
  - destruct Hr as [<- | []]. exists x. simpl. auto.
  - destruct Hr as [<- | Hr].
    + destruct (merge_srcs_in _ _ _ _ Hs) as [Hx | Hy]; [exists x | exists y]; simpl; auto.
    + destruct (IH rest s (ex_intro _ r (conj Hr Hs))) as [r0 [Hr0 Hs0]].
      exists r0. simpl. auto.
Qed.

Local Lemma merge_all_in : forall fuel runs s,
  In s (merge_all fuel runs) -> exists r, In r runs /\ In s r.
Proof.
  induction fuel as [|f IH]; intros runs s H; simpl in H.
  - destruct runs as [|x [|y rest]].
    + contradiction.
    + exists x. simpl. auto.
    + apply in_concat in H. exact H.
  - destruct runs as [|x [|y rest]].
    + contradiction.
    + exists x. simpl. auto.
    + apply merge_pairs_in. apply IH. exact H.
Qed.

Local Lemma sort_srcs_in : forall xs s, In s (sort_srcs xs) -> In s xs.
Proof.
  intros xs s H. unfold sort_srcs in H.
  apply merge_all_in in H as [r [Hr Hs]].
  apply in_map_iff in Hr as [x [<- Hx]]. destruct Hs as [<- | []]. exact Hx.
Qed.

(** Every source looked up in [group_sources] came from the input pair
    list under the same base key. *)
Local Lemma group_sources_in : forall ps b ss s,
  nm_find b (group_sources ps) = Some ss -> In s ss -> In (b, s) ps.
Proof.
  intros ps b ss s Hf Hs. unfold group_sources in Hf.
  set (step1 := fun (acc : list name * nmap (list half_src)) (p : name * half_src) =>
                  let '(ks, m) := acc in
                  let '(b0, s0) := p in
                  match nm_find b0 m with
                  | Some ss0 => (ks, nm_add b0 (s0 :: ss0) m)
                  | None => (b0 :: ks, nm_add b0 [s0] m)
                  end).
  set (res := fold_left step1 ps ([], nm_empty)) in *.
  assert (Hstep2 : forall ks m b0 ss0 s0,
            (forall bk ssk sk, nm_find bk m = Some ssk -> In sk ssk -> In (bk, sk) ps) ->
            nm_find b0 (fold_left (fun m0 k =>
                                     match nm_find k m0 with
                                     | Some ssk => nm_add k (sort_srcs ssk) m0
                                     | None => m0
                                     end) ks m) = Some ss0 ->
            In s0 ss0 -> In (b0, s0) ps).
  { induction ks as [|k ks IH]; intros m b0 ss0 s0 Hinv Hfind Hin; simpl in Hfind.
    - eapply Hinv; eassumption.
    - eapply IH; [|exact Hfind | exact Hin].
      intros bk ssk sk Hfb Hsk. destruct (nm_find k m) as [sm|] eqn:Ekm; [|eapply Hinv; eauto].
      rewrite nm_find_add in Hfb. destruct (name_eqb bk k) eqn:Ek.
      + apply term_eqb_eq in Ek. subst bk. injection Hfb as <-.
        eapply Hinv; [exact Ekm | exact (sort_srcs_in _ _ Hsk)].
      + eapply Hinv; eauto. }
  destruct (fold_left
              (fun (acc : list name * nmap (list half_src)) (p : name * half_src) =>
                 let '(ks, m) := acc in
                 let '(b0, s0) := p in
                 match nm_find b0 m with
                 | Some ss0 => (ks, nm_add b0 (s0 :: ss0) m)
                 | None => (b0 :: ks, nm_add b0 [s0] m)
                 end) ps ([], nm_empty)) as [ks buckets] eqn:Eres.
  eapply Hstep2; [|exact Hf | exact Hs].
  assert (Hstep1 : forall l ks0 m0,
            (forall bk ssk sk, nm_find bk m0 = Some ssk -> In sk ssk -> In (bk, sk) ps) ->
            (forall p, In p l -> In p ps) ->
            let '(_, m1) := fold_left step1 l (ks0, m0) in
            forall bk ssk sk, nm_find bk m1 = Some ssk -> In sk ssk -> In (bk, sk) ps).
  { induction l as [|[b1 s1] l IH]; intros ks0 m0 Hinv Hsub; simpl; [exact Hinv|].
    unfold step1 at 1.
    destruct (nm_find b1 m0) as [ss1|] eqn:Eb1;
      eapply IH; try (intros p Hp; apply Hsub; right; exact Hp);
      intros bk ssk sk Hfb Hsk; rewrite nm_find_add in Hfb;
      destruct (name_eqb bk b1) eqn:Ek;
      try (apply term_eqb_eq in Ek; subst bk; injection Hfb as <-;
           destruct Hsk as [<- | Hsk]; [apply Hsub; left; reflexivity | try contradiction; eapply Hinv; eauto]);
      eapply Hinv; eauto. }
  pose proof (Hstep1 ps [] nm_empty
                     (fun bk ssk sk Hfb _ => ltac:(rewrite nm_find_empty in Hfb; discriminate Hfb))
                     (fun p Hp => Hp)) as H1.
  unfold step1 in H1. rewrite Eres in H1. exact H1.
Qed.

Local Arguments find_half_source : simpl never.
Local Arguments half_sources : simpl never.
Local Arguments half_source_pairs : simpl never.
Local Arguments group_sources : simpl never.

(** Extracting provenance from [block_source_pairs] locates the exact
    qualifying instruction at index [hs_idx s] inside the block. *)
Local Lemma block_source_pairs_spec : forall once oset pre l idx ins b s,
  In (b, s) (block_source_pairs once oset pre l idx ins) ->
  hs_pre s = pre /\ hs_label s = l /\ idx <= hs_idx s /\
  exists k i1 o args,
    hs_idx s = idx + Z.of_nat k /\
    nth_error ins k = Some i1 /\
    i1 = Let (hs_q s) A o args /\
    proves_range o args = Some (hs_p s, hs_lo s, hs_hi s) /\
    nm_mem (hs_q s) oset = true /\
    nm_mem (hs_p s) oset = true.
Proof.
  intros once oset pre l idx ins. revert idx.
  induction ins as [|i rest IH]; intros idx b s H; cbn [block_source_pairs] in H; [contradiction|].
  apply in_app_or in H as [Hhere | Hrest].
  - destruct i as [q1 k1 o args | | | | | | | | | |]; try contradiction.
    destruct k1; try contradiction.
    destruct (proves_range o args) as [[[p1 lo1] hi1]|] eqn:Ep; [|contradiction].
    destruct (nm_mem q1 oset && nm_mem p1 oset) eqn:Eos; [|contradiction].
    apply andb_true_iff in Eos as [Hoq Hop].
    apply in_flat_map in Hhere as [e [_ He]].
    destruct e as [[bname | | ] [k0 k0']]; try contradiction.
    destruct ((k0 =? k0') && nm_mem bname oset); try contradiction.
    destruct He as [He | []]. injection He as <- <-. simpl.
    repeat split; try lia.
    exists 0%nat, (Let q1 A o args), o, args.
    repeat split; try lia; assumption || reflexivity.
  - destruct (IH (idx + 1) b s Hrest)
      as (Hpre & Hl & Hle & k & i1 & o & args & Hidx & Hnth & Hi1 & Hpr & Hoq & Hop).
    repeat split; try lia; auto.
    exists (S k), i1, o, args.
    repeat split; try lia; auto.
Qed.

(** Every candidate source in [half_sources] comes from a real qualifying
    instruction in a reachable block of f. *)
Local Lemma half_sources_spec : forall f once doms b ss s,
  nm_find b (half_sources f once doms) = Some ss -> In s ss ->
  exists blk k i1 o args,
    In blk (fn_blocks f) /\
    b_label blk = hs_label s /\
    0 <= hs_idx s /\ hs_idx s = Z.of_nat k /\
    nth_error (b_insts blk) k = Some i1 /\
    i1 = Let (hs_q s) A o args /\
    proves_range o args = Some (hs_p s, hs_lo s, hs_hi s) /\
    once_has once (hs_q s) = true /\
    once_has once (hs_p s) = true.
Proof.
  intros f once doms b ss s Hf Hs.
  pose proof (group_sources_in _ _ _ _ Hf Hs) as Hpair.
  unfold half_source_pairs in Hpair.
  apply in_flat_map in Hpair as [blk [Hblk Hbp]].
  destruct (nm_find (b_label blk) doms) as [[pre post]|] eqn:Edom; [|contradiction].
  destruct (block_source_pairs_spec _ _ _ _ _ _ _ _ Hbp)
    as (_ & Hl & Hle & k & i1 & o & args & Hidx & Hnth & Hi1 & Hpr & Hoq & Hop).
  rewrite !nm_mem_once_set in Hoq, Hop.
  exists blk, k, i1, o, args.
  repeat split; try lia; auto.
Qed.

(** Every check selected by [find_half_source] is backed by a dominating
    qualifying instruction in f whose proven range satisfies [half_known]
    at the validator's [pointer_distance]. *)
Local Lemma half_known_mod64 : forall bd lo hi d1 d2 lo1 hi1,
  Z.modulo (d1 - d2) (2 ^ 64) = 0 ->
  half_known bd lo hi d1 lo1 hi1 = half_known bd lo hi d2 lo1 hi1.
Proof.
  intros bd lo hi d1 d2 lo1 hi1 Hmod. unfold half_known.
  assert (Hpos : 2 ^ 64 > 0) by lia.
  pose proof (Z_div_mod_eq_full (d1 - d2) (2 ^ 64)) as Hdiv.
  rewrite Hmod, Z.add_0_r in Hdiv.
  assert (Heq : (d1 + 2 ^ 63) mod 2 ^ 64 = (d2 + 2 ^ 63) mod 2 ^ 64).
  { replace (d1 + 2 ^ 63) with ((d2 + 2 ^ 63) + ((d1 - d2) / 2 ^ 64) * 2 ^ 64) by lia.
    apply Z.mod_add. lia. }
  rewrite Heq. reflexivity.
Qed.

Local Lemma first_some_spec {X Y : Type} : forall (g : X -> option Y) xs y,
  first_some g xs = Some y -> exists x, In x xs /\ g x = Some y.
Proof.
  intros g xs y. induction xs as [|x xs IH]; simpl; intros H; [discriminate H|].
  destruct (g x) as [y0|] eqn:Eg.
  - injection H as <-. exists x. auto.
  - destruct (IH H) as [x' [Hx' Eg']]. exists x'. auto.
Qed.

Local Lemma find_half_source_spec : forall f once doms l idx p lo hi q1 bd,
  find_half_source once doms (half_sources f once doms) l idx p lo hi = Some (q1, bd) ->
  exists s d,
    hs_q s = q1 /\
    (if name_eqb (hs_label s) l then hs_idx s <? idx else dominates doms (hs_label s) l) = true /\
    pointer_distance once p (Tmp (hs_p s)) = Some d /\
    half_known bd lo hi d (hs_lo s) (hs_hi s) = true /\
    exists blk k i1 o args,
      In blk (fn_blocks f) /\
      b_label blk = hs_label s /\
      0 <= hs_idx s /\ hs_idx s = Z.of_nat k /\
      nth_error (b_insts blk) k = Some i1 /\
      i1 = Let q1 A o args /\
      proves_range o args = Some (hs_p s, hs_lo s, hs_hi s) /\
      once_has once q1 = true /\
      once_has once (hs_p s) = true.
Proof.
  intros f once doms l idx p lo hi q1 bd H.
  unfold find_half_source in H.
  apply first_some_spec in H as [e [_ He]].
  destruct e as [[bname | | ] [k0 k0']]; try discriminate He.
  destruct (k0 =? k0') eqn:Ek; [|discriminate He]. cbn [negb] in He.
  destruct (nm_find bname (half_sources f once doms)) as [ss|] eqn:Ess; [|discriminate He].
  apply first_some_spec in He as [s [Hs Hsel]].
  destruct (if name_eqb (hs_label s) l then hs_idx s <? idx else dominates doms (hs_label s) l) eqn:Hdom;
    [|discriminate Hsel].
  destruct (known_bound (k0 - hs_k s) lo hi (hs_lo s) (hs_hi s)) as [bd0|] eqn:Hkb; [|discriminate Hsel].
  destruct (pointer_distance once p (Tmp (hs_p s))) as [d|] eqn:Hpd; [|discriminate Hsel].
  destruct (Z.modulo (d - (k0 - hs_k s)) (2 ^ 64) =? 0) eqn:Hmod; [|discriminate Hsel].
  injection Hsel as Hq Hbd. subst bd0.
  apply Z.eqb_eq in Hmod.
  assert (Hhk0 : half_known bd lo hi (k0 - hs_k s) (hs_lo s) (hs_hi s) = true).
  { unfold known_bound in Hkb.
    destruct (half_known Lower lo hi (k0 - hs_k s) (hs_lo s) (hs_hi s)) eqn:El.
    - injection Hkb as <-. exact El.
    - destruct (half_known Upper lo hi (k0 - hs_k s) (hs_lo s) (hs_hi s)) eqn:Eu; [|discriminate Hkb].
      injection Hkb as <-. exact Eu. }
  rewrite <- (half_known_mod64 bd lo hi d (k0 - hs_k s) (hs_lo s) (hs_hi s) Hmod) in Hhk0.
  destruct (half_sources_spec f once doms bname ss s Ess Hs)
    as (blk & k & i1 & o & args & Hblk & Hbl & Hge0 & Hidx & Hnth & Hi1 & Hpr & Hoq & Hop).
  rewrite Hq in Hi1, Hoq.
  exists s, d. repeat split; auto.
  exists blk, k, i1, o, args. repeat split; auto.
Qed.

(** ## Discharging the four validator obligations

    With [find_half_source_spec] in hand, we discharge the four places
    where a rewritten `HalfCheck` introduces a new reference to `q1`:
    temporary typing ([valid_use]), strict SSA ([dominated_use]),
    absence from [limit_reads], and lookup in [s_renews]. *)

(** A temporary that appears in [temp_defs] with class `A` looks up to
    class `A` under [temp_classes_ok]. *)
Local Lemma temp_classes_ok_lookup : forall defs n k,
  temp_classes_ok defs = true -> In (n, k) defs -> lookup n defs = Some k.
Proof.
  intros defs n k Hok Hin. unfold temp_classes_ok in Hok.
  set (first := fold_left (fun m d => if nm_mem (fst d) m then m else nm_add (fst d) (snd d) m) defs nm_empty) in *.
  assert (Hfirst : forall (l : list (name * class)) (m : nmap class) (x : name),
            nm_find x (fold_left (fun m0 d => if nm_mem (fst d) m0 then m0 else nm_add (fst d) (snd d) m0) l m) =
            match nm_find x m with Some c => Some c | None => lookup x l end).
  { induction l as [|[a c] l IH]; intros m x; simpl; [destruct (nm_find x m); reflexivity|].
    rewrite IH. destruct (nm_mem a m) eqn:Eam.
    - destruct (name_eqb x a) eqn:Exa.
      + apply term_eqb_eq in Exa. subst x. unfold nm_mem in Eam.
        destruct (nm_find a m); [reflexivity | discriminate Eam].
      + reflexivity.
    - rewrite nm_find_add. destruct (name_eqb x a) eqn:Exa.
      + apply term_eqb_eq in Exa. subst x. unfold nm_mem in Eam.
        destruct (nm_find a m); [discriminate Eam | reflexivity].
      + reflexivity. }
  rewrite forallb_forall in Hok.
  pose proof (Hok (n, k) Hin) as Hnk. apply andb_true_iff in Hnk as [_ Hnk]. simpl in Hnk.
  unfold first in Hnk. rewrite Hfirst, nm_find_empty in Hnk.
  destruct (lookup n defs) as [c|]; [|discriminate Hnk].
  destruct c, k; simpl in Hnk; try discriminate Hnk; reflexivity.
Qed.

(** Any instruction `Let q A _ _` inside a block of f contributes `(q, A)`
    to [temp_defs f]. *)
Local Lemma inst_in_temp_defs : forall f blk i q k o args,
  In blk (fn_blocks f) -> In i (b_insts blk) -> i = Let q k o args ->
  In (q, k) (temp_defs f).
Proof.
  intros f blk i q k o args Hblk Hi ->. unfold temp_defs.
  apply in_or_app. right. apply in_flat_map. exists blk. split; [exact Hblk|].
  apply in_or_app. right. apply in_flat_map. exists (Let q k o args). split; [exact Hi|].
  left. reflexivity.
Qed.

(** Any instruction `Let q A _ _` at index k inside block blk of f
    records `SAt (b_label blk) (Z.of_nat k)` in [temp_sites f]. *)
Local Lemma temp_sites_has_inst : forall f blk k q c o args,
  In blk (fn_blocks f) ->
  nth_error (b_insts blk) k = Some (Let q c o args) ->
  exists ss, nm_find q (temp_sites f) = Some ss /\ In (SAt (b_label blk) (Z.of_nat k)) ss.
Proof.
  intros f blk k q c o args Hblk Hnth.
  set (add := fun (m : nmap (list site)) (n : name) (s : site) =>
                nm_add n (s :: match nm_find n m with Some ss => ss | None => [] end) m).
  assert (Hadd_mono : forall m n s s0,
            (exists ss, nm_find q m = Some ss /\ In s0 ss) ->
            exists ss, nm_find q (add m n s) = Some ss /\ In s0 ss).
  { intros m n s s0 [ss [Hf Hin]]. unfold add. rewrite nm_find_add.
    destruct (name_eqb q n) eqn:Eq.
    - apply term_eqb_eq in Eq. subst n. rewrite Hf. exists (s :: ss). auto using in_cons.
    - exists ss. auto. }
  assert (Hadd_new : forall m s,
            exists ss, nm_find q (add m q s) = Some ss /\ In s ss).
  { intros m s. unfold add. rewrite nm_find_add, term_eqb_refl.
    eexists. split; [reflexivity | left; reflexivity]. }
  assert (Hdefs_mono : forall (dks : list (name * class)) l j m s0,
            (exists ss, nm_find q m = Some ss /\ In s0 ss) ->
            exists ss, nm_find q (fold_left (fun m0 dk => add m0 (fst dk) (SAt l j)) dks m) = Some ss /\ In s0 ss).
  { induction dks as [|dk dks IH]; intros l j m s0 H; simpl; [exact H|].
    apply IH. apply Hadd_mono. exact H. }
  assert (Hphis_mono : forall phs l m s0,
            (exists ss, nm_find q m = Some ss /\ In s0 ss) ->
            exists ss, nm_find q (fold_left (fun m0 ph => match ph with Phi d _ _ => add m0 d (SAt l (-1)) end) phs m) = Some ss /\ In s0 ss).
  { induction phs as [|[d ck pairs] phs IH]; intros l m s0 H; simpl; [exact H|].
    apply IH. apply Hadd_mono. exact H. }
  assert (Hinsts_mono : forall ins l j m s0,
            (exists ss, nm_find q m = Some ss /\ In s0 ss) ->
            exists ss, nm_find q (fst (fold_left (fun (acc : nmap (list site) * Z) ins0 =>
                                                    let (m0, j0) := acc in
                                                    (fold_left (fun m1 dk => add m1 (fst dk) (SAt l j0))
                                                               (inst_temp_defs ins0) m0, j0 + 1)) ins (m, j))) = Some ss /\ In s0 ss).
  { induction ins as [|i ins IH]; intros l j m s0 H; simpl; [exact H|].
    apply IH. apply Hdefs_mono. exact H. }
  assert (Hblks_mono : forall bs m s0,
            (exists ss, nm_find q m = Some ss /\ In s0 ss) ->
            exists ss, nm_find q (fold_left (fun m0 b =>
                                               let m1 := fold_left (fun m1 ph => match ph with Phi d _ _ => add m1 d (SAt (b_label b) (-1)) end)
                                                                   (b_phis b) m0 in
                                               fst (fold_left (fun (acc : nmap (list site) * Z) ins0 =>
                                                                 let (m2, j0) := acc in
                                                                 (fold_left (fun m3 dk => add m3 (fst dk) (SAt (b_label b) j0))
                                                                            (inst_temp_defs ins0) m2, j0 + 1))
                                                              (b_insts b) (m1, 0))) bs m) = Some ss /\ In s0 ss).
  { induction bs as [|b bs IH]; intros m s0 H; simpl; [exact H|].
    apply IH. apply Hinsts_mono. apply Hphis_mono. exact H. }
  assert (Hinsts_hit : forall ins l j m idx,
            nth_error ins idx = Some (Let q c o args) ->
            exists ss, nm_find q (fst (fold_left (fun (acc : nmap (list site) * Z) ins0 =>
                                                    let (m0, j0) := acc in
                                                    (fold_left (fun m1 dk => add m1 (fst dk) (SAt l j0))
                                                               (inst_temp_defs ins0) m0, j0 + 1)) ins (m, j))) = Some ss /\
                       In (SAt l (j + Z.of_nat idx)) ss).
  { induction ins as [|i ins IH]; intros l j m idx H; [destruct idx; discriminate H|].
    destruct idx as [|idx']; simpl in H.
    - injection H as ->. simpl. replace (j + 0) with j by lia.
      apply Hinsts_mono. apply Hadd_new.
    - simpl. replace (j + Z.pos (Pos.of_succ_nat idx')) with ((j + 1) + Z.of_nat idx') by lia.
      apply IH. exact H. }
  assert (Hblks_hit : forall bs m,
            In blk bs ->
            exists ss, nm_find q (fold_left (fun m0 b =>
                                               let m1 := fold_left (fun m1 ph => match ph with Phi d _ _ => add m1 d (SAt (b_label b) (-1)) end)
                                                                   (b_phis b) m0 in
                                               fst (fold_left (fun (acc : nmap (list site) * Z) ins0 =>
                                                                 let (m2, j0) := acc in
                                                                 (fold_left (fun m3 dk => add m3 (fst dk) (SAt (b_label b) j0))
                                                                            (inst_temp_defs ins0) m2, j0 + 1))
                                                              (b_insts b) (m1, 0))) bs m) = Some ss /\
                       In (SAt (b_label blk) (Z.of_nat k)) ss).
  { induction bs as [|b bs IH]; intros m H; simpl in *; [contradiction|].
    destruct H as [<- | H].
    - apply Hblks_mono. replace (Z.of_nat k) with (0 + Z.of_nat k) by lia.
      apply Hinsts_hit. exact Hnth.
    - apply IH. exact H. }
  unfold temp_sites. apply Hblks_hit. exact Hblk.
Qed.

(** When a temporary name q appears once in [all_defs f], every entry in
    [all_defs f] with key q equals that unique definition. *)
Local Lemma once_unique_def : forall f q d1 d2,
  once_has (single_definitions f) q = true ->
  In (q, d1) (all_defs f) -> In (q, d2) (all_defs f) -> d1 = d2.
Proof.
  intros f q d1 d2 Ho H1 H2. unfold once_has in Ho.
  destruct (lookup q (single_definitions f)) as [d0|] eqn:El; [|discriminate Ho].
  assert (Hcnt : length (filter (fun d' => name_eqb q (fst d')) (all_defs f)) = 1%nat).
  { assert (Hin : In (q, d0) (single_definitions f)).
    { clear -El. induction (single_definitions f) as [|[a v] xs IH]; simpl in El; [discriminate|].
      destruct (name_eqb q a) eqn:E.
      - apply term_eqb_eq in E. injection El as <-. left. congruence.
      - right. apply IH. exact El. }
    unfold single_definitions in Hin. apply filter_In in Hin as [_ Hlen].
    apply Nat.eqb_eq in Hlen. exact Hlen. }
  set (xs := filter (fun d' => name_eqb q (fst d')) (all_defs f)) in *.
  assert (Hx1 : In (q, d1) xs) by (apply filter_In; split; [exact H1 | apply term_eqb_refl]).
  assert (Hx2 : In (q, d2) xs) by (apply filter_In; split; [exact H2 | apply term_eqb_refl]).
  destruct xs as [|x [|y zs]]; simpl in Hcnt; try lia.
  destruct Hx1 as [H1' | []]. destruct Hx2 as [H2' | []]. congruence.
Qed.

(** A single-definition instruction `Let q A o args` with [proves_range]
    non-empty cannot also be a `Limit` definition. *)
Local Lemma half_source_not_limit : forall f blk i1 q o args p lo hi,
  In blk (fn_blocks f) -> In i1 (b_insts blk) ->
  i1 = Let q A o args -> proves_range o args = Some (p, lo, hi) ->
  once_has (single_definitions f) q = true ->
  mem q (flat_map (fun b => flat_map (fun i => match i with Let n _ (Limit _) _ => [n] | _ => [] end)
                                     (b_insts b)) (fn_blocks f)) = false.
Proof.
  intros f blk i1 q o args p lo hi Hblk Hi1 -> Hpr Ho.
  destruct (mem q _) eqn:Em; [|reflexivity].
  exfalso. unfold mem in Em. apply existsb_exists in Em as [q' [Hq' Eq']].
  apply term_eqb_eq in Eq'. subst q'.
  apply in_flat_map in Hq' as [b2 [Hb2 Hq2]].
  apply in_flat_map in Hq2 as [i2 [Hi2 Hq3]].
  destruct i2 as [n2 k2 o2 args2 | | | | | | | | | |]; try contradiction.
  destruct o2; try contradiction. destruct Hq3 as [-> | []].
  assert (Hin1 : In (q, DInst (Let q A o args)) (all_defs f)).
  { unfold all_defs. apply in_or_app. right. apply in_flat_map. exists blk. split; [exact Hblk|].
    apply in_or_app. right. apply in_flat_map. exists (Let q A o args). split; [exact Hi1 | left; reflexivity]. }
  assert (Hin2 : In (q, DInst (Let q k2 (Limit size) args2)) (all_defs f)).
  { unfold all_defs. apply in_or_app. right. apply in_flat_map. exists b2. split; [exact Hb2|].
    apply in_or_app. right. apply in_flat_map. exists (Let q k2 (Limit size) args2). split; [exact Hi2 | left; reflexivity]. }
  pose proof (once_unique_def _ _ _ _ Ho Hin1 Hin2) as Heq.
  injection Heq as _ Ho2 _. subst o. discriminate Hpr.
Qed.

(** A single-definition qualifying check in f appears in [s_renews] under
    its proof name q1 with the exact pointer and bounds from [proves_range]. *)
Local Lemma half_source_in_renews : forall md f doms blk i1 q1 o args p1 lo1 hi1,
  setjmp_func f = false ->
  In blk (fn_blocks f) -> In i1 (b_insts blk) ->
  i1 = Let q1 A o args -> proves_range o args = Some (p1, lo1, hi1) ->
  once_has (single_definitions f) q1 = true ->
  once_has (single_definitions f) p1 = true ->
  exists al1, lookup q1 (s_renews (stage_sources md f doms)) = Some (p1, lo1, hi1, al1).
Proof.
  intros md f doms blk i1 q1 o args p1 lo1 hi1 Hsj Hblk Hi1 -> Hpr Hoq Hop.
  unfold stage_sources. rewrite Hsj. simpl.
  set (once := single_definitions f) in *.
  assert (Hal : exists al1, renew_source once (Let q1 A o args) = Some (q1, (p1, lo1, hi1, al1))).
  { unfold proves_range in Hpr. unfold renew_source.
    destruct o; try discriminate Hpr;
      destruct args as [|[pn| |] [|v2 [|]]]; try discriminate Hpr;
      injection Hpr as -> -> ->; rewrite Hoq, Hop; simpl; eexists; reflexivity. }
  destruct Hal as [al1 Hren].
  set (rs := flat_map (fun b => flat_map (fun i => match renew_source once i with
                                                   | Some r => [r] | None => [] end) (b_insts b)) (fn_blocks f)).
  assert (Hin : In (q1, (p1, lo1, hi1, al1)) rs).
  { unfold rs. apply in_flat_map. exists blk. split; [exact Hblk|].
    apply in_flat_map. exists (Let q1 A o args). split; [exact Hi1|].
    rewrite Hren. left. reflexivity. }
  assert (Huniq : forall v, In (q1, v) rs -> v = (p1, lo1, hi1, al1)).
  { intros v Hv. unfold rs in Hv.
    apply in_flat_map in Hv as [b2 [Hb2 Hv]].
    apply in_flat_map in Hv as [i2 [Hi2 Hv]].
    destruct (renew_source once i2) as [[q2 v2]|] eqn:Er2; [|contradiction].
    destruct Hv as [Hv | []]. injection Hv as -> ->.
    destruct i2 as [q2' k2 o2 args2 | | | | | | | | | |]; try discriminate Er2.
    destruct k2; try discriminate Er2.
    assert (Hq2 : q2' = q1).
    { unfold renew_source in Er2.
      destruct (match o2, args2 with
                | Check lo2 hi2 _ al2, [Tmp p2] | CheckAhead lo2 hi2 _ al2 _, [Tmp p2]
                | RenewIf lo2 hi2 _ al2, [Tmp p2; _] | CheckLimit lo2 hi2 _ al2, [Tmp p2; _]
                | HalfCheck _ lo2 hi2 _ al2, [_; Tmp p2] => Some (p2, lo2, hi2, al2)
                | _, _ => None
                end) as [[[[p2 lo2] hi2] al2]|]; [|discriminate Er2].
      destruct (once_has once q2' && once_has once p2); [injection Er2 as -> _; reflexivity | discriminate Er2]. }
    subst q2'.
    assert (Hd1 : In (q1, DInst (Let q1 A o args)) (all_defs f)).
    { unfold all_defs. apply in_or_app. right. apply in_flat_map. exists blk. split; [exact Hblk|].
      apply in_or_app. right. apply in_flat_map. exists (Let q1 A o args). split; [exact Hi1 | left; reflexivity]. }
    assert (Hd2 : In (q1, DInst (Let q1 A o2 args2)) (all_defs f)).
    { unfold all_defs. apply in_or_app. right. apply in_flat_map. exists b2. split; [exact Hb2|].
      apply in_or_app. right. apply in_flat_map. exists (Let q1 A o2 args2). split; [exact Hi2 | left; reflexivity]. }
    pose proof (once_unique_def _ _ _ _ Hoq Hd1 Hd2) as Heq.
    injection Heq as <- <-. rewrite Hren in Er2. injection Er2 as <-. reflexivity. }
  exists al1.
  clear -Hin Huniq. induction rs as [|[k v] rest IH]; simpl in *; [contradiction|].
  destruct (name_eqb q1 k) eqn:Ek.
  - apply term_eqb_eq in Ek. subst k. f_equal. apply Huniq. left. reflexivity.
  - destruct Hin as [Heq | Hin].
    + injection Heq as <- _. rewrite term_eqb_refl in Ek. discriminate Ek.
    + apply IH; [exact Hin | intros v' Hv'; apply Huniq; right; exact Hv'].
Qed.

(** ## Validity preservation for [half_checks_func] and [half_checks_module]

    Combining the generic refinement invariants with the four source-table
    obligations proves that [half_checks_func] preserves [valid_func] and
    that [half_checks_module] preserves [Validate.valid]. *)

(** An unchanged instruction consults the same function signatures and
    initializer entries after the pass rewrites the module. *)
Local Lemma refines_valid_inst : forall md0 md1 defs i,
  half_refines_module md0 md1 ->
  valid_inst md1 defs i = valid_inst md0 defs i.
Proof.
  intros md0 md1 defs i Hmd.
  destruct (refines_module_queries _ _ Hmd) as (Hsig & Hinit & _ & _ & _).
  destruct i as [q k o args | | | | r cl args | | | | | |]; simpl; try reflexivity.
  - destruct k; try reflexivity. destruct o; try reflexivity.
    destruct args as [|[| |g] [|]]; try reflexivity. rewrite Hinit. reflexivity.
  - destruct cl as [| |g]; try reflexivity. rewrite Hinit, Hsig. reflexivity.
Qed.

(** Rewriting a block's instructions with [half_insts] preserves
    [valid_inst] on every instruction. *)
Local Lemma half_insts_valid_inst : forall md0 md1 f doms l idx ins,
  half_refines_module md0 md1 ->
  temp_classes_ok (temp_defs f) = true ->
  forallb (valid_inst md0 (temp_defs f)) ins = true ->
  forallb (valid_inst md1 (temp_defs f))
          (half_insts (single_definitions f) doms (half_sources f (single_definitions f) doms) l idx ins) = true.
Proof.
  intros md0 md1 f doms l idx ins Hmd Htc.
  revert idx. induction ins as [|i rest IH]; intros idx Hvi; simpl in *; [reflexivity|].
  apply andb_true_iff in Hvi as [Hi Hrest]. apply andb_true_iff. split; [|apply IH; exact Hrest].
  pose proof (refines_valid_inst _ _ (temp_defs f) i Hmd) as Hkeep.
  destruct i as [q k o args | | | | | | | | | |]; try (rewrite Hkeep; exact Hi).
  destruct k; try (rewrite Hkeep; exact Hi).
  destruct o; try (rewrite Hkeep; exact Hi).
  destruct args as [|p [|]]; try (rewrite Hkeep; exact Hi).
  destruct rest as [|nxt rest']; try (rewrite Hkeep; exact Hi).
  destruct (find_half_source (single_definitions f) doms
                             (half_sources f (single_definitions f) doms) l idx p lo hi)
    as [[q1 bd]|] eqn:Ef; [|rewrite Hkeep; exact Hi].
  destruct (find_half_source_spec _ _ _ _ _ _ _ _ _ _ Ef)
    as (s & d & _ & _ & _ & _ & blk & k & i1 & o1 & args1 & Hblk & _ & _ & _ & Hnth & Hi1 & _ & _ & _).
  simpl in Hi |- *.
  rewrite !andb_true_r in Hi |- *.
  rewrite !andb_true_iff in Hi |- *.
  destruct Hi as [Hok Husep].
  repeat split; auto.
  pose proof (inst_in_temp_defs f blk i1 q1 A o1 args1 Hblk (nth_error_In _ _ Hnth) Hi1) as Htd.
  rewrite (temp_classes_ok_lookup _ _ _ Htc Htd). exact Husep.
Qed.

(** Rewriting a reachable block with [half_insts] preserves the
    instruction-dominance loop inside [definitions_dominate]. *)
Local Lemma half_insts_dominate : forall f doms l idx ins,
  let sites := temp_sites f in
  let fix check (is_ : list inst) (i : Z) : bool :=
    match is_ with
    | [] => true
    | ins0 :: rest => forallb (dominated_use sites doms l i) (inst_uses ins0) && check rest (i + 1)
    end in
  check ins idx = true ->
  check (half_insts (single_definitions f) doms (half_sources f (single_definitions f) doms) l idx ins) idx = true.
Proof.
  intros f doms l idx ins sites check. revert idx.
  induction ins as [|i rest IH]; intros idx; simpl; intros H; [reflexivity|].
  apply andb_true_iff in H as [Hi Hrest]. apply andb_true_iff. split; [|apply IH; exact Hrest].
  destruct i as [q k o args | | | | | | | | | |]; try exact Hi.
  destruct k; try exact Hi. destruct o; try exact Hi.
  destruct args as [|p [|]]; try exact Hi. destruct rest as [|nxt rest']; try exact Hi.
  destruct (find_half_source (single_definitions f) doms
                             (half_sources f (single_definitions f) doms) l idx p lo hi)
    as [[q1 bd]|] eqn:Ef; [|exact Hi].
  destruct (find_half_source_spec _ _ _ _ _ _ _ _ _ _ Ef)
    as (s & d & _ & Hdom & _ & _ & blk & k & i1 & o1 & args1 & Hblk & Hbl & _ & Hidx & Hnth & Hi1 & _ & _ & _).
  simpl in Hi |- *. apply andb_true_iff. split; [|exact Hi].
  unfold dominated_use, sites.
  rewrite Hi1 in Hnth.
  destruct (temp_sites_has_inst f blk k q1 A o1 args1 Hblk Hnth) as [ss [Hfs Hins]].
  rewrite Hfs. apply existsb_exists. exists (SAt (b_label blk) (Z.of_nat k)).
  split; [exact Hins|]. unfold site_dominates. rewrite Hbl, <- Hidx. exact Hdom.
Qed.

(** Rewriting a block's instructions with [half_insts] preserves its length. *)
Local Lemma half_insts_length : forall once doms sources l idx ins,
  length (half_insts once doms sources l idx ins) = length ins.
Proof.
  intros once doms sources l idx ins. revert idx.
  induction ins as [|i rest IH]; intros idx; simpl; [reflexivity | f_equal; apply IH].
Qed.

(** Rewriting a function with [half_checks_func] preserves
    [definitions_dominate]. *)
Local Lemma half_checks_func_dominate : forall f doms,
  block_intervals (fn_blocks f) = Some doms ->
  definitions_dominate f doms = true ->
  definitions_dominate (half_checks_func f) doms = true.
Proof.
  intros f doms Hdom Hd.
  pose proof (half_checks_func_refines f) as Href.
  pose proof (refines_temp_sites _ _ Href) as Hts.
  unfold definitions_dominate in Hd |- *. rewrite Hts.
  unfold half_checks_func in *. rewrite single_definitions_fast_eq.
  destruct (setjmp_func f); [exact Hd|]. rewrite Hdom in *. simpl in *.
  assert (Hends :
            map (fun b => (b_label b, Z.of_nat (length (b_insts b))))
                (map (fun b => if is_reachable doms (b_label b)
                               then mkBlock (b_label b) (b_phis b)
                                            (half_insts (single_definitions f) doms
                                                        (half_sources f (single_definitions f) doms) (b_label b) 0 (b_insts b))
                                            (b_jump b)
                               else b) (fn_blocks f)) =
            map (fun b => (b_label b, Z.of_nat (length (b_insts b)))) (fn_blocks f)).
  { clear Hdom Hd Href Hts.
    induction (fn_blocks f) as [|b bs IH]; simpl; [reflexivity|].
    rewrite IH. f_equal. destruct (is_reachable doms (b_label b)); [|reflexivity].
    simpl. rewrite half_insts_length. reflexivity. }
  rewrite Hends.
  rewrite forallb_forall in Hd |- *. intros b' Hb'.
  apply in_map_iff in Hb' as [b [<- Hb]].
  specialize (Hd b Hb).
  destruct (is_reachable doms (b_label b)) eqn:Hr; [|simpl; rewrite Hr; reflexivity].
  simpl in *. rewrite Hr in *. simpl in *. apply andb_true_iff in Hd as [Hins Hphs]. apply andb_true_iff. split; [|exact Hphs].
  set (sites := temp_sites f) in *.
  set (l := b_label b) in *.
  set (go := fix go (is_ : list inst) (i : Z) : bool :=
         match is_ with
         | [] => forallb (dominated_use sites doms l i) (jump_uses (b_jump b))
         | ins0 :: rest => forallb (dominated_use sites doms l i) (inst_uses ins0) && go rest (i + 1)
         end) in *.
  assert (Hsplit : forall is_ i,
            go is_ i =
            ((fix ck (xs : list inst) (j : Z) : bool :=
                match xs with
                | [] => true
                | ins0 :: rest => forallb (dominated_use sites doms l j) (inst_uses ins0) && ck rest (j + 1)
                end) is_ i) &&
            forallb (dominated_use sites doms l (i + Z.of_nat (length is_))) (jump_uses (b_jump b))).
  { induction is_ as [|x xs IH]; intros i; simpl.
    - rewrite Z.add_0_r. reflexivity.
    - rewrite IH, andb_assoc. f_equal. f_equal. f_equal. lia. }
  rewrite Hsplit in Hins |- *. apply andb_true_iff in Hins as [Hck Hj].
  apply andb_true_iff. split.
  - apply half_insts_dominate. exact Hck.
  - rewrite half_insts_length. exact Hj.
Qed.

(** Rewriting a function with [half_checks_func] preserves [limit_reads]. *)
Local Lemma half_checks_func_limit_reads : forall f doms,
  block_intervals (fn_blocks f) = Some doms ->
  limit_reads f = true ->
  limit_reads (half_checks_func f) = true.
Proof.
  intros f doms Hdom Hlr.
  pose proof (half_checks_func_refines f) as Href.
  unfold limit_reads in Hlr |- *.
  assert (Hlims :
            flat_map (fun b => flat_map (fun i => match i with Let n _ (Limit _) _ => [n] | _ => [] end) (b_insts b))
                     (fn_blocks (half_checks_func f)) =
            flat_map (fun b => flat_map (fun i => match i with Let n _ (Limit _) _ => [n] | _ => [] end) (b_insts b))
                     (fn_blocks f)).
  { clear Hdom Hlr. destruct Href as (_ & _ & _ & _ & Hbs).
    induction Hbs as [|b0 b1 r0 r1 (_ & _ & _ & His) _ IH]; simpl; [reflexivity|].
    rewrite IH. f_equal. eapply refines_inst_flat_map; [|exact His]. reflexivity. }
  rewrite Hlims.
  set (limits := flat_map (fun b => flat_map (fun i => match i with Let n _ (Limit _) _ => [n] | _ => [] end)
                                             (b_insts b)) (fn_blocks f)) in *.
  destruct limits as [|lm lms] eqn:Elims; [reflexivity|].
  unfold half_checks_func. rewrite single_definitions_fast_eq.
  destruct (setjmp_func f); [exact Hlr|]. rewrite Hdom. simpl.
  rewrite forallb_forall in Hlr |- *. intros b' Hb'.
  apply in_map_iff in Hb' as [b [<- Hb]].
  specialize (Hlr b Hb).
  destruct (is_reachable doms (b_label b)); [|exact Hlr].
  simpl in *. rewrite !andb_true_iff in Hlr |- *.
  destruct Hlr as [[Hins Hj] Hphs]. repeat split; auto.
  clear Hphs Hj. generalize 0.
  induction (b_insts b) as [|i rest IH]; intros idx; simpl in *; [reflexivity|].
  apply andb_true_iff in Hins as [Hi Hrest]. apply andb_true_iff. split; [|apply IH; exact Hrest].
  destruct i as [q k o args | | | | | | | | | |]; try exact Hi.
  destruct k; try exact Hi. destruct o; try exact Hi.
  destruct args as [|p [|]]; try exact Hi. destruct rest as [|nxt rest']; try exact Hi.
  destruct (find_half_source (single_definitions f) doms
                             (half_sources f (single_definitions f) doms) (b_label b) idx p lo hi)
    as [[q1 bd]|] eqn:Ef; [|exact Hi].
  destruct (find_half_source_spec _ _ _ _ _ _ _ _ _ _ Ef)
    as (s & d & _ & _ & _ & _ & blk & k & i1 & o1 & args1 & Hblk & _ & _ & _ & Hnth & Hi1 & Hpr & Hoq & _).
  simpl in Hi |- *. rewrite negb_true_iff in Hi |- *. apply orb_false_iff. split; [|exact Hi].
  pose proof (half_source_not_limit f blk i1 q1 o1 args1 (hs_p s) (hs_lo s) (hs_hi s)
                                    Hblk (nth_error_In _ _ Hnth) Hi1 Hpr Hoq) as Hnl.
  fold limits in Hnl. rewrite Elims in Hnl. exact Hnl.
Qed.

Local Ltac use_fallback lemma :=
  match goal with
  | H : checked_inst_rest _ ?ins _ _ = Some _ |- _ => left; exact (lemma ins H)
  end.

(** Stepping one unchanged instruction through [checked_inst_rest] under
    refined sources and a refined tail list yields the exact same exit
    live facts and advances the tail list in lockstep. *)
Local Lemma refines_checked_inst_rest_same : forall s0 s1 i rest0 rest1 live rest0' live',
  s_renews s1 = s_renews s0 ->
  Forall2 (fun x y => fst x = fst y /\ half_refines_def (snd x) (snd y)) (s_once s0) (s_once s1) ->
  s_ahead s1 = s_ahead s0 ->
  s_getters s1 = s_getters s0 ->
  Forall2 half_refines_inst rest0 rest1 ->
  checked_inst_rest s0 i rest0 live = Some (rest0', live') ->
  (rest0' = rest0 /\ checked_inst_rest s1 i rest1 live = Some (rest1, live')) \/
  (exists a0 a1 r0 r1,
     rest0 = a0 :: r0 /\ rest1 = a1 :: r1 /\
     half_refines_inst a0 a1 /\ Forall2 half_refines_inst r0 r1 /\
     rest0' = r0 /\ checked_inst_rest s1 i rest1 live = Some (r1, live')).
Proof.
  intros s0 s1 i rest0 rest1 live rest0' live' Hren Honce Hah Hget Hrest Ec.
  assert (Hafter_ref : forall i0 i1 fs, half_refines_inst i0 i1 -> evidence_after i1 fs = evidence_after i0 fs)
    by (intros i0 i1 fs [<- | (? & ? & ? & ? & ? & ? & ? & ? & -> & ->)]; reflexivity).
  assert (Hpu_ref : forall i0 i1 q lo hi r al,
            half_refines_inst i0 i1 -> proof_use i1 q lo hi r al = proof_use i0 q lo hi r al)
    by (intros i0 i1 q lo hi r al [<- | (? & ? & ? & ? & ? & ? & ? & ? & -> & ->)]; reflexivity).
  assert (Hraw_ref : forall i0 i1, half_refines_inst i0 i1 -> raw_access i1 = raw_access i0)
    by (intros i0 i1 [<- | (? & ? & ? & ? & ? & ? & ? & ? & -> & ->)]; reflexivity).
  assert (Hat_ref : forall i0 i1, half_refines_inst i0 i1 -> ahead_transparent i1 = ahead_transparent i0)
    by (intros i0 i1 [<- | (? & ? & ? & ? & ? & ? & ? & ? & -> & ->)]; reflexivity).
  assert (Hcov_ref : forall i0 i1 q lo hi r al,
            half_refines_inst i0 i1 -> covered_access i1 q lo hi r al = covered_access i0 q lo hi r al)
    by (intros i0 i1 q lo hi r al [<- | (? & ? & ? & ? & ? & ? & ? & ? & -> & ->)]; reflexivity).
  assert (Hsto_ref : forall i0 i1 st,
            half_refines_inst i0 i1 -> storage_effects i1 st = storage_effects i0 st)
    by (intros i0 i1 st [<- | (? & ? & ? & ? & ? & ? & ? & ? & -> & ->)]; reflexivity).
  set (permitted := fun ii =>
    match ii with
    | RawCall _ _ _ | Touch _ | Call _ (Tmp _) _
    | Let _ P (Add | Sub | Itop) _
    | Let _ P Copy [Tmp _] | Let _ P Copy [Const _] => false
    | _ => true
    end).
  set (covered := fun ii once =>
    match raw_access ii with
    | Some (q, x, _, _) =>
        reusing_access ii x &&
        match fact_of q live with
        | Some fa => covered_access ii q (f_lo fa) (f_hi fa) (f_r fa) (f_al fa) ||
                     hull_covered ii q (f_p fa) (f_lo fa) (f_al fa) live once
        | None => false
        end
    | None => permitted ii
    end).
  set (after := fun ii getters =>
    match ii with
    | Let d P Copy [Global g] =>
        match lookup d getters with
        | Some g1 => if name_eqb g1 g then kill d live else evidence_after ii live
        | None => evidence_after ii live
        end
    | _ => evidence_after ii live
    end).
  assert (Hcovered : forall ii, covered ii (s_once s1) = covered ii (s_once s0)).
  { intro ii. unfold covered. destruct (raw_access ii) as [[[[q x] off] r]|]; [|reflexivity].
    destruct (fact_of q live) as [fa|]; [|reflexivity].
    rewrite (refines_hull_covered _ _ _ _ q (f_p fa) (f_lo fa) (f_al fa) live
               Honce (or_introl eq_refl)). reflexivity. }
  assert (Hfb : forall ii,
    (if covered ii (s_once s0) then Some (rest0, after ii (s_getters s0)) else None) =
       Some (rest0', live') ->
    rest0' = rest0 /\
    (if covered ii (s_once s1) then Some (rest1, after ii (s_getters s1)) else None) =
       Some (rest1, live')).
  { intros ii H. rewrite Hcovered, Hget. destruct (covered ii (s_once s0)); [|discriminate H].
    injection H as <- <-. split; reflexivity. }
  assert (Hwa : forall ii q p lo hi r al (ok0 ok1 : bool),
            ok1 = ok0 ->
            (if negb ok0 then None else
             match rest0 with
             | access :: r0 => if proof_use access q lo hi r al
                               then Some (r0, after_check ii access q p lo hi r al live) else None
             | [] => None
             end) = Some (rest0', live') ->
            exists a0 a1 r0 r1,
              rest0 = a0 :: r0 /\ rest1 = a1 :: r1 /\
              half_refines_inst a0 a1 /\ Forall2 half_refines_inst r0 r1 /\
              rest0' = r0 /\
              (if negb ok1 then None else
               match rest1 with
               | access :: r1' => if proof_use access q lo hi r al
                                  then Some (r1', after_check ii access q p lo hi r al live) else None
               | [] => None
               end) = Some (r1, live')).
  { intros ii q p lo hi r al ok0 ok1 -> H.
    destruct (negb ok0); [discriminate H|].
    inversion Hrest as [|a0 a1 r0 r1 Ha Hr]; subst; [discriminate H|].
    destruct (proof_use a0 q lo hi r al) eqn:Hpu; [|discriminate H].
    injection H as <- <-. exists a0, a1, r0, r1. repeat split; auto.
    rewrite (Hpu_ref _ _ _ _ _ _ _ Ha), Hpu.
    unfold after_check. rewrite (Hafter_ref _ _ _ Ha). reflexivity. }
  destruct i as [q k o args | | | | | | | | | |]; try (use_fallback Hfb).
  destruct k; try (use_fallback Hfb).
  - (* k = A *)
    destruct o; try (use_fallback Hfb).
    + (* Check *)
      destruct args as [|p [|]]; try (use_fallback Hfb).
      right. exact (Hwa _ q p lo hi r align true true eq_refl Ec).
    + (* CheckAhead *)
      destruct args as [|p [|]]; try (use_fallback Hfb).
      unfold checked_inst_rest in Ec |- *. rewrite Hah.
      destruct (negb (mem q (s_ahead s0))); [discriminate Ec|].
      inversion Hrest as [|a0 a1 r0 r1 Ha Hr]; subst; [discriminate Ec|].
      destruct (proof_use a0 q lo ahi r align && ahead_transparent a0) eqn:Hpa; [|discriminate Ec].
      injection Ec as <- <-. apply andb_true_iff in Hpa as [Hpu Hat].
      right. exists a0, a1, r0, r1. repeat split; auto.
      rewrite (Hpu_ref _ _ _ _ _ _ _ Ha), (Hat_ref _ _ Ha), Hpu, Hat.
      unfold after_check. rewrite (Hafter_ref _ _ _ Ha). reflexivity.
    + (* Renew *)
      destruct args as [|q1 [|p [|]]]; try (use_fallback Hfb).
      unfold checked_inst_rest in Ec |- *. rewrite Hren.
      destruct q1 as [n1| |]; [|discriminate Ec | discriminate Ec].
      destruct (lookup n1 (s_renews s0)) as [[[[p1 lo1] hi1] al1]|]; [|discriminate Ec].
      rewrite (refines_pointer_distance _ _ p (Tmp p1) Honce).
      destruct (pointer_distance (s_once s0) p (Tmp p1)) as [d|]; [|discriminate Ec].
      right. eapply Hwa; [reflexivity | exact Ec].
    + (* RenewHull *)
      destruct args as [|ql [|qh [|p [|]]]]; try (use_fallback Hfb).
      right. eapply Hwa; [rewrite Hren; exact (refines_hull_renewable _ _ _ p lo hi align ql qh Honce) | exact Ec].
    + (* HalfCheck *)
      destruct args as [|q1 [|p [|]]]; try (use_fallback Hfb).
      right. eapply Hwa; [|exact Ec].
      rewrite Hren. destruct q1 as [n1| |]; [|reflexivity | reflexivity].
      destruct (lookup n1 (s_renews s0)) as [[[[p1 lo1] hi1] al1]|]; [|reflexivity].
      rewrite (refines_pointer_distance _ _ p (Tmp p1) Honce). reflexivity.
    + (* RenewIf *)
      destruct args as [|p [|g [|]]]; try (use_fallback Hfb).
      right. eapply Hwa; [exact (refines_guard_covers _ _ p g lo hi Honce) | exact Ec].
    + (* CheckLimit *)
      destruct args as [|p [|u [|]]]; try (use_fallback Hfb).
      right. eapply Hwa; [exact (refines_limit_covers _ _ p u lo hi Honce) | exact Ec].
    + (* CheckLocal *)
      destruct args; try (use_fallback Hfb).
      unfold checked_inst_rest in Ec |- *.
      inversion Hrest as [|a0 a1 r0 r1 Ha Hr]; subst; [discriminate Ec|].
      destruct (raw_access a0) as [[[[q' acc_x] acc_off] r0']|] eqn:Era; [|discriminate Ec].
      destruct acc_off; [|discriminate Ec | discriminate Ec].
      destruct (name_eqb q' q && covered_access a0 q 0 bytes r align && storage_effects a0 Local') eqn:Hok;
        [|discriminate Ec].
      injection Ec as <- <-. right. exists a0, a1, r0, r1. repeat split; auto.
      rewrite (Hraw_ref _ _ Ha), Era, (Hcov_ref _ _ _ _ _ _ _ Ha), (Hsto_ref _ _ _ Ha), Hok.
      rewrite (Hafter_ref _ _ _ Ha). reflexivity.
  - (* k = F *)
    destruct o; try (use_fallback Hfb).
    unfold checked_inst_rest in Ec |- *.
    inversion Hrest as [|a0 a1 r0 r1 Ha Hr]; subst; [discriminate Ec|].
    destruct a0 as [| | | | | cr cl cargs | | | | | ]; try discriminate Ec.
    destruct cl as [q'| |]; try discriminate Ec.
    destruct (name_eqb q' q) eqn:Eq'; [|discriminate Ec].
    destruct Ha as [<- | (? & ? & ? & ? & ? & ? & ? & ? & Hdis & _)]; [|discriminate Hdis].
    injection Ec as <- <-. right. exists (RawCall cr (Tmp q') cargs), (RawCall cr (Tmp q') cargs), r0, r1.
    repeat split; auto. left. reflexivity.
    rewrite Eq'. reflexivity.
Qed.

(** Stepping through a block rewritten by [half_insts] mirrors
    [checked_insts] on the original block instruction-for-instruction and
    returns the exact same exit live-fact list. *)
Local Lemma half_insts_checked_insts : forall md0 md1 f doms l,
  half_refines_module md0 md1 ->
  setjmp_func f = false ->
  let s0 := stage_sources md0 f doms in
  let s1 := stage_sources md1 (half_checks_func f) doms in
  forall fuel idx ins live out,
    checked_insts s0 fuel ins live = Some out ->
    checked_insts s1 fuel
      (half_insts (single_definitions f) doms (half_sources f (single_definitions f) doms) l idx ins) live
    = Some out.
Proof.
  intros md0 md1 f doms l Hmd Hsj s0 s1.
  pose proof (half_checks_func_refines f) as Href.
  destruct (refines_stage_sources md0 md1 f (half_checks_func f) doms Hmd Href)
    as (Hren & Honce & Hah & Hget).
  assert (Honce0 : s_once s0 = single_definitions f).
  { unfold s0, stage_sources. rewrite Hsj. reflexivity. }
  set (once := single_definitions f) in *.
  set (sources := half_sources f once doms) in *.
  induction fuel as [|fuel' IH]; intros idx ins live out H.
  - destruct ins as [|i rest]; simpl in H |- *; [exact H | discriminate H].
  - destruct ins as [|i rest]; cbn [half_insts checked_insts] in H |- *; [exact H|].
    destruct (checked_inst_rest s0 i rest live) as [[rest0 live']|] eqn:Ec; [|discriminate H].
    simpl in H.
    pose proof (half_insts_refines once doms sources l (idx + 1) rest) as Hrest.
    assert (Hkeep : (let* rl := checked_inst_rest s1 i
                      (half_insts once doms sources l (idx + 1) rest) live in
                      checked_insts s1 fuel' (fst rl) (snd rl)) = Some out).
    { destruct (refines_checked_inst_rest_same s0 s1 i rest _ live rest0 live'
                  Hren Honce Hah Hget Hrest Ec)
        as [[-> Hc1] | (a0 & a1 & r0 & r1 & -> & Hr1eq & _ & _ & -> & Hc1)].
      - rewrite Hc1. apply IH. exact H.
      - rewrite Hc1. injection Hr1eq as _ <-. apply IH. exact H. }
    destruct i as [q k o args | | | | | | | | | |]; try exact Hkeep.
    destruct k; try exact Hkeep.
    destruct o; try exact Hkeep.
    destruct args as [|p [|]]; try exact Hkeep.
    destruct rest as [|a r']; try exact Hkeep.
    destruct (find_half_source once doms sources l idx p lo hi) as [[q1 bd]|] eqn:Ef; [|exact Hkeep].
    destruct (find_half_source_spec f once doms l idx p lo hi q1 bd Ef)
      as (sr & d & _ & _ & Hpd & Hhk & blk & k & i1 & o1 & args1 & Hblk & _ & _ & _ & Hnth & Hi1 & Hpr & Hoq & Hop).
    destruct (half_source_in_renews md0 f doms blk i1 q1 o1 args1 (hs_p sr) (hs_lo sr) (hs_hi sr)
                                    Hsj Hblk (nth_error_In _ _ Hnth) Hi1 Hpr Hoq Hop) as [al1 Hlu].
    unfold checked_inst_rest in Ec.
    destruct (proof_use a q lo hi r align) eqn:Hpu; [|discriminate Ec].
    injection Ec as <- <-.
    cbn [half_insts] in Hrest |- *.
    match type of Hrest with Forall2 _ _ (?head :: _) => set (a' := head) in * end.
    inversion Hrest as [|? ? ? ? Ha_ref _]; subst.
    fold s0 s1 in Hren, Honce. fold s0 in Hlu.
    cbn [checked_inst_rest]. rewrite Hren, Hlu.
    rewrite (refines_pointer_distance _ _ p (Tmp (hs_p sr)) Honce), Honce0, Hpd, Hhk.
    assert (Hpu' : proof_use a' q lo hi r align = true)
      by (destruct Ha_ref as [<- | (? & ? & ? & ? & ? & ? & ? & ? & -> & ->)]; exact Hpu).
    rewrite Hpu'. cbn [negb]. unfold after_check.
    apply IH. unfold after_check in H.
    destruct Ha_ref as [<- | (? & ? & ? & ? & ? & ? & ? & ? & -> & ->)]; exact H.
Qed.

(** A block that the pass leaves alone has the same exit facts when the
    validator reads the refined source tables. *)
Local Lemma unchanged_checked_insts : forall md0 md1 f doms,
  half_refines_module md0 md1 ->
  forall fuel ins live out,
    checked_insts (stage_sources md0 f doms) fuel ins live = Some out ->
    checked_insts (stage_sources md1 (half_checks_func f) doms) fuel ins live = Some out.
Proof.
  intros md0 md1 f doms Hmd.
  destruct (refines_stage_sources _ _ _ _ doms Hmd (half_checks_func_refines f))
    as (Hr & Ho & Ha & Hg).
  induction fuel as [|fuel IH]; intros [|i rest] live out H;
    cbn [checked_insts] in H |- *; try exact H.
  destruct (checked_inst_rest _ i rest live) as [[r fs]|] eqn:Ec; [|discriminate H].
  destruct (refines_checked_inst_rest_same _ _ i rest rest live r fs Hr Ho Ha Hg
              (Forall2_refl _ (fun x => or_introl eq_refl) rest) Ec)
    as [[-> Hstep] | (a0 & a1 & r0 & r1 & E0 & E1 & _ & _ & -> & Hstep)].
  - rewrite Hstep. apply IH. exact H.
  - rewrite E0 in E1. injection E1 as _ <-. rewrite Hstep. apply IH. exact H.
Qed.

(** Rewriting a function with [half_checks_func] preserves [evidence_pass]. *)
Local Lemma half_checks_func_evidence_pass : forall md0 md1 f doms,
  half_refines_module md0 md1 ->
  block_intervals (fn_blocks f) = Some doms ->
  evidence_pass (stage_sources md0 f doms) f = true ->
  evidence_pass (stage_sources md1 (half_checks_func f) doms) (half_checks_func f) = true.
Proof.
  intros md0 md1 f doms Hmd Hdom Hep.
  pose proof (half_checks_func_refines f) as Href.
  destruct (setjmp_func f) eqn:Hsj.
  - unfold half_checks_func in *. rewrite Hsj in *.
    unfold stage_sources in *. rewrite Hsj in *. exact Hep.
  - destruct Href as (_ & _ & _ & _ & Hblocks).
    unfold evidence_pass in Hep |- *.
    match type of Hep with context [fold_left ?step _ _] => set (step0 := step) in Hep end.
    match goal with |- context [fold_left ?step _ _] => set (step1 := step) end.
    unfold half_checks_func. rewrite Hsj, Hdom, single_definitions_fast_eq. cbn [fn_blocks].
    match goal with |- context [map ?g (fn_blocks f)] => set (transform := g) end.
    assert (Hstep : forall b exits out,
              step0 (Some exits) b = Some out ->
              step1 (Some exits) (transform b) = Some out).
    { intros b exits out H. unfold step0 in H. unfold step1, transform.
      destruct (is_reachable doms (b_label b)); cbn [b_label b_phis b_insts];
        rewrite (refines_incoming _ _ _ Hblocks);
        match type of H with context [checked_insts _ _ _ ?fs] =>
          remember fs as live in H |- *
        end;
        destruct (checked_insts _ _ _ live) as [facts|] eqn:Hc; [|discriminate H| |discriminate H].
      - rewrite half_insts_length.
        rewrite (half_insts_checked_insts _ _ _ _ _ Hmd Hsj _ 0 _ _ _ Hc). exact H.
      - rewrite (unchanged_checked_insts _ _ _ _ Hmd _ _ _ _ Hc). exact H. }
    assert (Hnone : forall bs, fold_left step0 bs None = None).
    { induction bs; [reflexivity|exact IHbs]. }
    assert (Hfold : forall bs acc out, fold_left step0 bs acc = Some out ->
                fold_left step1 (map transform bs) acc = Some out).
    { induction bs as [|b bs IH]; intros acc out H; [exact H|].
      destruct acc as [exits|]; [|rewrite Hnone in H; discriminate].
      cbn [fold_left map] in H |- *.
      destruct (step0 (Some exits) b) as [next|] eqn:E; [|rewrite Hnone in H; discriminate].
      rewrite (Hstep _ _ _ E). apply IH. exact H. }
    destruct (fold_left step0 (fn_blocks f) (Some [])) eqn:E; [|discriminate Hep].
    rewrite (Hfold _ _ _ E). reflexivity.
Qed.

(** Rewriting a single valid function with [half_checks_func] preserves
    [valid_func] inside the transformed module. *)
Local Lemma half_checks_preserves_valid_func : forall md f,
  valid_func md f = true ->
  valid_func (half_checks_module md) (half_checks_func f) = true.
Proof.
  intros md f Hvf.
  pose proof (half_checks_refines md) as Hmd.
  pose proof (half_checks_func_refines f) as Href.
  destruct (refines_module_queries _ _ Hmd) as (_ & _ & _ & _ & Hmc).
  destruct Href as (_ & Hlk & Hr & _ & Hbs).
  pose proof (half_checks_func_refines f) as Href'.
  pose proof (refines_block_intervals _ _ Hbs) as Hinter.
  pose proof (refines_blocks_labels _ _ Hbs) as Hlabels.
  assert (Hentry : forall l,
      existsb (fun b => mem l (succ_labels (b_jump b))) (fn_blocks (half_checks_func f)) =
      existsb (fun b => mem l (succ_labels (b_jump b))) (fn_blocks f)).
  { clear -Hbs. intro l. induction Hbs as [|b0 b1 r0 r1 (_ & _ & Hj & _) _ IH]; simpl; congruence. }
  unfold valid_func in Hvf |- *.
  rewrite (refines_temp_defs _ _ Href'), (refines_extended_crosses _ _ Href'),
          (refines_proof_class_defs _ _ Href'), (refines_valid_locals _ _ Href'),
          <- Hlk, <- Hr, Hmc, Hlabels.
  destruct (fn_blocks f) as [|e bs] eqn:Ebs; [discriminate Hvf|].
  destruct (fn_blocks (half_checks_func f)) as [|e1 bs1] eqn:Ebs1; [inversion Hbs|].
  injection Hlabels as Hel _. rewrite Hinter, Hentry, Hel.
  destruct (block_intervals (e :: bs)) as [doms|] eqn:Edom; [|discriminate Hvf].
  rewrite !andb_true_iff in Hvf |- *.
  destruct Hvf as [[[[[[[[[[[SSA Hlkok] Hrok] Hext] Hnd] Htc] Hent] Hpc] Hdom] Hloc] Hblks] Hstg].
  repeat split; try assumption.
  - apply half_checks_func_dominate; [rewrite Ebs; exact Edom | exact Hdom].
  - rewrite <- Ebs in Hblks. rewrite <- Ebs1.
    rewrite <- Ebs, <- Ebs1 in Hbs.
    assert (Hblock : forall b b',
        b_label b' = b_label b -> b_phis b' = b_phis b -> b_jump b' = b_jump b ->
        (forallb (valid_inst md (temp_defs f)) (b_insts b) = true ->
         forallb (valid_inst (half_checks_module md) (temp_defs f)) (b_insts b') = true) ->
        valid_block md f (temp_defs f) b = true ->
        valid_block (half_checks_module md) (half_checks_func f) (temp_defs f) b' = true).
    { intros b b' Hl Hp Hj Hi Hb. unfold valid_block in Hb |- *.
      rewrite Hl, Hp, Hj, (refines_preds_of _ _ _ Hbs).
      unfold valid_jump, labels. rewrite <- Hr, (refines_blocks_labels _ _ Hbs).
      rewrite !andb_true_iff in Hb |- *. tauto. }
    assert (Hsame : forall b, valid_block md f (temp_defs f) b = true ->
          valid_block (half_checks_module md) (half_checks_func f) (temp_defs f) b = true).
    { intros b. apply Hblock; try reflexivity.
      rewrite !forallb_forall. intros H i Hi. rewrite (refines_valid_inst _ _ _ _ Hmd). auto. }
    rewrite forallb_forall in Hblks |- *. intros b' Hb'.
    unfold half_checks_func in Hb'. destruct (setjmp_func f); [auto|].
    rewrite Ebs, Edom, <- Ebs, single_definitions_fast_eq in Hb'.
    apply in_map_iff in Hb' as [b [<- Hb]]. specialize (Hblks b Hb).
    destruct (is_reachable doms (b_label b)); [|auto].
    apply (Hblock b); try reflexivity; [|exact Hblks].
    apply half_insts_valid_inst; assumption.
  - (* stage_func when module_checked *)
    apply orb_true_iff in Hstg as [Hnc | Hsf]; [apply orb_true_iff; left; exact Hnc|].
    apply orb_true_iff. right. unfold stage_func in Hsf |- *.
    rewrite !andb_true_iff in Hsf |- *. destruct Hsf as [[Hep Hlr] Hpoll].
    repeat split.
    + apply (half_checks_func_evidence_pass md (half_checks_module md) f doms Hmd);
        [rewrite Ebs; exact Edom | exact Hep].
    + apply (half_checks_func_limit_reads f doms); [rewrite Ebs; exact Edom | exact Hlr].
    + rewrite (refines_polls_every_cycle _ _ Href'). exact Hpoll.
Qed.

(** Every module accepted by [Validate.valid] remains valid after
    [half_checks_module]. *)
Theorem half_checks_preserves_valid : forall md,
  Validate.valid md = Some true ->
  Validate.valid (half_checks_module md) = Some true.
Proof.
  intros md Hv. unfold Validate.valid in Hv |- *.
  rewrite half_checks_exists_outside.
  destruct (existsb _ md); [discriminate Hv|].
  injection Hv as Hvi. f_equal.
  pose proof (half_checks_refines md) as Href.
  unfold valid_items in Hvi |- *.
  apply andb_true_iff in Hvi as [Hun Hall].
  apply andb_true_iff. split; [rewrite (refines_unique_names _ _ Href); exact Hun|].
  rewrite forallb_forall in Hall |- *. intros it' Hit'.
  unfold half_checks_module in Hit'. apply in_map_iff in Hit' as [it [<- Hit]].
  specialize (Hall it Hit).
  destruct it as [f | n t | n lk al its | n lk tg]; cbn [half_checks_item].
  - apply half_checks_preserves_valid_func. exact Hall.
  - reflexivity.
  - rewrite (refines_valid_data _ _ _ _ _ _ Href). exact Hall.
  - rewrite (refines_valid_alias _ _ _ _ _ Href). exact Hall.
Qed.

(** ## End-to-end runtime soundness

    Connecting [half_checks_preserves_valid] to
    [PizlonateSoundness.PizlonateSound] establishes that no execution of a
    half-checked valid module—or of a pizlonated and half-checked
    unchecked core-subset module—ever reaches an [[unchecked]] outcome
    under any [Runtime]. *)

(** Functor [HalfCheckSound] lifts [half_checks_preserves_valid] to
    runtime safety over any [Runtime] R. *)
Module HalfCheckSound (R : Runtime).

  Module PS := PizlonateSound R.

  (** Any validated module transformed by [half_checks_module] never steps
      to an [[unchecked]] outcome under R. *)
  Theorem valid_half_checks_no_unchecked : forall md ge f xs fr m fuel s0 c s w,
    Validate.valid md = Some true ->
    ge_module ge = half_checks_module md -> ge_free ge = R.free ->
    In (IFunc f) (half_checks_module md) -> call_frame f xs = Some fr -> R.ready s0 m ->
    PS.S.GD.G.H.P.I.RM.mreachable ge (mkConfig fr [] m fuel, s0) (c, s) ->
    step ge c <> Done (Unchecked w).
  Proof.
    intros md ge f xs fr m fuel s0 c s w Hv Hge Hfree Hin Hcf H0 Hreach.
    exact (PS.valid_module_no_unchecked ge (half_checks_module md) f xs fr m fuel s0 c s w
             (half_checks_preserves_valid _ Hv) Hge Hfree Hin Hcf H0 Hreach).
  Qed.

  (** Pizlonating a well-formed unchecked core-subset module and running
      [half_checks_module] yields a valid checked module whose runs under
      R never step to an [[unchecked]] outcome. *)
  Theorem pizlonate_half_checks_no_unchecked : forall m_in m_out md ge f xs fr m fuel s0 c s w,
    PizlonateEvidenceProof.valid_unchecked_module m_in ->
    Pizlonate.pizlonate_module m_in = Some m_out ->
    Transport.decode_module m_out = Some md ->
    ge_module ge = half_checks_module md -> ge_free ge = R.free ->
    In (IFunc f) (half_checks_module md) -> call_frame f xs = Some fr -> R.ready s0 m ->
    PS.S.GD.G.H.P.I.RM.mreachable ge (mkConfig fr [] m fuel, s0) (c, s) ->
    step ge c <> Done (Unchecked w).
  Proof.
    intros m_in m_out md ge f xs fr m fuel s0 c s w Hin Run Dec Hge Hfree Hf Hcf H0 Hreach.
    destruct (PizlonateProof.pizlonate_module_valid _ _ Hin Run) as (md' & Dec' & Val).
    rewrite Dec in Dec'. injection Dec' as <-.
    exact (valid_half_checks_no_unchecked md ge f xs fr m fuel s0 c s w Val Hge Hfree Hf Hcf H0 Hreach).
  Qed.

End HalfCheckSound.

(** Module [InterpHalfCheckSound] instantiates [HalfCheckSound] with
    [InterpRuntime]. *)
Module InterpHalfCheckSound := HalfCheckSound InterpRuntime.

(** Any validated module transformed by [half_checks_module] never steps
    to an [[unchecked]] outcome under [InterpRuntime]. *)
Corollary interp_half_checks_no_unchecked : forall md globals f xs fr m fuel s0 c s w,
  let md' := half_checks_module md in
  let ge := mkGenv md' globals InterpRuntime.free in
  Validate.valid md = Some true ->
  In (IFunc f) md' -> call_frame f xs = Some fr -> InterpRuntime.ready s0 m ->
  InterpHalfCheckSound.PS.S.GD.G.H.P.I.RM.mreachable ge (mkConfig fr [] m fuel, s0) (c, s) ->
  step ge c <> Done (Unchecked w).
Proof.
  intros md globals f xs fr m fuel s0 c s w md' ge Hv Hin Hcf H0 Hreach.
  exact (InterpHalfCheckSound.valid_half_checks_no_unchecked md ge f xs fr m fuel s0 c s w
           Hv eq_refl eq_refl Hin Hcf H0 Hreach).
Qed.

(** Pizlonating a well-formed unchecked core-subset module and running
    [half_checks_module] never steps to an [[unchecked]] outcome under
    [InterpRuntime]. *)
Corollary interp_pizlonate_half_checks_no_unchecked : forall m_in m_out md globals f xs fr m fuel s0 c s w,
  let md' := half_checks_module md in
  let ge := mkGenv md' globals InterpRuntime.free in
  PizlonateEvidenceProof.valid_unchecked_module m_in ->
  Pizlonate.pizlonate_module m_in = Some m_out ->
  Transport.decode_module m_out = Some md ->
  In (IFunc f) md' -> call_frame f xs = Some fr -> InterpRuntime.ready s0 m ->
  InterpHalfCheckSound.PS.S.GD.G.H.P.I.RM.mreachable ge (mkConfig fr [] m fuel, s0) (c, s) ->
  step ge c <> Done (Unchecked w).
Proof.
  intros m_in m_out md globals f xs fr m fuel s0 c s w md' ge Hin Run Dec Hf Hcf H0 Hreach.
  exact (InterpHalfCheckSound.pizlonate_half_checks_no_unchecked m_in m_out md ge f xs fr m fuel s0 c s w
           Hin Run Dec eq_refl eq_refl Hf Hcf H0 Hreach).
Qed.

(** Running [example_half_output] from any ready [InterpRuntime] state
    never steps to an [[unchecked]] outcome. *)
Example example_half_no_unchecked : forall globals xs fr m fuel s0 c s w,
  let md := [IFunc example_half_output] in
  let ge := mkGenv md globals InterpRuntime.free in
  call_frame example_half_output xs = Some fr -> InterpRuntime.ready s0 m ->
  InterpHalfCheckSound.PS.S.GD.G.H.P.I.RM.mreachable ge (mkConfig fr [] m fuel, s0) (c, s) ->
  step ge c <> Done (Unchecked w).
Proof.
  intros globals xs fr m fuel s0 c s w md ge Hcf H0 Hreach.
  destruct example_half_checks as (Heq & _ & Hv_in & _).
  assert (Hmd : md = half_checks_module [IFunc example_half_input]).
  { unfold md, half_checks_module. simpl. rewrite Heq. reflexivity. }
  exact (InterpHalfCheckSound.valid_half_checks_no_unchecked [IFunc example_half_input] ge
           example_half_output xs fr m fuel s0 c s w Hv_in Hmd eq_refl
           (ltac:(rewrite <- Hmd; left; reflexivity)) Hcf H0 Hreach).
Qed.
