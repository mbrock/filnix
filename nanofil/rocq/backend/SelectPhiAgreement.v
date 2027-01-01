(** The emitter builds parallel moves from [[phi]] nodes, while the
    checker builds them from the homes of the incoming values. They
    encode a word that stays in its home differently. Both discard
    that move before scheduling, but keep a narrowing conversion. *)
From Stdlib Require Import List Bool.
From Nanofil Require Import Term Maps Syntax Walk.
From Backend Require Import Asm Plan Layout Emit Regs Located LocatedAllocation
  SelectPhiLiteral SelectMoveSchedule SelectMoveBindings SelectMoveAgreement.
From Backend Require SelectHomes.
Import ListNotations.

(** The emitter records whether the source is already narrow. It
    records this bit even for a constant, which cannot be a self-copy. *)
Definition raw (op : home * origin) := let '(h,o) := op in match o with
  | Source half g => mkPMove half half (loc h) (PsLoc (loc g))
  | SingleConstant n => mkPMove true true (loc h) (PsConst n)
  | Literal x => mkPMove (narrow x) (narrow x) (loc h) (PsConst (number x))
  | _ => move op end.

Lemma one op : real op = true -> clean [raw op] = clean [move op].
Proof.
  destruct op as [h [x|half g|g|g|n]]; try reflexivity.
  - destruct h,x; try discriminate; reflexivity.
  - destruct half; [|reflexivity]. destruct h,g; try discriminate;
      cbn [clean raw move pmove_is_nop pmv_src pmv_half pmv_dst pmv_src_w loc filter map
        SelectHomes.same_home pm_loc_eqb]; try reflexivity;
      match goal with |- context [negb (?t && _)] => destruct t eqn:E end; try reflexivity;
      cbn [map normal andb negb pm_loc_eqb pmv_dst pmv_src pmv_half pmv_src_w]; unfold normal; cbn; now rewrite E.
  - destruct h; try discriminate; reflexivity.
Qed.

Lemma clean_app xs ys : clean (xs ++ ys) = clean xs ++ clean ys.
Proof. unfold clean. now rewrite filter_app,map_app. Qed.

(** The checker removes duplicate requests. A repeated self-copy
    does not matter, but we must account for every retained write. *)
Lemma requests_agree ops : forallb real ops = true ->
  NoDup (filter (fun op => negb (pmove_is_nop (move op))) ops) ->
  clean (map raw ops) = clean (map move (nodup same_request ops)).
Proof.
  induction ops as [|op ops IH]; [reflexivity|]. cbn [forallb].
  intros All Unique. apply andb_true_iff in All as [Real Rest].
  change (map raw (op::ops)) with ([raw op] ++ map raw ops). rewrite clean_app,(one _ Real).
  cbn [nodup]. destruct (in_dec same_request op ops) as [InOps|NotIn].
  - cbn [filter] in Unique. destruct (negb (pmove_is_nop (move op))) eqn:Keep.
    + inversion Unique as [|? ? Fresh _]. exfalso. apply Fresh. now apply filter_In.
    + unfold clean at 1. cbn [filter]. rewrite Keep. exact (IH Rest Unique).
  - change (map move (op::nodup same_request ops)) with ([move op] ++ map move (nodup same_request ops)). rewrite clean_app.
    f_equal. apply IH; [exact Rest|]. cbn [filter] in Unique.
    destruct (negb _) in Unique; [now inversion Unique|exact Unique].
Qed.

Section Edge.
Context (f : func) (pl : plan) (rc : rctx) (p : name).
Let pm := allocated_placement f pl rc.

Lemma primary_loc n : physical_home (pm_home pm n) = true ->
  key_pm_loc rc (KTmp n) = Some (loc (pm_home pm n)).
Proof.
  cbn [pm allocated_placement pm_home]. unfold temp_home. destruct (has_home _ _ _); [|discriminate].
  destruct (key_pm_loc _ _) as [[]|]; discriminate || reflexivity.
Qed.

Lemma lower_loc n : physical_home (pm_lower pm n) = true ->
  key_pm_loc rc (KLower (KTmp n)) = Some (loc (pm_lower pm n)).
Proof.
  cbn [pm allocated_placement pm_lower]. unfold lower_home. destruct (has_home _ _ _); [|discriminate].
  cbn [key_pm_loc]. destruct (slot _ _); discriminate || reflexivity.
Qed.

(** A word input can come from a long temporary. The emitter consults
    its class table, while the checker looks up the source declaration. *)
Hypothesis Width : forall n k, typed pm n k = true -> temp_is_w rc n = class_eqb k W.

Lemma build ps acc : forallb (supports pm p) ps = true ->
  forallb real (flat_map (requests pm p) ps) = true ->
  build_phi_pmoves_acc rc p ps acc = Some (rev acc ++ map raw (flat_map (requests pm p) ps)).
Proof.
  revert acc. induction ps as [|[d k pairs] ps IH]; intros acc All Real.
  { cbn [build_phi_pmoves_acc flat_map map]. unfold rev'. now rewrite rev_append_rev. }
  cbn [forallb] in All. apply andb_true_iff in All as [Ok Rest].
  cbn [flat_map] in Real |- *. rewrite forallb_app in Real. apply andb_true_iff in Real as [Here More].
  pose proof (fun a => IH a Rest More) as Tail. clear IH.
  assert (Pair : pair_value p pairs = lookup p pairs).
  { clear. induction pairs as [|[l v] pairs IH]; [reflexivity|]. cbn [pair_value lookup]. now rewrite name_eqb_sym,IH. }
  cbn [build_phi_pmoves_acc]. rewrite Pair,map_app. unfold supports in Ok. unfold requests in Here |- *.
  apply andb_true_iff in Ok as [Kind Input]. apply andb_true_iff in Kind as [_ Kind].
  destruct (lookup p pairs) as [[n|i|]|] eqn:Read; try discriminate.
  - apply andb_true_iff in Input as [Data Lower]. apply andb_true_iff in Data as [Ty Source].
    pose proof (primary_loc _ Source) as Src.
    destruct (typed pm n k) eqn:T.
    + pose proof (Width _ _ T) as Wd.
      destruct k; try discriminate; cbn [primary forallb real fst] in Here;
        apply andb_true_iff in Here as [Dst Low]; apply andb_true_iff in Dst as [D _];
        rewrite (primary_loc d D); unfold val_pm_src; rewrite Src,Wd.
      all: try solve [rewrite Tail; cbn [rev]; rewrite <- app_assoc; reflexivity].
      apply andb_true_iff in Low as [B _]. apply andb_true_iff in B as [DstLow _].
      rewrite (lower_loc d DstLow). unfold lower_pm_src.
      pose proof (lower_loc n ltac:(destruct (pm_lower pm n); discriminate || reflexivity)) as L.
      cbn [key_pm_loc] in L. destruct (slot _ _) as [off|] eqn:S in L; [|discriminate].
      injection L as Eq. rewrite S. cbn [option_map]. rewrite Tail.
      cbn [rev]. rewrite <- !app_assoc. rewrite Eq. reflexivity.
    + destruct k; try discriminate. cbn [orb class_eqb andb] in Ty.
      cbn [forallb real fst] in Here. apply andb_true_iff in Here as [Dst _]. apply andb_true_iff in Dst as [D _].
      rewrite (primary_loc d D). unfold val_pm_src. rewrite Src,(Width _ L Ty).
      cbn [option_map]. rewrite Tail. cbn [rev]. rewrite <- app_assoc. reflexivity.
  - destruct k; try discriminate; cbn [forallb real fst] in Here;
      apply andb_true_iff in Here as [Dst Low]; apply andb_true_iff in Dst as [D _]; rewrite (primary_loc d D).
    all: cbn [val_pm_src lower_pm_src].
    all: try solve [rewrite Tail; cbn [rev]; rewrite <- app_assoc; reflexivity].
    apply andb_true_iff in Low as [B _]. apply andb_true_iff in B as [DstLow _].
    rewrite (lower_loc d DstLow). cbn [lower_pm_src]. rewrite Tail.
    cbn [rev]. rewrite <- !app_assoc. reflexivity.
Qed.

(** A successful table lookup fixes the assignments on this edge.
    The checker can deduplicate them provided no surviving write
    occurs twice. This compares the actual lines, including their order. *)
Theorem lines l tag ps : block_phis (rc_cx rc) l = Some ps ->
  forallb (supports pm p) ps = true -> forallb real (operations pm p ps) = true ->
  NoDup (filter (fun op => negb (pmove_is_nop (move op))) (flat_map (requests pm p) ps)) ->
  redge_moves rc p (To l) tag = compile_pmoves (map move (operations pm p ps)).
Proof.
  intros Table Supported Physical Unique.
  assert (Real : forallb real (flat_map (requests pm p) ps) = true).
  { apply forallb_forall. intros x X. apply forallb_forall with (x:=x) in Physical; [exact Physical|].
    unfold operations. now apply nodup_In. }
  unfold redge_moves. cbn [edge_label]. rewrite Table,(build ps [] Supported Real),app_nil_r.
  apply agreement. now apply requests_agree.
Qed.
End Edge.
