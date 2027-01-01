(** Several [[phi]] nodes on one edge can exchange the contents of
    two stack slots. We show that the scheduler uses only the homes
    of the original moves and two scratch registers. This proves that
    the output passes the move check without scanning the listing. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Semantics.
From Backend Require Import Asm Layout Emit Regs RegsProof Amd64Word Amd64Asm Amd64ByteFamily
  Located SelectMoves SelectGoto SelectMemoryALU SelectPhi SelectPhiBindings
  SelectMoveLine SelectMoveSchedule SelectMoveBindings.
From Backend Require SelectHomes SelectForwardTrace.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section Moves.
Variable pm : placement.

(** The scheduler can read RCX after it saves a value to break a cycle.
    It never assigns a result there. A global would require an address
    calculation, which the move checker does not recognize. *)
Definition destination d := match d with
  | PmReg r => present pm (HReg r) = true
  | PmSlot off => present pm (HSlot off) = true
  | PmCycleTmp => False end.
Definition source s := match s with
  | PsLoc (PmSlot off) => present pm (HSlot off) = true
  | PsGlobal _ => False
  | _ => True end.
Definition allowed m := destination (pmv_dst m) /\ source (pmv_src m).

(** Parsing the instruction recovers the same registers and negates
    the displacement a second time to recover the slot offset. *)
Lemma recognized t : checked pm (instruction t) = check pm t.
Proof.
  assert (Read : parse (instruction t) = Some t).
  { destruct t as [[] r q|[] d q|[] [] n q|r d|n d];
      cbn [instruction parse ins reg Layout.mem imm class_suffix];
      change (String.eqb "l" "l") with true;
      change (String.eqb "q" "l") with false;
      rewrite ?parse_spelling,?Z.opp_involutive; reflexivity. }
  unfold checked. rewrite Read. destruct (same_lines _ _); congruence.
Qed.

(** A narrow immediate uses its low word. For a wide immediate the
    emitter chooses a signed word or a full register load. *)
Lemma constant h n q : writable pm q = true ->
  forallb (checked pm) (load_const_reg n h (spelling false q) (spelling true q)) = true.
Proof.
  intro Q. assert (Word : forall x, 0 <= x < two32 ->
    forallb (checked pm) [instruction (SetInt true false x q)] = true).
  { intros x Bound. cbn [forallb]. rewrite recognized. cbn [check negb andb]. rewrite Q,!andb_true_r.
    change ((-two31 <=? x) && (x <? two32) = true).
    rewrite andb_true_iff,Z.leb_le,Z.ltb_lt. unfold two31. lia. }
  unfold load_const_reg. destruct h.
  - apply (Word (n mod two32)). apply Z.mod_pos_bound. reflexivity.
  - fold (signed_literal n). pose proof (signed_literal_range n) as Range.
    set (x := signed_literal n) in *. clearbody x.
    destruct ((0 <=? x) && (x <? two31)) eqn:Small.
    + apply (Word x). rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in Small. unfold two31,two32 in *. lia.
    + destruct ((-two31 <=? x) && (x <? 0)) eqn:Signed.
      * change (forallb (checked pm) [instruction (SetInt false false x q)] = true).
        cbn [forallb]. rewrite recognized. cbn [check negb andb]. rewrite Q,!andb_true_r.
        change ((-two31 <=? x) && (x <? two31) = true).
        rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in Signed |- *. unfold two31 in *. lia.
      * change (forallb (checked pm) [instruction (SetInt false true x q)] = true).
        cbn [forallb]. rewrite recognized. cbn [check negb andb]. rewrite Q,!andb_true_r.
        change ((-two63 <=? x) && (x <? two64) = true).
        rewrite andb_true_iff,Z.leb_le,Z.ltb_lt. unfold two63,two64 in *. lia.
Qed.

(** The processor cannot copy directly between stack slots. It also
    needs a register to clear the high bits of a narrow value before
    storing the whole word. Both sequences use RAX. *)
Lemma emitted m : allowed m -> forallb (checked pm) (emit_one_pmove m) = true.
Proof.
  destruct m as [h w [q|d|] [[r|e|]|n|g]]; intros [D S];
    cbn [pmv_dst pmv_src destination source] in D,S; try contradiction.
  - change (forallb (checked pm) [instruction (Copy h (PrHReg r) (PrHReg q))] = true).
    cbn [forallb]. rewrite recognized,andb_true_r. exact D.
  - change (forallb (checked pm) [instruction (Load h e (PrHReg q))] = true).
    cbn [forallb]. rewrite recognized. cbn [check writable]. now rewrite D,S.
  - change (forallb (checked pm) [instruction (Copy h PrRcx (PrHReg q))] = true).
    cbn [forallb]. rewrite recognized,andb_true_r. exact D.
  - exact (constant h n (PrHReg q) D).
  - destruct h.
    + change (forallb (checked pm) [instruction (Copy true (PrHReg r) PrRax);instruction (Save PrRax d)] = true).
      cbn [forallb]. rewrite !recognized. cbn [check writable andb]. now rewrite D.
    + change (forallb (checked pm) [instruction (Save (PrHReg r) d)] = true).
      cbn [forallb]. rewrite recognized,andb_true_r. exact D.
  - change (forallb (checked pm) [instruction (Load h e PrRax);instruction (Save PrRax d)] = true).
    cbn [forallb]. rewrite !recognized. cbn [check writable]. now rewrite D,S.
  - destruct h.
    + change (forallb (checked pm) [instruction (Copy true PrRcx PrRax);instruction (Save PrRax d)] = true).
      cbn [forallb]. rewrite !recognized. cbn [check writable andb]. now rewrite D.
    + change (forallb (checked pm) [instruction (Save PrRcx d)] = true).
      cbn [forallb]. rewrite recognized,andb_true_r. exact D.
  - assert (Via : forallb (checked pm) (load_const_reg n h "rax" "eax" ++ [instruction (Save PrRax d)]) = true).
    { rewrite forallb_app,andb_true_iff. split; [exact (constant h n PrRax eq_refl)|].
      cbn [forallb]. rewrite recognized,andb_true_r. exact D. }
    destruct h; [exact Via|]. cbn [emit_one_pmove pmv_dst pmv_src pmv_half negb].
    pose proof (store_fits n) as Fit. unfold choose_store in Fit.
    destruct (integer_immediate false n) as [i|]; [|exact Via].
    change (forallb (checked pm) [instruction (SetSlot i d)] = true).
    cbn [forallb]. rewrite recognized. cbn [check]. cbn [fits_store] in Fit. now rewrite Fit,D.
Qed.

(** When a cycle blocks every move, the scheduler saves the first
    destination in RCX. It can read that destination because the
    allocator assigned it to a temporary. *)
Lemma saved d : destination d -> forallb (checked pm) (emit_save_cycle_tmp d) = true.
Proof.
  destruct d as [r|e|]; intro D; [| |reflexivity].
  - change (forallb (checked pm) [instruction (Copy false (PrHReg r) PrRcx)] = true).
    cbn [forallb]. now rewrite recognized.
  - change (forallb (checked pm) [instruction (Load false e PrRcx)] = true).
    cbn [forallb]. rewrite recognized. cbn [check writable]. now rewrite !andb_true_r.
Qed.

(** Each step extends the reversed output. Removing a ready move
    introduces no new homes. Breaking a cycle can add just one
    source, RCX, which [source] already permits. *)
Lemma steps fuel ms acc :
  (forall m, In m ms -> allowed m) -> forallb (checked pm) (rev acc) = true ->
  first_todo (compile_pmoves_fuel fuel ms acc) = None ->
  forallb (checked pm) (compile_pmoves_fuel fuel ms acc) = true.
Proof.
  revert ms acc. induction fuel as [|fuel IH]; intros [|m ms] acc All Acc Done;
    cbn [compile_pmoves_fuel] in Done |- *; try (unfold rev'; now rewrite <- rev_alt).
  - rewrite rev_append_rev in Done. exfalso. generalize Done. clear.
    induction (rev acc) as [|ln tail IH]; [discriminate|]. cbn [app first_todo].
    destruct (is_todo ln); [|exact IH]. repeat match goal with
      | |- context [match ?x with _ => _ end] => destruct x end; discriminate.
  - destruct (pick_ready_pmove (m :: ms) []) as [[x rest]|] eqn:Ready.
    + destruct (pick_ready_pmove_some _ _ _ _ Ready) as (_ & Found & Members & _).
      apply IH; [| |exact Done].
      * intros y I. apply All. apply (proj2 (Members y)). now right.
      * rewrite rev_append_rev,rev_app_distr,rev_involutive,forallb_app,Acc.
        now apply emitted,All.
    + apply IH; [| |exact Done].
      * intros y I. rewrite subst_pmove_src_eq in I. cbn [rev app] in I.
        apply filter_In in I as [I _]. apply in_map_iff in I as (x & <- & Member).
        destruct (All x Member) as [D S]. split; [exact D|]. cbn [subst_pmove_one pmv_src].
        destruct (pmv_src x) as [l| |]; try exact S. destruct (pm_loc_eqb l _); [exact I|exact S].
      * rewrite rev_append_rev,rev_app_distr,rev_involutive,forallb_app,Acc.
        apply saved. exact (proj1 (All m (or_introl eq_refl))).
Qed.

(** The scheduler's fuel bound depends only on the moves. We apply
    its termination proof to a machine full of zeros, where every
    source marked as a word already fits in 32 bits. *)
Theorem compiled ms : NoDup (map pmv_dst ms) -> loc_read_in_pmoves PmCycleTmp ms = false ->
  (forall m, In m ms -> allowed m) -> forallb (checked pm) (compile_pmoves ms) = true.
Proof.
  intros Dist Free All. unfold compile_pmoves. apply steps.
  - intros m Member. rewrite drop_nop_pmoves_acc_eq in Member. cbn [rev app] in Member.
    apply All. now apply filter_In in Member as [Member _].
  - reflexivity.
  - apply (compile_pmoves_no_todo (mkPmMach (fun _ => 0) 0 0 (fun _ => 0)) ms).
    split; [intros [r|d|]; (split; [apply Z.le_refl|reflexivity])|].
    split; [exact Dist|]. split; [exact Free|]. apply Forall_forall. intros m Member.
    destruct (All m Member) as [D S]. unfold pmove_wf. split.
    + intro E. rewrite E in D. exact D.
    + destruct (pmv_src m) as [[r|d|]|n|g]; try (intros _; reflexivity); [exact I|contradiction].
Qed.

(** A pointer occupies two homes. The placement lists the name only
    once, so a move of its [[lower]] uses the pointer class to show
    that the second home also belongs to the frame. *)
Lemma assigned n k h : typed pm n k = true -> occupies pm n k h ->
  physical_home h = true -> destination (loc h).
Proof.
  intros T Own Real. apply member_class in T.
  destruct h as [r|e|]; [| |discriminate].
  all: cbn [loc destination present]; apply existsb_exists; exists (n,k); split; [exact T|];
    cbn [fst snd]; apply orb_true_iff; destruct Own as [E|[-> E]];
    [left|right]; rewrite E,SelectForwardTrace.same_home_refl; reflexivity.
Qed.

(** The input can have the result's class or supply the low word of
    a long integer. Either declaration identifies the source slot. *)
Lemma requested p ph op : supports pm p ph = true -> In op (requests pm p ph) ->
  real op = true -> allowed (move op).
Proof.
  assert (Read : forall h, destination (loc h) -> source (PsLoc (loc h))).
  { intros [r|e|] D; [exact I|exact D|exact I]. }
  destruct ph as [d k pairs]. unfold supports,requests. intros Ok Member.
  rewrite !andb_true_iff in Ok. destruct Ok as [[D _] Src].
  destruct (lookup p pairs) as [[n|z|]|]; try contradiction.
  - rewrite !andb_true_iff in Src. destruct Src as [[T Physical] _].
    destruct Member as [<-|M].
    + pose proof (assigned d k _ D (or_introl eq_refl)) as Dest.
      assert (Input : source (PsLoc (loc (pm_home pm n)))).
      { apply Read. apply orb_true_iff in T as [Same|Wide].
        - exact (assigned n k _ Same (or_introl eq_refl) Physical).
        - apply andb_true_iff in Wide as [_ Long]. exact (assigned n L _ Long (or_introl eq_refl) Physical). }
      intro Real. apply andb_true_iff in Real as [H _]. specialize (Dest H).
      destruct (typed pm n k); [destruct k|]; (split; [exact Dest|exact Input]).
    + destruct k; try contradiction. destruct M as [<-|[]].
      cbn [class_eqb andb] in T. rewrite orb_false_r in T.
      intro Real. apply andb_true_iff in Real as [H G]. split.
      * exact (assigned d P _ D (or_intror (conj eq_refl eq_refl)) H).
      * apply Read. exact (assigned n P _ T (or_intror (conj eq_refl eq_refl)) G).
  - destruct Member as [<-|M].
    + intro Real. apply andb_true_iff in Real as [H _].
      pose proof (assigned d k _ D (or_introl eq_refl) H) as Dest.
      destruct k; (split; [exact Dest|exact I]).
    + destruct k; try contradiction. destruct M as [<-|[]].
      intro Real. apply andb_true_iff in Real as [H _]. split; [|exact I].
      exact (assigned d P _ D (or_intror (conj eq_refl eq_refl)) H).
Qed.

(** The allocator rules out both repeated destinations and ghost
    destinations. Those facts suffice for the separation check. *)
Lemma separated ops : forallb real ops = true -> NoDup (map fst ops) -> separate (map fst ops) = true.
Proof.
  induction ops as [|[h o] tail IH]; [reflexivity|]. intros Real Dist.
  apply andb_true_iff in Real as [R Rest]. apply andb_true_iff in R as [H _].
  inversion Dist as [|? ? Fresh Unique]; subst.
  assert (Absent : existsb (SelectHomes.same_home h) (map fst tail) = false).
  { destruct (existsb _ _) eqn:E; [|reflexivity]. apply existsb_exists in E as (g & M & Eq).
    apply SelectHomes.same_home_eq in Eq. subst g. contradiction. }
  destruct h; try discriminate; cbn [map fst separate]; now rewrite Absent,(IH Rest Unique).
Qed.

(** Distinct destinations before deduplication let us use the same
    requests as the emitter. The proof needs no test on its output. *)
Theorem schedule p ps : forallb (supports pm p) ps = true ->
  forallb real (operations pm p ps) = true -> NoDup (map fst (flat_map (requests pm p) ps)) ->
  SelectMoveSchedule.schedule pm (operations pm p ps) (compile_pmoves (map move (operations pm p ps))) = true.
Proof.
  intros All Real Dist. assert (Unique : NoDup (map fst (operations pm p ps))).
  { unfold operations. rewrite nodup_fixed_point; [exact Dist|now apply (NoDup_map_inv fst)]. }
  unfold SelectMoveSchedule.schedule. rewrite Real,(separated _ Real Unique).
  destruct (same_lines _ _) as [_|Bad]; [|contradiction]. cbn [andb]. rewrite andb_true_r.
  pose (u := Amd64Machine.mkMachineState (fun _ => 0) (fun _ => false) (fun _ => 0)
    (fun _ => false) [] (fun _ => 0)).
  destruct (well_formed _ u Real Unique) as (_ & D & Free & _). apply compiled; [exact D|exact Free|].
  intros m Member. apply in_map_iff in Member as (op & <- & M).
  pose proof (proj1 (forallb_forall _ _) Real _ M) as R. apply request_in in M as (ph & InP & InR).
  exact (requested p ph op (proj1 (forallb_forall _ _) All _ InP) InR R).
Qed.
End Moves.
