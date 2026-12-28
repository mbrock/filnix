(** A return can split a pointer into two words. A branch can absorb
    its comparison and the arithmetic that supplies the left operand.
    We recover the reads of the original jump in both cases. When
    a comparison disappears, its result must have a ghost home. *)

From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg Semantics Validate.
From Backend Require Import Asm Plan Abi Layout Regs Located LocatedGraph LocatedScan.
Import ListNotations.
Local Open Scope list_scope.

Lemma word_reads ws acc : words_uses_acc ws acc = rev acc ++ flat_map word_uses ws.
Proof.
  revert acc. induction ws as [|w ws IH]; intro acc.
  - cbn [words_uses_acc]. unfold rev'. now rewrite <- rev_alt, app_nil_r.
  - cbn [words_uses_acc flat_map]. rewrite IH, rev_append_rev, rev_app_distr, rev_involutive.
    now rewrite app_assoc.
Qed.

Lemma tuple_reads ks vs : length ks = length vs ->
  incl (value_temps vs) (flat_map word_uses
    (fast_args (map (fun kv => Arg (fst kv) (snd kv)) (combine ks vs)))).
Proof.
  revert vs. induction ks as [|k ks IH]; intros [|v vs] E; try discriminate; [apply incl_refl|].
  injection E as E. specialize (IH _ E). unfold fast_args in *.
  cbn [map combine fst snd flat_map]. rewrite flat_map_app. apply incl_app.
  - apply incl_appl. destruct k; cbn [flat_map word_uses]; unfold value_temps; cbn [flat_map];
      rewrite ?app_nil_r; unfold incl; intros n I; repeat rewrite in_app_iff; tauto.
  - now apply incl_appr.
Qed.

Lemma lowered_jump r ret j : pjump_targets (lower_jump r ret j) = jump_targets j /\
  incl (jump_uses j) (pjump_uses (lower_jump r ret j)).
Proof.
  destruct j; try solve [split; [reflexivity|apply incl_refl]].
  all: destruct r, ret; try solve [split; [reflexivity|apply incl_refl]].
  all: cbn [lower_jump]; try solve [destruct (existsb _ _); split; [reflexivity|apply incl_refl|reflexivity|apply incl_refl]].
  destruct (_ && _) eqn:Guard; [|split; [reflexivity|apply incl_refl]].
  apply andb_true_iff in Guard as [Sizes _]. apply Z.eqb_eq in Sizes.
  rewrite !Zlength_correct in Sizes. split; [reflexivity|].
  cbn [pjump_uses jump_uses]. rewrite word_reads. apply tuple_reads. lia.
Qed.

Definition at_jump (ns : list name) (exit : list nat) : frontier := fun n t => In n ns \/ In t exit.

(** A scan can end in a larger set than the original jump demands.
    We use the surplus to put back the instructions that the branch
    absorbed, without changing the checks in the prefix. *)
Lemma append_scan pm tm rm bs ins outs xs ys before mid last :
  scan pm tm rm bs ins outs xs before mid ->
  scan pm tm rm bs ins outs ys mid last ->
  scan pm tm rm bs ins outs (xs ++ ys) before last.
Proof.
  revert before. induction xs as [|x xs IH]; intros before Prefix Tail.
  - destruct ys as [|y ys].
    + intros n t N Need. exact (Prefix _ _ N (Tail _ _ N Need)).
    + destruct Tail as (next & [Carry Save Pair] & Rest). exists next. split; [|exact Rest].
      constructor; [|exact Save|exact Pair]. intros n t N Need. exact (Prefix _ _ N (Carry _ _ N Need)).
  - destruct Prefix as (next & Step & Rest). exists next. split; [exact Step|exact (IH _ Rest Tail)].
Qed.

Inductive branch_form : list einst -> pjump -> list einst -> ejump -> Prop :=
| unchanged es j : branch_form es j es (EJumpPlain j)
| compare_only es i d c k x y a b :
    branch_form (EPlain i (PInst (FPlain (Let d W (Cmp c k) [x;y]))) :: es)
      (PJump (JBranch (Tmp d) a b)) es (EJumpCmp c k x y a b)
| compare_pair es i j d c k x h o args y a b : simple_int_op o h = true ->
    branch_form (EPlain i (PInst (FPlain (Let d W (Cmp c k) [Tmp x;y]))) ::
      EPlain j (PInst (FPlain (Let x h o args))) :: es)
      (PJump (JBranch (Tmp d) a b)) es (EJumpLetCmp x h o args c k y a b).

Lemma branch_choice reads pb :
  branch_form (build_einsts_rev reads 0 (pb_insts pb) []) (pb_jump pb)
    (rev (eb_insts (build_eblock reads pb))) (eb_jump (build_eblock reads pb)).
Proof.
  unfold build_eblock. generalize (build_einsts_rev reads 0 (pb_insts pb) []).
  generalize (pb_jump pb). intros jump back.
  repeat match goal with
  | |- branch_form _ _ (rev (eb_insts (if ?x && ?y then _ else _))) _ => destruct (x && y) eqn:?
  | |- branch_form _ _ (rev (eb_insts (match ?v with _ => _ end))) _ => destruct v
  end; cbn [eb_insts eb_jump]; unfold rev'; rewrite <- rev_alt, rev_involutive;
    try apply unchanged.
  all: repeat match goal with
  | H : _ && _ = true |- _ => apply andb_true_iff in H as [? ?]
  | H : name_eqb _ _ = true |- _ => apply term_eqb_eq in H; subst
  end; first [apply compare_only | apply compare_pair; assumption].
Qed.

(** The difference between the two lists consists exactly of the
    results absorbed by the jump. We keep their names so that the
    caller can check them against the placement of the whole function. *)
Definition unplaced pm ns := forall n r, pm_home pm n = HReg r -> ~ In n ns.

Section Branch.
Context (pm : placement) (tm : nmap nat) (rm : ZMap.t hreg) (bs : list rblock)
  (ins outs : ZMap.t (list nat)) (exit : list nat).

Lemma hidden_result i d k o args ns :
  pinst_call (PInst (FPlain (Let d k o args))) = RCallNone -> unplaced pm [d] ->
  (forall n t, placed_number pm tm n t -> In n (value_temps args) -> In n ns) ->
  crosses pm tm rm bs ins outs (selected_event (EPlain i (PInst (FPlain (Let d k o args)))))
    (at_jump ns exit) (at_jump ns exit).
Proof.
  intros Silent Gone Read. constructor.
  - intros n t N [I|[Next _]]; [left; exact (Read _ _ N I)|exact Next].
  - intros n t N [[Call _]|[Call _]]; cbn [selected_event helper einst_call] in Call; congruence.
  - intros n t x u N [_ [r R]] _ _ D. exact (False_rect _ (Gone _ _ R D)).
Qed.

Lemma branch_scan full j rest ej : branch_form full j rest ej ->
  ejump_targets ej = pjump_targets j /\ exists gone,
    flat_map einst_defs (rev full) = flat_map einst_defs (rev rest) ++ gone /\
    (unplaced pm gone -> forall before,
      scan pm tm rm bs ins outs (map selected_event (rev rest)) before (at_jump (ejump_uses ej) exit) ->
      scan pm tm rm bs ins outs (map selected_event (rev full)) before (at_jump (pjump_uses j) exit)).
Proof.
  intro Shape. destruct Shape; split; try reflexivity.
  - exists []. rewrite app_nil_r. split; [reflexivity|auto].
  - exists [d]. cbn [rev]. rewrite flat_map_app, map_app. split; [reflexivity|].
    intros Gone before Run. eapply append_scan; [exact Run|].
    exists (at_jump (value_temps [x;y]) exit). split.
    + apply hidden_result; [reflexivity|exact Gone|auto].
    + intros n t [_ [r R]] [Read|Out]; [exfalso; exact (Gone _ _ R Read)|now right].
  - exists [x;d]. cbn [rev]. rewrite <- app_assoc, flat_map_app, map_app. split; [reflexivity|].
    intros Gone before Run. eapply append_scan; [exact Run|].
    set (ns := value_temps args ++ value_temps [y]).
    exists (at_jump ns exit). split.
    + apply hidden_result.
      * destruct o; try reflexivity. destruct h; discriminate.
      * intros n r R [E|[]]. apply (Gone _ _ R). now left.
      * intros n t N I. apply in_or_app. now left.
    + exists (at_jump ns exit). split.
      * apply hidden_result; [reflexivity| |].
        -- intros n r R I. apply (Gone _ _ R). now right.
        -- intros n t [_ [r R]] [E|I].
           ++ exfalso. apply (Gone _ _ R). now left.
           ++ apply in_or_app. now right.
      * intros n t [_ [r R]] [Read|Out]; [exfalso; apply (Gone _ _ R); now right|now right].
Qed.
End Branch.
