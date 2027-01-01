(** The checker names each argument once. The emitter instead handles
    one word at a time, with two words for a pointer. We match each
    name to the exact locations that supplied its words. *)
From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Semantics Validate Dominance.
From Backend Require Import Plan Fuse Abi Layout Regs Amd64Survives Amd64StaticUsesLines
  Amd64AllocatedState Located LocatedAllocation SelectRep SelectHomes SelectSlotInputs SelectParameterHomes.
From Backend Require LocatedCuts Amd64AllocatedClasses Amd64AllocatedDestination.
Import ListNotations.

Definition part k a := Wf k (SrcSlot a).
Definition key_of w := match w with Wf _ (SrcSlot a) => a | _ => KThread end.
Definition ordinary k := k = W \/ k = L \/ k = Single \/ k = Double.

Lemma kind sy f pl k n : lower_function sy f = Some pl -> In (k,n) (body_params f) ->
  k = P \/ ordinary k.
Proof.
  unfold lower_function,signature,word_codes. destruct (fused_blocks _ _); [|discriminate].
  destruct (ret_kinds _); [|discriminate]. destruct (all_some _ _); [|discriminate].
  destruct (all_some _ _) as [ds|] eqn:D; [|discriminate]. intros _ I.
  assert (In (k,n) (fn_params f) \/ k = P) as [A|A].
  { unfold body_params in I. destruct (variadic_func f) in I; [apply in_app_iff in I as [I|[E|[]]]; [|injection E as <- <-; auto]|]; auto. }
  2: now left. clear I. rename A into I.
  clear -D I. revert ds D. induction (fn_params f) as [|[j m] ps IH]; [contradiction|].
  intros ds D. cbn [map fst all_some] in D. destruct (class_digit j) eqn:J; [|discriminate].
  destruct I as [E|I].
  - injection E as <- <-. destruct j; unfold ordinary; try discriminate; auto.
  - destruct (all_some _ _) eqn:E; [eapply IH; eauto|discriminate].
Qed.

Definition parts n k a xs := match a with
  | Pointer addr lo => k = P /\ In (part L (KTmp n),addr) xs /\ In (lower n,lo) xs
  | Integer j l => k = j /\ k <> P /\ In (part k (KTmp n),l) xs end.

Local Lemma paired ps ls acc n k : NoDup (map snd ps) -> In (k,n) ps ->
  length (fast_params ps) = length ls -> exists a, lookup n (sources ps ls acc) = Some a /\
    parts n k a (combine (fast_params ps) ls).
Proof.
  revert ls acc. induction ps as [|[j m] ps IH]; intros ls acc D I Len; [contradiction|].
  inversion D as [|? ? Fresh Rest]; subst.
  destruct j; destruct ls as [|l ls]; cbn [fast_params flat_map app fst snd length] in Len; try discriminate.
  all: try match type of Len with S (S _) = _ => destruct ls as [|b ls]; [discriminate|] end.
  all: cbn [sources fast_params flat_map fst snd app combine]; destruct I as [E|I].
  all: try (injection E as <- <-; rewrite SelectSlotInputs.stays,lookup_put_name,term_eqb_refl by exact Fresh;
    eexists; split; [reflexivity|cbn [parts In]; intuition discriminate]).
  all: match goal with |- context [sources _ ?tail ?acc'] =>
    destruct (IH tail acc' Rest I ltac:(now injection Len)) as (a & At & Good);
    exists a; split; [exact At|destruct a; cbn [parts In] in *; tauto] end.
Qed.

Section Function.
Context (md : Syntax.module) (f : func) (pl : plan) (rc : rctx).
Hypothesis V : valid md = Some true.
Hypothesis M : In (IFunc f) md.
Hypothesis Lw : lower_function (module_symbols md) f = Some pl.
Hypothesis C : allocated_context (module_symbols md) f pl = Some rc.

Lemma named k n : In (k,n) (fn_params (private_body f)) -> In (n,k) (function_temps f).
Proof. intro I. apply in_or_app. left. apply in_map_iff. exists (k,n). auto. Qed.

Lemma binding n a : lookup n (args_of (private_body f)) = Some a ->
  exists k, In (k,n) (fn_params (private_body f)) /\ parts n k a (packet (private_body f)).
Proof.
  intro A. destruct (existsb (name_eqb n) (map snd (fn_params (private_body f)))) eqn:Has.
  - apply existsb_exists in Has as (m & I & E). apply term_eqb_eq in E. subst m.
    apply in_map_iff in I as ([k m] & E & I). cbn in E. subst m. exists k. split; [exact I|].
    pose proof (valid_function_temps _ _ V M) as D. unfold function_temps in D.
    rewrite map_app,map_map in D. apply NoDup_app_remove_r in D.
    pose proof (proj1 (proj2 (layout (private_body f)))) as Len. apply Forall2_length in Len. rewrite length_map in Len.
    destruct (paired _ _ [] _ _ D I Len) as (b & B & Good). change (lookup n (args_of (private_body f)) = Some b) in B. rewrite A in B. injection B as <-. exact Good.
  - unfold args_of in A. rewrite SelectSlotInputs.stays in A; [discriminate|].
    intro I. apply Bool.diff_true_false. rewrite <- Has. symmetry. apply existsb_exists.
    exists n. split; [exact I|apply term_eqb_refl].
Qed.

Lemma width n k : In (n,k) (function_temps f) -> temp_is_w rc n = class_eqb k W.
Proof.
  intro D. pose proof (Amd64AllocatedClasses.numbered_definition f n k D) as Number.
  pose proof (function_numbered f) as Numbered. unfold allocated_context in C.
  destruct (number_func_blocks _ _) as [[[tm cm] ns] count].
  destruct Number as (i & t & _ & At & Class & Def).
  pose proof (LocatedCuts.unique_class _ _ _ _ (valid_function_temps _ _ V M) D Def) as Eq. subst t.
  destruct (function_registers _ _ _ _ _) as [rm|]; [|discriminate].
  injection C as Eq. unfold temp_is_w. rewrite <- Eq. cbn [rc_class].
  rewrite (Amd64AllocatedDestination.chosen_class _ _ _ _ _ _ _ (proj1 (proj2 Numbered)) At Class).
  now destruct k.
Qed.

Lemma shape w l : In (w,l) (packet (private_body f)) -> exists k a, w = part k a /\ ordinary k /\ belongs f a /\
  (forall n, a = KTmp n -> temp_is_w rc n = class_eqb k W).
Proof.
  intro I. apply in_combine_l in I. apply in_flat_map in I as ([j m] & J & At).
  pose proof (width _ _ (named _ _ J)) as Size.
  assert (B : belongs f (KTmp m)) by (constructor; apply in_map_iff; exists (j,m); auto).
  destruct (kind _ _ _ _ _ Lw J) as [->|[->|[->|[->| ->]]]];
    cbn [fst snd In] in At; repeat destruct At as [<-|At]; try contradiction.
  all: do 2 eexists; split; [reflexivity|].
  all: split; [unfold ordinary; auto|].
  all: split; [assumption || now constructor|intros n E; try discriminate; injection E as <-; exact Size].
Qed.
End Function.
