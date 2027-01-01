(** The private prologue consumes two stack positions before it clears
    the roots. The remaining moves must preserve those words. Each
    parameter has its own destination, even when it shares a slot with
    a temporary that the function defines later. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Semantics Validate Dominance.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Machine Amd64Asm Amd64EmitFrame
  Amd64StaticUsesLines Amd64Survives Located LocatedAllocation SelectRep SelectInstall SelectHomes SelectImageBank
  SelectSlotInputs SelectSlotMoves SelectSlotGroup SelectParamWords SelectParamOwner SelectParamMove.
From Backend Require SelectParameterHomes SelectPollLayout.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition original k l := match k with Single | Double => float_source l | _ => from_location l end.
Definition result k x := match k with Single => Low x | _ => x end.
Definition landed k l y := exists x, original k l = Some x /\ view k y = result k x.
Definition keys (xs : list (Plan.word * location)) := map (fun p => key_of (fst p)) xs.

Local Lemma separate ps : NoDup (map snd ps) -> NoDup (map key_of (fast_params ps)).
Proof.
  induction ps as [|[j m] ps IH]; [constructor|]. intro D. inversion D as [|? ? Fresh Rest]; subst.
  assert (N : forall a, a = KTmp m \/ a = KLower (KTmp m) -> ~ In a (map key_of (fast_params ps))).
  { intros a E I. apply in_map_iff in I as (w & <- & I). apply in_flat_map in I as ([k n] & J & W).
    apply Fresh. apply in_map_iff. exists (k,n). split; [|exact J].
    destruct k; cbn [fst snd In] in W; repeat destruct W as [<-|W]; try contradiction;
      cbn [key_of] in E; cbn [snd]; intuition congruence. }
  destruct j; cbn [fast_params flat_map app map fst snd key_of]; constructor; try (apply N; auto); try now apply IH.
  - intros [E|I]; [discriminate|exact (N _ (or_introl eq_refl) I)].
  - constructor; [apply N; auto|now apply IH].
Qed.

Section Function.
Context (md : Syntax.module) (f : func) (pl : plan) (rc : rctx) (names : list string).
Hypothesis V : valid md = Some true.
Hypothesis M : In (IFunc f) md.
Hypothesis Lw : lower_function (module_symbols md) f = Some pl.
Hypothesis C : allocated_context (module_symbols md) f pl = Some rc.

(** The private entry narrows a Single in the register that holds it.
    Neither RSI nor RAX can be a parameter home, so this extra write
    preserves every other home, even when the destination is a slot. *)
Local Lemma private_move a im out s r k :
  (s = "si" /\ r = RSI \/ s = "a" /\ r = RAX) ->
  (forall n, a = KTmp n -> temp_is_w rc n = class_eqb k W) ->
  source_reg im r = expected r ->
  compute rc (private_body f) names im (rprivate_incoming rc s (part k a)) = Some out ->
  effect im out (dest rc a) k (result k (expected r)).
Proof.
  intros Lane Width E Run.
  assert (S : spelling (reg64 s) r) by (destruct Lane as [[-> ->]|[-> ->]]; now split).
  destruct k; try exact (receive rc (private_body f) names a im out (reg64 s) r _ (expected r) S Width ltac:(now rewrite E) Run).
  destruct Lane as [[-> ->]|[-> ->]];
    match type of S with spelling ?src ?q =>
      change (compute rc (private_body f) names (put_reg im q (Low (source_reg im q)))
        (rstore_key rc src a) = Some out) in Run;
      destruct (receive rc (private_body f) names a (put_reg im q (Low (source_reg im q))) out src q Single (Low (expected q)) S Width
        ltac:(change (Low (source_reg im q) = Low (expected q)); now rewrite E) Run) as [At Keep];
      split; [exact At|]; intros [h| |] N; rewrite Keep by exact N; try reflexivity; destruct h; reflexivity end.
Qed.

Local Lemma move mode k a l xs im out : In (part k a,l) (packet (private_body f)) -> ordinary k ->
  (forall n, a = KTmp n -> temp_is_w rc n = class_eqb k W) ->
  live mode ((part k a,l)::xs) (registers im) -> active mode (part k a) l = true ->
  compute rc (private_body f) names im (one rc mode (part k a) l) = Some out ->
  landed k l (physical out (dest rc a)) /\
  forall g, g <> dest rc a -> physical out g = physical im g.
Proof.
  intros I K Width Live. pose proof (lane _ _ _ I) as Kind. unfold active,one.
  destruct l as [s|x|i].
  - destruct Kind as [T [q Q]]. destruct mode as [[|]|]; try discriminate; intros _ Run.
    all: assert (E : spelling (reg64 s) q /\ source_reg im q = Original q /\ from_location (LocReg s) = Some (Original q)) by
      (destruct Q as [B|[B|[B|[B|[]]]]]; injection B as <- <-; unfold source_reg;
        rewrite Live by (left; unfold public; auto); repeat split; reflexivity).
    all: destruct E as (S & R & From); destruct (receive _ _ _ _ _ _ _ _ k (Original q) S Width ltac:(now rewrite R) Run) as [At Keep].
    all: split; [exists (Original q); destruct k; try discriminate; now split|exact Keep].
  - destruct Kind as [T X]. destruct mode as [[|]|]; try discriminate; intros _ Run.
    all: destruct (xmm_move _ _ _ _ _ _ _ _ T X Width Run) as (r & R & At & Keep).
    all: split; [exists (Lane r); destruct k; try discriminate|exact Keep].
    all: split; [cbn [original float_source]; now rewrite R|exact At].
  - destruct (private_reg _ _) as [s|] eqn:R,mode as [[|]|]; try discriminate; intros _ Run.
    { cbn [private_reg part word_class] in R. destruct (class_half k) eqn:H; [|discriminate].
      destruct (Z.eqb_spec i 0) as [->|N]; [|destruct (Z.eqb_spec i 1) as [->|N']; [|discriminate]]; injection R as <-.
      all: match type of Run with context [rprivate_incoming _ ?str _] =>
        let r := eval compute in (if String.eqb str "si" then RSI else RAX) in
        assert (E : source_reg im r = expected r) by (apply (Live r); right; split; [reflexivity|exists (part k a); split; [cbn [part word_class]; congruence|cbn [In]; auto]]);
        destruct (private_move a im out str r k ltac:(first [left; now split|right; now split]) Width E Run) as [At Keep];
        split; [exists (expected r); destruct k; now split|exact Keep] end. }
    all: destruct (stack_move _ _ _ _ _ _ _ _ K Width Run) as [At Keep].
    all: split; [exists (OldSlot (-(16+8*i))); destruct k; now split|exact Keep].
Qed.

Definition written mode xs a := exists k l, In (part k a,l) xs /\ active mode (part k a) l = true.

Lemma unique : NoDup (keys (packet (private_body f))) /\ NoDup (map snd (packet (private_body f))).
Proof.
  { pose proof (valid_function_temps _ _ V M) as Names. unfold function_temps in Names.
    rewrite map_app,map_map in Names. apply NoDup_app_remove_r in Names.
    pose proof (separate _ Names) as U. pose proof (proj1 (layout (private_body f))) as S.
    unfold keys,packet. cbn [private_body fn_params]. clear -U S. revert S. generalize (inputs (private_body f)).
    induction (fast_params (body_params f)) as [|w ws IH]; intros [|l ls] S; try solve [split; constructor].
    inversion U as [|? ? A B]; subst. inversion S as [|? ? X Y]; subst. destruct (IH B ls Y) as [P Q].
    split; constructor; auto; intro I; apply in_map_iff in I as ([u v] & E & J); cbn in E.
    - apply A. apply in_map_iff. exists u. split; [exact E|now apply in_combine_l in J].
    - subst v. apply X. now apply in_combine_r in J. }
Qed.

Lemma run mode im out : live mode (packet (private_body f)) (registers im) ->
  compute rc (private_body f) names im (group rc mode (fast_params (fn_params (private_body f))) (inputs (private_body f)) []) = Some out ->
  (forall r, public r -> registers out r = expected r) /\
  (forall k a l, In (part k a,l) (packet (private_body f)) -> active mode (part k a) l = true ->
    landed k l (physical out (dest rc a))) /\
  (forall a, SelectParameterHomes.belongs f a -> ~ written mode (packet (private_body f)) a ->
    physical out (dest rc a) = physical im (dest rc a)).
Proof.
  rewrite SelectSlotGroup.lines. cbn [rev app]. fold (packet (private_body f)). pose proof unique as D.
  assert (Apart : forall n, slot (rc_cx rc) (KTmp n) <> Some 0).
  { intros n S. pose proof (word_bounds _ _ (SelectPollLayout.ready _ _ _ _ _ V M Lw C) _ _ S) as [B _]. lia. }
  pose proof (valid_function_temps _ _ V M) as Names. unfold function_temps in Names. rewrite map_app,map_map in Names. apply NoDup_app_remove_r in Names.
  pose proof (incl_refl (packet (private_body f))) as Sub. revert D Sub im. generalize (packet (private_body f)) at 1 2 3 5 6 7 8.
  induction l as [|[w l] xs IH]; intros [Keys Locs] Sub im Live Run.
  - injection Run as <-. split; [intros; apply Live; now left|]. split; [intros k a l []|reflexivity].
  - inversion Keys as [|? ? Fresh Tail]; subst. inversion Locs as [|? ? New Rest]; subst.
    pose proof (Sub _ (or_introl eq_refl)) as I. destruct (shape _ _ _ _ V M Lw C _ _ I) as (k & a & -> & K & B & Width).
    cbn [flat_map fst snd] in Run. rewrite append in Run. destruct (compute _ _ _ _ _) as [mid|] eqn:T; [|discriminate].
    pose proof (proj1 (SelectSlotGroup.single (private_body f) _ _ Names 0 Apart _ _ _ _ _ _ I New Live T)) as Next.
    destruct (IH (conj Tail Rest) (fun x X => Sub x (or_intror X)) mid Next Run) as (Bank & Done & Keep).
    split; [exact Bank|]. split.
    + intros j b t [E|J] Active; [|now apply Done]. unfold part in E. injection E as <- <- <-.
      rewrite Keep; [exact (proj1 (move _ _ _ _ _ _ _ I K Width Live Active T))|exact B|].
      intros (j & t & J & _). apply Fresh. apply in_map_iff. exists (part j a,t). now split.
    + intros b Bel Miss. rewrite Keep; [|exact Bel|intros (j & t & J & A); apply Miss; exists j,t; auto with datatypes].
      destruct (active mode (part k a) l) eqn:A.
      * apply (proj2 (move _ _ _ _ _ _ _ I K Width Live A T)). intro Eq.
        pose proof (distinct _ _ _ _ V M Lw C _ _ Bel B Eq) as E. subst b. apply Miss. exists k,l. auto with datatypes.
      * unfold active in A. unfold one in T. destruct mode as [[|]|],(private_reg (part k a) l); try discriminate; now injection T as <-.
Qed.
End Function.
