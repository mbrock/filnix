(** The incoming stack arguments must fit in the displacement of a load
    from the frame pointer. We count the homes of the incoming words to
    show that the existing frame size limit already implies this bound. *)
From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Syntax Validate Semantics.
From Backend Require Import Plan Abi Layout Regs Amd64Survives Amd64StaticUsesLines
  Amd64EmitFrame LocatedAllocation SelectRep SelectHomes SelectParameterHomes.
From Backend Require SelectPollLayout SelectFrameEncoding SelectImageExecution SelectImageOrdinary Gimso Encode.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition keys (ps : list (class * name)) := flat_map (fun p => match fst p with
  | P => [KTmp (snd p); KLower (KTmp (snd p))]
  | _ => [KTmp (snd p)] end) ps.

Lemma member ps k : In k (keys ps) -> exists n, In n (map snd ps) /\
  (k = KTmp n \/ (k = KLower (KTmp n) /\ In (P,n) ps)).
Proof.
  intro I. apply in_flat_map in I as ([c n] & A & B). exists n. split.
  - apply in_map_iff. exists (c,n). auto.
  - destruct c; cbn in B; intuition congruence.
Qed.

Lemma distinct ps : NoDup (map snd ps) -> NoDup (keys ps).
Proof.
  induction ps as [|[c n] ps IH]; [constructor|]. intro D. inversion D as [|? ? Fresh Rest]; subst.
  specialize (IH Rest). assert (A : ~ In (KTmp n) (keys ps)) by
    (intro I; destruct (member _ _ I) as (m & M & E); intuition congruence).
  assert (B : ~ In (KLower (KTmp n)) (keys ps)) by
    (intro I; destruct (member _ _ I) as (m & M & E); intuition congruence).
  destruct c; cbn [keys flat_map fst snd app]; constructor; try assumption.
  - intros [E|I]; [discriminate|contradiction].
  - now constructor.
Qed.

Lemma size ps : length (keys ps) = length (fast_params ps).
Proof.
  induction ps as [|[c n] ps IH]; [reflexivity|].
  unfold keys,fast_params in *. destruct c; cbn [flat_map fst snd app length]; now rewrite IH.
Qed.

Local Lemma count md f pl rc ks : valid md = Some true -> In (IFunc f) md ->
  lower_function (module_symbols md) f = Some pl -> allocated_context (module_symbols md) f pl = Some rc ->
  NoDup ks -> (forall k, In k ks -> belongs f k) ->
  exists xs, NoDup xs /\ length xs = length ks /\ forall x, In x xs -> exists k, In k ks /\ place rc k x.
Proof.
  intros V M L C D. induction D as [|k ks Fresh D IH]; intro All.
  - exists []. split; [constructor|]. split; [reflexivity|contradiction].
  - destruct (IH (fun a I => All a (or_intror I))) as (xs & U & Len & Here).
    pose proof (All k (or_introl eq_refl)) as K.
    destruct (exists_place _ _ _ _ V M L C _ K) as (x & X). exists (x::xs). split.
    + constructor; [|exact U]. intro I. destruct (Here _ I) as (b & J & Y).
      apply Fresh. rewrite (unique _ _ _ _ V M L C _ _ _ K (All b (or_intror J)) X Y). exact J.
    + split; [cbn; congruence|]. intros y [<-|I]; [exists k; auto with datatypes|].
      destruct (Here _ I) as (b & J & Y). exists b. auto with datatypes.
Qed.

(** Seven registers can hold words outside the frame. Two header words
    cannot hold parameters, and the thread pointer occupies a third. *)
Theorem capacity md f pl rc : valid md = Some true -> In (IFunc f) md ->
  lower_function (module_symbols md) f = Some pl -> allocated_context (module_symbols md) f pl = Some rc ->
  8 * (Z.of_nat (length (fast_params (body_params f))) - 4) <= depth rc.
Proof.
  intros V M L C. pose proof (valid_function_temps _ _ V M) as Names.
  unfold function_temps in Names. rewrite map_app,map_map in Names. apply NoDup_app_remove_r in Names.
  assert (D : NoDup (KThread :: keys (body_params f))).
  { constructor; [|now apply distinct]. intro I. destruct (member _ _ I) as (n & _ & E). intuition discriminate. }
  assert (All : forall k, In k (KThread :: keys (body_params f)) -> belongs f k).
  { intros k [<-|I]; [constructor|]. destruct (member _ _ I) as (n & N & [->|[-> J]]); now constructor. }
  destruct (count _ _ _ _ _ V M L C D All) as (xs & U & Len & Here).
  pose proof (SelectPollLayout.ready _ _ _ _ _ V M L C) as R.
  pose proof (base_bounds _ _ R) as Bounds. unfold depth.
  set (limit := (cx_size (rc_cx rc) - 16) / 8).
  set (pool := map (@inl hreg Z) all_hregs ++ map (fun i => @inr hreg Z (8 * Z.of_nat i)) (seq 1 (Z.to_nat limit))).
  assert (I : incl xs pool).
  { intros x X. destruct (Here _ X) as (k & _ & H). apply in_or_app. destruct x as [r|d].
    - left. apply in_map. destruct r; cbn; tauto.
    - right. destruct (word_bounds _ _ R _ _ H) as [[Lo Hi] Mod].
      pose proof (Z.div_mod d 8 ltac:(lia)). apply in_map_iff. exists (Z.to_nat (d/8)). split.
      + f_equal. lia.
      + apply in_seq. unfold limit. pose proof (Z.div_mod (cx_size (rc_cx rc)-16) 8 ltac:(lia)).
        pose proof (Z.mod_pos_bound (cx_size (rc_cx rc)-16) 8 ltac:(lia)). lia. }
  pose proof (NoDup_incl_length U I) as Fit. unfold pool in Fit. rewrite Len,length_app,!length_map,length_seq in Fit.
  cbn [length all_hregs] in Fit. rewrite size in Fit. unfold limit in Fit.
  pose proof (Z.div_mod (cx_size (rc_cx rc)-16) 8 ltac:(lia)).
  pose proof (Z.mod_pos_bound (cx_size (rc_cx rc)-16) 8 ltac:(lia)). lia.
Qed.

(** A stack argument appears only after a bank fills up. The integer
    bank holds four words and the floating-point bank holds eight. *)
Lemma bank ks rs x s ls n y : bank_locations ks rs x s = (ls,n,y) ->
  n = s \/ n - s + Z.min (Z.of_nat (length rs)) (8-x) <= Z.of_nat (length ks).
Proof.
  revert rs x s ls. induction ks as [|k ks IH]; intros rs x s ls H.
  - injection H as <- <-. now left.
  - cbn [bank_locations] in H. destruct (float_class k).
    + destruct (x <? eight) eqn:E; unfold eight in E; [apply Z.ltb_lt in E|apply Z.ltb_ge in E].
      all: destruct (bank_locations _ _ _ _) as [[tail m] z] eqn:B in H; injection H as <- <- <-;
        specialize (IH _ _ _ _ B); cbn [length]; lia.
    + destruct rs as [|r rs]; destruct (bank_locations _ _ _ _) as [[tail m] z] eqn:B in H;
        injection H as <- <- <-; specialize (IH _ _ _ _ B); cbn [length]; lia.
Qed.

Theorem bounded md f pl rc : valid md = Some true -> In (IFunc f) md ->
  lower_function (module_symbols md) f = Some pl -> allocated_context (module_symbols md) f pl = Some rc ->
  8 * stack_words (private_body f) <= depth rc.
Proof.
  intros V M L C. pose proof (capacity _ _ _ _ V M L C) as Cap.
  pose proof (base_bounds _ _ (SelectPollLayout.ready _ _ _ _ _ V M L C)) as Bounds.
  unfold stack_words,typed_locations,depth in *. cbn [fn_params private_body]. destruct (bank_locations _ _ _ _) as [[ls n] y] eqn:B.
  pose proof (bank _ _ _ _ _ _ _ B) as Fit. rewrite length_map in Fit.
  change (Z.min (Z.of_nat (length (form_short_regs Registers))) (8-0)) with 4 in Fit.
  cbn [fst snd]. lia.
Qed.

Theorem compiled md code rest obj f : valid md = Some true -> Gimso.compiles_to_amd64 md code ->
  Encode.encode_lines rest code = inl obj -> In (IFunc f) md -> stack_words (private_body f) <= 268435454.
Proof.
  intros V Built Enc M. destruct (SelectFrameEncoding.compiled _ _ _ _ _ V Built Enc M)
    as (pl & rc & L & C & Fit & _). pose proof (bounded _ _ _ _ V M L C). lia.
Qed.

(** Only a setjmp snapshot can prevent the ordinary symbolic prologue
    from producing an image. The separate checks of its contents remain. *)
Theorem image md code rest obj f pl rc : valid md = Some true -> Gimso.compiles_to_amd64 md code ->
  Encode.encode_lines rest code = inl obj -> In (IFunc f) md ->
  lower_function (module_symbols md) f = Some pl -> allocated_context (module_symbols md) f pl = Some rc ->
  variadic_func f = false -> pl_return pl = Registers ->
  ((exists im, final_image f pl rc = Some im) <-> pl_sites pl = []).
Proof.
  intros V Built Enc M L C Fixed Ret.
  rewrite (proj1 (SelectImageExecution.checked _ _ _ _ _ _ _ V Built Enc M L C Fixed Ret)).
  pose proof (compiled _ _ _ _ _ V Built Enc M) as Fit. rewrite (SelectImageOrdinary.fixed_body _ Fixed) in Fit. tauto.
Qed.
