(** The private shim loads the first two stack words at full width.
    Only a Single needs a narrower load there. The checker accepts
    every other argument, including a Single in a later stack word. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Syntax Semantics Validate Dominance.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Word Amd64Machine Amd64Asm Amd64Survives
  Amd64StaticUsesLines Amd64AuditInterface Amd64Xmm Located LocatedAllocation
  SelectRep SelectInstall SelectHomes SelectDriver SelectImageOrdinary SelectSlotInputs
  SelectParamWords SelectParamOwner SelectParamMove SelectParamGroup SelectParamImage.
From Backend Require LocatedCuts SelectEntrySlots Gimso Encode.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition compatible f pl := forallb (fun wl => negb (class_eqb (word_class (fst wl)) Single &&
  via_shim (has_private_entry (entry_plan f pl)) (snd wl))) (packet (private_body f)).

Local Lemma same x : same_source x x = true.
Proof.
  induction x; cbn [same_source]; auto using gpr_eqb_refl,Z.eqb_refl,String.eqb_refl.
  destruct (xmm_eq _ _); congruence.
Qed.

Local Lemma full im h l b : landed b L l (physical im h) -> SelectHomes.delivered im h l = true.
Proof.
  intros (x & From & Eq). change (from_location l = Some x) in From.
  change (physical im h = x) in Eq. destruct h; try reflexivity; unfold SelectHomes.delivered; rewrite From,Eq; apply same.
Qed.

Section Function.
Context (md : Syntax.module) (f : func) (pl : plan) (rc : rctx).
Hypothesis V : valid md = Some true.
Hypothesis M : In (IFunc f) md.
Hypothesis Lw : lower_function (module_symbols md) f = Some pl.
Hypothesis C : allocated_context (module_symbols md) f pl = Some rc.
Hypothesis Ret : pl_return pl = Registers.
Let priv := has_private_entry (entry_plan f pl).
Let pm := allocated_placement f pl rc.

Local Lemma root n l : In (lower n,l) (packet (private_body f)) -> lower_ok (incoming_registers pl) l = true.
Proof.
  intro I. pose proof (lane _ _ _ I) as Kind. destruct l as [s|x|i]; [|destruct Kind as [Bad _]; discriminate|reflexivity].
  destruct Kind as [_ [q Q]]. assert (R : sized_register S64 (reg (reg64 s)) = Some q) by
    (destruct Q as [B|[B|[B|[B|[]]]]]; injection B as <- <-; reflexivity).
  unfold lower_ok,from_location. rewrite R. apply existsb_exists. exists q. split; [|apply gpr_eqb_refl].
  apply incoming_register_spec. exists n,s. pose proof (lowered_words _ _ _ Lw) as W.
  rewrite W,Ret. now split.
Qed.

Local Lemma check im n k a : In (n,k) (function_temps f) -> lookup n (args_of (private_body f)) = Some a ->
  (forall j d l, In (part j d,l) (packet (private_body f)) -> landed (via_shim priv l) j l (physical im (dest rc d))) ->
  check_parameter im pm (args_of (private_body f)) (incoming_registers pl) n k =
    match a with Integer Single l => negb (via_shim priv l) | _ => true end.
Proof.
  intros Temp Look Done. destruct (binding _ _ V M _ _ Look) as (j & J & B).
  pose proof (LocatedCuts.unique_class _ _ _ _ (valid_function_temps _ _ V M) Temp (named _ _ _ J)) as E. subst j.
  destruct (allocated _ _ _ _ V M Lw C _ _ J) as [Home Lower].
  pose proof (assigned_word _ _ _ _ V M Lw C _ _ _ false J Look ltac:(discriminate)) as Main.
  unfold check_parameter,pm. cbn [position] in Main. rewrite Look,Home,Main. cbn [andb].
  destruct a as [t l|addr lo].
  - destruct B as [Eq [N I]]. subst t. pose proof (Done _ _ _ I) as Land.
    destruct (kind _ _ _ _ _ Lw J) as [Bad|[->|[->|[->| ->]]]]; [contradiction| |exact (full _ _ _ _ Land)| |].
    + destruct Land as (x & From & Eq). cbn [original view result] in From,Eq.
      unfold delivered_half. destruct (dest rc _); try reflexivity; rewrite From,Eq; apply same.
    + destruct Land as (x & From & Eq). cbn [original view result] in From,Eq.
      unfold delivered_float. unfold dest in Eq |- *. destruct (key_pm_loc _ _) as [[]|];
        rewrite From,Eq; destruct (via_shim _ _); try apply same;
        destruct l; cbn [float_source from_location] in From; try discriminate;
        try (destruct (xmm_register _) in From; [|discriminate]); injection From as <-; reflexivity.
    + destruct Land as (x & From & Eq). cbn [original view result] in From,Eq.
      unfold delivered_float. destruct (dest rc _); try reflexivity; rewrite From,Eq; apply same.
  - destruct B as [-> [I D]]. pose proof (assigned_word _ _ _ _ V M Lw C _ _ _ true J Look (fun _ => eq_refl)) as Low.
    cbn [position] in Low. rewrite (Lower eq_refl),Low,(full _ _ _ _ (Done _ _ _ I)),(root _ _ D).
    rewrite (full _ _ _ _ (Done L (KLower (KTmp n)) lo D)). reflexivity.
Qed.

Theorem parameters_exact rs im : shim_regs (private_body f) Original (shim f pl rc) = Some rs ->
  arguments f pl rc rs = Some im ->
  (parameters im pm (args_of (private_body f)) (incoming_registers pl) = true <-> compatible f pl = true).
Proof.
  intros Shim Run. pose proof (SelectParamImage.delivered _ _ _ _ V M Lw C Ret _ _ Shim Run) as Done.
  unfold parameters,compatible. rewrite !forallb_forall. split.
  - intros All [w l] I. cbn [fst snd]. destruct (class_eqb (word_class w) Single) eqn:E; [|reflexivity].
    pose proof I as At. apply in_combine_l in At. apply in_flat_map in At as ([k n] & J & W).
    destruct k; cbn [fst snd In] in W; repeat destruct W as [<-|W]; try contradiction; try discriminate.
    pose proof (valid_function_temps _ _ V M) as D. unfold function_temps in D. rewrite map_app,map_map in D. apply NoDup_app_remove_r in D.
    pose proof (proj1 (proj2 (layout (private_body f)))) as Len. apply Forall2_length in Len. rewrite length_map in Len.
    destruct (SelectParamWords.paired _ _ [] _ _ D J Len) as ([j t|] & Look & B); [|destruct B as [Bad _]; discriminate].
    destruct B as [Eq [_ P]]. subst j. destruct (SelectParamImage.once _ _ _ _ (proj1 (unique _ _ V M)) I _ _ P) as [_ Eq]. subst t.
    pose proof (named _ _ _ J) as T. specialize (All _ T). cbn [fst snd] in All.
    rewrite (check _ _ _ _ T Look Done) in All. exact All.
  - intros All [n k] T. cbn [fst snd]. destruct (lookup n (args_of (private_body f))) as [a|] eqn:A.
    + rewrite (check _ _ _ _ T A Done). destruct a as [j l|]; [destruct j; try reflexivity|reflexivity].
      destruct (binding _ _ V M _ _ A) as (j & _ & Eq & _ & I). subst j. exact (All _ I).
    + unfold check_parameter. now rewrite A.
Qed.
End Function.

(** This test depends only on the incoming bank assignment and whether
    the function has a private entry. No inspection of the frame or
    symbolic execution of the prologue remains. *)
Theorem ordinary md code rest obj f pl rc : valid md = Some true -> Gimso.compiles_to_amd64 md code ->
  Encode.encode_lines rest code = inl obj -> In (IFunc f) md ->
  lower_function (module_symbols md) f = Some pl -> allocated_context (module_symbols md) f pl = Some rc ->
  variadic_func f = false -> pl_return pl = Registers -> setjmp_func f = false ->
  (checked_image f pl rc = true <-> compatible f pl = true).
Proof.
  intros V Built Enc M Lw C Fixed Ret Plain.
  destruct (SelectEntrySlots.ordinary _ _ _ _ _ _ _ V Built Enc M Lw C Fixed Ret Plain) as (im & Run & _ & Tests).
  destruct (SelectImageOrdinary.ordinary _ _ _ _ _ _ _ V Built Enc M Lw C Fixed Ret) as (rs & Shim & _ & Image & _).
  rewrite Tests. rewrite Image in Run. destruct (pl_sites pl); [|discriminate].
  pose proof (parameters_exact _ _ _ _ V M Lw C Ret rs im) as E. rewrite (fixed_body _ Fixed) in E. exact (E Shim Run).
Qed.
