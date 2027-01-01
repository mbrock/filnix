(** The prologue gives each Single a full word with zeros in its upper
    half. The parameter checker therefore sees the same value whether
    the argument came through the private shim or a public entry. *)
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

Local Lemma same x : same_source x x = true.
Proof.
  induction x; cbn [same_source]; auto using gpr_eqb_refl,Z.eqb_refl,String.eqb_refl.
  destruct (xmm_eq _ _); congruence.
Qed.

Local Lemma full im h l : landed L l (physical im h) -> SelectHomes.delivered im h l = true.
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
  (forall j d l, In (part j d,l) (packet (private_body f)) -> landed j l (physical im (dest rc d))) ->
  check_parameter im pm (args_of (private_body f)) (incoming_registers pl) n k = true.
Proof.
  intros Temp Look Done. destruct (binding _ _ V M _ _ Look) as (j & J & B).
  pose proof (LocatedCuts.unique_class _ _ _ _ (valid_function_temps _ _ V M) Temp (named _ _ _ J)) as E. subst j.
  destruct (allocated _ _ _ _ V M Lw C _ _ J) as [Home Lower].
  pose proof (assigned_word _ _ _ _ V M Lw C _ _ _ false J Look ltac:(discriminate)) as Main.
  unfold check_parameter,pm. cbn [position] in Main. rewrite Look,Home,Main. cbn [andb].
  destruct a as [t l|addr lo].
  - destruct B as [Eq [N I]]. subst t. pose proof (Done _ _ _ I) as Land.
    destruct (kind _ _ _ _ _ Lw J) as [Bad|[->|[->|[->| ->]]]]; [contradiction| |exact (full _ _ _ Land)| |].
    { destruct Land as (x & From & Eq). cbn [original view result] in From,Eq.
      unfold delivered_half. destruct (dest rc _); try reflexivity; rewrite From,Eq; apply same. }
    all: destruct Land as (x & From & Eq); cbn [original view result] in From,Eq;
      unfold delivered_float; destruct (dest rc _); try reflexivity; rewrite From,Eq; apply same.
  - destruct B as [-> [I D]]. pose proof (assigned_word _ _ _ _ V M Lw C _ _ _ true J Look (fun _ => eq_refl)) as Low.
    cbn [position] in Low. rewrite (Lower eq_refl),Low,(full _ _ _ (Done _ _ _ I)),(root _ _ D).
    rewrite (full _ _ _ (Done L (KLower (KTmp n)) lo D)). reflexivity.
Qed.

Theorem parameters_exact rs im : shim_regs (private_body f) Original (shim f pl rc) = Some rs ->
  arguments f pl rc rs = Some im ->
  parameters im pm (args_of (private_body f)) (incoming_registers pl) = true.
Proof.
  intros Shim Run. pose proof (SelectParamImage.delivered _ _ _ _ V M Lw C Ret _ _ Shim Run) as Done.
  unfold parameters. apply forallb_forall. intros [n k] T. cbn [fst snd].
  destruct (lookup n (args_of (private_body f))) as [a|] eqn:A.
  - exact (check _ _ _ _ T A Done).
  - unfold check_parameter. now rewrite A.
Qed.
End Function.

(** An ordinary register return needs no further argument check once
    validation and object encoding have succeeded. *)
Theorem ordinary md code rest obj f pl rc : valid md = Some true -> Gimso.compiles_to_amd64 md code ->
  Encode.encode_lines rest code = inl obj -> In (IFunc f) md ->
  lower_function (module_symbols md) f = Some pl -> allocated_context (module_symbols md) f pl = Some rc ->
  variadic_func f = false -> pl_return pl = Registers -> setjmp_func f = false ->
  checked_image f pl rc = true.
Proof.
  intros V Built Enc M Lw C Fixed Ret Plain.
  destruct (SelectEntrySlots.ordinary _ _ _ _ _ _ _ V Built Enc M Lw C Fixed Ret Plain) as (im & Run & _ & Tests).
  destruct (SelectImageOrdinary.ordinary _ _ _ _ _ _ _ V Built Enc M Lw C Fixed Ret) as (rs & Shim & _ & Image & _).
  rewrite Tests. rewrite Image in Run. destruct (pl_sites pl); [|discriminate].
  pose proof (parameters_exact _ _ _ _ V M Lw C Ret rs im) as E. rewrite (fixed_body _ Fixed) in E. exact (E Shim Run).
Qed.
