(** When the prologue publishes a frame it uses RAX and writes the
    frame header. The arguments it has already moved sit in other
    registers, below the roots, or in roots that the prologue skips. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Semantics Validate.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Machine Amd64Survives Amd64AllocatedHome
  Amd64StaticUsesLines Amd64EmitFrame Amd64EmitListing Amd64Labels Located SelectRep SelectInstall SelectHomes
  SelectDriver SelectImagePrefix SelectImageHeader SelectImageOrdinary SelectImageBank SelectSlotInputs
  SelectSlotMoves SelectSlotGroup SelectParamWords SelectParamOwner SelectParamGroup.
From Backend Require SelectSlotClear SelectEntrySlots SelectMapPayload SelectParameterHomes SelectPollLayout.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Local Lemma once xs k a l : NoDup (keys xs) -> In (part k a,l) xs ->
  forall j t, In (part j a,t) xs -> j = k /\ t = l.
Proof.
  induction xs as [|p xs IH]; [contradiction|]. intros D I j t J. inversion D as [|? ? N U]; subst.
  destruct I as [E|I],J as [F|J].
  - rewrite E in F. unfold part in F. now injection F.
  - subst p. exfalso. apply N. apply in_map_iff. exists (part j a,t). now split.
  - subst p. exfalso. apply N. apply in_map_iff. exists (part k a,l). now split.
  - now apply IH.
Qed.

Definition via_shim (priv : bool) l := priv && match l with
  | LocStack i => (i =? 0) || (i =? 1) | _ => false end.

Section Function.
Context (md : Syntax.module) (f : func) (pl : plan) (rc : rctx).
Hypothesis V : valid md = Some true.
Hypothesis M : In (IFunc f) md.
Hypothesis Lw : lower_function (module_symbols md) f = Some pl.
Hypothesis C : allocated_context (module_symbols md) f pl = Some rc.
Hypothesis Ret : pl_return pl = Registers.
Let p := entry_plan f pl.
Let base := cx_base (rc_cx rc).
Let priv := has_private_entry p.
Let names := symbolic_labels (allocated_tail f pl rc).
Let zeros := if rc_framed rc then rlowers_zeroing (root_count p) base (skipped rc (private_body f)) else [].

Local Lemma between im out : compute rc (private_body f) names im zeros = Some out ->
  (forall r, public r -> registers (publish rc out) r = registers im r) /\
  forall a, SelectParameterHomes.belongs f a -> physical (publish rc out) (dest rc a) = physical im (dest rc a).
Proof.
  unfold zeros. destruct (rc_framed rc) eqn:Fr.
  2: { intro Run. injection Run as <-. unfold publish. rewrite Fr. now split. }
  set (count := root_count p). set (skip := skipped rc (private_body f)).
  assert (Start : exists mid, (forall r, r <> RAX -> registers mid r = registers im r) /\ slots mid = slots im /\
    (rlower_entry_stores (Z.to_nat count) 0 base skip = [] \/ registers mid RAX = Low Zero) /\
    compute rc (private_body f) names mid (rlower_entry_stores (Z.to_nat count) 0 base skip) =
    compute rc (private_body f) names im (rlowers_zeroing count base skip)).
  { unfold rlowers_zeroing. destruct (rlower_entry_stores _ _ _ _) as [|w ws].
    - exists im. auto.
    - exists (put_reg im RAX (Low Zero)). split.
      + intros r N. cbn [registers put_reg]. now rewrite gpr_eqb_neq.
      + split; [reflexivity|]. split; [now right|reflexivity]. }
  destruct Start as (mid & Bank & Slots & Init & Eq). rewrite <- Eq. intro Run.
  pose proof (fun j => SelectSlotClear.stores rc (private_body f) names base j skip _ _ _ _ Init Run) as Keep.
  assert (Reg : forall r, r <> RAX -> registers (publish rc out) r = registers im r).
  { intros r N. unfold publish. rewrite Fr. cbn [registers put_reg put_link put_slot].
    rewrite gpr_eqb_neq by exact N. rewrite (proj1 (Keep 0)). now apply Bank. }
  split; [intros r [->|[->|[->| ->]]]; apply Reg; discriminate|].
  intros a A. pose proof (real _ _ _ _ V M Lw C _ A) as Place.
  destruct (dest rc a) as [r|d|]; [apply Reg; destruct r; discriminate| |contradiction].
  pose proof (SelectPollLayout.ready _ _ _ _ _ V M Lw C) as Ready.
  destruct (word_bounds _ _ Ready _ _ Place) as [B Align].
  cbn [physical]. rewrite (proj1 (SelectSlotClear.header rc out d ltac:(lia))),<- Slots.
  pose proof (base_aligned _ _ Ready) as AlignB. fold base in AlignB.
  apply Z.mod_divide in AlignB as [b Base]; [|lia]. apply Z.mod_divide in Align as [e D]; [|lia].
  set (j := b-2-e). replace d with (base-16-8*j) by (unfold j; lia).
  apply (proj1 (proj2 (Keep j))). replace (base-16-8*j) with d by (unfold j; lia).
  destruct A as [n I|n I|].
  - pose proof (SelectMapPayload.payload_before _ _ _ _ _ _ V M Lw C (or_intror (ex_intro _ n eq_refl)) Place) as Bound.
    fold p base in Bound. unfold count,root_count,j. lia.
  - left. unfold skip,skipped,incoming_lower_offs. apply in_flat_map. exists (lower n). split.
    + apply in_flat_map. exists (P,n). split; [exact I|]. right. now left.
    + cbn [lower]. rewrite Place. now left.
  - pose proof (thread_before _ _ Ready) as T. unfold before_roots in T. unfold thread_offset in T.
    rewrite Place in T. fold base p in T. unfold count,j. lia.
Qed.

Theorem delivered rs im : shim_regs (private_body f) Original (shim f pl rc) = Some rs ->
  arguments f pl rc rs = Some im -> forall k a l, In (part k a,l) (packet (private_body f)) ->
  landed (via_shim priv l) k l (physical im (dest rc a)).
Proof.
  intros Shim Run. destruct (SelectEntrySlots.words _ _ _ Lw Ret) as (W & R & _). fold p in W,R.
  set (ws := fast_params (fn_params (private_body f))). fold ws in W.
  assert (Stages : early rc p = (if priv then group rc (Some true) ws (inputs (private_body f)) [] else []) ++ zeros /\
    late rc p = group rc (if priv then None else Some false) ws (inputs (private_body f)) []).
  { unfold early,late,inputs,zeros. rewrite W. unfold ws,priv,base,skipped.
    destruct (typed_locations _ _) as [[ls n] x],(has_private_entry p); now split. }
  unfold arguments in Run. fold p names in Run. rewrite (proj1 Stages),(proj2 Stages),append in Run.
  destruct (compute _ _ _ _ _) as [u|] eqn:First; [|discriminate].
  destruct (compute rc (private_body f) names u zeros) as [v|] eqn:Clear; [|discriminate].
  destruct (between _ _ Clear) as [Reg Save].
  assert (Live : live (Some priv) (packet (private_body f)) (registers (installed rc rs))).
  { rewrite (proj1 (unchanged rc rs)). exact (SelectSlotInputs.initial _ _ _ _ W R Shim). }
  pose proof (run _ _ _ _ names V M Lw C) as Group.
  intros k a l I. destruct (shape _ _ _ _ V M Lw C _ _ I) as (j & b & E & K & B & _).
  unfold part in E. injection E as <- <-. destruct priv.
  - destruct (Group _ _ _ Live First) as (Bank & Early & _).
    assert (Late : live None (packet (private_body f)) (registers (publish rc v))) by
      (intros r [P|[Bad _]]; [now rewrite Reg,Bank|discriminate]).
    destruct (Group _ _ _ Late Run) as (_ & Done & Preserve).
    assert (A : active (Some true) (part k a) l = via_shim true l).
    { destruct l; try reflexivity. unfold via_shim. destruct K as [->|[->|[->| ->]]]; cbn [active private_reg part word_class class_half];
        destruct (i =? 0),(i =? 1); reflexivity. }
    rewrite <- A. destruct (active _ _ _) eqn:Act.
    + rewrite Preserve,Save by (try exact B; intros (t & loc & J & H);
        destruct (once _ _ _ _ (proj1 (unique _ _ V M)) I _ _ J) as [-> ->];
        unfold active in Act,H; destruct (private_reg (part k a) l); discriminate).
      exact (Early _ _ _ I Act).
    + apply Done; [exact I|]. unfold active in *. destruct (private_reg (part k a) l); reflexivity || discriminate.
  - injection First as <-. assert (Late : live (Some false) (packet (private_body f)) (registers (publish rc v))) by
      (intros r [P|[Bad _]]; [rewrite Reg by exact P; apply Live; now left|discriminate]).
    exact (proj1 (proj2 (Group _ _ _ Late Run)) _ _ _ I eq_refl).
Qed.
End Function.
