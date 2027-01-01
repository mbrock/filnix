(** The prologue skips a [[root]] when an incoming pointer will fill it.
    We recover the argument name and its [[lower]] from the same bank
    assignment that the emitter uses. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Semantics Validate Dominance.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Machine Amd64Survives
  Amd64StaticUsesLines Amd64AuditInterface Located LocatedAllocation SelectRep
  SelectDriver SelectInstall SelectHomes SelectMapEntry.
From Backend Require SelectPacket SelectMixedWire SelectRoots SelectMapPayload.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition packet f := combine (fast_params (fn_params f)) (inputs f).
Definition lower n := Wf L (SrcSlot (KLower (KTmp n))).
Definition skipped rc f := incoming_lower_offs (rc_cx rc) (fast_params (fn_params f)).
Definition supplied f x := existsb (from_pointer (args_of f) x) (map fst (args_of f)) = true.

Lemma layout f : NoDup (inputs f) /\
  Forall2 SelectMixedWire.permitted_lane (map word_class (fast_params (fn_params f))) (inputs f) /\
  forall i, In (LocStack i) (inputs f) -> 0 <= i < stack_words f.
Proof.
  pose proof (SelectMixedWire.distinct_lanes (map word_class (fast_params (fn_params f)))
    SelectPacket.bank 0 0 (incl_refl _) ltac:(repeat constructor; cbn; intuition discriminate) ltac:(lia)) as Bank.
  change (map fst SelectPacket.bank) with (form_short_regs Registers) in Bank.
  unfold inputs,stack_words,typed_locations. destruct (bank_locations _ _ _ _) as [[ls n] nx].
  destruct Bank as (_ & ND & Typed & Shape). split; [exact ND|]. split; [exact Typed|].
  intros i I. exact (Shape (LocStack i) I).
Qed.

Lemma lane f w l : In (w,l) (packet f) -> SelectMixedWire.permitted_lane (word_class w) l.
Proof.
  pose proof (proj1 (proj2 (layout f))) as All. unfold packet.
  generalize (inputs f) All. clear All. induction (fast_params (fn_params f)) as [|a ws IH];
    intros [|b ls] Typed Here; try contradiction. inversion Typed; subst.
  destruct Here as [Eq|I]; [injection Eq as <- <-; assumption|now apply (IH ls)].
Qed.

Local Lemma stays ps ls acc n : ~ In n (map snd ps) ->
  lookup n (sources ps ls acc) = lookup n acc.
Proof.
  revert ls acc. induction ps as [|[k m] ps IH]; intros [|l ls] acc Fresh; try reflexivity.
  { destruct k; reflexivity. }
  assert (E : name_eqb n m = false) by
    (destruct (name_eqb n m) eqn:E; [apply term_eqb_eq in E; subst; elim Fresh; now left|reflexivity]).
  assert (N : ~ In n (map snd ps)) by (intro I; apply Fresh; now right).
  destruct k; destruct ls; cbn [sources]; rewrite IH,lookup_put_name,E by exact N; reflexivity.
Qed.

Local Lemma binding ps ls acc n l : NoDup (map snd ps) ->
  In (lower n,l) (combine (fast_params ps) ls) ->
  exists a, lookup n (sources ps ls acc) = Some (Pointer a l).
Proof.
  revert ls acc. induction ps as [|[k m] ps IH]; intros [|a ls] acc D I; try contradiction.
  { destruct k; contradiction. }
  inversion D as [|? ? Fresh Rest]; subst. destruct k; cbn [fast_params flat_map app fst snd combine In] in I;
    destruct I as [Bad|I]; try discriminate; try (apply IH; assumption).
  destruct ls as [|b ls]; [contradiction|]. destruct I as [E|I]; [|apply IH; assumption].
  unfold lower in E. injection E as <- <-. exists a. cbn [sources]. rewrite stays,lookup_put_name,term_eqb_refl by exact Fresh. reflexivity.
Qed.

Lemma delivered md f n l x : valid md = Some true -> In (IFunc f) md ->
  In (lower n,l) (packet f) -> from_location l = Some x -> supplied f x.
Proof.
  intros V M I X. pose proof (valid_temp_names _ _ V M) as Names.
  unfold temp_defs in Names. rewrite map_app,map_map in Names. apply NoDup_app_remove_r in Names.
  destruct (binding _ _ [] _ _ Names I) as [a H]. change (lookup n (args_of f) = Some (Pointer a l)) in H.
  apply existsb_exists. exists n. split.
  - apply lookup_some_in in H as (m & E & At). apply term_eqb_eq in E. subst m.
    apply in_map_iff. exists (n,Pointer a l). auto.
  - unfold from_pointer. rewrite H,X. destruct l; cbn [from_location] in X; try discriminate.
    + destruct (Amd64Asm.sized_register _ _) in X; [|discriminate]. injection X as <-. apply Amd64Machine.gpr_eqb_refl.
    + injection X as <-. apply Z.eqb_refl.
Qed.

Lemma skip rc f d : In d (skipped rc f) <-> exists n l,
  In (lower n,l) (packet f) /\ slot (rc_cx rc) (KLower (KTmp n)) = Some d.
Proof.
  unfold skipped,incoming_lower_offs,packet. rewrite in_flat_map. split.
  - intros (w & W & H). assert (Exists : exists l, In (w,l) (combine (fast_params (fn_params f)) (inputs f))).
    { destruct (proj2 (layout f)) as [T _]. apply Forall2_length in T. rewrite length_map in T.
      clear -T W. revert T. generalize (inputs f). induction (fast_params (fn_params f)) as [|a ws IH];
        intros [|b ls] E; try discriminate; try contradiction. destruct W as [<-|W]; [exists b; now left|].
      destruct (IH W ls ltac:(now injection E)) as [l I]. exists l. now right. }
    apply in_flat_map in W as ([k n] & _ & J). destruct k; cbn [fst snd In] in J;
      repeat destruct J as [<-|J]; try contradiction.
    destruct (slot _ _) as [off|] eqn:S; [|contradiction]. destruct H as [<-|[]].
    destruct Exists as [l I]. now exists n,l.
  - intros (n & l & I & S). exists (lower n). split; [now apply in_combine_l in I|].
    cbn [lower]. rewrite S. now left.
Qed.

(** An argument that the shim copies to RSI or RAX must keep its
    stack origin until the private entry consumes that register. The
    other four argument registers survive both the shim and the header. *)
Definition public r := r = RDX \/ r = RCX \/ r = R8 \/ r = R9.
Definition expected r := match r with RSI => OldSlot (-16) | RAX => OldSlot (-24) | _ => Original r end.
Definition needs (xs : list (Plan.word * location)) r := exists n,
  (r = RSI /\ In (lower n,LocStack 0) xs) \/ (r = RAX /\ In (lower n,LocStack 1) xs).
Definition live mode xs rs := forall r, public r \/ (mode = Some true /\ needs xs r) -> rs r = expected r.

Local Lemma prefix ws ls acc : private_shim_acc ws ls acc = rev acc ++ private_shim_acc ws ls [].
Proof.
  revert ls acc. induction ws; intros [|l ls] acc; cbn [private_shim_acc];
    try (unfold rev'; rewrite <- !rev_alt,app_nil_r; reflexivity).
  rewrite IHws,(IHws ls (rev_append _ [])),!rev_append_rev,!rev_app_distr,!rev_involutive.
  now rewrite <- app_assoc.
Qed.

Local Lemma loads f ws ls tag rs out r :
  shim_regs f rs (private_shim_acc ws ls [] ++ [label tag]) = Some out ->
  needs (combine ws ls) r \/ rs r = expected r -> out r = expected r.
Proof.
  revert ls rs. induction ws as [|w ws IH]; intros [|l ls] rs Run Init;
    cbn [private_shim_acc] in Run; try (injection Run as <-; destruct Init as [[n [[_ I]|[_ I]]]|H]; contradiction || assumption).
  rewrite prefix,rev_append_rev,rev_app_distr,rev_involutive,<- app_assoc in Run.
  assert (Next : needs (combine ws ls) r \/ rs r = expected r \/
    exists n, w = lower n /\ ((r = RSI /\ l = LocStack 0) \/ (r = RAX /\ l = LocStack 1))).
  { destruct Init as [[n [[-> [E|I]]|[-> [E|I]]]]|H]; try solve [left; exists n; auto]; try tauto;
      injection E as W Loc; subst w l; right; right; exists n; auto. }
  destruct l as [| |i]; try (eapply IH; [exact Run|destruct Next as [H|[H|[n [_ [[_ E]|[_ E]]]]]]; tauto || discriminate]).
  unfold private_reg in Run. destruct (class_half (word_class w)) eqn:K.
  - destruct (Z.eqb_spec i 0) as [->|N]; [|destruct (Z.eqb_spec i 1) as [->|M]].
    + simpl shim_regs in Run. destruct (stack_arg f 16); [|discriminate]. eapply IH; [exact Run|].
      cbv beta. destruct (gpr_eqb r RSI) eqn:E; [apply gpr_eqb_eq in E; subst; now right|].
      destruct Next as [H|[H|[n [_ [[-> _]|[_ Bad]]]]]]; auto; discriminate.
    + simpl shim_regs in Run. destruct (stack_arg f 24); [|discriminate]. eapply IH; [exact Run|].
      cbv beta. destruct (gpr_eqb r RAX) eqn:E; [apply gpr_eqb_eq in E; subst; now right|].
      destruct Next as [H|[H|[n [_ [[_ Bad]|[-> _]]]]]]; auto; discriminate.
    + eapply IH; [exact Run|]. destruct Next as [H|[H|[n [_ [[_ E]|[_ E]]]]]]; auto; congruence.
  - eapply IH; [exact Run|]. destruct Next as [H|[H|[n [-> _]]]]; auto; discriminate.
Qed.

Lemma initial f pl rc rs : let p := entry_plan f pl in
  pl_incoming p = fast_params (fn_params f) -> pl_return p = Registers ->
  shim_regs f Original (shim f pl rc) = Some rs ->
  live (Some (has_private_entry p)) (packet f) rs.
Proof.
  intros p Words Ret. unfold shim. fold p. destruct (has_private_entry p).
  - rewrite Words,Ret. unfold packet,inputs. destruct (typed_locations _ _) as [[ls n] x].
    intros Run r [P|[_ N]]; apply (loads _ _ _ _ _ _ _ Run); [right|now left].
    destruct P as [->|[->|[->| ->]]]; reflexivity.
  - intro Run. injection Run as <-. intros r [P|[Bad _]]; [|discriminate].
    destruct P as [->|[->|[->| ->]]]; reflexivity.
Qed.

(** Incoming pointer bounds precede the auxiliary slots reserved for
    local arrays. Sharing slots with later temporaries cannot move an
    argument into that suffix. *)
Lemma before md f pl rc d : valid md = Some true -> In (IFunc f) md ->
  lower_function (module_symbols md) f = Some pl -> allocated_context (module_symbols md) f pl = Some rc ->
  variadic_func f = false -> In d (skipped rc f) ->
  SelectRoots.indexed (cx_base (rc_cx rc)) (SelectRoots.count (entry_plan f pl)) d.
Proof.
  intros V M L C Fixed I. apply skip in I as (n & l & At & D). apply in_combine_l in At.
  apply in_flat_map in At as ([k a] & A & B). destruct k; cbn [fst snd In] in B;
    repeat destruct B as [E|B]; try contradiction; try discriminate.
  unfold lower in E. injection E as Eq. subst a.
  assert (Member : In (n,P) (function_temps f)).
  { apply in_or_app. left. unfold body_params. rewrite Fixed. apply in_map_iff. exists (P,n). auto. }
  assert (Kept : In n (materialized f (allocated_blocks pl))).
  { apply in_or_app. left. unfold body_params. rewrite Fixed. apply in_map_iff. exists (P,n). auto. }
  destruct (SelectRoots.ordinary_lower _ _ _ _ _ V M L C Member Kept) as (off & At & Range).
  cbn [pm_lower allocated_placement] in At. unfold lower_home in At. rewrite D in At.
  destruct (has_home _ _ _) in At; [|discriminate]. injection At as <-. exact Range.
Qed.
