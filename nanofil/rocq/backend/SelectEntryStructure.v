(** The entry checker visits every [[temporary]], including values
    the body will define later. Allocation keeps their slots clear of
    the saved words. The checker still rejects an extended floating-point
    value that needs a physical home. *)
From Stdlib Require Import String List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Semantics Validate.
From Nanofil Require IRNotation.
From Backend Require Import Plan Abi Layout Regs Located LocatedAllocation Amd64Word Amd64Frame
  Amd64Survives Amd64StaticUsesLines Amd64EmitFrame Amd64AuditInterface Amd64Compiled Amd64AuditCompiler
  SelectRep SelectInstall SelectHomes SelectDriver SelectBodyShim.
From Backend Require Encode Gimso Amd64EmitAllocation Amd64AllocatedClasses Amd64WordCompiler
  RegsProof LocatedSlots LocatedFrameDemand SelectVariadicDepth SelectFrameEncoding SelectPollLayout
  SelectFamilies SelectLocalStructure SelectRuntime SelectRetained SelectMapEntry SelectBodyEntry.
Import ListNotations.
Local Open Scope Z_scope.

Lemma words f : 0 <= stack_words f.
Proof.
  exact (proj1 (SelectVariadicDepth.spill_bound (map word_class (fast_params (fn_params f)))
    (form_short_regs Registers) 0 0 O (Nat.le_0_l _) ltac:(lia))).
Qed.

Local Lemma apart_words d q : d mod 8 = 0 -> q mod 8 = 0 -> d <> q -> apart d q = true.
Proof.
  intros D Q N. apply Z.mod_divide in D as [i I]; [|lia]. apply Z.mod_divide in Q as [j J]; [|lia].
  unfold apart. rewrite orb_true_iff,!Z.leb_le. lia.
Qed.

Lemma clear_slot rc count k d : frame_ready rc count -> frame_encodable (rc_cx rc) ->
  k <> KThread -> slot (rc_cx rc) k = Some d -> spare rc d = true.
Proof.
  intros Ready Fits Other At. destruct (slot_usable _ _ _ _ Ready Other At) as [[Range Align] [Thread Saves]].
  pose proof (base_bounds _ _ Ready) as Bounds. pose proof (thread_at _ _ Ready) as T.
  unfold spare,slot_test. rewrite T,!andb_true_iff,!Z.leb_le,Z.eqb_eq,fits_signed_iff.
  change (size_modulus S32 / 2) with 2147483648. unfold frame_encodable in Fits. unfold depth.
  split; [split|].
  - split; [lia|]. apply apart_words; [exact Align| |exact Thread]. exact (proj2 (word_bounds _ _ Ready _ _ T)).
  - apply forallb_forall. intros [r q] S. apply apart_words; [exact Align| |].
    + exact (proj2 (proj1 (save_bounds _ _ Ready _ _ S))).
    + cbn [snd]. intro E. subst q. exact (Saves r S).
  - apply orb_true_iff. right. unfold apart. rewrite andb_true_iff,!orb_true_iff,!Z.leb_le. lia.
Qed.

Local Lemma source f n k : In (n,k) (function_temps f) -> k <> P -> In (n,k) (temp_defs f).
Proof.
  unfold function_temps,body_params,temp_defs. destruct (variadic_func f); [|auto].
  rewrite map_app,!in_app_iff. cbn [map In fst snd]. intuition congruence.
Qed.

Section Function.
Context (md : Syntax.module) (sy : symbols) (f : func) (pl : plan) (rc : rctx).
Hypothesis V : valid md = Some true.
Hypothesis M : In (IFunc f) md.
Hypothesis L : lower_function sy f = Some pl.
Hypothesis C : allocated_context sy f pl = Some rc.

(** The register validator allows only integers and pointers in general
    registers. The other materialized values have a slot, even when
    their class takes more than one word. *)
Local Lemma floating n k : In (n,k) (function_temps f) ->
  (k = Single \/ k = Double \/ k = Extended) ->
  nm_find n (rc_reg rc) = None /\ exists d, slot (rc_cx rc) (KTmp n) = Some d.
Proof.
  intros I K. assert (D : In (n,k) (temp_defs f)) by (apply source; [exact I|intuition congruence]).
  assert (Value : proof_class k = false) by (destruct K as [->|[->| ->]]; reflexivity).
  destruct (Amd64WordCompiler.chosen_registers _ _ _ _ (LocatedSlots.slot_context _ _ _ _ C))
    as (tm & cm & ns & count & rm & Numbers & _ & Pass & Eq).
  pose proof (Amd64AllocatedClasses.validated_value_index _ _ _ _ V M D Value) as Index.
  fold (Amd64EmitAllocation.numbering f) in Index. rewrite Numbers in Index.
  destruct Index as (i & Id & _ & _ & Class).
  pose proof (assigned_registers _ sy pl _ _ _ _ rm (rc_framed rc) _ _ Numbers Id) as Reg.
  pose proof (proj2 (assigned_home _ _ _ _ _ _ _ _ _ (rc_framed rc) _ _ V M L Numbers Pass D Value)) as Home.
  rewrite <- Eq in Reg,Home. unfold usable_home in Home. rewrite Reg in Home |- *.
  destruct (zmap_find_nat i rm) as [r|] eqn:R.
  - pose proof (RegsProof.valid_alloc_classes_eligible _ _ _ _ _ _ Pass R). intuition congruence.
  - destruct Home as (d & At & _). split; [reflexivity|now exists d].
Qed.

Lemma homes : frame_encodable (rc_cx rc) ->
  (free_homes rc (allocated_placement f pl rc) = true <->
    forall n, In (n,Extended) (function_temps f) -> ~ LocatedFrameDemand.keep f pl n).
Proof.
  intro Fits. pose proof (SelectPollLayout.ready _ _ _ _ _ V M L C) as Ready.
  unfold free_homes. rewrite forallb_forall. split.
  - intros All n I Kept. specialize (All (n,Extended) I). apply andb_true_iff in All as [H _].
    destruct (floating n Extended I ltac:(auto)) as [Reg [d Slot]].
    cbn [allocated_placement pm_home] in H. unfold temp_home in H. unfold LocatedFrameDemand.keep in Kept.
    rewrite Kept in H. cbn [key_pm_loc] in H. rewrite Reg,Slot in H. discriminate.
  - intros Narrow [n k] I. change (In (n,k) (function_temps f)) in I.
    cbn [allocated_placement pm_home pm_lower]. unfold temp_home,lower_home.
    destruct (has_home _ _ _) eqn:Kept; [|destruct k; reflexivity].
    assert (Kind : k = W \/ k = Syntax.L \/ k = P \/ k = Single \/ k = Double).
    { pose proof (LocatedFrameDemand.proof_absent _ _ _ k (valid_function_temps _ _ V M) Kept) as Proof.
      destruct k; try tauto. exfalso. exact (Narrow n I Kept). }
    apply andb_true_iff. split.
    + cbn [key_pm_loc]. destruct (nm_find n (rc_reg rc)) eqn:Reg.
      * destruct Kind as [->|[->|[->|Float]]]; try reflexivity.
        rewrite (proj1 (floating _ _ I ltac:(tauto))) in Reg. discriminate.
      * destruct (slot (rc_cx rc) (KTmp n)) eqn:S; [|reflexivity].
        pose proof (clear_slot _ _ (KTmp n) _ Ready Fits ltac:(discriminate) S) as Clear.
        destruct Kind as [->|[->|[->|[->| ->]]]]; exact Clear.
    + destruct k; try reflexivity. destruct (slot (rc_cx rc) (KLower (KTmp n))) eqn:S; [|reflexivity].
      exact (clear_slot _ _ (KLower (KTmp n)) _ Ready Fits ltac:(discriminate) S).
Qed.
End Function.

(** A variadic call adds a snapshot pointer to the incoming arguments.
    The shim must leave each incoming [[lower]] in place until the
    prologue has copied it to its root slot. *)
Definition variadic_image f pl rc :=
  match body_image f pl rc, shim_regs (private_body f) Original (shim f pl rc) with
  | Some im, Some rs =>
      let src := SelectRetained.body_sources f in
      saved_image rc im && origin_image f rc im && SelectMapEntry.check_entry_slots rc pl im src &&
      parameters im (allocated_placement f pl rc) src (incoming_registers pl) &&
      forallb (fun entry => unchanged_lower rs (snd entry)) src
  | _,_ => false end.

Definition remaining f pl rc := pl_return pl = Registers /\
  (forall n, In (n,Extended) (function_temps f) -> ~ LocatedFrameDemand.keep f pl n) /\
  SelectLocalStructure.ordered f = true /\
  (if variadic_func f then SelectRuntime.local_target f rc && variadic_image f pl rc
   else checked_image f pl rc) = true.

Lemma reduced md sy f pl rc : valid md = Some true -> In (IFunc f) md ->
  lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  0 <= depth rc -> fits_signed S32 (depth rc) = true ->
  (SelectFamilies.entry_ok f pl rc = true \/ SelectBodyEntry.body_ok f pl rc = true <-> remaining f pl rc).
Proof.
  intros V M L C Pos Fit. destruct (Amd64EmitAllocation.validated_entry _ _ V M) as ([b ph xs j] & bs & B & Ph).
  cbn [b_phis] in Ph. subst ph.
  assert (Fits : frame_encodable (rc_cx rc)) by (apply fits_signed_iff in Fit; exact (Z.lt_le_incl _ _ (proj2 Fit))).
  unfold SelectFamilies.entry_ok,SelectBodyEntry.body_ok,remaining,variadic_image.
  rewrite (SelectLocalStructure.reduced _ _ _ _ _ V M L C Fits), (SelectLocalStructure.entry_order _ _ V M).
  rewrite B, <- (homes _ _ _ _ _ V M L C Fits). destruct (pl_return pl) as [|n]; [|intuition discriminate].
  rewrite (proj2 (Z.leb_le _ _) Pos),Fit,(proj2 (Z.leb_le _ _) (words f)),(proj2 (Z.leb_le _ _) (words (private_body f))).
  destruct (variadic_func f), (body_image f pl rc), (shim_regs (private_body f) Original (shim f pl rc));
    cbn [negb andb]; rewrite ?andb_false_r, ?andb_true_r, ?andb_true_iff; intuition discriminate.
Qed.

Theorem entry md code rest obj f pl rc borrowed enabled i act :
  valid md = Some true -> Gimso.compiles_to_amd64 md code -> Encode.encode_lines rest code = inl obj ->
  In (IFunc f) md -> lower_function (module_symbols md) f = Some pl ->
  allocated_context (module_symbols md) f pl = Some rc -> act = Entry \/ act = PrivateEntry ->
  (SelectFamilies.family_with borrowed enabled md (Item i f pl rc act) = true <-> remaining f pl rc).
Proof.
  intros V Built Enc M L C Kind.
  destruct (SelectFrameEncoding.compiled _ _ _ _ _ V Built Enc M) as (p & r & Low & Context & [Pos _] & Fit & _).
  rewrite L in Low. injection Low as <-. rewrite C in Context. injection Context as <-.
  rewrite <- (reduced _ _ _ _ _ V M L C Pos Fit). split.
  - intro Ok. exact (SelectFamilies.entry_forms _ _ _ _ _ _ _ _ Ok Kind).
  - intros Ok. assert (H : (SelectFamilies.fam_entry (Item i f pl rc act) || SelectFamilies.fam_body (Item i f pl rc act)) = true).
    { apply orb_true_iff. destruct Kind as [->| ->]; exact Ok. }
    unfold SelectFamilies.family_with. rewrite H. reflexivity.
Qed.

(** A function can widen a double without passing an extended value
    across the ABI. The object encodes and the argument image checks,
    but the entry checker rejects the new temporary's slot. *)
Section Wide.
Import IRNotation.
Local Open Scope string_scope.
Let f := ir_fn{ "export" "ext"(Double %"x") -> RVoid {
  @"start": %"wide" : Extended = (ExtF Double) %"x" => ret void
} }.
Let md := [IFunc f].
Let sy := module_symbols md.
Example extended_slot : valid md = Some true /\
  (match force_pieces (module_code_allocated md) with
   | Some os => match Encode.encode_lines false (output_lines os) with inl _ => true | _ => false end
   | None => false end) = true /\
  (match lower_function sy f with
   | Some pl => match allocated_context sy f pl with
     | Some rc => Some (checked_image f pl rc,free_homes rc (allocated_placement f pl rc),SelectFamilies.entry_ok f pl rc)
     | None => None end
   | None => None end) = Some (true,false,false).
Proof. vm_compute. auto. Qed.
End Wide.
