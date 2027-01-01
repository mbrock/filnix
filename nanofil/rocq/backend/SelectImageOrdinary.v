(** The ordinary entry checker follows the emitted moves to recover
    each argument's home. Once that execution succeeds, the saved
    words and origin follow from the compiler's layout. The remaining
    value checks concern the parameters and the [[root|roots]]. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Semantics Validate.
From Backend Require Import Asm Plan Abi Layout Emit Regs Amd64Word Amd64Frame
  Amd64Machine Amd64Survives Amd64StaticUsesLines Amd64AuditInterface Amd64EmitFrame
  Amd64EmitListing Amd64Labels Located LocatedAllocation SelectDriver SelectRep SelectInstall
  SelectHomes SelectImagePrefix SelectImageMoves SelectImageHeader.
From Backend Require SelectPollLayout SelectPollStep SelectFrameEncoding Gimso Encode SelectMapEntry OrderNames.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition early rc p :=
  (if has_private_entry p then let '(ls,_,_) := typed_locations (pl_incoming p) Registers in
     rtyped_incoming_acc rc true (pl_incoming p) ls [] else []) ++
  (if rc_framed rc then rlowers_zeroing (root_count p) (cx_base (rc_cx rc))
    (incoming_lower_offs (rc_cx rc) (pl_incoming p)) else []).

Definition late rc p := let '(ls,_,_) := typed_locations (pl_incoming p) Registers in
  if has_private_entry p then rpublic_incoming_acc rc (pl_incoming p) ls []
  else rtyped_incoming_acc rc false (pl_incoming p) ls [].

Local Lemma parts rc f pl count : frame_ready rc count -> pl_return pl = Registers ->
  let p := entry_plan f pl in
  suffix rc f pl = early rc p ++ header rc ++ late rc p ++ entry_snapshots (rc_cx rc) p.
Proof.
  intros Ready Ret p. assert (E : pl_return p = Registers).
  { unfold p,entry_plan,share_param_lowers. destruct (shared_flights f); exact Ret. }
  unfold suffix,transfers,rentry_lines. fold p. rewrite E. cbn [entry_regs_shift app skipn].
  unfold slot_store,with_slot. rewrite (thread_at _ _ Ready),skipn_app. unfold callee_save_stores.
  rewrite length_map,skipn_all2 by (rewrite length_map; lia).
  replace (List.length (rc_saves rc) + 1 - List.length (rc_saves rc))%nat with 1%nat by lia.
  cbn [skipn app]. unfold early,header,late,root_count. rewrite <- app_assoc.
  destruct (rc_framed rc); [now rewrite <- app_assoc|reflexivity].
Qed.

Local Lemma stable sy f pl rc : lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  let p := entry_plan f pl in frame_ready rc (root_count p) ->
  Forall (safe rc) (early rc p) /\ Forall (safe rc) (late rc p).
Proof.
  intros L C p Ready. assert (Inputs : Forall input (pl_incoming p)).
  { assert (Words : pl_incoming p = fast_params (body_params f)).
    { unfold p,entry_plan,share_param_lowers. destruct (shared_flights _); exact (lowered_words _ _ _ L). }
    rewrite Words. apply Forall_forall. intros w I. apply in_flat_map in I as ([k n] & _ & I).
    destruct k; cbn [fst snd In] in I; repeat destruct I as [<-|I]; try contradiction;
      unfold input; eexists; eexists; (split; [reflexivity|discriminate]). }
  unfold early,late. destruct (typed_locations _ _) as [[ls n] x].
  destruct (moves _ _ Ready (allocated _ _ _ _ C) _ ls [] Inputs (Forall_nil _)) as [Typed Public].
  split; [apply Forall_app; split|].
  - destruct (has_private_entry p); [apply Typed|constructor].
  - destruct (rc_framed rc); [apply zeroing; exact Ready|constructor].
  - destruct (has_private_entry p); [exact Public|apply Typed].
Qed.

Local Lemma append rc f names a b im : compute rc f names im (a ++ b) =
  match compute rc f names im a with Some mid => compute rc f names mid b | None => None end.
Proof.
  revert im. induction a; intro im; [reflexivity|]. cbn [app compute].
  destruct (transfer _ _ _ _ _); [apply IHa|reflexivity].
Qed.

(** The snapshot allocator calls a helper. The symbolic machine
    accepts no such call, so an image rules out every setjmp site. *)
Local Lemma snapshots rc f names p im : compute rc f names im (entry_snapshots (rc_cx rc) p) =
  match pl_sites p with [] => Some im | _ => None end.
Proof.
  unfold entry_snapshots. destruct (pl_sites p) as [|n ns]; [reflexivity|].
  pose proof (proj2 (OrderNames.names_present (n::ns) n) (or_introl eq_refl)) as I.
  destruct (Liveness.nsort _) as [|x xs]; [contradiction|]. cbn [setjmp_snapshots flat_map].
  rewrite <- !app_assoc,append. destruct (compute _ _ _ _ _); [|reflexivity].
  rewrite append. destruct (compute _ _ _ _ _); [|reflexivity].
  cbn [app compute]. destruct (transfer _ _ _ _ _); reflexivity.
Qed.

Definition arguments f pl rc rs := let p := entry_plan f pl in
  let names := symbolic_labels (allocated_tail f pl rc) in
  match compute rc (private_body f) names (installed rc rs) (early rc p) with
  | Some mid => compute rc (private_body f) names (publish rc mid) (late rc p)
  | None => None end.

Theorem body md code rest obj f pl rc : valid md = Some true -> Gimso.compiles_to_amd64 md code ->
  Encode.encode_lines rest code = inl obj -> In (IFunc f) md ->
  lower_function (module_symbols md) f = Some pl -> allocated_context (module_symbols md) f pl = Some rc ->
  pl_return pl = Registers ->
  exists rs, shim_regs (private_body f) Original (shim f pl rc) = Some rs /\ untouched rs /\
    body_image f pl rc = match pl_sites pl with [] => arguments f pl rc rs | _ => None end /\
    (forall im, arguments f pl rc rs = Some im -> saved_image rc im = true /\ origin_image f rc im = true).
Proof.
  intros V Built Enc M L C Ret.
  destruct (SelectFrameEncoding.compiled _ _ _ _ _ V Built Enc M) as (p & r & Low & Context & _ & _ & Fits).
  rewrite L in Low. injection Low as <-. rewrite C in Context. injection Context as <-.
  pose proof (SelectPollLayout.ready _ _ _ _ _ V M L C) as Ready.
  destruct (public _ _ _ rc L) as [rs [Shim U]]. exists rs. split; [exact Shim|]. split; [exact U|].
  assert (Keep : forall im, arguments f pl rc rs = Some im -> saved_image rc im = true /\ origin_image f rc im = true).
  { intros im. unfold arguments. destruct (compute _ _ _ _ _) as [mid|] eqn:A; [|discriminate]. intro B.
    destruct (stable _ _ _ _ L C Ready) as [Before After].
    exact (protected _ _ Ready _ _ _ _ (no_retbuf _ _ _ _ L C Ret) (SelectPollStep.context_name _ _ _ _ L C) U
      (run _ _ _ _ _ _ Before A) (run _ _ _ _ _ _ After B)). }
  assert (Image : body_image f pl rc = match pl_sites pl with [] => arguments f pl rc rs | _ => None end).
  { unfold body_image,arguments. rewrite Shim,(prefix _ _ Ready Fits _ _ _ Ret U),(parts _ _ _ _ Ready Ret),append.
    assert (Sites : pl_sites (entry_plan f pl) = pl_sites pl) by
      (unfold entry_plan,share_param_lowers; destruct (shared_flights _); reflexivity).
    destruct (compute _ _ _ _ _) as [mid|]; [|now destruct (pl_sites pl)].
    rewrite append,(install _ _ Ready _ _ _ Fits),append.
    destruct (compute _ _ _ _ _); [rewrite snapshots,Sites|]; now destruct (pl_sites pl). }
  exact (conj Image Keep).
Qed.

Lemma fixed_body f : variadic_func f = false -> private_body f = f.
Proof. intro Fixed. unfold private_body,body_params. rewrite Fixed. now destruct f. Qed.

Theorem ordinary md code rest obj f pl rc : valid md = Some true -> Gimso.compiles_to_amd64 md code ->
  Encode.encode_lines rest code = inl obj -> In (IFunc f) md ->
  lower_function (module_symbols md) f = Some pl -> allocated_context (module_symbols md) f pl = Some rc ->
  variadic_func f = false -> pl_return pl = Registers ->
  exists rs, shim_regs f Original (shim f pl rc) = Some rs /\ untouched rs /\
    final_image f pl rc = match pl_sites pl with [] => arguments f pl rc rs | _ => None end /\
    (forall im, arguments f pl rc rs = Some im -> saved_image rc im = true /\ origin_image f rc im = true) /\
    (checked_image f pl rc = true <-> pl_sites pl = [] /\ exists im, arguments f pl rc rs = Some im /\
      SelectMapEntry.check_entry_slots rc pl im (args_of f) = true /\
      parameters im (allocated_placement f pl rc) (args_of f) (incoming_registers pl) = true).
Proof.
  intros V Built Enc M L C Fixed Ret.
  destruct (body _ _ _ _ _ _ _ V Built Enc M L C Ret) as (rs & Shim & U & Image & Keep).
  unfold body_image in Image. rewrite (fixed_body _ Fixed) in Shim,Image. fold (final_image f pl rc) in Image.
  exists rs. split; [exact Shim|]. split; [exact U|]. split; [exact Image|]. split; [exact Keep|].
  unfold checked_image. rewrite Image. destruct (pl_sites pl); [|intuition discriminate].
  destruct (arguments _ _ _ _) as [im|] eqn:A.
  - destruct (Keep _ eq_refl) as [S O]. rewrite S,O. cbn [andb]. rewrite andb_true_iff.
    split; [intro H; split; [reflexivity|now exists im]|]. intros [_ [other [Eq H]]]. now injection Eq as <-.
  - split; [discriminate|intros [_ [im [E _]]]; discriminate].
Qed.
