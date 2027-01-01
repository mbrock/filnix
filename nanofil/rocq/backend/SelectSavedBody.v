(** The buffered convention leaves one fewer register for arguments.
    The machine checker accounts for that register with an extra word.
    The IR still binds the original parameters to the caller's values,
    so we pair those names directly with the buffered locations. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Validate.
From Backend Require Import Asm Plan Abi Layout Emit Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Asm Amd64Flow Amd64Procedure Amd64AuditWorld Amd64AuditInterface Amd64AuditCompiler
  Amd64StaticUsesLines Amd64Survives Amd64File Located LocatedAllocation Gimso SelectRep
  SelectFile SelectFragment SelectEntry ResultArea SelectBuffer Amd64EmitFrame Amd64Labels
  Amd64EmitListing SelectTerms SelectInstall SelectHomes SelectFunctionRoot Amd64Checks.
From Backend Require SelectSavedOpen SelectSavedBuffer SelectSavedCall SetjmpExit SelectRuntime ResultRow.
Import ListNotations.
Local Open Scope Z_scope.
Module B := SelectSavedBuffer.
Module R := SelectRuntime.

Definition actual f n := sources (fn_params f)
  (fst (fst (typed_locations (fast_params (fn_params f)) (Buffer n)))) [].
Definition bank c ro := World (entry c) (call_memory c) ro (fun _ => CNone).
Definition lower w c K ro loc cap := exists lw, incoming (bank c ro) loc = Some lw /\
  R.home_lower w K (call_memory c) ro (entry c) lw cap.

(** The admitted pointer keeps its object or its function header.
    The register or stack word tells us which lower the machine saw. *)
Lemma argument_lower w c n K ro p lw :
  root (R.function_lower w) c n K (WPtr p) ->
  selection_root (R.function_lower w) (call_memory c) ro lw (ptr_cap p) ->
  R.home_lower w K (call_memory c) ro (entry c) lw (ptr_cap p).
Proof.
  unfold root. generalize (ptr_cap p). intros cap Kept [Native|(f & -> & Pin)].
  - left. left. split; [exact Native|]. destruct Native as [|b obj Found]; [now left|].
    right. exists b. split; [reflexivity|]. unfold object_cap in Kept.
    destruct (ro b); destruct Kept as (o & _ & Keep); exact Keep.
  - destruct Kept as (b & Addr & Header & _). assert (b = lw) by congruence. subst b.
    right. left. exists f. auto.
Qed.

Lemma packet w c n K ro auth ps xs ls src e :
  let u := World (entry c) (call_memory c) ro auth in
  arguments (R.function_lower w) u ps xs ls -> Forall (root (R.function_lower w) c n K) xs ->
  (forall y short r, In (Wf L (SrcSlot (KLower (KTmp y))), LocReg short) (combine (fast_params ps) ls) ->
    sized_register S64 (reg (reg64 short)) = Some r ->
    selection_root (R.function_lower w) (call_memory c) ro (root_word u r) (auth r)) ->
  paired (bank c ro) (lower w c K ro) src e -> paired (bank c ro) (lower w c K ro) (sources ps ls src)
    (fold_left (fun e px => put (snd (fst px)) (snd px) e) (combine ps xs) e).
Proof.
  intro u. revert xs ls src e. induction ps as [|[k y] ps IH]; intros [|x xs] ls src e H Used Roots Old;
    try contradiction; try solve [destruct k; contradiction]; [now destruct ls|].
  inversion Used as [|? ? Keep Rest]; subst. destruct k,x,ls as [|loc ls]; try contradiction;
    try solve [apply IH; [exact (proj2 H)|exact Rest|intros a short r InT; apply (Roots a short r); now right|
      apply paired_put; [assumption|exact (proj1 H)]]].
  destruct ls as [|low ls]; [contradiction|]. destruct H as (A & D & Tail).
  apply IH; [exact Tail|exact Rest| |apply paired_put; [exact Old|split; [exact A|]]].
  - intros a short r InT. apply (Roots a short r). right. now right.
  - destruct low as [short|x|i]; [|contradiction|].
    + cbn [incoming_cap] in D. destruct (sized_register S64 (reg (reg64 short))) as [r|] eqn:Reg; [|contradiction].
      exists (root_word u r). split; [cbn [incoming]; now rewrite Reg|].
      apply (argument_lower _ _ _ _ _ _ _ Keep). rewrite D. apply (Roots y short r); [right; now left|exact Reg].
    + eexists. split; [reflexivity|]. exact (argument_lower _ _ _ _ _ _ _ Keep D).
Qed.

(** A framed function publishes its own origin, even though the
    argument moves read the shifted register bank. An unframed
    function needs no address for that label. *)
Lemma published rt rc c im v : origin_image (call_function c) rc im = true ->
  (rc_framed rc = true -> exists p, symbol_address rt (origin_label (cx_name (rc_cx rc)) "c"%string) = Some p /\
    0 <= p < size_modulus S64) -> agrees rt rc (B.view c) im v -> origin_set rt (call_function c) rc (entry c) v.
Proof.
  intros Test Addr A Framed. destruct (Addr Framed) as (p & Symbol & Bound).
  unfold origin_image,slot_test in Test. rewrite Framed in Test. cbn [negb orb] in Test.
  rewrite !andb_true_iff,String.eqb_eq,!Z.leb_le,Z.eqb_eq in Test.
  destruct Test as [[Name [[Lo Hi] Al]] Src]. apply same_source_eq in Src.
  pose proof (slot_at _ _ _ _ _ A (cx_base (rc_cx rc) - 8) ltac:(lia) Al) as Eq.
  rewrite Src in Eq. cbn [value_of] in Eq. rewrite Symbol,wrap_small in Eq by assumption.
  rewrite <- Name,Symbol. unfold contents,at_slot in Eq. unfold frame_link,at_slot.
  replace (stack (entry c) - 8 - cx_base (rc_cx rc) + 8) with
    (stack (entry c) - 8 - (cx_base (rc_cx rc) - 8)) by lia. now rewrite <- Eq.
Qed.

Definition initial_store rt c n pl rc im := let f := call_function c in
  seed rt (B.view c) im (allocated_placement f pl rc) (actual f n) (bindings f (call_arguments c)).

Definition represented w c K ro cap lw := R.home_lower w K (call_memory c) ro (entry c) lw cap.

(** The store uses the original function's allocation. Only the
    physical sources of the incoming words follow the buffered ABI. *)
Lemma installed w rt c n K ro pl rc im v :
  let f := call_function c in let pm := allocated_placement f pl rc in
  let st := initial_store rt c n pl rc im in
  paired (bank c ro) (lower w c K ro) (actual f n) (bindings f (call_arguments c)) ->
  parameters im pm (actual f n) (incoming_registers pl) = true -> free_homes rc pm = true ->
  agrees rt rc (B.view c) im v -> homes pm rc (entry c) st v /\ installed_bits (represented w c K ro) pm (entry c) st v.
Proof.
  intros f pm st Pair Params Free A.
  refine (seed_homes rt (B.view c) im pm _ _ (bank c ro) (bounds (from_plan pl (rc_cx rc)))
    eq_refl _ Pair Params (represented w c K ro) _ rc v A _).
  - intros loc cap src From _ (lw & Bits & Root).
    rewrite (location_value rt (B.view c) (bank c ro) _ _ eq_refl From) in Bits. now injection Bits as ->.
  - intros y k h Member Occ. pose proof (free_at _ _ _ _ _ Free Member Occ) as T.
    destruct h; [| |exact I]; cbn [free_home] in T; [destruct k; discriminate || auto|].
    apply andb_true_iff in T as [Kind Spare]. split; [destruct k; discriminate || auto 6|].
    unfold spare,slot_test in Spare. rewrite !andb_true_iff,!Z.leb_le,Z.eqb_eq in Spare. tauto.
Qed.

(** A local caller has already paired each pointer with its physical
    lower. The stack check needs only space for the prologue. A public
    caller supplies both facts through its admission contract. *)
Definition prepared w lend md c n K ro pl rc :=
  let f := call_function c in
  valid md = Some true /\ In (IFunc f) md /\ 0 <= n /\ pl_return pl = Buffer n /\ loan lend c n /\
  paired (bank c ro) (lower w c K ro) (actual f n) (bindings f (call_arguments c)) /\
  exists auth regs, frame_space (R.function_lower w) (CallBounds (depth rc + 8 + 16) regs)
    (World (entry c) (call_memory c) ro auth).

Lemma public w lend md c n K ro pl rc : let sy := module_symbols md in let f := call_function c in
  admit (R.function_lower w) lend md c n K ro -> lower_function sy f = Some pl ->
  allocated_context sy f pl = Some rc -> prepared w lend md c n K ro pl rc.
Proof.
  intros sy f Admit Low Alloc.
  destruct (shape _ _ _ _ _ _ _ Admit) as (ks & _ & Large).
  assert (Count : 0 <= n) by (destruct Large as [E|[E|[E|[]]]]; injection E; lia).
  destruct Admit as (V & Member & Var & Loan & _ & Roots & _ & p & r & auth & Plan & Context & Ret & _ & Place & Room & Back & Args).
  fold sy f in Plan,Context. assert (p = pl) by congruence. subst p. assert (r = rc) by congruence. subst r.
  split; [exact V|]. split; [exact Member|]. split; [exact Count|]. split; [exact Ret|]. split; [exact Loan|]. split.
  - refine (packet w c n K ro auth _ _ _ [] [] Args Roots _ (fun _ => I)).
    intros y short reg Pair Reg. apply (call_roots _ _ Place). apply incoming_register_spec.
    exists y,short. split; [|exact Reg]. rewrite Ret,(lowered_words _ _ _ Low).
    unfold body_params. fold f in Var. now rewrite Var.
  - exists auth,(incoming_registers pl). split; [exact Place|now split].
Qed.

(** The entry leaves the located machine at the original first block.
    Its store already loads the arguments before the first push. The
    machine reaches those homes only after the last argument move. *)
Theorem emitted {rt code} (a : addresses rt code) {result : FileCall.exit_contract}
    w lend md c n K ro pl rc im ge pc b bs cs fuel :
  let f := call_function c in let s := entry c in let sy := module_symbols md in
  let pm := allocated_placement f pl rc in let st := initial_store rt c n pl rc im in
  let l := entry_state f st b cs (call_memory c) fuel in
  prepared w lend md c n K ro pl rc -> lower_function sy f = Some pl ->
  allocated_context sy f pl = Some rc -> fn_blocks f = b::bs -> fits_signed S32 (depth rc) = true ->
  (forall name, In name (symbolic_labels (allocated_tail f pl rc)) -> exists p, symbol_address rt name = Some p) ->
  (rc_framed rc = true -> exists p, symbol_address rt (origin_label (cx_name (rc_cx rc)) "c"%string) = Some p /\
    0 <= p < size_modulus S64) ->
  B.image_for f pl rc = Some im -> B.checked rc im = true -> origin_image f rc im = true ->
  parameters im pm (actual f n) (incoming_registers pl) = true -> free_homes rc pm = true ->
  paired (bank c ro) (lower w c K ro) (actual f n) (bindings f (call_arguments c)) /\
  loaded (function_placement sy f) (bindings f (call_arguments c)) st /\
  fragment result a (B.view c) ge (allocated_layout sy) (fun dst next v => dst = None /\ next = l /\
    mapped v = mapped s /\ untouched s v /\ origin_set rt f rc s v /\ active md s l v /\
    SetjmpExit.returns_at rc s v (base c) /\ installed_bits (represented w c K ro) pm s st v /\
    agrees rt rc (B.view c) im v) (rentry_lines rc (entry_plan f pl)) pc l (call_machine c).
Proof.
  intros f s sy pm st l Admit Low Alloc Blocks Fits Names Addr Run Test Origin Params Free.
  destruct Admit as (V & Member & Count & Ret & Loan & Pair & auth & regs & Place & Room & Back).
  split; [exact Pair|]. split.
  { unfold function_placement. rewrite Low,Alloc.
    exact (seed_loaded rt (B.view c) im pm _ _ (bank c ro) (bounds (from_plan pl (rc_cx rc))) eq_refl _ Pair Params). }
  set (u := World s (call_memory c) ro auth). set (bound := CallBounds (depth rc + 8 + 16) regs).
  assert (Space : frame_space (R.function_lower w) bound u) by (split; [exact Place|now split]).
  pose proof (image_range rc (B.view c) u regs eq_refl Place) as Range.
  change (depth rc + 24 <= stack s /\ stack s + 8 <= size_modulus S64 /\ tls s + 24 <= size_modulus S64 /\
    (tls s + 24 <= stack s - depth rc - 24 \/ stack s + 8 <= tls s)) in Range.
  pose proof Range as (Size & Top & Thread & Apart).
  change (limit s < stack s - (depth rc + 8 + 16) + 16) in Room.
  destruct (base_bounds _ _ (context_frame _ _ _ _ _ V Member Low Alloc)) as [Cnt Base].
  fold (depth rc) in Base. assert (Pos : 0 <= depth rc) by lia.
  assert (Inputs : entry_inputs (call_function (B.view c)) s).
  { change (entry_inputs (B.shifted f) s). unfold entry_inputs. rewrite (B.locations f n).
    intros i [Bad|I]; [discriminate|]. destruct (below_result _ _ _ _ Loan I) as [Nat End].
    pose proof (ceiling _ _ _ Loan). fold s in End. split; [exact Nat|]. split; [lia|].
    intros x Inside. apply (SelectBuffer.readable _ _ _ Loan). fold s. lia. }
  rewrite <- (firstn_skipn 7 (rentry_lines rc (entry_plan f pl))).
  apply (SelectSavedOpen.prefix a c ge (allocated_layout sy) l rc pl n _ _ pc Ret Pos Fits
    ltac:(fold s; lia) Top Thread ltac:(fold s; lia) ltac:(fold s; lia)).
  - intros x X. destruct Back as (_ & _ & Map). apply Map.
    change (limit s - stack_slack <= x < stack s + 8 \/ tls s <= x < tls s + 24).
    fold s in X. unfold stack_slack. lia.
  - intros t Open.
    assert (Moves : installs rt rc (B.view c) (agrees rt rc (B.view c) im) (B.rows f pl rc) t).
    { refine (compute_correct rt rc (B.view c) Pos Range _ _ _ (start_image Original) im t _ Names Run _ (fun _ A => A)).
      - intros i I. destruct (Inputs i I) as (Nat & High & Read).
        split; [exact Nat|]. split; [exact High|]. intros x X. exact (proj2 (Read x X)).
      - apply (opened_agrees rt rc (B.view c) Pos Range Original s t); [repeat split; reflexivity|exact Open]. }
    apply preserve_caller in Moves.
    + apply (incoming_steps a (B.view c) ge (allocated_layout sy) l u rc bound eq_refl Space eq_refl Inputs _ _ _ _ _ Moves).
      * exact (opened_map _ _ _ Open).
      * intros v [A Keep] Map. unfold B.checked in Test. apply andb_true_iff in Test as [Saved _].
        pose proof (proj2 (saved_correct rt rc (B.view c) im Saved Size Top Apart) v A) as Frame.
        destruct (installed w rt c n K ro pl rc im v Pair Params Free A) as [Homes Bits].
        split; [reflexivity|]. split; [reflexivity|]. split; [exact Map|]. split; [exact Keep|].
        split; [exact (published _ _ _ _ _ Origin Addr A)|]. split.
        -- exists pl,rc. split; [exact Low|]. split; [exact Alloc|].
           change (body (function_placement sy f) rc s st v). unfold function_placement. rewrite Low,Alloc. now constructor.
        -- split; [exact (SelectSavedCall.reached _ _ _ _ _ _ _ V Member Low Alloc Ret Frame)|now split].
    + change (limit s - stack_slack <= at_slot s (depth rc)). unfold stack_slack,at_slot. lia.
    + change (untouched s t). intros x High _. rewrite (opened_bytes _ _ _ Open).
      unfold pushed. apply write_bytes_outside. cbn. unfold stack_slack in High. fold s. lia.
Qed.
