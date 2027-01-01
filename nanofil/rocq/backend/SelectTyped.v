(** A caller supplies machine words in registers and on the stack.
    Their widths give the IR its initial argument bounds. The typing
    invariant then supplies the operands that instruction selection
    needs at every reachable point of this call. *)

From Stdlib Require Import List ZArith Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance ExternalMachine Steps Single Walk Invariant.
From Backend Require Import OpenIR OpenLocated LocatedResult LocatedBindings.
From Backend Require Import Layout Amd64Word Amd64Memory Amd64Machine Amd64AuditWorld
  Located LocatedAllocation LocatedLive LocatedNeed LocatedCuts LocatedTyped Gimso SelectRep SelectDriver.
From Backend Require SelectRuntime LocatedBindings LocatedSharedCaps.
Import ListNotations.
Local Open Scope Z_scope.

(** Both a register read and a stack read deliver a 64-bit word. *)
Lemma incoming_range w loc x : incoming w loc = Some x -> 0 <= x < 2^64.
Proof.
  destruct loc; cbn [incoming]; try discriminate.
  - destruct (Amd64Asm.sized_register _ _) eqn:R; [|discriminate].
    intros [= <-]. apply get_reg_range.
  - intros [= <-]. apply read_at_range.
Qed.

(** Validation gives each parameter its own name. Binding the rest of
    the packet therefore leaves both the location and the value of
    this parameter available for inspection. *)
Lemma source_keep n ps : ~ In n (map snd ps) -> forall ls src,
  lookup n (sources ps ls src) = lookup n src.
Proof.
  induction ps as [|[k y] ps IH]; intros Fresh [|a ls] src; try reflexivity; [now destruct k|].
  assert (Diff : name_eqb n y = false) by (apply Bool.not_true_is_false; intro E; apply name_eqb_true in E; apply Fresh; now left).
  specialize (IH ltac:(intro Bad; apply Fresh; now right)).
  destruct k; try destruct ls; cbn [sources]; now rewrite IH,lookup_put_name,Diff.
Qed.

Lemma binding_keep n (ps : list (class * name)) : ~ In n (map snd ps) -> forall (xs : list word) (e : env),
  lookup n (fold_left (fun e px => put (snd (fst px)) (snd px) e) (combine ps xs) e) = lookup n e.
Proof.
  induction ps as [|[k y] ps IH]; intros Fresh [|x xs] e; try reflexivity.
  assert (Diff : name_eqb n y = false) by (apply Bool.not_true_is_false; intro E; apply name_eqb_true in E; apply Fresh; now left).
  specialize (IH ltac:(intro Bad; apply Fresh; now right)).
  cbn [combine fold_left snd fst]. now rewrite IH,lookup_put_name,Diff.
Qed.

Lemma input_size f : length (inputs f) = length (Abi.fast_params (fn_params f)).
Proof.
  assert (Bank : forall ks rs x s, length (fst (fst (bank_locations ks rs x s))) = length ks).
  { induction ks as [|k ks IH]; intros rs x s; [reflexivity|]. cbn [bank_locations].
    destruct (float_class k); [destruct (x <? _)|destruct rs];
      match goal with |- context [bank_locations ks ?r ?a ?b] => specialize (IH r a b); destruct (bank_locations ks r a b) as [[ls ?] ?] end;
      cbn in *; now rewrite IH. }
  unfold inputs,typed_locations. now rewrite Bank,length_map.
Qed.

(** A pointer uses two words. Its address fits in a machine word even
    when the collector has changed the other word to the free singleton. *)
Lemma paired_bounds w root ps xs ls src e : NoDup (map snd ps) -> length ls = length (Abi.fast_params ps) ->
  Forall2 (fun p x => word_at_class (fst p) x = Some x) ps xs ->
  paired w root (sources ps ls src) (fold_left (fun e px => put (snd (fst px)) (snd px) e) (combine ps xs) e) ->
  pointer_arguments xs /\
  Forall2 (fun k x => canonical k x /\ match x with WLimit _ _ => False | _ => True end)
    (map fst ps) xs.
Proof.
  intros Names Len Classes. revert ls src e Names Len.
  induction Classes as [|[k n] x ps xs Class Rest IH]; intros ls src e Names Len Pair; [split; constructor|].
  inversion Names as [|? ? Fresh Tail]; subst.
  assert (Self : name_eqb n n = true) by (apply name_eqb_true; reflexivity).
  pose proof (Pair n) as Head. cbn [combine fold_left fst snd] in Head,Pair.
  destruct ls as [|a ls]; [destruct k; discriminate|].
  destruct k.
  3: { destruct ls as [|low ls]; [discriminate|].
       cbn [sources] in Head,Pair. rewrite source_keep,binding_keep,!lookup_put_name,Self in Head by assumption.
       destruct (IH _ _ _ Tail ltac:(now inversion Len) Pair) as [Ptr A]. destruct x; try contradiction.
       destruct Head as [Addr _]. split; constructor; [exact (incoming_range _ _ _ Addr)|exact Ptr|now split|exact A]. }
  all: cbn [sources] in Head,Pair; rewrite source_keep,binding_keep,!lookup_put_name,Self in Head by assumption.
  all: destruct (IH _ _ _ Tail ltac:(now inversion Len) Pair) as [Ptr A]; destruct x; try contradiction.
  all: split; constructor; try assumption; try exact I.
  all: split; [|exact I].
  all: cbn [describes] in Head; try solve [exact (incoming_range _ _ _ Head)].
  all: unfold incoming_float in Head; match type of Head with context [option_map _ ?v] => destruct v end;
    [|discriminate]; injection Head as <-; apply wrap_range.
Qed.

Lemma argument_bounds w md c : validated md -> SelectRuntime.ready w md c ->
  In (IFunc (call_function c)) md /\ pointer_arguments (call_arguments c) /\
  Forall2 (fun k x => canonical k x /\ match x with WLimit _ _ => False | _ => True end)
    (map fst (fn_params (call_function c))) (call_arguments c).
Proof.
  intros V Ready. destruct (SelectRuntime.initial_packet _ _ _ Ready) as (K & ro & Pair).
  destruct (SelectRuntime.initial_call _ _ _ Ready) as [[M _] [Classes _]]. split; [exact M|].
  unfold SelectRuntime.public_packet in Pair. cbn zeta in Pair.
  eapply paired_bounds; [|apply input_size|exact Classes|exact Pair].
  pose proof (Validate.valid_temp_names _ _ V M) as Names. unfold Validate.temp_defs in Names.
  rewrite map_app,map_map in Names. now apply NoDup_app_remove_r in Names.
Qed.

Lemma packet_accepts k x : result_word k x -> accepts k x.
Proof. intros [C [B _]]. apply accept_form. destruct k,x; first [exact C|exact B]. Qed.

Lemma import_form md f r o ys e e' D : Validate.valid md = Some true -> In (IFunc f) md ->
  incl (destinations r) (function_temps f) -> LocatedBindings.bindings f e -> present e D ->
  result_packet r o ys -> returned_env r o e = Some e' ->
  LocatedBindings.bindings f e' /\ present e' (extend D (result_names r)).
Proof.
  intros V M K B P Packet Bind. destruct r as [|d k|ds],o; try contradiction.
  - exact (returned_form _ _ CVoid [] _ _ _ V M K B P (or_introl eq_refl) Bind).
  - destruct Packet as [_ X]. eapply (returned_form _ _ (CResult d k) [_] _ _ _ V M K B P); [|exact Bind].
    right. constructor; [now apply packet_accepts|constructor].
  - destruct Packet as [-> A]. apply Forall2_impl with (R2 := accepts) in A; [|exact packet_accepts].
    destruct xs as [|x [|y tail]].
    + destruct ds; [|discriminate]. injection Bind as <-. split; auto. intros n [N|[]]. auto.
    + destruct ds as [|[d k] [|z ds]]; try discriminate. inversion A; subst.
      exact (returned_form _ _ (CResult d k) [x] _ _ _ V M K B P (or_intror A) Bind).
    + exact (returned_form _ _ (CTuple ds) (x::y::tail) _ _ _ V M K B P (or_intror A) Bind).
Qed.

Lemma import_step md ge c d : validated md -> ge_module ge = md -> canonical_environment ge ->
  canonical_memory (c_mem c) -> state_form md c -> open_step LinkedIR.E_boundary ge c d ->
  canonical_memory (c_mem d) /\ state_form md d.
Proof.
  intros V G Env Bytes Old Step. destruct Step as [c d S|c site xs o m' e Site Args Safe Bind].
  - split; [eapply LocatedMemory.memory_step|eapply LocatedBindings.state_step]; eassumption.
  - destruct Safe as [Mem [ys Packet] _ _ _].
    split; [exact Mem|]. destruct Old as (Stack & M & B & D & R & Pr).
    destruct (site_instruction _ _ _ Site) as (_ & i & At & Kind).
    split; [exact Stack|]. rewrite At in R.
    pose proof (LocatedSharedCaps.route_ready _ _ _ _ _ _ V M R (instr _ _ i _ _)) as Next.
    assert (Defs : incl (Validate.inst_temp_defs i) (function_temps (fr_fn (c_frame c)))).
    { inversion R as [| |b k ins F Reach K Bound Scope]; subst.
      intros z Z. apply inventory_in. apply in_or_app. right. apply in_flat_map. exists b.
      split; [exact (proj1 (find_block_in _ _ _ F))|]. apply in_or_app. right. apply in_flat_map.
      exists i. split; [exact (nth_error_In _ _ (proj1 (skipn_cons _ _ _ _ _ K)))|exact Z]. }
    destruct Kind as [->|[q ->]]; rewrite ?call_defs, ?raw_call_defs in Next;
      destruct (import_form _ _ (site_result site) _ _ _ _ _ V M Defs B Pr Packet Bind) as [Form Present];
      exact (conj M (conj Form (ex_intro _ _ (conj Next Present)))).
Qed.

(** The type proof needs the named arguments and the initial memory.
    The caller may also supply extra words for the [[snapshot]]. *)
Definition inputs_ok md c := In (IFunc (call_function c)) md /\ canonical_memory (call_memory c) /\
  pointer_arguments (call_arguments c) /\ canonical_args (call_function c) (call_arguments c).

(** A fixed call supplies exactly as many arguments as the function names. *)
Lemma fixed_inputs w md c : validated md -> SelectRuntime.ready w md c -> inputs_ok md c.
Proof.
  intros V Ready. destruct (argument_bounds _ _ _ V Ready) as (M & Ptr & A).
  split; [exact M|]. split; [exact (SelectRuntime.initial_bytes w md c Ready)|]. split; [exact Ptr|].
  unfold canonical_args. pose proof (Forall2_length A) as Len. rewrite length_map in Len.
  rewrite firstn_all2; [exact A|now rewrite Len].
Qed.

(** The IR preserves the types of the bindings as execution passes from
    one function to another. *)
Theorem bindings_inputs md : validated md ->
  forall ge c fuel init first,
  program_environment md ge -> inputs_ok md c ->
  starts (layout_of md) (call_function c) (call_arguments c) (call_memory c) fuel init first ->
  forall state, open_reachable LinkedIR.E_boundary ge init state -> LocatedBindings.state_form md state.
Proof.
  intros V ge c fuel init first [G Env] (M & Mem & Ptr & A) Start.
  assert (Initial : state_form md init).
  { refine (bindings_run md ge _ _ _ fuel init V G M Env Mem Ptr A _ init (rt_refl _ _ _)).
    destruct Start as (fr & st & F & _ & Init & _). now exists fr. }
  intros state Run. enough (canonical_memory (c_mem state) /\ state_form md state) by tauto.
  assert (Bytes : canonical_memory (c_mem init)).
  { destruct Start as (fr & st & _ & _ & -> & _). exact Mem. }
  clear Start. induction Run; [eapply import_step; eassumption|auto|].
  destruct (IHRun1 Initial Bytes). now apply IHRun2.
Qed.

(** The ordinary entry contract supplies the initial types directly. *)
Theorem bindings_call w md : validated md ->
  forall ge c fuel init first,
  program_environment md ge -> SelectRuntime.ready w md c ->
  starts (layout_of md) (call_function c) (call_arguments c) (call_memory c) fuel init first ->
  forall state, open_reachable LinkedIR.E_boundary ge init state -> LocatedBindings.state_form md state.
Proof. intros V ge c fuel init first G R. exact (bindings_inputs md V ge c fuel init first G (fixed_inputs _ _ _ V R)). Qed.

(** If the caller supplies values of the right types, each instruction
    can rely on the types of its operands. The selector uses this fact
    for runs with no limit on the number of steps. *)
Theorem typed_call w md : validated md ->
  forall ge c fuel init first,
  program_environment md ge -> SelectRuntime.ready w md c -> fuel < 0 ->
  starts (layout_of md) (call_function c) (call_arguments c) (call_memory c) fuel init first ->
  forall state, open_reachable LinkedIR.E_boundary ge init state -> typed_operands md (c_frame state).
Proof.
  intros V ge c fuel init first Env Ready _ Start state Run. apply state_operands; [exact V|].
  exact (bindings_call w md V ge c fuel init first Env Ready Start state Run).
Qed.

Lemma matched_operands md c l : let lo := layout_of md in validated md ->
  LocatedAllocation.matches lo c l -> typed_operands md (c_frame c) -> located_operands lo l.
Proof.
  intros lo V ((Fn & _ & _ & At) & _ & _ & _ & Equal) [Member Bound].
  rewrite Fn in Member, Bound. rewrite At in Bound.
  intros n k Use K. pose proof K as Class. unfold lo,layout_of in Class. rewrite allocated_inventory in Class.
  destruct (Bound n k Use Class) as (x & Lookup & Form).
  specialize (Equal _ n (loses_same _ _) Use). rewrite Lookup in Equal.
  exists x. split; [exact Equal|]. split; [|now apply canonical_at_class].
  rewrite <- Equal. symmetry. apply view_read.
  - exact (in_map fst _ _ K).
  - intros j J. unfold lo,layout_of in J. rewrite allocated_inventory in J.
    now rewrite (unique_class _ _ _ _ (valid_function_temps _ _ V Member) J Class).
Qed.

Theorem open_operands md ge f xs m fuel c0 start :
  let lo := layout_of md in
  validated md -> plain_module md -> no_dropped_reads md ->
  ge_module ge = md -> In (IFunc f) md -> starts lo f xs m fuel c0 start ->
  (forall c, open_reachable LinkedIR.E_boundary ge c0 c -> typed_operands md (c_frame c)) ->
  forall l, open_lreachable LinkedIR.E_boundary ge lo start l -> located_operands lo l.
Proof.
  intros lo V Plain Reads G M Start Typed l Reach.
  destruct (open_allocated_sound _ md V Plain Reads ge f xs m fuel c0 start G M Start l Reach)
    as (c & Steps & Match & _).
  exact (matched_operands md c l V Match (Typed c Steps)).
Qed.

(** A pointer that the function will use later can survive several
    instructions without appearing among their operands. The IR still
    binds its name, and the allocator keeps both words readable. *)
Theorem needed_pointer_form md l state n :
  let fr := lc_frame l in let f := lf_fn fr in
  validated md -> plain_module md -> state_form md state ->
  LocatedLive.invariant needed (layout_of md) md state l ->
  In (n,P) (function_temps f) -> needed f (lf_at fr) n ->
  exists p, read_temp (lo_place (layout_of md) f) (lf_store fr) n P = Some (WPtr p).
Proof.
  intros fr f V Plain Form Link. subst f fr.
  destruct Link as [f e st ls why pt cs ds m z D M Stack R Cov Agree].
  destruct Form as (_ & _ & Bound & E & Entry & Present). cbn [lc_frame lf_fn lf_store lf_at fr_env fr_fn fr_at c_frame] in *.
  intros Class Need. pose proof (LocatedSharedCaps.needed_ready md f pt n V M (Plain f M) Need) as Known.
  specialize (Present n (Known _ Entry)). specialize (Agree n (conj (Known _ R) Need)).
  destruct (lookup n e) as [x|] eqn:X; [|contradiction]. specialize (Bound n P x Class X).
  destruct x as [|p|]; try contradiction. exists p. rewrite Agree. symmetry. apply view_read.
  - unfold layout_of. rewrite allocated_inventory. exact (in_map fst _ _ Class).
  - intros k K. unfold layout_of in K. rewrite allocated_inventory in K.
    now rewrite (unique_class _ _ _ _ (valid_function_temps _ _ V M) K Class).
Qed.

Theorem needed_pointer_inputs md ge c l state n :
  let fr := lc_frame l in let f := lf_fn fr in
  validated md -> plain_module md -> program_environment md ge -> inputs_ok md c ->
  LocatedLive.invariant needed (layout_of md) md state l ->
  (exists fuel init first, starts (layout_of md) (call_function c) (call_arguments c) (call_memory c) fuel init first /\
    open_reachable LinkedIR.E_boundary ge init state) ->
  In (n,P) (function_temps f) -> needed f (lf_at fr) n ->
  exists p, read_temp (lo_place (layout_of md) f) (lf_store fr) n P = Some (WPtr p).
Proof.
  intros fr f V Plain Env Ready Link (fuel & init & first & Start & Run). subst f fr.
  pose proof (bindings_inputs md V ge c fuel init first Env Ready Start state Run) as Form.
  exact (needed_pointer_form md l state n V Plain Form Link).
Qed.

(** A fixed caller supplies these inputs through its ordinary entry contract. *)
Theorem needed_pointer w md ge c l state n :
  let fr := lc_frame l in let f := lf_fn fr in
  validated md -> plain_module md -> program_environment md ge -> SelectRuntime.ready w md c ->
  LocatedLive.invariant needed (layout_of md) md state l ->
  (exists fuel init first, starts (layout_of md) (call_function c) (call_arguments c) (call_memory c) fuel init first /\
    open_reachable LinkedIR.E_boundary ge init state) ->
  In (n,P) (function_temps f) -> needed f (lf_at fr) n ->
  exists p, read_temp (lo_place (layout_of md) f) (lf_store fr) n P = Some (WPtr p).
Proof. intros fr f V P0 G R. exact (needed_pointer_inputs md ge c l state n V P0 G (fixed_inputs _ _ _ V R)). Qed.
