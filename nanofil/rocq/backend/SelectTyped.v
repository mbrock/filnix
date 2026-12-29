(** A caller supplies machine words in registers and on the stack.
    Their widths give the IR its initial argument bounds. The typing
    invariant then supplies the operands that instruction selection
    needs at every reachable point of this call. *)

From Stdlib Require Import List ZArith Relations.
From Nanofil Require Import Term Syntax Values Memory Semantics Dominance ExternalMachine Steps Single Walk Invariant.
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

(** The fast entry takes one word for an integer and two for a
    pointer. Only the address word contributes to the pointer bound. *)
Lemma argument_bounds {T} w ps xs ls : arguments T w ps xs ls ->
  pointer_arguments xs /\
  Forall2 (fun k x => canonical k x /\ match x with WLimit _ _ => False | _ => True end)
    (map fst ps) xs.
Proof.
  revert xs ls. induction ps as [|[k n] ps IH]; intros [|x xs] ls H; try contradiction; try solve [destruct k; contradiction].
  - split; constructor.
  - destruct k,x,ls as [|loc ls]; try contradiction.
    + destruct H as [X Rest]. destruct (IH _ _ Rest) as [P A].
      destruct (incoming _ _) eqn:E; [|discriminate]. injection X as <-.
      split; constructor; [exact I|exact P|split; [apply wrap_range|exact I]|exact A].
    + destruct H as [X Rest]. destruct (IH _ _ Rest) as [P A].
      split; constructor; [exact I|exact P|split; [exact (incoming_range _ _ _ X)|exact I]|exact A].
    + destruct ls; [contradiction|]. destruct H as (X & _ & Rest). destruct (IH _ _ Rest) as [P A].
      split; constructor; [exact (incoming_range _ _ _ X)|exact P|now split|exact A].
    + destruct H as [X Rest]. destruct (IH _ _ Rest) as [P A]. unfold incoming_float in X.
      match type of X with context [option_map _ ?v] => destruct v end; [|discriminate]. injection X as <-.
      split; constructor; [exact I|exact P|split; [apply wrap_range|exact I]|exact A].
    + destruct H as [X Rest]. destruct (IH _ _ Rest) as [P A]. unfold incoming_float in X.
      match type of X with context [option_map _ ?v] => destruct v end; [|discriminate]. injection X as <-.
      split; constructor; [exact I|exact P|split; [apply wrap_range|exact I]|exact A].
Qed.

Lemma packet_accepts k x : result_word k x -> accepts k x.
Proof. intros [C [B _]]. apply accept_form. destruct k,x; first [exact C|exact B]. Qed.

Lemma import_form md f r o ys e e' D : Validate.valid md = Some true -> In (IFunc f) md ->
  incl (destinations r) (function_temps f) -> bindings f e -> present e D ->
  result_packet r o ys -> returned_env r o e = Some e' ->
  bindings f e' /\ present e' (extend D (result_names r)).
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
  canonical_memory (c_mem c) -> state_form md c -> open_step E_safe ge c d ->
  canonical_memory (c_mem d) /\ state_form md d.
Proof.
  intros V G Env Bytes Old Step. destruct Step as [c d S|c site xs o m' e Site Args Safe Bind].
  - split; [eapply LocatedMemory.memory_step|eapply LocatedBindings.state_step]; eassumption.
  - destruct Safe as (born & ext & src & wr & rel & ys & _ & _ & _ & _ & Mem & Packet & _).
    split; [exact Mem|]. destruct Old as (Stack & M & B & D & R & Pr). destruct Site as (_ & At & _).
    split; [exact Stack|]. rewrite At in R.
    set (i := Call (site_result site) (Global (site_name site)) (site_args site)) in *.
    pose proof (LocatedSharedCaps.route_ready _ _ _ _ _ _ V M R (instr _ _ i _ _)) as Next. unfold i in Next. rewrite call_defs in Next.
    assert (Defs : incl (Validate.inst_temp_defs i) (function_temps (fr_fn (c_frame c)))).
    { inversion R as [| |b k ins F Reach K Bound Scope]; subst.
      intros z Z. apply inventory_in. apply in_or_app. right. apply in_flat_map. exists b.
      split; [exact (proj1 (find_block_in _ _ _ F))|]. apply in_or_app. right. apply in_flat_map.
      exists i. split; [exact (nth_error_In _ _ (proj1 (skipn_cons _ _ _ _ _ K)))|exact Z]. }
    destruct (import_form _ _ (site_result site) _ _ _ _ _ V M Defs B Pr Packet Bind) as [Form Present].
    exact (conj M (conj Form (ex_intro _ _ (conj Next Present)))).
Qed.

(** The argument bounds hold at entry. The IR preserves the types of
    the bindings as execution passes from one function to another. *)
Theorem bindings_call w md : validated md ->
  forall ge c fuel init first,
  program_environment md ge -> SelectRuntime.ready w md c ->
  starts (layout_of md) (call_function c) (call_arguments c) (call_memory c) fuel init first ->
  forall state, open_reachable E_safe ge init state -> LocatedBindings.state_form md state.
Proof.
  intros V ge c fuel init first [G Env] Ready Start.
  destruct (SelectRuntime.ready_at _ _ _ Ready) as [(M & spec & entry & _ & _ & _ & _ & _ & _ & Args) _].
  destruct (argument_bounds _ _ _ _ Args) as [Ptr A].
  assert (Initial : state_form md init).
  { refine (bindings_run md ge _ _ _ fuel init V G M Env (SelectRuntime.initial_bytes w md c Ready) Ptr _ _ init (rt_refl _ _ _)).
  - unfold canonical_args. pose proof (Forall2_length A) as Len. rewrite length_map in Len.
    rewrite firstn_all2; [exact A|now rewrite Len].
  - destruct Start as (fr & st & F & _ & Init & _). now exists fr. }
  intros state Run. enough (canonical_memory (c_mem state) /\ state_form md state) by tauto.
  assert (Bytes : canonical_memory (c_mem init)).
  { destruct Start as (fr & st & _ & _ & -> & _). exact (SelectRuntime.initial_bytes w md c Ready). }
  clear Start. induction Run; [eapply import_step; eassumption|auto|].
  destruct (IHRun1 Initial Bytes). now apply IHRun2.
Qed.

(** If the caller supplies values of the right types, each instruction
    can rely on the types of its operands. The selector uses this fact
    for runs with no limit on the number of steps. *)
Theorem typed_call w md : validated md ->
  forall ge c fuel init first,
  program_environment md ge -> SelectRuntime.ready w md c -> fuel < 0 ->
  starts (layout_of md) (call_function c) (call_arguments c) (call_memory c) fuel init first ->
  forall state, open_reachable E_safe ge init state -> typed_operands md (c_frame state).
Proof.
  intros V ge c fuel init first Env Ready _ Start state Run. apply state_operands; [exact V|].
  exact (bindings_call w md V ge c fuel init first Env Ready Start state Run).
Qed.

Theorem open_operands md ge f xs m fuel c0 start :
  let lo := layout_of md in
  validated md -> plain_module md -> no_dropped_reads md ->
  ge_module ge = md -> In (IFunc f) md -> starts lo f xs m fuel c0 start ->
  (forall c, open_reachable E_safe ge c0 c -> typed_operands md (c_frame c)) ->
  forall l, open_lreachable E_safe ge lo start l -> located_operands lo l.
Proof.
  intros lo V Plain Reads G M Start Typed l Reach.
  destruct (open_allocated_sound _ md V Plain Reads ge f xs m fuel c0 start G M Start l Reach)
    as (c & Steps & (Same & _ & _ & _ & Equal) & _).
  destruct Same as (Fn & _ & _ & At). destruct (Typed c Steps) as [Member Bound].
  rewrite Fn in Member, Bound. rewrite At in Bound.
  intros n k Use K. pose proof K as Class. unfold lo,layout_of in Class. rewrite allocated_inventory in Class.
  destruct (Bound n k Use Class) as (x & Lookup & Form).
  specialize (Equal _ n (loses_same _ _) Use). rewrite Lookup in Equal.
  exists x. split; [exact Equal|]. split; [|now apply canonical_at_class].
  rewrite <- Equal. symmetry. apply view_read.
  - exact (in_map fst _ _ K).
  - intros j J. unfold OpenLocated.layout_of in J. rewrite allocated_inventory in J.
    now rewrite (unique_class _ _ _ _ (valid_function_temps _ _ V Member) J Class).
Qed.

(** A pointer that the function will use later can survive several
    instructions without appearing among their operands. The IR still
    binds its name, and the allocator keeps both words readable. *)
Theorem needed_pointer w md ge c l state n :
  let fr := lc_frame l in let f := lf_fn fr in
  validated md -> plain_module md -> program_environment md ge -> SelectRuntime.ready w md c ->
  LocatedLive.invariant needed (layout_of md) md state l ->
  (exists fuel init first, starts (layout_of md) (call_function c) (call_arguments c) (call_memory c) fuel init first /\
    open_reachable E_safe ge init state) ->
  In (n,P) (function_temps f) -> needed f (lf_at fr) n ->
  exists p, read_temp (lo_place (layout_of md) f) (lf_store fr) n P = Some (WPtr p).
Proof.
  intros fr f V Plain Env Ready Link (fuel & init & first & Start & Run). subst f fr.
  pose proof (bindings_call w md V ge c fuel init first Env Ready Start state Run) as Form.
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
