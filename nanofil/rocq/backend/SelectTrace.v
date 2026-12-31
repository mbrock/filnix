(** When a function calls another function, it saves the address of
    its own frame. We follow those addresses from the current frame
    to find the pointers each caller will need when it resumes. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics Dominance.
From Backend Require Import Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64Step Amd64AuditWorld Amd64Survives
  Amd64StaticUsesLines Located LocatedAllocation LocatedNeed Gimso SelectRep SelectStack SelectRuntime.
From Backend Require SelectSuspended SelectPoll SelectRoots SelectDemand.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(** The collector gets the current [[origin]] as an argument. For
    every older frame it reads the origin from the word immediately
    after the link to the next caller. *)
Lemma older v origin tail p o ls : linked_frame v origin p o ->
  linked_prefix v tail (word_at v p) ls ->
  forall q, In q ls -> linked_frame v origin q (word_at v (q+8)).
Proof.
  intros Link Prefix. revert p o Link Prefix. induction ls as [|a ls IH];
    intros p o Link Prefix q Member; [contradiction|].
  destruct Prefix as [Eq [NZ Rest]]. change (word_at v p = a) in Eq. subst a.
  pose proof (SelectRuntime.parent _ _ _ _ _ Link NZ) as Next.
  destruct Member as [<-|Member]; [exact Next|]. eapply IH; eassumption.
Qed.

Theorem older_frames md outer cs s v ls rc origin :
  chain md outer cs s v ls -> frame rc s v -> rc_framed rc = true ->
  tls v = tls s -> top v <> 0 ->
  forall q, In q ls -> linked_frame v origin q (word_at v (q+8)).
Proof.
  intros Chain Frame Framed Thread Head.
  pose proof (suspended_prefix _ _ _ _ _ _ _ Chain Frame) as Prefix.
  rewrite Framed in Prefix. change (top_link v v <> 0) in Head.
  assert (Top : top_link v v = top_link s v) by (unfold top_link; now rewrite Thread).
  apply (older v origin (top_link outer outer) (top v) origin ls); [apply current; exact Head|].
  change (linked_prefix v (top_link outer outer) (word_at v (top_link v v)) ls).
  now rewrite Top.
Qed.

Lemma stack_word w md c v p : ready w md c -> backed c v ->
  limit (call_machine c) - stack_slack <= p -> p <= stack (call_machine c) -> accessible S64 p v = true.
Proof.
  intros Ready Map Low High. apply all_mapped_spec. intros i I. change (0 <= i < 8) in I.
  rewrite Map by (apply SelectPoll.lent_stack; lia).
  destruct (initial_call _ _ _ Ready) as [[_ (spec & env & _ & _ & _ & Init & (_ & _ & _ & _ & _ & Pages) & _)] _].
  rewrite Init in Low,High |- *. apply Pages. left. change (limit (initial env) - stack_slack <= p+i < stack (initial env)+8). lia.
Qed.

(** A call may destroy the registers that once held a pointer. The
    collector only needs its lower bound. We recover that word from
    the stack as it stands now, even if other words have changed.

    Two recursive calls can suspend the same instruction with the
    same values. We keep the address of each frame so that the
    collector reads the slot belonging to that particular call. *)
Definition root_word md rt v origin lf n p :=
  let f := lf_fn lf in let sy := Abi.module_symbols md in
  exists pl rc o which i parent d,
    In (IFunc f) md /\ Abi.lower_function sy f = Some pl /\ allocated_context sy f pl = Some rc /\
    linked_frame v origin p o /\ In which ["n";"c"] /\
    symbol_address rt (origin_label (name_text (fn_name f)) which) = Some o /\
    p = frame_link rc parent /\ pm_lower (function_placement sy f) n = HSlot d /\
    p+16+8*i = at_slot parent d /\
    0 <= i < SelectRoots.count (entry_plan f pl) /\ accessible S64 (p+16+8*i) v = true /\
    encodes (lf_store lf (pm_lower (function_placement sy f) n)) (word_at v (p+16+8*i)).

Theorem suspended_word_by md rt c cs s v ls origin :
  validated md -> plain_module md -> no_dropped_reads md ->
  (forall p, limit (call_machine c) - stack_slack <= p -> p <= stack (call_machine c) -> accessible S64 p v = true) ->
  chain md (call_machine c) cs s v ls -> Forall2 (SelectSuspended.caller md rt v) cs ls ->
  limit (call_machine c) - stack_slack + 8 <= stack s ->
  (forall q, In q ls -> linked_frame v origin q (word_at v (q+8))) ->
  forall k lf n, nth_error (map fst cs) k = Some lf -> In (n,P) (function_temps (lf_fn lf)) ->
    needed (lf_fn lf) (lf_at lf) n -> exists p, nth_error ls k = Some p /\ root_word md rt v origin lf n p.
Proof.
  intros Valid Plain Reads Read Chain.
  induction Chain as [v|lf pd cs parent before u addr v ls pl rc sy f
    Chain IH Plan Ctx Body Range Order TLS Limit Top Regs Keep Args Bounds Link]; [intros _ _ _ [|k] lf n; discriminate|].
  intros All Low Links k target n Member N Need. rewrite pushed_stack in Low by lia.
  remember (if rc_framed rc then frame_link rc parent :: ls else ls) as nodes eqn:Eq.
  destruct nodes as [|p tail]; inversion All as [|? ? ? ? Head Rest]; subst.
  destruct Head as (Fn & Suffix & Framed & which & Kind & Origin).
  pose proof (Framed _ _ Plan Ctx) as Frame. rewrite Frame in Eq. injection Eq as Node Tail. subst p tail.
  destruct k as [|k].
  - injection Member as <-. destruct Suffix as (b & pre & i & rest & B & Split & Call & Point).
    cbn [fst] in Point. rewrite Point in Need.
    pose proof (SelectDemand.resume_pointer md f pl rc Valid Plain Reads Fn Plan Ctx b pre i rest n B Split Call Need N) as Live.
    destruct (SelectRoots.ordinary_lower md f pl rc n Valid Fn Plan Ctx N Live) as (d & Slot & j & Bound & Off).
    assert (Here : occupies (allocated_placement f pl rc) n P (HSlot d)) by (right; auto).
    destruct (home_slot _ _ _ _ _ _ Here) as [key At].
    assert (Word : private_word rc parent (at_slot parent d)) by (left; now exists key,d).
    destruct (Bounds _ Word) as [Lo Hi]. pose proof (proj1 (chain_bounds _ _ _ _ _ _ Chain)) as Above.
    assert (Place : function_placement sy f = allocated_placement f pl rc) by (unfold function_placement; now rewrite Plan,Ctx).
    rewrite Place in Body. destruct (body_homes _ _ _ _ _ Body n P _ N Here) as (_ & _ & _ & Bits).
    exists (frame_link rc parent). split; [reflexivity|].
    exists pl,rc,(word_at v (frame_link rc parent+8)),which,j,parent,d.
    split; [exact Fn|]. split; [exact Plan|]. split; [exact Ctx|]. split; [apply Links; now left|].
    split; [exact Kind|]. split; [exact Origin|]. split; [reflexivity|].
    split; [fold f sy; now rewrite Place|]. split; [unfold frame_link,at_slot; lia|]. split; [exact Bound|].
    replace (frame_link rc parent+16+8*j) with (at_slot parent d) by (unfold frame_link,at_slot; lia).
    split; [apply Read; lia|]. fold f sy. rewrite Place,Slot. unfold word_at.
    rewrite (read_at_agree S64 _ _ _ (Keep _ Word)). exact Bits.
  - cbn [map nth_error] in Member |- *. eapply IH; try eassumption; try reflexivity; [lia|].
    intros q Q. apply Links. now right.
Qed.

(** A getter can call the collector in the middle of a block. The
    slot itself tells us that the compiler kept this pointer. We
    need no information about the instructions before the call. *)
Theorem active_word_by md rt c l s v ls origin pl rc which n d :
  let lf := lc_frame l in let f := lf_fn lf in let sy := Abi.module_symbols md in
  validated md ->
  (forall p, limit (call_machine c) - stack_slack <= p -> p <= stack (call_machine c) -> accessible S64 p v = true) ->
  chain md (call_machine c) (lc_callers l) s v ls ->
  limit (call_machine c) - 16 <= stack v <= stack s -> tls v = tls s -> top v <> 0 ->
  In (IFunc f) md -> Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  rc_framed rc = true -> body (function_placement sy f) rc s (lf_store lf) v ->
  In which ["n";"c"] -> symbol_address rt (origin_label (name_text (fn_name f)) which) = Some origin ->
  In (n,P) (function_temps f) -> pm_lower (function_placement sy f) n = HSlot d ->
  root_word md rt v origin lf n (top v).
Proof.
    intros lf f sy Valid Read Chain Range Thread Head Fn Plan Ctx Framed [Homes Frame] Kind Origin N Physical.
    assert (Place : function_placement sy f = allocated_placement f pl rc) by (unfold function_placement; now rewrite Plan,Ctx).
    assert (Live : In n (materialized f (allocated_blocks pl))).
    { rewrite Place in Physical. cbn [pm_lower allocated_placement] in Physical. unfold lower_home in Physical.
      destruct (has_home _ _ _) eqn:Has; [|discriminate]. unfold has_home in Has.
      apply Bool.andb_true_iff in Has as [Kept _]. apply existsb_exists in Kept as (q & Member & Eq).
      apply name_eqb_true in Eq. now subst q. }
    destruct (SelectRoots.ordinary_lower md f pl rc n Valid Fn Plan Ctx N Live) as (off & Slot & j & Bound & Off).
    rewrite Place,Slot in Physical. injection Physical as Eq. subst off.
    rewrite Place in Homes. destruct (Homes n P (HSlot d) N (or_intror (conj eq_refl (eq_sym Slot)))) as (_ & Depth & _ & Bits).
    exists pl,rc,origin,which,j,s,d.
    split; [exact Fn|]. split; [exact Plan|]. split; [exact Ctx|].
    split; [now apply current|]. split; [exact Kind|]. split; [exact Origin|].
    assert (Top : top v = frame_link rc s).
    { change (top_link v v = frame_link rc s). unfold top_link. rewrite Thread. fold (top_link s v).
      now rewrite (frame_top _ _ _ Frame),Framed. }
    split; [exact Top|]. split; [fold f sy; now rewrite Place|].
    replace (top v+16+8*j) with (at_slot s d) by (rewrite Top; unfold frame_link,at_slot; lia).
    split; [reflexivity|]. split; [exact Bound|].
    split; [|fold f sy; rewrite Place,Slot; exact Bits].
    pose proof (proj1 (chain_bounds _ _ _ _ _ _ Chain)). destruct Frame as [_ [SP _]].
    apply Read; unfold at_slot,stack_slack in *; lia.
Qed.

Theorem suspended_word w md rt c cs s v ls origin :
  validated md -> plain_module md -> no_dropped_reads md -> ready w md c -> backed c v ->
  chain md (call_machine c) cs s v ls -> Forall2 (SelectSuspended.caller md rt v) cs ls ->
  limit (call_machine c) - stack_slack + 8 <= stack s ->
  (forall q, In q ls -> linked_frame v origin q (word_at v (q+8))) ->
  forall k lf n, nth_error (map fst cs) k = Some lf -> In (n,P) (function_temps (lf_fn lf)) ->
    needed (lf_fn lf) (lf_at lf) n -> exists p, nth_error ls k = Some p /\ root_word md rt v origin lf n p.
Proof.
  intros Valid Plain Reads Ready Map.
  exact (suspended_word_by md rt c cs s v ls origin Valid Plain Reads (fun p => stack_word w md c v p Ready Map)).
Qed.

Theorem active_word w md rt c l s v ls origin pl rc which n d :
  let lf := lc_frame l in let f := lf_fn lf in let sy := Abi.module_symbols md in
  validated md -> ready w md c -> backed c v ->
  chain md (call_machine c) (lc_callers l) s v ls ->
  limit (call_machine c) - 16 <= stack v <= stack s -> tls v = tls s -> top v <> 0 ->
  In (IFunc f) md -> Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  rc_framed rc = true -> body (function_placement sy f) rc s (lf_store lf) v ->
  In which ["n";"c"] -> symbol_address rt (origin_label (name_text (fn_name f)) which) = Some origin ->
  In (n,P) (function_temps f) -> pm_lower (function_placement sy f) n = HSlot d ->
  root_word md rt v origin lf n (top v).
Proof.
  intros lf f sy Valid Ready Map.
  exact (active_word_by md rt c l s v ls origin pl rc which n d Valid (fun p => stack_word w md c v p Ready Map)).
Qed.
