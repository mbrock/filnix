(** A buffered return can change several words in the caller's stack
    map. A slot that receives a new lower takes its identity from the
    result. A slot that the copies miss keeps its suspended identity. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics Dominance.
From Nanofil Require Single Validate.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Flow Amd64File Amd64AuditCompiler Amd64StaticUsesLines Located LocatedAllocation Gimso
  SelectDriver SelectTerms SelectRep SelectFile SelectFragment SelectMoves SelectStack SelectCall
  SelectReturn SelectInv SelectRelease SelectMap SelectMapFlow SelectMapLocal ResultArea SelectBuffer.
From Backend Require LocatedBindings LocatedCuts LocatedSlots LocatedNeed SelectSavedCopies
  SelectSavedReturn SelectSavedStatus SelectSavedLayout SelectSavedResume SelectSavedStep SelectSavedFrame
  SelectRuntime SelectRetained SelectLocalState SelectLocalKeep SelectLocalHomes SelectForwardTrace
  SelectMapKeep SelectAuxPrivate SelectRest SelectBank SelectThunkFinish SelectEndLocals SelectReleaseLocals
  SelectPoll SelectSuspended SelectBufferCall SelectBufferRet SelectBufferPop SelectMapActive SelectAuxRow.
Import ListNotations.
Local Open Scope Z_scope.
Module C := SelectSavedCopies.
Module R := SelectSavedResume.
Module H := SelectRetained.
Module W := SelectRuntime.

(** Each copy writes a declared temporary. Only a pointer's second
    word can change a slot that the collector scans. *)
Lemma writers md f rs args b m T K ro c n t xs :
  let pm := function_placement (module_symbols md) f in
  let hs := SelectSavedLayout.homes_for pm (CTuple rs) in
  Validate.valid md = Some true -> In (IFunc f) md -> In (IFunc (call_function c)) md ->
  In b (fn_blocks f) -> In (Call (CTuple rs) (Global (fn_name (call_function c))) args) (b_insts b) ->
  payload T K ro m c n t (Rets xs) ->
  (forall h, In h hs -> exists x k, In (x,k) (function_temps f) /\ occupies pm x k h /\
    (h = pm_home pm x \/ exists cap, In (h,CCap cap) (combine hs (C.cells (Rets xs))))) /\
  (forall x, In (x,P) (function_temps f) -> In x (map fst rs) -> In (pm_lower pm x) hs).
Proof.
  intros pm hs V F G B Call Data.
  destruct (SelectSavedStep.tuple md f rs args b m T K ro c n t xs V F G B Call Data)
    as (x & y & i & j & -> & Ret & Defs).
  pose proof (Defs _ (or_introl eq_refl)) as X. pose proof (Defs _ (or_intror (or_introl eq_refl))) as Y.
  split.
  - unfold payload in Data. rewrite Ret in Data. cbv zeta in Data.
    repeat match type of Data with match ?v with _ => _ end => destruct v; try contradiction end.
    all: unfold hs; cbn [SelectSavedLayout.homes_for LocatedBindings.destinations flat_map C.cells app combine fst snd];
      intros h I; repeat destruct I as [<-|I]; try contradiction.
    all: lazymatch goal with
      | |- context [occupies _ _ _ (pm_home _ ?d)] => exists d; eexists; split; [eassumption|]; split; left; reflexivity
      | |- context [occupies _ _ _ (pm_lower _ ?d)] => exists d,P; split; [assumption|]; split;
          [right; auto|right; eexists; cbn; repeat first [left; reflexivity | right]]
      end.
  - intros d D [<-|[<-|[]]]; unfold hs; apply in_flat_map.
    + pose proof (LocatedCuts.unique_class _ _ _ _ (valid_function_temps _ _ V F) D X) as <-.
      exists (x,P). cbn. auto.
    + pose proof (LocatedCuts.unique_class _ _ _ _ (valid_function_temps _ _ V F) D Y) as <-.
      exists (y,P). cbn. auto.
Qed.

(** At the return address the saved row still describes the caller.
    The pending names have no demand there. After the copies we can
    discharge those demands from the exact returned words. *)
Section Copies.
Context {rt os} (a : addresses rt (output_lines os)) (w : W.world) (md : Syntax.module) (ge : genv)
  (outer c : function_call) (s z t v : machine) (lf child : lframe) (cs : list (lframe * pending))
  (m prior : Memory.mem) (fuel : Z) (K : SelectFootprint.tracked) (ro : oid -> bool) (arrays : oid -> Z)
  (rs : list (name * class)) (xs : list Values.word) (pl : plan) (rc : rctx).
Let f := lf_fn lf.
Let sy := module_symbols md.
Let pm := function_placement sy f.
Let hs := SelectSavedLayout.homes_for pm (CTuple rs).
Let words := C.cells (Rets xs).
Let pd := mkPending (CTuple rs) None.
Let st := C.install (refresh (lf_store lf) t) hs words.
Let ret := mkLConfig child ((lf,pd)::cs) prior fuel.
Let first := mkLConfig (with_store lf (refresh (lf_store lf) z)) cs m fuel.
Let next := mkLConfig (with_store lf st) cs m fuel.
Let o := call_machine outer.
Hypothesis Program : program_ok md ge.
Hypothesis Ready : W.ready w md outer.
Hypothesis Origins : W.origin_links w rt.
Hypothesis Member : In (IFunc f) md.
Hypothesis Plan : lower_function sy f = Some pl.
Hypothesis Ctx : allocated_context sy f pl = Some rc.
Hypothesis Framed : rc_framed rc = true.
Hypothesis Path : reached md ge outer ret.
Hypothesis Step : lstep ge (layout_of md) ret next.
Hypothesis Point : forall b p, lf_at lf <> Enter b p.
Hypothesis Before : active_frame w md os a outer s first z.
Hypothesis After : active_frame w md os a outer s next v.
Hypothesis Local : local_bytes s z v.
Hypothesis Map : mapped v = mapped z.
Hypothesis Results : R.result_roots w K m ro s v hs xs.
Hypothesis Same : SelectSavedStep.agree hs words.
Hypothesis Keep : forall d, d mod 8 = 0 -> ~ In (HSlot d) hs -> contents s v d = contents s z d.
Hypothesis Writes : forall h, In h hs -> exists x k, In (x,k) (function_temps f) /\ occupies pm x k h /\
  (h = pm_home pm x \/ exists cap, In (h,CCap cap) (combine hs words)).
Hypothesis Named : forall x, In (x,P) (function_temps f) -> In x (map fst rs) -> In (pm_lower pm x) hs.

Lemma untouched : untouched_words pm s z v.
Proof.
  intros d Al Free. apply Keep; [exact Al|]. intro I. destruct (Writes _ I) as (x & k & Def & Occ & _).
  apply (Free x k); [unfold pm,function_placement; now rewrite Plan,Ctx|exact Occ].
Qed.

Lemma row : W.metadata_kept w z v -> keeps_row w K m rc s z v.
Proof.
  intros Meta d Al Away Old. destruct (in_dec home_dec (HSlot d) hs) as [I|Out].
  - destruct (Writes _ I) as (x & k & Def & Occ & [Eq|[cap At]]).
    + exfalso. apply (Away (KTmp x) (or_intror (ex_intro _ x eq_refl))).
      unfold pm,function_placement in Eq. rewrite Plan,Ctx in Eq. exact (LocatedSlots.payload_slot _ _ _ _ _ Eq).
    + exact (classify_home _ _ _ _ _ _ _ (Results _ _ At)).
  - rewrite Keep by assumption. eapply SelectMapKeep.classified_more with (K:=K) (m:=m); [exact Meta| |auto|exact Old].
    intros i obj Live Found. split; [exact Live|now exists obj].
Qed.

Lemma demands : W.metadata_kept w z v -> H.waiting w md K m ro z (lf,pd) (frame_link rc s) ->
  H.current_demands [] w md outer next v K ro.
Proof.
  intros Meta Old. destruct Program as (V & Plain & Reads & Env).
  apply H.at_cut; [exact (SelectForwardTrace.caller_cut _ _ _ _ _ _ _ _ _ _ V Plain Reads Env Ready Path)|].
  apply (in_body w md outer next v K ro (fun b => Point b None)).
  intros x p Class Need Skip Read d Low.
  change (In (x,P) (function_temps f)) in Class. change (pm_lower pm x = HSlot d) in Low.
  change (read_temp pm st x P = Some (WPtr p)) in Read.
  rewrite (SelectLocalState.active_base _ _ _ _ (here _ _ _ _ _ _ _ _ After)).
  change (W.home_lower w K m ro v (contents s v d) (ptr_cap p)).
  destruct (in_dec home_dec (HSlot d) hs) as [I|Out].
  - destruct (Writes _ I) as (y & k & Def & Occ & [Eq|[cap At]]).
    + unfold pm,function_placement in Low,Eq. rewrite Plan,Ctx in Low,Eq.
      exfalso. exact (LocatedSlots.root_excludes_payload _ _ _ _ _ _ _ V Member Plan
        (LocatedSlots.slot_context _ _ _ _ Ctx) Class (eq_sym Low) Eq).
    + unfold read_temp in Read. rewrite Low in Read. unfold st in Read.
      rewrite (SelectSavedStep.installed _ _ _ _ _ Same At) in Read.
      destruct (C.install _ _ _ _) as [[i| |]| |]; try discriminate. injection Read as <-. exact (Results d cap At).
  - assert (Other : ~ In x (Single.result_names (pd_res pd))) by (intro X; apply Out; rewrite <- Low; now apply Named).
    pose proof (return_pointer w md ge outer ret next V Plain Reads Env Ready Path Step lf pd eq_refl x Need Class Other) as Eq.
    change (read_temp pm st x P = read_temp pm (lf_store lf) x P) in Eq. rewrite Eq in Read.
    pose proof (Old pl rc Plan Ctx x p Class Need Other Read d Low) as Root.
    replace (frame_link rc s + cx_base (rc_cx rc)) with (stack s-8) in Root by (unfold frame_link,at_slot; lia).
    unfold pm,function_placement in Low. rewrite Plan,Ctx in Low.
    pose proof (slots _ _ _ _ _ _ _ _ After pl rc x P d Plan Ctx Class (or_intror (conj eq_refl (eq_sym Low)))) as Slot.
    rewrite (Keep _ (slot_align _ _ _ _ Slot) Out).
    eapply H.home_change; [exact Root|reflexivity|auto|auto|auto|exact Meta].
Qed.

(** The caller's own locals occupy neither result home. The older
    callers lie above every copy. We check the ordinary and auxiliary
    parts of the collector map separately. *)
Theorem resume : saved_locals md outer lf cs ->
  SelectBank.base_spare w outer (lf_locals lf ++ flat_map (fun p => lf_locals (fst p)) cs) m ->
  (exists b u ls, chain md o ((lf,pd)::cs) b u (frame_link rc s::ls) /\
    H.waiting_all w md K m ro u ((lf,pd)::cs) (frame_link rc s::ls)) ->
  H.retained_on w md outer first z K ro arrays ->
  H.resting w md K m ro z (SelectLocalState.local_cursor (fst (W.local_space w)) cs) (lf,pd) (frame_link rc s) ->
  H.suspended_demands w md outer first z K ro -> mapped_slots w o K m z ->
  W.lock_state w (bytes z) (tls o) = W.released ->
  H.resident w md outer next v /\ SelectLocalState.live w md outer next v.
Proof.
  intros Objects Bank (b0 & u0 & ls0 & Stack & Waiting) Held Saved Older Slots Free.
  pose proof (here _ _ _ _ _ _ _ _ Before) as A. pose proof (here _ _ _ _ _ _ _ _ After) as B.
  pose proof (SelectLocalState.active_base _ _ _ _ A) as BP.
  assert (Base : SelectRest.linked_bp md f z (frame_link rc s)).
  { intros p r P Q. unfold sy in Plan,Ctx. rewrite Plan in P. injection P as <-. rewrite Ctx in Q. injection Q as <-.
    split; [exact Framed|unfold frame_link,at_slot; lia]. }
  pose proof (SelectRest.resume_room w md outer K m ro u0 lf pd cs o b0 _ _ _ pl rc
    (W.initial_locals _ _ _ Ready) (proj1 Objects) Bank Stack Waiting Plan Ctx) as Room.
  destruct (SelectRest.resume_local w md outer first z K ro pd _ lf Point eq_refl eq_refl eq_refl
    Room (proj2 Objects) Base Saved) as (Live & Homes & Excluded).
  pose proof (outer_change _ _ _ _ (bounds_at _ _ _ _ _ _ _ _ Before) Map Local) as Private.
  pose proof (H.private_metadata _ _ _ _ _ Ready Private) as Meta.
  pose proof (SelectInv.area _ _ _ _ _ _ _ _ Before pl rc Plan Ctx) as Area.
  assert (Kept : SelectLocalKeep.local_words rc (allocated_placement f pl rc) s z v).
  { intros d Safe Away _. apply untouched; [exact (slot_align _ _ _ _ Safe)|].
    unfold pm,function_placement. now rewrite Plan,Ctx. }
  split.
  2: { exact (SelectLocalKeep.private_live w md outer s first z next v Live A B
      (SelectInv.area _ _ _ _ _ _ _ _ Before) (fun b => Point b None) (fun b => Point b None)
      eq_refl eq_refl eq_refl (conj eq_refl (conj eq_refl untouched))). }
  exists K,ro,arrays. split.
  - destruct (H.retained_change _ _ _ _ _ _ _ _ _ Ready Held Map Private). constructor; assumption.
  - split; [split; [exact Excluded|]|split; [exact (demands Meta (proj1 Saved))|]; split; [|split]].
    + refine (SelectLocalHomes.keep_homes _ _ _ _ _ _ _ _ _ _ _ s BP
        (SelectLocalState.active_base _ _ _ _ B) Homes eq_refl eq_refl _ _ _).
      * intros p r P Q _. change (lower_function sy f = Some p) in P. change (allocated_context sy f p = Some r) in Q.
        rewrite Plan in P. injection P as <-. rewrite Ctx in Q. injection Q as <-. now split.
      * intros; reflexivity.
      * intros lw cap Root. eapply H.home_change; [exact Root|reflexivity|auto|auto|auto|exact Meta].
    + apply (in_body w md outer next v K ro (fun b => Point b None)).
      destruct (suspended_at _ _ _ _ _ _ _ _ Before) as (ls & Chain & Count).
      eapply local_callers; [exact Chain|exact Count| |exact A|exact B|reflexivity|reflexivity|apply H.same_rows|exact Local|exact Meta|exact Older].
      eapply higher_chain; [exact Chain|]. intros; apply Local; lia.
    + destruct A as (p & r & P & Q & Body).
      change (lower_function sy f = Some p) in P. change (allocated_context sy f p = Some r) in Q.
      rewrite Plan in P. injection P as <-. rewrite Ctx in Q. injection Q as <-.
      refine (local_map w md os a outer s next z v z pl rc K Ready Origins (proj1 Program) Member Plan Ctx After
        (body_frame _ _ _ _ _ Body) eq_refl Local Map (H.metadata_at _ _ _ _ _ _ _ _ Held) Meta _ _ Slots).
      * eapply SelectAuxPrivate.private_arrays; [exact (proj1 Program)|exact Member|exact Plan|exact Ctx|exact Meta|exact Map| |exact Area|exact Kept].
        exact (SelectAuxPrivate.live_headers w md outer first s z pl rc Live (here _ _ _ _ _ _ _ _ Before)
          (fun b => Point b None) Plan Ctx).
      * intros d _. exact (row Meta d).
    + exact (eq_trans (proj2 (W.private_stable _ _ _ Ready _ _ _ (H.history_at _ _ _ _ _ _ _ _ Held) Private)) Free).
Qed.
End Copies.

(** The child writes between the return address and the caller's old
    stack pointer. For the scan we can put a return address directly
    below the old stack pointer instead. This describes the same chain
    and makes no claim about the contents of the result area. *)
Section Pop.
Context {rt os} (a : addresses rt (output_lines os)) (w : W.world) (md : Syntax.module)
  (outer parent c : function_call) (l : lconfig) (before : machine) (lf : lframe) (pd : pending)
  (pl : plan) (rc : rctx) (n : Z) (ws : list Plan.word) (site : nat) (u : machine).
Let o := call_machine outer.
Let s := call_machine parent.
Let e := entry c.
Let cs := lc_callers l.
Let f := lf_fn lf.
Let sy := module_symbols md.
Hypothesis Ready : W.ready w md outer.
Hypothesis Cont : SelectSavedReturn.continuation w md os rt a outer parent c l before lf pl rc n ws site u.
Hypothesis Member : In (IFunc f) md.
Hypothesis Suffix : SelectSuspended.call_suffix lf.

Lemma anchor : exists b ls,
  chain md o ((lf,pd)::cs) b u (frame_link rc s::ls) /\
  Forall2 (SelectSuspended.caller md rt u) ((lf,pd)::cs) (frame_link rc s::ls) /\
  stack b + 8 = stack before /\ stack before <= stack o /\ limit o - stack_slack <= stack before /\
  tls b = tls e /\ top_link b b = top_link e e.
Proof.
  destruct Cont as (_ & State & _ & Fn & Store & Plan & Alloc & Fr & N & Small & Packet & Loan & TLS & _ &
    (v & tail & Passed & Entered & Susp) & Same).
  destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & Parents).
  destruct (here _ _ _ _ _ _ _ _ State) as (p & r & P & Q & Body).
  unfold sy in *. assert (p = pl) by congruence. subst p. assert (r = rc) by congruence. subst r.
  pose proof (body_frame _ _ _ _ _ Body) as Frame.
  pose proof (SelectInv.area _ _ _ _ _ _ _ _ State pl rc Plan Alloc) as Area.
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Limit & Thread).
  destruct Susp as (_ & _ & _ & Snap & Bounds & Th & Head & _).
  fold e s o cs in Snap,Th,Head,Same,Bounds,Chain,Parents,Area,Frame,High,Limit,Thread.
  pose proof (limit_apart w md outer s before cs ls Ready Chain) as Far.
  pose proof (exit_limit _ _ _ Area) as Low. pose proof (exit_low _ _ _ Area) as Room.
  pose proof (exit_nonneg _ _ _ Area) as Depth. pose proof (proj1 (proj2 Frame)) as SP.
  pose proof (proj1 (exit_link _ _ _ Area Fr)) as Link.
  assert (Range : 8 <= stack before <= stack s) by (unfold at_slot in SP; lia).
  assert (Apart : stack s+8 <= tls s \/ tls s+24 <= stack before-8) by (unfold stack_slack in Far; lia).
  assert (NZ : frame_link rc s <> 0 /\ frame_link rc s <> tls s+16) by (unfold frame_link,at_slot in *; lia).
  set (raw := set_reg S64 RDI (tls s) before).
  assert (T : tls raw = tls s) by (unfold raw,tls; rewrite get_set_reg_same by reflexivity; apply wrap_small,get_reg_range).
  destruct (push_frame md o cs s before ls lf pd pl rc raw 0 Chain ltac:(now rewrite Fn)
    ltac:(now rewrite Fn) ltac:(now rewrite Fn,Store) Range eq_refl T eq_refl eq_refl
    ltac:(intros r R; destruct r; reflexivity) Apart (current_limit _ _ _ _ _ _ _ _ State) Bounds (fun _ => NZ))
    as [(_ & _ & _ & Copy & _ & Tls & Top & _) Push].
  rewrite Fr in Push. set (b := push_address raw 0) in *.
  assert (Base : stack b+8 = stack before) by (unfold b; rewrite pushed_stack by exact (proj1 Range); change (stack before-8+8 = stack before); lia).
  assert (Bytes : forall x, stack before <= x < stack o + 8 -> bytes u x = bytes before x).
  { intros x X. now rewrite Same,Snap. }
  exists b,ls. split.
  - eapply SelectPoll.suspended_bytes; [exact Push|]. rewrite Base. intros x X. now rewrite Bytes,Copy.
  - split; [constructor|].
    + split; [exact Member|]. split; [exact Suffix|]. split.
      * intros p r A B. cbn [fst] in A,B. rewrite Fn,Plan in A. injection A as <-. rewrite Fn,Alloc in B. now injection B as <-.
      * destruct (current_origin _ _ _ _ _ _ _ _ State _ _ Plan Alloc Fr) as (which & Kind & Symbol).
        exists which. split; [exact Kind|]. cbn [fst]. rewrite Fn,Symbol. f_equal. symmetry. apply read_at_agree.
        intros i I. cbn in I. apply Bytes. fold s. unfold frame_link,at_slot in *. lia.
    + eapply SelectSuspended.keep_callers; [exact Chain|exact Parents|]. intros; apply Bytes; lia.
    + split; [exact Base|]. split; [lia|]. split; [unfold stack_slack; lia|]. split; [congruence|].
      unfold top_link. rewrite Tls,Th. exact (eq_trans Top (eq_sym Head)).
Qed.

(** The child's map supplies the words in the older rows. We recover
    the shape of those rows from the caller chain, so the proof never
    reads a collector slot from the area lent to the child. *)
Theorem pop t T K ro arrays prior m fuel child r out h j :
  let ret := mkLConfig child ((lf,pd)::cs) prior fuel in
  let z := released (buffer_bytes n) j (released (packet n ws) h t) in
  let first := mkLConfig (with_store lf (refresh (lf_store lf) z)) cs m fuel in
  Validate.valid md = Some true -> W.origin_links w rt -> backed outer u ->
  (exists p, lower_function sy (lf_fn child) = Some p /\ allocated_context sy (lf_fn child) p = Some r) ->
  frame r e u -> exit_area r e u -> H.retained_on w md outer ret u K ro arrays ->
  H.suspended_demands w md outer ret u K ro -> mapped_slots w o K prior u ->
  W.lock_state w (bytes u) (tls o) = W.released ->
  SelectReleaseLocals.released_locals K prior m -> SelectEndLocals.returned_rows w ((lf,pd)::cs) prior m ->
  W.represents_memory w u m -> SelectSavedReturn.restored md outer parent c l lf rc n ws t ->
  SelectBufferRet.delivered T K ro prior c n u r (fun p => stack before - buffer_bytes n <= p < stack before) t out ->
  (exists b v ls, chain md o ((lf,pd)::cs) b v (frame_link rc s::ls) /\
    H.waiting_all w md K m ro v ((lf,pd)::cs) (frame_link rc s::ls)) /\
  H.retained_on w md outer first z K ro arrays /\
  H.resting w md K m ro z (SelectLocalState.local_cursor (fst (W.local_space w)) cs) (lf,pd) (frame_link rc s) /\
  H.suspended_demands w md outer first z K ro /\ mapped_slots w o K m z /\
  W.lock_state w (bytes z) (tls o) = W.released.
Proof.
  intros ret z first Valid Origins Back (p & P & Q) Child Area Roots (nodes & All & Read)
    (Pages & Scan & Aux) Free Gone Rows History Restored Delivered.
  destruct anchor as (b & ls & Chain & Count & Floor & High & Low & TLS & Top).
  pose proof (proj2 (proj2 (chain_bounds _ _ _ _ _ _ Chain))) as Thread.
  pose proof (chain_links _ _ _ _ _ _ Chain) as Seen.
  specialize (Read ltac:(discriminate) p r P Q).
  replace (top_link (call_machine outer) u) with (top_link e u) in Read by (unfold top_link; now rewrite <- TLS,Thread).
  assert (Wait : H.waiting_all w md K prior ro u ((lf,pd)::cs) (frame_link rc s::ls)).
  { unfold W.word_at in Read. rewrite (frame_top _ _ _ Child) in Read. destruct (rc_framed r) eqn:F in Read;
      [rewrite (frame_parent _ _ _ Child F) in Read|]; rewrite <- Top in Read;
      rewrite (H.prefix_unique _ _ _ _ _ Seen Read (eq_trans (eq_sym (Forall2_length Count))
        (Forall2_length (H.waiting_all_temps _ _ _ _ _ _ _ _ All)))); exact All. }
  destruct (SelectThunkFinish.pop_roots w md outer child _ prior m fuel u K ro arrays _ Gone Rows History Roots Wait)
    as (Waiting & Held & Grow).
  split; [now exists b,u,ls|].
  assert (SavedMap : return_map w K prior o b u).
  { assert (NZ : rc_framed r = true -> frame_link r e <> 0).
    { intros Fr. pose proof (proj1 (exit_link _ _ _ Area Fr)). pose proof (exit_low _ _ _ Area). unfold frame_link,at_slot. lia. }
    assert (ET : tls e = tls o) by congruence.
    split; [exact Pages|]. split; [exact Thread|]. split; [split|].
    - refine (SelectMapActive.caller_shape _ _ _ _ _ _ _ _ Valid Ready Origins Back
        (H.links_held _ _ _ _ _ _ _ _ (H.outside_at _ _ _ _ _ _ _ _ Roots)) Pages
        (H.metadata_at _ _ _ _ _ _ _ _ Roots) Chain Count _). rewrite Floor. exact Low.
    - rewrite Top. exact (proj2 (proj1 (frame_words w K prior o e u u r ET Child eq_refl NZ) Scan)).
    - rewrite Top. exact (proj2 (proj1 (SelectAuxRow.frame_arrays _ _ _ _ _ _ _ _ ET Child eq_refl NZ) Aux)). }
  destruct (SelectSavedReturn.apart w md os rt a outer parent c l before lf pl rc n ws site Ready u Cont) as [_ Off].
  destruct Cont as (_ & State & Old & Fn & _ & Plan & Alloc & Fr & N & Small & Packet & Loan & Th & _ &
    (v & tail & Passed & Entered & Susp) & _).
  destruct (SelectBufferCall.from_caller w md outer c rt rc n ws s before v l _ pl
    Ready State Old Plan Alloc Fr Small Passed Entered Packet N) as (_ & _ & _ & Region & _).
  destruct Delivered as (Map & _ & _ & Lend & Bytes).
  assert (ZB : bytes z = bytes t) by (unfold z; now rewrite !released_bytes).
  assert (ZM : mapped z = mapped u) by (unfold z; now rewrite !released_map).
  assert (Private : private_change o u z).
  { intros x Outside. rewrite ZB,ZM. split; [|reflexivity]. apply Bytes.
    - intro A. apply Outside. left. now apply Region.
    - intros _. unfold SelectBufferPop.off_top. rewrite Th. unfold o in *. lia. }
  pose proof (H.private_metadata _ _ _ _ _ Ready Private) as Meta.
  assert (Copy : forall x, stack b+8 <= x -> SelectBufferPop.off_top e x -> bytes z x = bytes u x).
  { intros x X Away. rewrite ZB. apply Bytes; [intro I; specialize (Lend _ I); lia|auto]. }
  assert (Same : forall x, stack b+8 <= x < stack o+8 -> bytes z x = bytes u x).
  { intros x X. apply Copy; [lia|apply Off; fold o; lia]. }
  destruct (H.waiting_change _ _ _ _ _ _ _ _ _ _ _ m Chain Waiting eq_refl (H.same_rows _ _) Meta Same) as [Saved Rest].
  pose proof (chain_links _ _ _ _ _ _ (SelectPoll.suspended_bytes _ _ _ _ _ _ _ Chain Same)) as (Head & _ & Prefix).
  pose proof (body_frame _ _ _ _ _ (proj2 (proj2 (proj2 (Restored h j))))) as Frame. fold s z in Frame.
  assert (New : top_link o z = frame_link rc s).
  { destruct (proj1 (proj2 (proj2 (Restored h j)))) as [tail' Tail].
    pose proof (proj2 (proj2 (chain_bounds _ _ _ _ _ _ Tail))) as Eq. fold s o in Eq.
    unfold top_link. rewrite <- Eq. fold (top_link s z). now rewrite (frame_top _ _ _ Frame),Fr. }
  split; [destruct (H.retained_change _ _ _ _ _ _ _ _ _ Ready Held ZM Private); constructor; assumption|].
  split; [exact Saved|]. split; [|split].
  - exists ls. split; [exact Rest|]. intros _ p' q' A B. cbn [first lc_frame with_store lf_fn] in A,B.
    rewrite Fn,Plan in A. injection A as <-. rewrite Fn,Alloc in B. injection B as <-.
    fold o. rewrite Fr,New. exact Prefix.
  - destruct SavedMap as (_ & _ & Slots & Arrays). apply Grow. unfold mapped_slots. fold o.
    rewrite New,<- Head. split; [unfold outer_mapped; now rewrite ZM|]. split.
    + eapply saved_map; [exact Slots|exact Meta|]. intros x X Away _. apply Copy; [exact X|unfold SelectBufferPop.off_top; now rewrite <- TLS].
    + eapply private_aux with (low:=stack b+8); [lia|rewrite <- Thread; exact (proj1 Slots)|exact Arrays|exact Meta|exact ZM|].
      intros x X Away _. apply Copy; [exact X|unfold SelectBufferPop.off_top; now rewrite <- TLS,Thread].
  - exact (eq_trans (proj2 (W.private_stable _ _ _ Ready _ _ _ (H.history_at _ _ _ _ _ _ _ _ Held) Private)) Free).
Qed.
End Pop.
