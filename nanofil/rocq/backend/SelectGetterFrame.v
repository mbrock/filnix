(** A [[getter]] borrows its caller's frame. The thread points to
    that frame throughout initialization. We follow its links both
    before the first call and after the last return, including links
    into the program that called this module. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64File Amd64AuditCompiler Amd64StaticUsesLines Located LocatedAllocation Gimso SelectTerms SelectRep
  SelectStack SelectInv SelectDriver SelectReturn SelectRuntime SelectRetained SelectRuntimePoll
  SelectPoll SelectGetter SelectHelper SelectCold SelectCopy SelectMap SelectMapHelper.
From Backend Require SelectPollFrame SelectTrace SelectSuspended SelectAuxKeep.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma previous rc s u : frame rc s u -> rc_framed rc = true -> tls u = tls s ->
  top u = frame_link rc s /\ word_at u (top u) = top_link s s.
Proof.
  intros Frame Framed Thread. assert (Top : top u = frame_link rc s).
  { change (top_link u u = frame_link rc s). unfold top_link. rewrite Thread. fold (top_link s u).
    now rewrite (frame_top _ _ _ Frame),Framed. }
  split; [exact Top|]. rewrite Top. destruct Frame as (_ & _ & _ & _ & Saved).
  apply Saved. unfold saved. rewrite Framed. right. right. right. right. right. now left.
Qed.

Lemma bounds w outer s u rc origin : callers_linked w outer s u -> stack s <= stack outer ->
  frame rc s u -> rc_framed rc = true -> tls u = tls s -> stack u <= top u -> top u + 16 <= stack s ->
  forall p o, linked_frame u origin p o -> stack u <= p /\ word_at u p <> top u.
Proof.
  intros Old High Frame Framed Thread Low Limit p o Path.
  assert (Nonzero : top u <> 0) by (induction Path; assumption).
  pose proof (proj2 (previous _ _ _ Frame Framed Thread)) as Prev.
  set (head := top_link s s) in *.
  assert (Which : p = top u \/ frame_chain u head (word_at u (head+8)) p o).
  { induction Path as [Nz|q a Path IH Nz]; [now left|]. right. destruct IH as [->|Older].
    - rewrite Prev in Nz |- *. now apply current.
    - exact (parent _ _ _ _ _ Older Nz). }
  destruct Which as [->|Older].
  - rewrite Prev. split; [exact Low|]. intro Eq.
    assert (NZ : head <> 0) by congruence.
    pose proof (proj1 (Old _ _ (current u head (word_at u (head+8)) NZ))). lia.
  - destruct (Old _ _ Older) as (Above & _ & _ & _ & Next). split; [lia|].
    intro Eq. assert (NZ : word_at u p <> 0) by congruence.
    specialize (Next NZ). lia.
Qed.

Lemma convention_after w c s u t :
  let outer := call_machine c in
  intact w c u t -> tls u = tls outer -> reg64_at u RBP = stack s-8 ->
  limit outer <= stack u -> stack s <= stack outer ->
  (stack outer+8 <= tls outer \/ tls outer+24 <= stack u) ->
  thread_call 0 (Some (top u+8)) u t.
Proof.
  intros outer Keep Thread BP Low High Sep. split.
  - constructor; [exact (intact_regs _ _ _ _ Keep)|].
    intros p (A & B & Hole). change (stack u + 0 <= p) in A. rewrite BP in B.
    assert (L : forall i, 0 <= i < 8 -> lent c (p+i)) by (intros; apply lent_stack; fold outer; unfold stack_slack; lia).
    split.
    + apply read_at_agree. intros i I. cbn in I. apply (intact_stack _ _ _ _ Keep); [split; [now apply L|fold outer; lia]|fold outer; lia|lia|lia].
    + apply Bool.eq_true_iff_eq. unfold accessible. rewrite !all_mapped_spec. split; intros M i I;
        specialize (M i I); rewrite (intact_maps _ _ _ _ Keep _ (L i I)) in *; exact M.
  - change (top_link u t = top u). unfold top_link. rewrite Thread. exact (intact_top _ _ _ _ Keep).
Qed.

(** The getter can change the active origin. Each older caller
    still points to the same description of its own stack slots. *)
Lemma linked_after w c s u t rc :
  let outer := call_machine c in
  callers_linked w outer s u -> stack s <= stack outer ->
  frame rc s u -> rc_framed rc = true -> tls u = tls s -> top u <> 0 ->
  stack u <= top u -> top u + 16 <= stack s -> intact w c u t -> metadata_kept w u t ->
  callers_linked w outer s t.
Proof.
  intros outer Old High Frame Framed Thread NZ Low Limit Keep Meta.
  pose proof (proj2 (previous _ _ _ Frame Framed Thread)) as Prev.
  set (head := top_link s s) in *.
  pose proof (intact_links _ _ _ _ Keep 0 (bounds _ _ _ _ _ _ Old High Frame Framed Thread Low Limit)) as Same.
  assert (Word : forall p o, frame_chain u head (word_at u (head+8)) p o ->
    word_at t p = word_at u p /\ word_at t (p+8) = word_at u (p+8)).
  { intros p o Path. pose proof (proj1 (Old _ _ Path)) as Above.
    assert (Link : linked_frame u 0 p o).
    { clear Above. induction Path as [N|q a Path IH N].
      - pose proof (parent _ _ _ _ _ (current u (top u) 0 NZ) ltac:(now rewrite Prev)) as First.
        now rewrite Prev in First.
      - exact (parent _ _ _ _ _ IH N). }
    destruct (Same _ _ Link) as [A B]. split; [exact A|apply B; lia]. }
  intros p o Path. fold head in Path.
  assert (Before : frame_chain u head (word_at u (head+8)) p o).
  { induction Path as [N|q a Path IH N].
    - pose proof (current u head (word_at u (head+8)) N) as First. now rewrite (proj2 (Word _ _ First)).
    - rewrite (proj1 (Word _ _ IH)) in N |- *. pose proof (parent _ _ _ _ _ IH N) as Next.
      now rewrite (proj2 (Word _ _ Next)). }
  destruct (Old _ _ Before) as (Above & Sep & Listed & Node).
  split; [exact Above|]. split; [exact Sep|]. split; [|rewrite (proj1 (Word _ _ Before)); exact Node].
  replace (word_at t o) with (word_at u o); [exact Listed|].
  symmetry. apply read_at_agree. intros i I. cbn in I. apply Meta. right. left. exists o,(word_at u o). split; [exact Listed|left; lia].
Qed.

From Backend Require SelectPointerDemand.

(** The getter can overwrite the scratch registers before the caller
    saves the result. We account for those registers in the store,
    and keep the old pointer evidence until the IR binds the result. *)
Theorem returned_by w md os rt (a : addresses rt (output_lines os)) c public s f st locals cs b ins j m fuel u t pl rc ls K ro K' ro' original arrays :
  let outer := call_machine c in let sy := Abi.module_symbols md in let pm := function_placement sy f in
  let l := at_inst f st locals cs b ins j m fuel in
  let next := at_inst f (after_poll st t) locals cs b ins j m fuel in
  let base := call_machine public in let h := top_link base u in
  preservation w md public -> origin_links w rt -> In (IFunc f) md ->
  tls outer = tls base -> top outer = top base -> stack outer <= stack base ->
  scan_shape w u (tls base) (stack u) h (word_at u (h+8)) ->
  accessible S64 (top u+8) t = true ->
  retained_on w md public l u K ro arrays -> mapped_slots w base K m u ->
  active_frame w md os a c s l u -> backed c u -> chain md outer cs s u ls ->
  Forall2 (SelectSuspended.caller md rt u) cs ls -> Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  rc_framed rc = true -> body pm rc s st u -> protected pm rc s u -> top u <> 0 ->
  stack u <= top u -> top u+16 <= stack s -> limit outer <= stack u ->
  (stack outer+8 <= tls outer \/ tls outer+24 <= stack u) ->
  intact w c u t -> (word_at t (top u+8) = word_at u (top u+8) \/
    symbol_address rt (origin_label (name_text (fn_name f)) "c") = Some (word_at t (top u+8))) ->
  metadata_kept w u t -> growth m K K' ro ro' ->
  demands w md K m ro u (with_store (lc_frame l) original) (get_reg S64 RBP u) [] -> waiting_all w md K m ro u cs ls ->
  backed c t /\ active_frame w md os a c s next t /\ suspended_demands w md public next t K' ro' /\
  demands w md K' m ro' t (with_store (lc_frame l) original) (get_reg S64 RBP t) [] /\ mapped_slots w base K' m t.
Proof.
  intros outer sy pm l next base head Ready Origins Fn TLS0 Top0 High0 Shape Readable Heap Scanned State Map Chain Parents Plan Ctx Framed Body Protect NZ Low Limit Room Sep Keep Origin Meta Grow Active Wait.
  assert (HeadEq : forall v, top_link outer v = top_link base v) by (intro; unfold top_link; now rewrite TLS0).
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Bound & TLS).
  assert (Back : backed c t) by (intros x L; rewrite (intact_maps _ _ _ _ Keep _ L); now apply Map).
  pose proof (body_frame _ _ _ _ _ Body) as Frame. pose proof (proj1 Protect) as Thread.
  pose proof (proj1 (previous _ _ _ Frame Framed Thread)) as Top.
  pose proof (convention_after w c s u t Keep (eq_trans Thread TLS) (proj1 Frame) Room High Sep) as Conv.
  destruct (poll_frame _ _ _ _ _ _ Protect Conv (body_homes _ _ _ _ _ Body) Frame) as [Homes Saved].
  assert (After : SelectRep.active md s next t) by (exists pl,rc; split; [exact Plan|split; [exact Ctx|now constructor]]).
  assert (Bytes : forall x, stack s <= x < stack outer+8 -> bytes t x = bytes u x).
  { intros x X. apply (intact_stack _ _ _ _ Keep); [split; [apply lent_stack|]; fold outer; unfold stack_slack; lia|fold outer; lia|lia|lia]. }
  assert (Later : chain md outer cs s t ls) by (eapply suspended_bytes; [exact Chain|intros; apply Bytes; lia]).
  assert (Resume : active_frame w md os a c s next t).
  { pose proof (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) as Area.
    destruct (frame_mapping c s u t rc Map Back High Bound TLS Area) as [Exit Slots].
    constructor; cbn [next at_inst lc_frame lf_fn lc_callers].
    + exact After.
    + exact (paid _ _ _ _ _ _ _ _ State).
    + intros pl' rc' P C. unfold sy in Plan,Ctx. rewrite Plan in P. injection P as <-. rewrite Ctx in C. now injection C as <-.
    + intros pl' rc' n k d P C M O. unfold sy in Plan,Ctx. rewrite Plan in P. injection P as <-.
      rewrite Ctx in C. injection C as <-. apply Slots. exact (slots _ _ _ _ _ _ _ _ State _ _ _ _ _ Plan Ctx M O).
    + exists ls. split; [exact Later|]. eapply SelectSuspended.keep_callers; [exact Chain|exact Parents|exact Bytes].
    + exact (linked_after _ _ _ _ _ _ (links _ _ _ _ _ _ _ _ State) High Frame Framed Thread NZ Low Limit Keep Meta).
    + exact (continuation _ _ _ _ _ _ _ _ State).
    + exact (entry_aligned _ _ _ _ _ _ _ _ State).
    + unfold outer in TLS. rewrite TLS, (intact_limit _ _ _ _ Keep), <- TLS. exact (current_limit _ _ _ _ _ _ _ _ State).
    + intros pl' rc' P C _. unfold sy in Plan,Ctx. rewrite Plan in P. injection P as <-. rewrite Ctx in C. injection C as <-.
      rewrite Top in Origin. destruct Origin as [Same|Changed].
      * rewrite Same. exact (current_origin _ _ _ _ _ _ _ _ State _ _ Plan Ctx Framed).
      * exists "c". split; [right; now left|exact Changed]. }
  split; [exact Back|]. split; [exact Resume|]. split.
  - assert (Susp : suspended_demands w md c next t K' ro' -> suspended_demands w md public next t K' ro').
    { unfold suspended_demands. cbn zeta. fold outer base. change (top_link outer outer) with (top outer).
      change (top_link base base) with (top base). now rewrite Top0,HeadEq. }
    apply Susp. eapply waiting_intro; [exact Later|exact After|].
      eapply waiting_change; [exact Chain|eapply SelectPointerDemand.waiting_move; [exact Chain|apply same_rows|intros lw cap H; eapply home_change; [exact H|reflexivity|exact (proj1 Grow)|exact (proj1 (proj2 Grow))|exact (proj1 (proj2 (proj2 Grow)))|intros; now split]|intros h e Row New; exact (proj2 (proj2 (proj2 Grow)) h _ New Row eq_refl)|exact Wait]|reflexivity|apply same_rows|exact Meta|intros; apply Bytes; lia].
  - split.
    + intros n p Class Need Free Read d Slot.
      pose proof (Active n p Class Need Free Read d Slot) as Old.
      assert (Member : In (n,P) (pm_temps pm)).
      { change (In (n,P) (pm_temps (lo_place (layout_of md) f))). unfold layout_of. now rewrite LocatedNeed.allocated_inventory. }
      pose proof (proj2 (proj2 Protect) n P d Member (or_intror (conj eq_refl (eq_sym Slot)))) as Word.
      rewrite (proj1 Frame) in Old. rewrite (proj1 Saved).
      change (home_lower w K' m ro' t (word_at t (at_slot s d)) (ptr_cap p)).
      rewrite (proj1 (stack_kept _ _ _ _ (proj1 Conv) _ Word)).
      eapply home_change; [exact Old|reflexivity|exact (proj1 Grow)|exact (proj1 (proj2 Grow))|exact (proj1 (proj2 (proj2 Grow)))|exact Meta].
    + assert (Head : top_link base u = top u) by (rewrite <- HeadEq; unfold top_link; rewrite <- TLS,<- Thread; reflexivity).
      eapply (resume_map_by w md os rt a public c s l u t K ro arrays pl rc next K' Ready Origins TLS0 Shape Fn Plan Ctx Framed State Heap Scanned);
        [|exact Meta| | | |reflexivity|exact Resume|intros x X; exact (proj1 (proj1 Grow x X))|exact (proj1 (proj2 Grow))].
      * assert (Prefix : helper_prefix c u).
        { eapply active_prefix; [exact Chain|exact Frame|exact Framed|exact (eq_trans Thread TLS)| |exact NZ|]; fold outer; lia. }
        unfold helper_prefix in *. cbn zeta in Prefix |- *. fold outer in Prefix. fold base.
        rewrite Top0,HeadEq in Prefix. destruct Prefix as (SP & Nonzero & Above & Nodes). repeat split; try assumption; lia.
      * fold base. rewrite Head. apply (intact_rows _ _ _ _ Keep).
        exact (bounds _ _ _ _ _ _ (links _ _ _ _ _ _ _ _ State) High Frame Framed Thread Low Limit).
      * fold base. now rewrite Head.
      * fold base. rewrite Head. intros p o Path Above Listed q (i & I & Good & Q) Away.
        assert (Hi : top u <= p).
        { apply SelectMapStack.split_chain in Path; [|exact NZ]. destruct Path as [[-> _]|Old]; [lia|].
          unfold SelectMapStack.prior_origin in Old. rewrite (proj2 (previous _ _ _ Frame Framed Thread)) in Old.
          pose proof (proj1 (links _ _ _ _ _ _ _ _ State _ _ Old)). lia. }
        refine (intact_arrays _ _ _ _ Keep _ (bounds _ _ _ _ _ _ (links _ _ _ _ _ _ _ _ State)
          High Frame Framed Thread Low Limit) _ _ Path Hi Low i _ (or_introl eq_refl) q Q).
        split; [exact Listed|]. split; [exact I|]. split.
        -- eapply SelectAuxKeep.lower_floor; [|exact Good]. lia.
        -- pose proof (proj1 (proj2 (proj2 Scanned))) as Rows. fold base in Rows. rewrite Head in Rows.
           fold outer. rewrite TLS0. exact (proj1 (proj2 (proj2 (Rows _ _ Path) _ I))).
Qed.

(** On a fixed entry the original call also supplies the machine frame.
    The stack loan still covers the origin word after the helper returns. *)
Theorem returned w md os rt (a : addresses rt (output_lines os)) c s f st locals cs b ins j m fuel u t pl rc ls K ro K' ro' original arrays :
  let outer := call_machine c in let sy := Abi.module_symbols md in let pm := function_placement sy f in
  let l := at_inst f st locals cs b ins j m fuel in
  let next := at_inst f (after_poll st t) locals cs b ins j m fuel in
  validated md -> ready w md c -> origin_links w rt -> In (IFunc f) md ->
  retained_on w md c l u K ro arrays -> mapped_slots w outer K m u ->
  active_frame w md os a c s l u -> backed c u -> chain md outer cs s u ls ->
  Forall2 (SelectSuspended.caller md rt u) cs ls -> Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  rc_framed rc = true -> body pm rc s st u -> protected pm rc s u -> top u <> 0 ->
  stack u <= top u -> top u+16 <= stack s -> limit outer <= stack u ->
  (stack outer+8 <= tls outer \/ tls outer+24 <= stack u) ->
  intact w c u t -> (word_at t (top u+8) = word_at u (top u+8) \/
    symbol_address rt (origin_label (name_text (fn_name f)) "c") = Some (word_at t (top u+8))) ->
  metadata_kept w u t -> growth m K K' ro ro' ->
  demands w md K m ro u (with_store (lc_frame l) original) (get_reg S64 RBP u) [] -> waiting_all w md K m ro u cs ls ->
  backed c t /\ active_frame w md os a c s next t /\ suspended_demands w md c next t K' ro' /\
  demands w md K' m ro' t (with_store (lc_frame l) original) (get_reg S64 RBP t) [] /\ mapped_slots w outer K' m t.
Proof.
  intros outer sy pm l next Valid Ready Origins Fn Heap Scanned State Map Chain Parents Plan Ctx Framed Body Protect NZ Low Limit Room Sep Keep Origin Meta Grow Active Wait.
  refine (returned_by w md os rt a c c s f st locals cs b ins j m fuel u t pl rc ls K ro K' ro' original arrays
    (fixed_preservation _ _ _ Ready) Origins Fn eq_refl eq_refl (Z.le_refl _)
    (proj1 (SelectMapActive.active_shape w md os rt a c s l u K ro arrays Valid Ready Origins Map Fn State Heap (proj1 Scanned)))
    _ Heap Scanned State Map Chain Parents Plan Ctx Framed Body Protect NZ Low Limit Room Sep Keep Origin Meta Grow Active Wait).
  pose proof (proj1 (chain_bounds _ _ _ _ _ _ Chain)) as High.
  apply (SelectTrace.stack_word w md c _ _ Ready); [|unfold stack_slack; fold outer; lia|fold outer; lia].
  intros x L. rewrite (intact_maps _ _ _ _ Keep _ L). now apply Map.
Qed.
