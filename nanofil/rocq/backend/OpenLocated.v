(** A caller must keep its arguments available until the call reads
    them. When the function returns, we write its results into
    the homes that the allocator chose for them. The remaining homes
    keep their contents unless the call can overwrite them. *)

From Stdlib Require Import List Relations ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg Values Memory Semantics Validate Machine
  Dominance Walk Steps Invariant Single ExternalMachine.
From Backend Require Import Abi Regs Amd64StaticUsesLines Located LocatedAllocation LocatedLive LocatedNeed
  LocatedCuts LocatedCoverage LocatedSlots LocatedSharedCaps SelectTerms OpenIR.
Import ListNotations.
Local Open Scope Z_scope.

Local Abbreviation validated md := (Validate.valid md = Some true).
Local Definition layout_of md := allocated_layout (Abi.module_symbols md).
Local Lemma needed_layout md : validated md -> plain_module md -> no_dropped_reads md ->
  live_layout md (layout_of md) needed.
Proof.
  intros V Plain Reads. pose proof (frame_writes md V Plain Reads) as W.
  apply (allocated_live md V (calls_covered md V Plain Reads) (fun g => valid_function_temps md g V)
    (writes_covered md V Plain Reads) (slot_aliases_from_cuts md V Plain W)).
  apply (shared_values_from_overlap md V Plain).
  exact (fun g pl rc dst x y => coexist_overlap md g pl rc dst x y V W).
Qed.

Inductive open_lstep (E : effect) (ge : genv) (lo : layout) : lconfig -> lconfig -> Prop :=
| located_core l next : lstep ge lo l next -> open_lstep E ge lo l next
| located_import l site xs o m' e s0 s1 s2 :
    let lf := lc_frame l in let pm := lo_place lo (lf_fn lf) in
    let c := config_of lo (mkLConfig (with_store lf s0) (lc_callers l) (lc_mem l) (lc_fuel l)) in
    loses (lost_before lo (lf_fn lf) (lf_at lf)) (lf_store lf) s0 ->
    open_site ge c site ->
    map_option (arg_x ge (fr_env (c_frame c))) (site_args site) = Some xs ->
    E ge site xs (lc_mem l) o m' ->
    returned_env (site_result site) o (fr_env (c_frame c)) = Some e ->
    loses (lost_during lo (lf_fn lf) (lf_at lf)) s0 s1 ->
    writes pm (result_names (site_result site)) (fr_env (c_frame c)) e s1 s2 ->
    open_lstep E ge lo l (mkLConfig (placed (c_frame (resume_external c site e m')) s2)
      (lc_callers l) m' (lc_fuel l)).

Definition open_lreachable E ge lo := clos_refl_trans lconfig (open_lstep E ge lo).

Lemma lift_run E ge lo l next : lreachable ge lo l next -> open_lreachable E ge lo l next.
Proof. intro Run. unfold open_lreachable. induction Run; eauto using rt_trans, rt_refl, rt_step, located_core. Qed.

Definition open_reached E md ge c l := exists fuel initial first,
  fuel < 0 /\ starts (layout_of md) (call_function c) (call_arguments c) (call_memory c) fuel initial first /\
  open_lreachable E ge (layout_of md) first l.

(** The allocator offers only two caller-saved registers, R10 and R11.
    Its other five registers are callee-saved. A defined call suspends
    the caller and loses scratch registers on return. A direct import
    loses those registers after reading arguments. An indirect call
    can also use them while preparing the arguments, so [located_import]
    accounts for losses before the reads as well. *)
Lemma import_loss md f l r n args rest j h :
  let lo := layout_of md in let pt := Exec l (Call r (Global n) args :: rest) j in
  ~ lost_before lo f pt h /\ (lost_during lo f pt h <-> lo_return lo f h) /\
  (lo_return lo f h <-> h = HReg HR10 \/ h = HReg HR11).
Proof.
  cbn [layout_of allocated_layout lo_return lost_before lo_before lost_during lo_during inst_call].
  unfold scratch_home, caller_saved_hregs. simpl. split; [intros [Bad _]; discriminate|].
  split; [intuition discriminate|]. split.
  - intros (a & -> & [<-|[<-|[]]]); auto.
  - intros [-> | ->]; eauto.
Qed.

Definition no_import : effect := fun _ _ _ _ _ _ => False.

Lemma closed_lstep ge lo l next : open_lstep no_import ge lo l next <-> lstep ge lo l next.
Proof. split; [intros H; destruct H; [assumption|contradiction]|apply located_core]. Qed.

Lemma closed_lreachable ge lo l next : open_lreachable no_import ge lo l next <-> lreachable ge lo l next.
Proof.
  unfold open_lreachable, lreachable. split; intro H; induction H;
    eauto using rt_step, rt_refl, rt_trans, located_core. apply rt_step. now apply closed_lstep.
Qed.

(** ## Sharing a pointer slot

    Two addresses can share one [[capability]] slot when both copy the
    same parameter. A call cannot redefine that parameter or the result
    of a [[flight]]. We can therefore keep the history of these copies
    even after an import has changed the heap. *)

Lemma open_track E md ge c d : validated md -> plain_module md -> ge_module ge = md ->
  open_step E ge c d -> tracked md c -> tracked md d.
Proof.
  intros V Plain G S T. destruct S as [c d S|c site xs o m' e Site Args Eff Bind].
  - exact (track_step _ _ _ _ V Plain G S T).
  - destruct (site_instruction _ _ _ Site) as (_ & i & At & Kind).
    destruct T as (Stack & M & D & R & Old). rewrite At in R.
    split; [exact Stack|]. split; [exact M|]. eexists. split.
    + eapply (route_ready _ _ _ _ _ _ V M R (instr _ _ _ _ _)).
    + eapply (history_inst _ _ ge _ (c_mem c) _ _ Old).
      * inversion R as [| |b k ins B Reach K Bound Scope]; subst.
        exists b. split; [exact (proj1 (find_block_in _ _ _ B))|].
        exact (nth_error_In _ _ (proj1 (skipn_cons _ _ _ _ _ K))).
      * destruct Kind as [->|[q ->]]; rewrite ?call_defs, ?raw_call_defs;
          intros n N; exact (returned_env_other _ _ _ _ _ Bind N).
      * destruct Kind as [->|[q ->]]; discriminate.
Qed.

Lemma open_history E md ge f xs fr m fuel c : validated md -> plain_module md -> ge_module ge = md ->
  In (IFunc f) md -> call_frame f xs = Some fr -> open_reachable E ge (mkConfig fr [] m fuel) c ->
  tracked md c.
Proof.
  intros V Plain G M Frame Run.
  assert (Start : tracked md (mkConfig fr [] m fuel))
    by (split; [constructor|exact (entry_history _ _ (xs,xs) _ V Plain M Frame)]).
  clear Frame. induction Run; eauto using open_track.
Qed.

Lemma closed_seen md ge f xs fr m fuel c : ge_module ge = md -> In (IFunc f) md ->
  call_frame f xs = Some fr -> open_reachable no_import ge (mkConfig fr [] m fuel) c ->
  seen md (fr_fn (c_frame c)) (fr_at (c_frame c)) (fr_env (c_frame c)).
Proof.
  intros G M Frame Run. exists ge,f,xs,fr,m,fuel,c. repeat split; auto.
  unfold reachable. induction Run; eauto using rt_refl, rt_trans. destruct H; [now apply rt_step|contradiction].
Qed.

Section Allocation.
Context (md : module) (V : validated md) (Plain : plain_module md) (Reads : no_dropped_reads md).
Local Abbreviation lo := (layout_of md).
Let Layout := needed_layout md V Plain Reads.
Local Abbreviation homes f := (lo_place lo f).
Local Abbreviation gv f st := (view (homes f) st).

(** Two live names cannot share an ordinary spill slot. If they share
    the slot for a pointer's lower bound, the allocator must have copied
    that bound from a parameter. The history tells us its value. *)
Lemma tracked_compatible f dst n d e : coexist f dst n d -> active_history md f dst e ->
  compatible (homes f) n d e.
Proof.
  intros Both (M & D & Next & H) k j [r|off|x lower] K J N Def.
  - exfalso. exact (registers_separate _ _ _ _ _ _ (writes_covered md V Plain Reads) M Both
      (register_home _ _ _ _ _ N) (register_home _ _ _ _ _ Def)).
  - pose proof (frame_writes md V Plain Reads) as W.
    destruct (slot_aliases_from_cuts md V Plain W _ _ _ _ _ _ _ M Both K J N Def) as (A & B & -> & ->).
    split; [symmetry; exact A|]. split; [symmetry; exact B|]. split; [reflexivity|]. split.
    { intros k' K'. eapply unique_class; [|exact K'|exact K].
      rewrite (inventory _ _ _ Layout _ M). exact (valid_function_temps _ _ V M). }
    assert (Rel : related f n d).
    { unfold function_placement in A,B. destruct (lower_function _ _) as [pl|] eqn:L; [|discriminate].
      destruct (allocated_context _ _ _) as [rc|] eqn:C; [|discriminate].
      assert (Ne : n <> d) by (intros ->; destruct Both as (? & ? & ? & _ & _ & _ & Old & New); contradiction).
      destruct (classify_slots _ _ _ _ _ _ _ V M L C Ne A B) as [Pool|Rel]; [|exact Rel].
      destruct (coexist_overlap _ _ _ _ _ _ _ V W M L C Both (proj1 (lower_slot_home _ _ _ _ _ A))
        (proj1 (lower_slot_home _ _ _ _ _ B))) as (a & Over).
      contradiction (Ne (pooled_apart _ _ _ _ _ _ L Over Pool)). }
    destruct Both as (E & pt & ds & R & Path & Need & _ & New).
    pose proof (needed_ready _ _ _ _ V M (Plain _ M) Need D Next) as LiveN.
    pose proof (written_ready _ _ _ _ _ _ _ (Plain _ M) R Path New Next) as LiveD.
    destruct Rel as [F|[F|(q & F & G)]].
    + exact (H _ _ F LiveN).
    + destruct (H _ _ F LiveD) as (a & b & c & X & Y). exists b,a,c. auto.
    + destruct (H _ _ F LiveN) as (a & b & c & X & Y), (H _ _ G LiveD) as (u & v & w & U & Z).
      exists a,u,c. split; congruence.
  - pose proof (ghost_owner _ _ _ _ _ _ N). pose proof (ghost_owner _ _ _ _ _ _ Def).
    destruct Both as (? & ? & ? & _ & _ & _ & Old & New). exfalso. apply Old. congruence.
Qed.

(** A live name survives a write either because its cells stay put or
    because a shared slot receives the same capability. This argument
    also covers the first ordinary instruction after a call. *)
Lemma tracked_write f src dst D E defs e v st s1 s2 :
  In (IFunc f) md -> ready f E src -> route f src dst defs -> active_history md f dst e ->
  LocatedLive.covered f (extend D defs) -> agree (survives needed f src D defs) e v ->
  changes defs (gv f st) v -> loses (lost_during lo f src) st s1 ->
  writes (homes f) defs (gv f st) v s1 s2 -> agree (kept needed f dst (extend D defs)) e (gv f s2).
Proof.
  intros M R Path History C A Change Loss [W Keep] n [N Live].
  assert (Listed : In n (map fst (pm_temps (homes f)))) by (rewrite (inventory _ _ _ Layout _ M); auto).
  destruct (Validate.mem n defs) eqn:New.
  { apply mem_in in New. rewrite (A n (or_intror New)). symmetry. apply view_read; [auto|].
    intros k I. apply W; auto. }
  assert (Old : ~ In n defs) by (rewrite <- mem_in; congruence).
  destruct (across _ _ _ Layout _ _ _ _ _ _ M R Path Live Old) as [Prev [Safe _]].
  assert (Value : lookup n e = lookup n (gv f st)).
  { rewrite <- (Change n Old). apply A. left. split; [destruct N; tauto|auto]. }
  rewrite Value. symmetry. apply view_kept. intros k I h Occ.
  destruct (cell_dec (s2 h) (st h)) as [Same|Diff]; auto. exfalso. apply Diff.
  rewrite <- (Loss _ (Safe k I h Occ)). apply Keep. intros d j J Written Touch.
  assert (Def : In d defs).
  { destruct Written as [Def|DiffD]; auto. destruct (Validate.mem d defs) eqn:B.
    - now apply mem_in.
    - exfalso. apply DiffD, Change. rewrite <- mem_in. congruence. }
  assert (Both : coexist f dst n d) by (exists E,src,defs; auto).
  destruct (tracked_compatible _ _ _ _ _ Both History k j h I J Occ Touch) as (Hn & Hd & -> & Class & a & b & c & X & Y).
  apply Diff. assert (Read : lookup n (gv f st) = read_temp (homes f) st n P).
  { apply view_read; auto. intros k' K. now rewrite (Class k' K). }
  rewrite Value, Read in X. rewrite (A d (or_intror Def)), <- (W d P J (or_introl Def)) in Y.
  rewrite Hd, (lower_read _ _ _ _ _ Y), <- Hd, Hn. symmetry. eapply lower_read; eauto.
Qed.

End Allocation.

(** ## Following the allocated run

    Both executions read the same arguments because the allocator
    protects every operand. We choose the same return in both executions
    and update only the result names. The caller's stack of suspended
    frames stays in place. *)

(** Only the snapshot step reaches the first block of a variadic body.
    The step writes the hidden pointer even when no later use is live. *)
Definition snapshot_agrees lo c l :=
  let lf := lc_frame l in forall label, lf_at lf = Enter label None -> variadic_func (lf_fn lf) = true ->
  lookup va_snapshot (view (lo_place lo (lf_fn lf)) (lf_store lf)) = lookup va_snapshot (fr_env (c_frame c)).

Lemma packet_cut lo f args fr st cs ds m fuel : packet_frame f args = Some fr ->
  snapshot_agrees lo (mkConfig fr cs m fuel) (mkLConfig (placed fr st) ds m fuel).
Proof.
  destruct args as [xs packet]. unfold packet_frame. destruct (Nat.ltb _ _), (fn_blocks f); try discriminate.
  intros [= <-] label. simpl. destruct (variadic_func f); congruence.
Qed.

Lemma simulate_cut E ge c l next : let md := ge_module ge in let lo := layout_of md in
  validated md -> plain_module md -> no_dropped_reads md -> tracked md c ->
  invariant needed lo md c l -> open_lstep E ge lo l next ->
  exists d, open_step E ge c d /\ invariant needed lo md d next /\ snapshot_agrees lo d next.
Proof.
  intros md lo V Plain Reads Track Inv Step. pose proof (needed_layout md V Plain Reads) as Layout.
  destruct Step as [l next Step|l site xs o m' v s0 s1 s2 lf pm state Early Site Args Effect Bind Loss Write].
  - destruct Step as
      [lf ds m fuel s0 d s1 s2 s3 f pm L S Callers During W After
      |lf ds m fuel s0 d saved pd st f L S Callers Load
      |lf caller pd ds m fuel d s1 s2 pm S Callers L W];
      inversion Inv as [g e s ls why pt cs ds0 m0 fuel0 D M Stack Ready Cov A]; subst;
      cbn [config_of frame_of with_store lc_frame lc_callers lc_mem lc_fuel lf_fn lf_at lf_store
           lf_doomed lf_locals] in *.
    all: try unfold pm in *; try unfold f in *.
    1,2: apply (before _ _ _ _ _ _ _ _ _ Layout M Ready L) in A.
    all: pose proof (evaluate needed ge _ _ _ ls why _ _ m fuel _ _ _ Layout V M Stack A Cov Ready) as Eval;
      destruct (follow _ _ _ _ _ Eval eq_refl S) as (c' & IR & Move);
      pose proof (proj2 (track_step _ _ _ _ V Plain eq_refl IR Track)) as History;
      exists c'; split; [now apply open_core|].
    3: destruct caller as [fn store0 locals doom point0].
    all: inversion Move; subst; cbn [c_callers c_frame c_mem c_fuel fr_env fr_at fr_fn] in *;
      try solve [apply (f_equal (@length _)) in Callers; simpl in Callers; lia |
        apply (f_equal (@length _)) in H; simpl in H;
        try (apply (f_equal (@length _)) in Callers; simpl in Callers); lia].
    + split.
      2: { intros label At Var. cbn [lc_frame lf_fn lf_at lf_store c_frame fr_env fr_fn fr_at placed] in *.
           subst. inversion H; subst. rewrite (H3 va_snapshot (or_intror (or_introl eq_refl))).
           transitivity (lookup va_snapshot (view (lo_place lo g) s2)).
           - apply view_kept. intros k I h O. apply After. unfold nothing. simpl. tauto.
           - apply view_read.
             + change (In va_snapshot (map fst (pm_temps (lo_place (layout_of md) g)))).
               rewrite (inventory _ _ _ Layout _ M). apply H2. right. now left.
             + intros k I. apply (proj1 W); [exact I|left; now left]. }
      eapply linked; eauto.
      assert (Defs : point_defs g pt = defs) by (destruct H; simpl; try reflexivity; now rewrite H).
      rewrite Defs in W. intros n N.
      rewrite (tracked_write _ V Plain Reads _ _ _ _ _ _ _ _ _ _ _ M Ready H History H2 H3 H0 During W n N).
      symmetry. apply view_kept. intros k I h O. apply After.
      exact (poll _ _ _ Layout _ _ _ _ _ _ M Ready H (proj2 N) k I h O).
    + injection Callers as <- <-. split; [|eapply packet_cut; eauto]. eapply initial; eauto.
      rewrite (proj1 (call_frame_entry _ _ _ H0)) in Load. exact Load.
    + split; [|inversion H11; subst; intros label Bad; discriminate]. eapply linked; eauto. inversion H11; subst.
      eapply (tracked_write _ V Plain Reads _ _ _ _ _ _ _ _ _ _ _ H7 H0 (instr _ _ _ _ _) History);
        try rewrite H; eauto.
      destruct i; try contradiction; intros h Not; apply L; intro Scratch; apply Not;
        split; [discriminate|exact Scratch|discriminate|exact Scratch].
  - destruct Inv as [f e st ls why pt cs ds m fuel D M Stack R Cov A].
    destruct (site_instruction _ _ _ Site) as (Doom & i & At & Kind).
    unfold state, pm, lf in *.
    cbn [config_of frame_of with_store lc_frame lc_mem lf_fn lf_store lf_at lf_doomed c_frame fr_doomed fr_at fr_env] in *.
    apply (before _ _ _ _ _ _ _ _ _ Layout M R Early) in A. subst why pt.
    set (src := Exec (site_label site) (i :: site_rest site) (site_jump site)) in *.
    set (old := mkConfig (mkFrame f e ls None src) cs m fuel).
    assert (Read : agree (fun n => In n (next_uses src)) e (view (lo_place lo f) s0)).
    { intros n U. apply A. split; [exact (operands _ _ _ _ V M R n U)|exact (proj1 (reads _ _ _ Layout _ _ _ M R) n U)]. }
    assert (Same : map_option (arg_x ge e) (site_args site) = Some xs).
    { rewrite <- Args. unfold src in Read. destruct Kind as [->|[q ->]].
      - exact (arguments _ _ _ (Global (site_name site)) _ Read).
      - exact (arguments _ _ _ (Tmp q) _ Read). }
    pose proof (results (site_result site) o _ _ _ A) as Both. fold lo in Both. rewrite Bind in Both.
    destruct (returned_env _ _ e) as [e'|] eqn:Return in Both; [|contradiction].
    assert (IRSite : open_site ge old site).
    { destruct Site as [(Doom & At & Rest)|(Doom & q & b & At & Target & Rest)].
      - left. split; [reflexivity|split; [exact At|exact Rest]].
      - right. split; [reflexivity|]. exists q,b. split; [exact At|]. split; [|exact Rest].
        cbn [config_of frame_of with_store lc_frame lf_at c_frame fr_at] in At. rewrite At in Read.
        cbn [old c_frame fr_env].
        rewrite (values ge e _ (Tmp q :: map arg_value (site_args site)) Read (Tmp q) (or_introl eq_refl) F).
        exact Target. }
    pose proof (open_return E ge old site xs o m' e' IRSite Same Effect Return) as S.
    pose proof (proj2 (open_track _ _ _ _ _ V Plain eq_refl S Track)) as History.
    eexists. split; [exact S|]. split; [|intros label Bad; discriminate].
    pose proof (instr f (site_label site) i (site_rest site) (site_jump site)) as Path.
    pose proof (route_ready _ _ _ _ _ _ V M R Path) as Next.
    assert (C : LocatedLive.covered f (extend D (map fst (inst_temp_defs i)))).
    { intros n [N|N]; auto. apply in_map_iff in N as (p & <- & P).
      inversion R as [| |b k ins B Reach K Bound Scope]; subst.
      apply in_map. unfold function_temps. apply in_or_app. right. apply in_flat_map.
      exists b. split; [exact (proj1 (find_block_in _ _ _ B))|]. apply in_or_app. right.
      apply in_flat_map. exists i. split; [exact (nth_error_In _ _ (proj1 (skipn_cons _ _ _ _ _ K)))|exact P]. }
    eapply linked; [exact M|exact Stack|exact Next|exact C|].
    assert (Defs : map fst (inst_temp_defs i) = result_names (site_result site))
      by (destruct Kind as [->|[q ->]]; [apply call_defs|apply raw_call_defs]).
    eapply (tracked_write _ V Plain Reads _ _ _ _ _ _ _ v s0 s1 _ M R Path History C); try rewrite Defs.
    + exact Both.
    + intros n N. exact (returned_env_other _ _ _ _ _ Bind N).
    + exact Loss.
    + exact Write.
Qed.

Lemma open_simulate E ge c l next : let md := ge_module ge in let lo := layout_of md in
  validated md -> plain_module md -> no_dropped_reads md -> tracked md c ->
  invariant needed lo md c l -> open_lstep E ge lo l next ->
  exists d, open_step E ge c d /\ invariant needed lo md d next.
Proof.
  intros md lo V P R T I S. destruct (simulate_cut _ _ _ _ _ V P R T I S) as (d & Move & Inv & _).
  now exists d.
Qed.

Lemma allocated_cut E md : validated md -> plain_module md -> no_dropped_reads md ->
  forall ge f xs m fuel init first, ge_module ge = md -> In (IFunc f) md ->
  starts (layout_of md) f xs m fuel init first -> forall l, open_lreachable E ge (layout_of md) first l ->
  exists c, open_reachable E ge init c /\ invariant needed (layout_of md) md c l /\ snapshot_agrees (layout_of md) c l.
Proof.
  intros V Plain Reads ge f xs m fuel init first <- M (fr & st & Frame & Load & -> & ->) l Path.
  pose proof (needed_layout _ V Plain Reads) as Layout.
  set (start := mkConfig fr [] m fuel).
  assert (Run : forall a b, open_lreachable E ge (layout_of (ge_module ge)) a b ->
    forall c, open_reachable E ge start c -> invariant needed (layout_of (ge_module ge)) (ge_module ge) c a ->
    snapshot_agrees (layout_of (ge_module ge)) c a -> exists d, open_reachable E ge start d /\
      invariant needed (layout_of (ge_module ge)) (ge_module ge) d b /\ snapshot_agrees (layout_of (ge_module ge)) d b).
  { intros a b H. induction H; intros c Steps Inv Cut.
    - destruct (simulate_cut _ _ _ _ _ V Plain Reads
        (open_history _ _ _ _ _ _ _ _ _ V Plain eq_refl M Frame Steps) Inv H) as (d & S & I).
      exists d. split; [eapply rt_trans; [exact Steps|now apply rt_step]|exact I].
    - eauto.
    - destruct (IHclos_refl_trans1 _ Steps Inv Cut) as (d & S & I & C). exact (IHclos_refl_trans2 _ S I C). }
  exact (Run _ _ Path _ (rt_refl _ _ _) (initial needed _ _ _ (xs,xs) _ _ [] [] m fuel Layout V M Frame Load
    (empty_stack _ _)) (packet_cut _ _ (xs,xs) _ _ _ _ _ _ Frame)).
Qed.

Lemma open_allocated_run E md : validated md -> plain_module md -> no_dropped_reads md ->
  forall ge f xs m fuel init first, ge_module ge = md -> In (IFunc f) md ->
  starts (layout_of md) f xs m fuel init first -> forall l, open_lreachable E ge (layout_of md) first l ->
  exists c, open_reachable E ge init c /\ invariant needed (layout_of md) md c l.
Proof.
  intros V P R ge f xs m fuel init first G M Start l Path.
  destruct (allocated_cut _ _ V P R _ _ _ _ _ _ _ G M Start _ Path) as (c & Run & Inv & _). now exists c.
Qed.

(** Moving values into registers and stack slots must preserve the
    result of a run. Both runs use the same rules for outside calls.
    When a variadic function enters its first block, both runs must
    also give it the same [[snapshot]] of its arguments. *)
Definition open_allocation_sound E md lo :=
  forall ge f xs m fuel init first, ge_module ge = md -> In (IFunc f) md ->
  starts lo f xs m fuel init first -> forall l, open_lreachable E ge lo first l ->
  exists c, open_reachable E ge init c /\ LocatedAllocation.matches lo c l /\
    snapshot_agrees lo c l /\ forall o, lfinal ge lo l o -> final ge c o.

Theorem open_allocated_sound E md : validated md -> plain_module md -> no_dropped_reads md ->
  open_allocation_sound E md (layout_of md).
Proof.
  intros V Plain Reads ge f xs m fuel init first <- M Start l Path.
  destruct (allocated_cut _ _ V Plain Reads _ _ _ _ _ _ _ eq_refl M Start _ Path) as (d & Run & Inv & Cut).
  destruct (observe _ _ _ _ _ (needed_layout _ V Plain Reads) V Inv) as [Match Final].
  exists d. auto.
Qed.
