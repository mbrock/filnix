(** An adapter can call a function whose branch fuses a comparison
    with the jump. We recover its operands from the public path and
    use the private [[frame]] to justify any reloads. *)
From Stdlib Require Import List Bool String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance Walk.
From Backend Require Import Asm Plan Layout Emit Regs Fuse Amd64Word Amd64Memory Amd64Machine Amd64AllocatedHome
  Amd64Flow Amd64ProcedureLoop Amd64Labels Amd64AuditCompiler Amd64StaticUsesLines Amd64Compiled Amd64File
  Located LocatedAllocation LocatedTyped Gimso SelectRep SelectFile SelectLayout SelectEdges SelectFragment
  SelectCopy SelectMoves SelectJump SelectReturn SelectDriver SelectInv SelectWindows SelectFamilies SelectRouting
  SelectTerms SelectPhiBindings.
From Backend Require Import Amd64Step Amd64Asm Amd64Procedure Amd64LoopGuard Amd64AuditDecode Amd64Survives SelectIdentity.
From Backend Require RootJump SelectLocalJump SelectLocalPrefix SelectRuntime SelectPair SelectFused
  PacketTransfer RootRoutes RootCompare SelectLetRoute SelectFlags Amd64EmitFusion EmitOps BufferedOrigin
  BufferEntry Ledger OpenLocated BufferedBase BufferedSegment BufferedFrame FixedPublic BufferedJump BufferedArm BufferedLet.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Section Edges.
Context (effect : OpenIR.effect) (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (route : routing a) (how : BufferedOrigin.binding) (c : function_call).
Let lo := layout_of md.
Let sites := BufferedBase.support w md os a route.
Let now_at := BufferedBase.current w md os a how ge sites [] c.
Let sy := Abi.module_symbols md.
Hypothesis Built : force_pieces (module_code_allocated md) = Some os.
Hypothesis Unique : unique_labels (output_lines os) = true.
Hypothesis Honest : SelectRuntime.honest w rt.
Hypothesis Test : BufferedOrigin.buffered c = true.

(** Neither arm can restart the local declarations in this function. *)
Lemma branch_locals_by root f st locals cs b xs src yes no m fuel pc u :
  now_at root (at_inst f st locals cs b xs (JBranch src yes no) m fuel) pc u ->
  SelectLocalPrefix.declarations (prepared_insts xs) = [] ->
  SelectLocalPrefix.declarations xs = [] /\ SelectLocalJump.clear f (edge_label yes) /\ SelectLocalJump.clear f (edge_label no).
Proof.
  intros [Ready _ _ Program Path] Empty. rewrite SelectLocalJump.prepared. split; [exact Empty|].
  pose proof (proj1 (FixedPublic.inputs _ _ _ _ (proj1 Program) Ready)) as Member.
  split; eapply RootJump.target; [exact Program|exact Member|exact Path|now left|exact Program|exact Member|exact Path|right; now left].
Qed.

(** A conditional jump either names the destination or falls through
    its label. Both paths enter the chosen block before the next cut. *)
Theorem branch : forall x l pc u inner, site os md x l pc -> reaches route c pc u ->
  fam_branch x = true -> now_at inner l pc u -> OpenLocated.open_reached effect md ge c l ->
  Ledger.account w (call_memory c) (lc_mem l) ->
  run_by route (OutsideStep:=effect) BufferEntry.owned (BufferedBase.result effect w ge) ge lo (cuts os md)
    (BufferedBase.either w md os a how effect ge route c) c false l pc u.
Proof.
  intros x l pc u root Site Machine Ok Inv Public Account. pose proof Site as (X & _ & Listed & _).
  unfold fam_branch in Ok. destruct (action x) as [| | |n eb|] eqn:Act; try discriminate.
  destruct (eb_jump eb) as [p| |] eqn:Jump; try discriminate. destruct p; try discriminate.
  match type of Jump with context [PJump ?j] => destruct j as [|src t f| | | |] end; try discriminate.
  rewrite !andb_true_iff in Ok. destruct Ok as [[[Input Yes] No] Plain].
  destruct (BufferedJump.jump_start w md os a ge route how c Built x root l pc u n eb (JBranch src t f) Act Jump I Site Inv)
    as (s0 & st & locals & cs & xs & m & fuel & b & gs & -> & -> & Neg & Locals & CurrentFrame & Empty & E & Aligned & Here).
  pose proof Inv as [Ready _ _ Program (z & init & first & Zneg & Start & Path) _ _ Anchor _ _ _ _ _].
  pose proof (here _ _ _ _ _ _ _ _ CurrentFrame) as State.
  destruct (BufferedFrame.frame _ _ _ _ _ _ _ _ _ Anchor (bounds_at _ _ _ _ _ _ _ _ CurrentFrame)) as (Bounds & _).
  pose proof (local_locations ge lo [] (fn x) st locals cs (eb_label eb) xs [] (JBranch src t f) m fuel Empty) as Local.
  rewrite app_nil_r in Local. pose proof (local_run _ _ _ _ _ Local) as Skip.
  destruct (integer_at md x s0 st locals cs (eb_label eb) [] (JBranch src t f) m fuel u true src X Input
    (fun v k off InT Home => free_slot w md os a _ _ _ _ _ _ _ _ X CurrentFrame eq_refl InT (or_introl (eq_sym Home)))
    ltac:(intros v ->; now left) State (BufferedLet.typed _ _ _ _ _ how Program Ready ltac:(exists z,init,first; split; [exact Zneg|];
      split; [exact Start|eapply append_core; eassumption]))) as [value Word].
  destruct (test_prefix md (PacketTransfer.physical c) s0 a ge lo (context x) (fn x) st locals cs (eb_label eb) xs t f m fuel u src value
    Local Word Bounds State) as (Steps & Nonempty & Trace).
  set (prefix := test_lines (context x) src) in *.
  assert (Code : emitted x = prefix ++ rselected_branch (context x) Ne t f (eb_label eb) (following (lowered x) n)).
  { unfold emitted. rewrite Act,Jump. destruct src; reflexivity. }
  destruct (SelectFused.branch_window os md x n eb b gs prefix Ne "ne" t f Built Unique X Listed Act E Aligned Plain Code
    Nonempty eq_refl) as (Open & Inside & Fall).
  destruct (BufferedArm.checked effect w md os a ge route how c Built Unique Honest Test x eb t "t" _ _ _ _ _ _ _ _ X Listed Yes Inv Public Account CurrentFrame Inside (Fall t)) as (jt & T & TrueArm).
  destruct (BufferedArm.checked effect w md os a ge route how c Built Unique Honest Test x eb f "f" _ _ _ _ _ _ _ _ X Listed No Inv Public Account CurrentFrame Inside (Fall f)) as (jf & F & FalseArm).
  rewrite Code in Here. destruct (SelectRoutes.placed_split _ _ _ _ Here) as [PrefixAt Branch].
  assert (LocalTest : stays_on route prefix).
  { unfold prefix,test_lines. destruct src; try destruct (nm_find _ _);
      try (apply SelectLetRoute.append_stays; [apply SelectLetRoute.load_stays|]);
      intros line [<-|[]] v; apply ordinary_here; discriminate. }
  apply BufferedSegment.provider.
  eapply RootRoutes.finish_trace_by; [exact LocalTest|exact Nonempty|exact Trace|exact PrefixAt|exact Open|].
  intros v (Flag & Bytes & Active & Effect) Advance.
  eexists. split; [exact (local_run _ _ _ _ _ Steps)|].
  eapply RootRoutes.route_by with (cc:=Ne) (suffix:="ne"); [exact (Advance Machine)|exact Unique|reflexivity|exact Branch|exact T|exact F| |];
    cbn [condition_holds SelectCompare.test_for]; rewrite Flag;
    destruct (wrap S32 value =? 0); try discriminate; intro.
  - destruct (branch_locals_by root _ _ _ _ _ _ _ _ _ _ _ _ _ Inv ltac:(rewrite Empty; reflexivity)) as (NoneLeft & Clear & _).
    exact (TrueArm st locals cs m fuel v Neg Locals Steps Bytes ltac:(discriminate) eq_refl NoneLeft Clear Active Effect).
  - destruct (branch_locals_by root _ _ _ _ _ _ _ _ _ _ _ _ _ Inv ltac:(rewrite Empty; reflexivity)) as (NoneLeft & _ & Clear).
    exact (FalseArm st locals cs m fuel v Neg Locals Steps Bytes ltac:(discriminate) eq_refl NoneLeft Clear Active Effect).
Qed.

(** The comparison reads both operands before the edge can overwrite
    either register. The chosen arm receives the ghost result together
    with the unchanged physical homes. *)
Theorem fused : forall x l pc u inner, site os md x l pc -> reaches route c pc u ->
  fam_fused x = true -> now_at inner l pc u -> OpenLocated.open_reached effect md ge c l ->
  Ledger.account w (call_memory c) (lc_mem l) ->
  run_by route (OutsideStep:=effect) BufferEntry.owned (BufferedBase.result effect w ge) ge lo (cuts os md)
    (BufferedBase.either w md os a how effect ge route c) c false l pc u.
Proof.
  intros x l pc u root Site Machine Ok Inv Public Account. pose proof Site as (X & Fn & Listed & _).
  destruct (fused_form _ Ok) as (n & eb & cc & half & q & y & t & f & Act & Jump & Check).
  unfold fused_ok in Check. destruct (EmitOps.cond_code cc) as [suffix|] eqn:Cond; [|discriminate].
  rewrite !andb_true_iff in Check. destruct Check as [[[[[Hidden A] B] Yes] No] Calls].
  destruct (SelectFused.fused_site _ _ _ _ _ _ _ _ _ _ _ _ _ _ Act Jump Site Hidden)
    as (b & gs & d & xs & -> & E & Aligned & Here & Point & Prepared & Ghost & Member).
  pose proof Inv as [Ready _ _ Program Reach _ _ Anchor _ [[_ Phase]|[Suffix _]] _ _ _]; [|now elim (fresh_cut _ _ Built _ X)].
  pose proof (proj1 Program) as Valid.
  inversion Phase as [inner fr st cs fuel pc' u' Frame Load Seed _ _|l' pc' u' Control [s0 CurrentFrame]|l' pc' u' r z Resume _ _|]; subst.
  4: { discriminate Point. }
  - unfold call_frame in Frame. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks (call_function inner)); [discriminate|].
    injection Frame as <-. cbn [lc_frame placed lf_at fr_at] in Point. destruct (variadic_func (call_function inner)); discriminate.
  - destruct l as [[func st locals doom pt] cs m fuel]. destruct Control as (Doom & Objects & Neg & _).
    cbn [lc_frame lc_callers lf_fn lf_at lf_locals lf_doomed] in Fn,Doom,Objects,Point. subst func doom pt.
    set (cur := at_inst (fn x) st locals cs (eb_label eb) xs (JBranch (Tmp d) t f) m fuel) in *.
    pose proof (here _ _ _ _ _ _ _ _ CurrentFrame) as State.
    destruct (item_facts _ _ X) as (At & _ & Plan & Context & _).
    assert (Pm : lo_place lo (fn x) = placement_of x).
    { change (function_placement sy (fn x) = placement_of x). unfold function_placement,sy. now rewrite Plan,Context. }
    set (k := SelectCompare.int_class half) in *.
    set (i := Let d W (Cmp cc k) [q;y]).
    destruct (SelectFused.skip_prefix ge lo (fn x) st locals (lc_callers cur) (eb_label eb) xs (JBranch (Tmp d) t f)
      m fuel d W _ _ (or_introl eq_refl) Prepared) as (locs & Empty & Skip).
    set (atcmp := at_inst (fn x) st locals cs (eb_label eb) (i::locs) (JBranch (Tmp d) t f) m fuel).
    assert (Reads : located_operands lo atcmp).
    { apply (BufferedLet.typed _ _ _ _ _ how Program Ready). destruct Reach as (z & init & first & N & Start & Path).
      exists z,init,first. split; [exact N|]. split; [exact Start|]. eapply append_core; [exact Path|exact (local_run _ _ _ _ _ Skip)]. }
    assert (Input : forall arg, In arg [q;y] -> integer_source x k arg = true ->
      exists z, input_word half (context x) s0 u (view (lo_place lo (fn x)) st) arg z).
    { intros arg Use Arg. exact (integer_at md x s0 st locals cs (eb_label eb) (i::locs) (JBranch (Tmp d) t f) m fuel u half arg X Arg
        (fun v kind off InT Home => free_slot w md os a _ _ _ _ _ _ _ _ X CurrentFrame eq_refl InT (or_introl (eq_sym Home)))
        ltac:(intros v Eq; apply Amd64EmitFusion.value_names; now rewrite <- Eq) State Reads). }
    destruct (Input q (or_introl eq_refl) A) as [vx Left].
    destruct (Input y (or_intror (or_introl eq_refl)) B) as [vy Right].
    set (prefix := rcompare_flags (context x) k q y).
    pose proof (SelectPair.compare_nonempty (context x) half q y) as Nonempty.
    assert (Code : emitted x = prefix ++ rselected_branch (context x) cc t f (eb_label eb) (following (lowered x) n))
      by (unfold emitted; now rewrite Act,Jump).
    pose proof (SelectFused.branch_window os md x n eb b gs prefix cc suffix t f Built Unique X Listed Act E Aligned Calls Code
      Nonempty Cond) as Window. destruct Window as (Open & Inside & Fall).
    destruct (BufferedArm.checked effect w md os a ge route how c Built Unique Honest Test x eb t "t" _ _ _ _ _ _ _ _ X Listed Yes Inv Public Account CurrentFrame Inside (Fall t)) as (jt & T & TrueArm).
    destruct (BufferedArm.checked effect w md os a ge route how c Built Unique Honest Test x eb f "f" _ _ _ _ _ _ _ _ X Listed No Inv Public Account CurrentFrame Inside (Fall f)) as (jf & F & FalseArm).
    destruct State as (pl & rc & P & C & Body).
    change (Abi.lower_function (Abi.module_symbols md) (fn x) = Some pl) in P. rewrite Plan in P. injection P as <-.
    change (allocated_context (Abi.module_symbols md) (fn x) (lowered x) = Some rc) in C. rewrite Context in C. injection C as <-.
    rewrite Code in Here. rewrite <- Pm in Member,Ghost.
    assert (Names : NoDup (map fst (pm_temps (lo_place lo (fn x))))) by
      (rewrite Pm; exact (valid_function_temps _ _ Valid (nth_error_In _ _ At))).
    destruct (BufferedFrame.frame _ _ _ _ _ _ _ _ _ Anchor (bounds_at _ _ _ _ _ _ _ _ CurrentFrame)) as (Bounds & _).
    pose proof (proj1 (body_frame _ _ _ _ _ Body)) as BP.
    destruct (SelectPair.branch_input _ (PacketTransfer.physical c) _ (lc_mem cur) _ _ _ _ _ Bounds BP Left) as (lhs & P1 & Safe1 & V1).
    destruct (SelectPair.branch_input _ (PacketTransfer.physical c) _ (lc_mem cur) _ _ _ _ _ Bounds BP Right) as (r & P2 & Safe2 & V2).
    pose proof (SelectFlags.flags_trace a (PacketTransfer.physical c) lo cur (context x) half cc suffix q y lhs r u Cond P1 P2 Safe1 Safe2) as Trace.
    rewrite V1,V2 in Trace.
    apply BufferedSegment.provider.
    eapply (RootCompare.compare_run_by md c a route ge _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ half cc suffix q y u _ _ _ jt jf cur prefix
      (SelectLetRoute.compare_stays route _ _ _ _) Machine Skip Unique Empty Cond (input_value _ _ _ ge _ _ _ half Left) (input_value _ _ _ ge _ _ _ half Right)
      Nonempty Trace Names Member Ghost Body Here Open T F).
    + intros take last v target Steps New Keep Bytes Map.
      destruct (branch_locals_by root _ _ _ _ _ _ _ _ _ _ _ _ _ Inv ltac:(rewrite Prepared; reflexivity)) as (NoneLeft & YesClear & NoClear).
      destruct take; [apply (TrueArm last locals cs m fuel v Neg Objects Steps Bytes ltac:(discriminate) eq_refl NoneLeft YesClear)|
        apply (FalseArm last locals cs m fuel v Neg Objects Steps Bytes ltac:(discriminate) eq_refl NoneLeft NoClear)].
      all: try (exists (lowered x),(context x); exact (conj Plan (conj Context New))).
      all: split; [reflexivity|]; split; [reflexivity|]; split; [exact Keep|]; split; [exact Map|split; [reflexivity|intros p Away; congruence]].
  - now elim (fresh_cut _ _ Built _ X).
Qed.

(** The processor can test a pointer or an arithmetic result without saving
    either intermediate result. We show that the IR can record both
    results without overwriting a value that the chosen branch needs. *)
Theorem pair : forall x l pc u inner, site os md x l pc -> reaches route c pc u ->
  SelectPair.fam_pair checked_edge x = true -> now_at inner l pc u -> OpenLocated.open_reached effect md ge c l ->
  Ledger.account w (call_memory c) (lc_mem l) ->
  run_by route (OutsideStep:=effect) BufferEntry.owned (BufferedBase.result effect w ge) ge lo (cuts os md)
    (BufferedBase.either w md os a how effect ge route c) c false l pc u.
Proof.
  intros x l pc u root Site Machine Ok Inv Public Account. pose proof Site as (X & Fn & Listed & _).
  destruct (SelectPair.pair_form _ _ Ok) as (n & eb & q & k & o & args & cc & half & y & t & f & Act & Jump & Check).
  unfold SelectPair.accepts_pair in Check. destruct (EmitOps.cond_code cc) as [suffix|] eqn:Cond; [|discriminate].
  rewrite !andb_true_iff in Check. destruct Check as [[[[Hidden Pair] Yes] No] Calls].
  destruct (SelectFused.hidden_site os md x l pc n eb t f (placement_of x)
    (fun d => [Let q k o args; Let d W (Cmp cc (SelectCompare.int_class half)) [Tmp q;y]]) Act
    (fun b gs A => SelectPair.pair_suffix _ _ _ _ _ _ _ _ _ _ _ _ _ A Jump) Site Hidden)
    as (b & gs & d & xs & -> & E & Aligned & Here & Point & Prepared & Ghost & Member).
  pose proof Inv as [Ready _ _ Program Reach _ _ Anchor _ [[_ Phase]|[Suffix _]] _ _ _]; [|now elim (fresh_cut _ _ Built _ X)].
  pose proof (proj1 Program) as Valid.
  inversion Phase as [inner fr st cs fuel pc' u' Frame Load Seed _ _|l' pc' u' Control [s0 CurrentFrame]|l' pc' u' r z Resume _ _|]; subst.
  4: { discriminate Point. }
  - unfold call_frame in Frame. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks (call_function inner)); [discriminate|].
    injection Frame as <-. cbn [lc_frame placed lf_at fr_at] in Point. destruct (variadic_func (call_function inner)); discriminate.
  - destruct l as [[func st locals doom pt] cs m fuel]. destruct Control as (Doom & Objects & Neg & _).
    cbn [lc_frame lf_fn lf_at lf_locals lf_doomed] in Fn,Doom,Objects,Point. subst func doom pt.
    destruct (item_facts _ _ X) as (At & _ & Plan & Context & _).
    assert (Pm : lo_place lo (fn x) = placement_of x).
    { change (function_placement sy (fn x) = placement_of x). unfold function_placement,sy. now rewrite Plan,Context. }
    destruct (SelectPair.pair_window os md x n eb b gs q k o args cc half y t f suffix
      Built Unique X Listed Act E Aligned Calls Jump Cond) as (Code & Open & Inside & Fall).
    destruct (BufferedArm.checked effect w md os a ge route how c Built Unique Honest Test x eb t "t" _ _ _ _ _ _ _ _ X Listed Yes Inv Public Account CurrentFrame Inside (Fall t)) as (jt & T & TrueArm).
    destruct (BufferedArm.checked effect w md os a ge route how c Built Unique Honest Test x eb f "f" _ _ _ _ _ _ _ _ X Listed No Inv Public Account CurrentFrame Inside (Fall f)) as (jf & F & FalseArm).
    destruct (here _ _ _ _ _ _ _ _ CurrentFrame) as (pl & rc & P & C & Body).
    change (Abi.lower_function (Abi.module_symbols md) (fn x) = Some pl) in P. rewrite Plan in P. injection P as <-.
    change (allocated_context (Abi.module_symbols md) (fn x) (lowered x) = Some rc) in C. rewrite Context in C. injection C as <-.
    rewrite Code in Here. fold (placement_of x) in Pair. rewrite <- Pm in Member,Ghost,Pair.
    assert (Names : NoDup (map fst (pm_temps (lo_place lo (fn x))))) by
      (rewrite Pm; exact (valid_function_temps _ _ Valid (nth_error_In _ _ At))).
    assert (Reads : forall next, lreachable ge lo (at_inst (fn x) st locals cs (eb_label eb) xs (JBranch (Tmp d) t f) m fuel) next ->
      located_operands lo next).
    { intros next Steps. apply (BufferedLet.typed _ _ _ _ _ how Program Ready). destruct Reach as (z & init & first & N & Start & Path).
      exists z,init,first. split; [exact N|]. split; [exact Start|]. eapply append_core; [exact Path|exact Steps]. }
    assert (Free : SelectLet.free_slots (lo_place lo (fn x)) (context x) s0 u).
    { rewrite Pm. intros v kind off InT Home.
      exact (free_slot w md os a _ _ _ _ _ _ _ _ X CurrentFrame eq_refl InT (or_introl (eq_sym Home))). }
    assert (Compare : stays_on route (rcompare_with_reg (context x) half (reg_name "a" half) y)).
    { unfold rcompare_with_reg. destruct (direct_src_operand _ _ _);
        [|apply SelectLetRoute.append_stays; [apply SelectLetRoute.load_stays|]];
        intros line [<-|[]] v; apply ordinary_here; discriminate. }
    destruct (BufferedFrame.frame _ _ _ _ _ _ _ _ _ Anchor (bounds_at _ _ _ _ _ _ _ _ CurrentFrame)) as (Bounds & _).
    apply BufferedSegment.provider.
    eapply (RootCompare.checked_route_by md c a route ge _ _ _ (context x) s0 (fn x) st locals cs (eb_label eb) xs d t f m fuel
      half cc suffix q y u _ jt jf k o args (SelectLetRoute.int_stays route _ _ _ _ _ _ _) Compare Machine Pair Unique Prepared Cond Names Member Ghost Body
      Bounds Free Reads Here Open T F).
    + intros take last v target Steps New Keep Bytes Map.
      destruct (branch_locals_by root _ _ _ _ _ _ _ _ _ _ _ _ _ Inv ltac:(rewrite Prepared; reflexivity)) as (NoneLeft & YesClear & NoClear).
      destruct take; [apply (TrueArm last locals cs m fuel v Neg Objects Steps Bytes ltac:(discriminate) eq_refl NoneLeft YesClear)|
        apply (FalseArm last locals cs m fuel v Neg Objects Steps Bytes ltac:(discriminate) eq_refl NoneLeft NoClear)].
      all: try (exists (lowered x),(context x); exact (conj Plan (conj Context New))).
      all: split; [reflexivity|]; split; [reflexivity|]; split; [exact Keep|]; split; [exact Map|split; [reflexivity|intros p Away; congruence]].
  - now elim (fresh_cut _ _ Built _ X).
Qed.
End Edges.
