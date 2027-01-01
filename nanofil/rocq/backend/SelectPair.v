(** The allocator can fuse two bindings into one branch. It computes
    the first result in RAX and compares it without saving either
    result. The located machine needs both bindings, so we recover
    the two original instructions before following the machine lines. *)

From Stdlib Require Import List String Bool ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics Dominance.
From Backend Require Import Asm Plan Layout Emit EmitOps Regs Amd64Word Amd64Machine Amd64Step
  Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64AuditDecode
  Amd64Labels Amd64File Amd64AllocatedHome Amd64StaticUsesLines Amd64Survives Located LocatedAllocation
  LocatedTyped LocatedNeed Gimso SelectRep SelectFile SelectCompare SelectJump SelectFragment
  SelectMoves SelectLayout SelectEdges SelectWindows SelectDriver SelectRoutes SelectFlight Fuse Amd64AuditCompiler
  SelectFused SelectALU SelectSpill SelectMemoryALU Amd64Compiled SelectLiveness SelectFlags SelectLet Amd64Memory.
From Backend Require SelectHomes SelectPhi Amd64EmitFusion SelectCount SelectWiden SelectScratch SelectCarry SelectThree SelectStaged SelectShortcut.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma pair_suffix pl b eb gs x h o args cc k y t f : aligned pl b eb gs ->
  eb_jump eb = EJumpLetCmp x h o args cc k y t f ->
  exists d, b_jump b = JBranch (Tmp d) t f /\
    prepared_insts (residual b gs) = [Let x h o args; Let d W (Cmp cc k) [Tmp x;y]].
Proof.
  intros (_ & _ & _ & _ & _ & End & _) Jump. unfold ending in End. rewrite Jump in End.
  destruct End as (hidden & Cover & Shape).
  inversion Shape as [| |es i j d c kind n width op vs right a other Simple Full Branch]; subst.
  exists d. split.
  - destruct (b_jump b); cbn [Abi.lower_jump] in Branch;
      repeat match type of Branch with context [match ?v with _ => _ end] => destruct v end; congruence.
  - assert (Eq : hidden = [EPlain j (PInst (FPlain (Let x h o args)));
                           EPlain i (PInst (FPlain (Let d W (Cmp cc k) [Tmp x;y])))]).
    { apply (f_equal (@rev einst)) in Full. cbn [rev] in Full. rewrite !rev_involutive, <- app_assoc in Full.
      now apply app_inv_head in Full. }
    subst hidden. inversion Cover as [|xs e rest es Pick More Source]; subst.
    inversion More as [|ys e tail es Second Last Rest]; subst. inversion Last; subst.
    apply plain_chunk in Pick,Second. now rewrite Pick,Second.
Qed.

(** Source locations can precede either binding or follow the second
    one. The machine takes no steps for them, so the located machine
    crosses each gap before reading the next operand. *)
Lemma pair_point xs n k o args d cc h y :
  let i := Let n k o args in let cmp := Let d W (Cmp cc h) [Tmp n;y] in
  (k = W \/ k = L) -> prepared_insts xs = [i;cmp] ->
  exists pre mid tail, xs = pre ++ i :: mid ++ cmp :: tail /\
    prepared_insts pre = [] /\ prepared_insts mid = [] /\ prepared_insts tail = [].
Proof.
  intros i cmp Width Pair. destruct (prepared_split xs [i] [cmp] Pair) as (first & second & -> & A & B).
  destruct (split_locations first) as (pre & rest & -> & P & Head).
  destruct (split_locations second) as (gap & more & -> & G & Next).
  unfold prepared_insts in A,B,P,G. rewrite flat_map_app,P in A. rewrite flat_map_app,G in B.
  destruct (single_source _ n k o args Head Width A) as (after & -> & E).
  destruct (single_source _ d W _ _ Next (or_introl eq_refl) B) as (tail & -> & T).
  exists pre,(after ++ gap),tail. split.
  { rewrite <- app_assoc. cbn [app]. now rewrite <- app_assoc. }
  split; [exact P|]. split; [|exact T]. unfold prepared_insts in *. now rewrite flat_map_app,E,G.
Qed.

(** The first binding can use several lines. Until its last line
    finishes, each memory operand belongs to the same located state.
    The comparison starts at the very next line, without a cut. *)
Lemma finish_trace_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt code} (a : addresses rt code) (mode : routing a) ge lo cut inv c l pc u lines post :
  let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut inv c in
  stays_on mode lines ->
  lines <> [] -> trace a c lo l lines u post -> placed_at code pc lines ->
  (forall j, (pc < j <= pc + List.length lines)%nat -> cut j = false) ->
  (forall v, post v -> (reaches mode c pc u -> reaches mode c (pc + List.length lines)%nat v) ->
    exists next, lreachable ge lo l next /\ run false next (pc + List.length lines)%nat v) -> run false l pc u.
Proof.
  intros run. revert pc u. induction lines as [|[| |op suf args|] lines IH]; intros pc u Local Nonempty Exec Here Open End; try contradiction.
  destruct (placed_cons _ _ _ _ Here) as [At More]. destruct Exec as [Access Step].
  eapply routed_line; [exact At|exact (Local _ (or_introl eq_refl) u)|exact Access|]. intro h. destruct (Step h pc) as (v & Next & Rest).
  rewrite Next. cbn [List.length] in Open,End. rewrite (Open (S pc) ltac:(lia)).
  destruct lines as [|op' lines].
  - cbn [List.length] in End. rewrite Nat.add_1_r in End. apply End; [exact Rest|]. intro Start. eapply reach_step; [eassumption|eassumption|exact (Local _ (or_introl eq_refl) u)|eassumption].
  - exists l. split; [apply rt_refl|]. apply (IH _ _ (fun x H => Local x (or_intror H)) ltac:(discriminate) Rest More); [intros; apply Open; lia|].
    rewrite Nat.add_succ_r in End. intros last Done Reach. apply End; [exact Done|].
    intro Start. apply Reach. eapply reach_step; [eassumption|eassumption|exact (Local _ (or_introl eq_refl) u)|eassumption].
Qed.

Lemma run_trace_from_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt code} (a : addresses rt code) (mode : routing a) ge lo cut inv c l pc u lines post :
  let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut inv c in
  stays_on mode lines ->
  trace a c lo l lines u post -> placed_at code pc lines ->
  (forall j, (pc < j <= pc + List.length lines)%nat -> cut j = false) ->
  (forall v, post v -> (reaches mode c pc u -> reaches mode c (pc + List.length lines)%nat v) ->
    run false l (pc + List.length lines)%nat v) -> run false l pc u.
Proof.
  intros run Local Trace Here Open End. destruct lines; [rewrite Nat.add_0_r in End; apply End; auto|].
  eapply finish_trace_by; [exact Local| |exact Trace|exact Here|exact Open|]; [discriminate|].
  intros v Done Reach. exists l. split; [apply rt_refl|exact (End v Done Reach)].
Qed.

Lemma run_trace_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt code} (a : addresses rt code) (mode : routing a) ge lo cut inv c l pc u lines post :
  let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut inv c in
  stays_on mode lines ->
  trace a c lo l lines u post -> placed_at code pc lines ->
  (forall j, (pc < j <= pc + List.length lines)%nat -> cut j = false) ->
  (forall v, post v -> run false l (pc + List.length lines)%nat v) -> run false l pc u.
Proof.
  intros run Local Trace Here Open End. eapply run_trace_from_by; [exact Local|exact Trace|exact Here|exact Open|].
  intros v Done _. exact (End v Done).
Qed.

(** A comparison reads only the low word of a wide operand when
    the IR requests a word. For a spill, the frame still owns all
    eight bytes, so it also owns the shorter read. *)
Lemma branch_input rc c s m u e half arg x : within c s -> get_reg S64 RBP u = stack s - 8 ->
  input_word half rc s u e arg x -> exists p, locate rc arg = Some p /\
    allowed rc c m u (width half) p /\ read_input (width half) p u = wrap (width half) x.
Proof.
  intros Bounds BP. unfold locate,input_word. destruct arg as [n|n|]; [|intros ->; exists (Literal n); repeat split|contradiction].
  intros [_ Place]. destruct (nm_find n _) as [r|].
  - exists (FromReg r). split; [reflexivity|]. split; [exact I|]. rewrite Place. unfold read_input,get_reg.
    now rewrite wrap_narrower by (destruct half; cbn; lia).
  - destruct Place as (off & Slot & Ok & ->). rewrite Slot. exists (FromSlot off). split; [reflexivity|].
    split; [exists s; now apply slot_accessible|]. unfold read_input,contents,at_slot. rewrite BP.
    apply read_at_narrower. destruct half; cbn; lia.
Qed.

Lemma right_nonempty rc h r y : rcompare_with_reg rc h r y <> [].
Proof.
  unfold rcompare_with_reg. destruct (direct_src_operand _ _ _); [discriminate|].
  intro Nil. apply app_eq_nil in Nil. destruct Nil as [_ Bad]. discriminate.
Qed.

Lemma compare_nonempty rc half x y : rcompare_flags rc (int_class half) x y <> [].
Proof.
  destruct half,x; cbn [int_class rcompare_flags]; try destruct (nm_find _ _); try apply right_nonempty;
    intro Nil; apply app_eq_nil in Nil; exact (right_nonempty _ _ _ _ (proj2 Nil)).
Qed.

(** The processor can reload either operand before setting the flags.
    Only the final flags decide the branch. The located machine records
    the comparison result and consumes it before either edge runs. *)
Lemma compare_run_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} md c {rt code} (a : addresses rt code) (mode : routing a) ge cut inv pc rc s fn st locals cs b locs d t f m fuel
    half cc suffix x y u vx vy next jt jf initial prefix :
  let lo := layout_of md in let pm := lo_place lo fn in
  let i := Let d W (Cmp cc (int_class half)) [x;y] in
  let l := cursor fn st locals cs b (i::locs) (JBranch (Tmp d) t f) m fuel in
  let branch := (pc + List.length prefix)%nat in
  let lines := rselected_branch rc cc t f b next in
  let dst := fun target last => mkLConfig (mkLFrame fn last locals None (Enter (edge_label target) (Some b))) cs m fuel in
  stays_on mode prefix -> reaches mode c pc u -> local_path ge lo [] initial l -> unique_labels code = true -> prepared_insts locs = [] -> cond_code cc = Some suffix ->
  value_x ge (view pm st) (int_class half) x = Some (WInt vx) ->
  value_x ge (view pm st) (int_class half) y = Some (WInt vy) ->
  prefix <> [] -> trace a c lo initial prefix u (comparison_result u half cc vx vy) ->
  NoDup (map fst (pm_temps pm)) -> In (d,W) (pm_temps pm) -> pm_home pm d = HGhost d false ->
  body pm rc s st u -> placed_at code pc (prefix ++ lines) ->
  (forall j, (pc < j <= branch)%nat -> cut j = false) ->
  label_pc code (edge_name rc t) = Some jt -> label_pc code (edge_name rc f) = Some jf ->
  (forall (take : bool) last v, let target := if take then t else f in
    local_path ge lo [] initial (dst target last) -> body pm rc s last v -> inherits st last ->
    bytes v = bytes u -> mapped v = mapped u ->
    arm_by (result:=result) a mode ge lo cut inv c (dst target last) branch (branch + List.length lines)%nat v
      (redge_moves rc b target (if take then "t" else "f")) (edge_name rc target)
      (if take then jt else jf) (to_next target next)) ->
  run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut inv c false initial pc u.
Proof.
  intros lo pm i l branch lines dst Local Machine Prefix Unique Skip Code X Y Nonempty Trace Names Member Ghost Body Here Open T F End.
  destruct (placed_split _ _ _ _ Here) as [First Tail].
  eapply finish_trace_by; [exact Local|exact Nonempty|exact Trace|exact First|exact Open|].
  intros v [Same Bit] Advance. set (take := condition_holds (test_for cc) (flags v)).
  assert (Eval : inst_step ge (frame_of lo (lc_frame l)) m i =
    Some (IContinue (put d (WInt (if take then 1 else 0)) (view pm st)) locals m)).
  { unfold l,i,pm in *. destruct half; cbn -[value_x view cond_bit lo_place wrap take flag_bit] in X,Y,Bit |- *;
      rewrite X,Y; cbn -[cond_bit wrap take]; rewrite Bit; reflexivity. }
  unfold l in Eval. rewrite <- (app_nil_r locs) in Eval.
  destruct (hidden_let md ge fn st locals cs b locs [] _ m fuel d W _ _ _ rc s u Skip (or_introl eq_refl)
    Names Member Ghost Body Eval) as (last & Path & Read & New & Keep).
  rewrite app_nil_r in Path.
  assert (Reach : local_path ge lo [] initial (dst (if take then t else f) last)).
  { eapply rt_trans; [exact Prefix|]. eapply rt_trans; [exact Path|]. now apply branch_bit. }
  exists (dst (if take then t else f) last). split; [exact (local_run _ _ _ _ _ Reach)|].
  specialize (End take last v Reach (preserve_body _ _ _ _ _ _ Same New) Keep (proj1 Same) (proj1 (proj2 Same))).
  eapply route_by; [exact (Advance Machine)|exact Unique|exact Code|exact Tail|exact T|exact F| |];
    fold take; intro Taken; rewrite Taken in End |- *; exact End.
Qed.

(** RAX holds the first result, even when the comparison reads only
    its low word. The located machine reads the other operand after
    the first binding, just as it would without fusion. *)
Lemma pair_route_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} md c {rt code} (a : addresses rt code) (mode : routing a) ge cut inv pc rc s fn st locals cs b mid locs d t f m fuel
    half cc suffix n y u next jt jf initial k o args value :
  let lo := layout_of md in let pm := lo_place lo fn in
  let i := Let n k o args in let cmp := Let d W (Cmp cc (int_class half)) [Tmp n;y] in
  let jump := JBranch (Tmp d) t f in let l := cursor fn st locals cs b (i::mid ++ cmp::locs) jump m fuel in
  let atcmp := fun last => cursor fn last locals cs b (cmp::locs) jump m fuel in
  let prefix := rint_op_into rc o k args None "rax" "eax" in
  let test := rcompare_with_reg rc half (reg_name "a" half) y in
  let lines := rselected_branch rc cc t f b next in let branch := (pc + List.length prefix + List.length test)%nat in
  let dst := fun target last => mkLConfig (mkLFrame fn last locals None (Enter (edge_label target) (Some b))) cs m fuel in
  stays_on mode prefix -> stays_on mode test -> reaches mode c pc u -> local_path ge lo [] initial l -> unique_labels code = true -> prepared_insts mid = [] -> prepared_insts locs = [] ->
  cond_code cc = Some suffix -> (k = W \/ k = L) ->
  NoDup (map fst (pm_temps pm)) -> In (n,k) (pm_temps pm) -> pm_home pm n = HGhost n false ->
  In (d,W) (pm_temps pm) -> pm_home pm d = HGhost d false -> body pm rc s st u ->
  inst_step ge (frame_of lo (lc_frame l)) m i = Some (IContinue (put n (WInt value) (view pm st)) locals m) ->
  trace a c lo initial prefix u (delivered u RAX value) ->
  (forall last v, lreachable ge lo initial (atcmp last) -> body pm rc s last v -> mapped v = mapped u ->
    exists p, locate rc y = Some p /\ allowed rc c (lc_mem initial) v (width half) p /\
      value_x ge (view pm last) (int_class half) y = Some (WInt (read_input (width half) p v))) ->
  placed_at code pc (prefix ++ test ++ lines) ->
  (forall j, (pc < j <= branch)%nat -> cut j = false) ->
  label_pc code (edge_name rc t) = Some jt -> label_pc code (edge_name rc f) = Some jf ->
  (forall (take : bool) last v, let target := if take then t else f in
    local_path ge lo [] initial (dst target last) -> body pm rc s last v -> inherits st last ->
    bytes v = bytes u -> mapped v = mapped u ->
    arm_by (result:=result) a mode ge lo cut inv c (dst target last) branch (branch + List.length lines)%nat v
      (redge_moves rc b target (if take then "t" else "f")) (edge_name rc target)
      (if take then jt else jf) (to_next target next)) ->
  run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut inv c false initial pc u.
Proof.
  intros lo pm i cmp jump l atcmp prefix test lines branch dst Local TestLocal Machine Start Unique Mid Skip Code Width Names N Ghost D Hidden
    Body Eval Trace Input Here Open T F End.
  destruct (placed_split _ _ _ _ Here) as [First Tail].
  destruct (hidden_let md ge fn st locals cs b mid (cmp::locs) jump m fuel n k o args value rc s u
    Mid Width Names N Ghost Body Eval) as (last & Path & Read & New & Keep).
  assert (Reach : local_path ge lo [] initial (atcmp last)) by (eapply rt_trans; eassumption).
  unfold branch in Open. eapply run_trace_from_by; [exact Local|exact Trace|exact First|intros; apply Open; lia|].
  intros v [Same Result] Advance. pose proof (preserve_body _ _ _ _ _ _ Same New) as Rep.
  assert (X : value_x ge (view pm last) (int_class half) (Tmp n) = Some (WInt (get_reg (width half) RAX v))).
  { unfold value_x,pm,lo. rewrite Read, <- Result. unfold get_reg.
    destruct half; [exact (f_equal (fun z => Some (WInt z)) (wrap_narrower S32 S64 (regs v RAX) ltac:(cbn; lia)))|
      exact (f_equal (fun z => Some (WInt z)) (wrap_wrap S64 (regs v RAX)))]. }
  destruct (Input last v (local_run _ _ _ _ _ Reach) Rep (proj1 (proj2 Same))) as (p & Loc & Access & Y).
  pose proof (right_trace a c lo initial rc half cc suffix None y p v v Code
    (conj eq_refl (conj eq_refl (fun _ _ _ => eq_refl))) Loc Access) as Flags.
  eapply (compare_run_by md c a mode ge cut inv _ rc s fn last locals cs b locs d t f m fuel half cc suffix (Tmp n) y v
    _ _ next jt jf initial test TestLocal (Advance Machine) Reach Unique Skip Code X Y (right_nonempty _ _ _ _) Flags
    Names D Hidden Rep Tail ltac:(intros; apply Open; lia) T F).
  intros take final w target Land Homes From Bytes Map. apply End; try assumption.
  - intros h cap Cell Nonnull. destruct (From h cap Cell Nonnull) as [q Old]. exact (Keep q cap Old Nonnull).
  - now rewrite Bytes,(proj1 Same).
  - now rewrite Map,(proj1 (proj2 Same)).
Qed.

(** A pointer conversion copies the address. The located read still
    checks the [[capability]] cell, even though RAX needs only the
    address word. Arithmetic uses the same reloads as a spilled result
    but leaves the answer in RAX instead of storing it. *)
Section Prefix.
Context {rt code} (a : addresses rt code) (c : function_call) (ge : genv) (lo : layout) (initial : lconfig)
  (rc : rctx) (fn : func) (st : store) (locals : list (name * option oid)) (cs : list (lframe * pending))
  (b : name) (rest : list inst) (j : jump) (m : Memory.mem) (fuel : Z) (d : name) (u : machine).
Let pm := lo_place lo fn.

Definition computes k o args :=
  let i := Let d k o args in let l := cursor fn st locals cs b (i::rest) j m fuel in
  exists value, inst_step ge (frame_of lo (lc_frame l)) m i = Some (IContinue (put d (WInt value) (view pm st)) locals m) /\
    trace a c lo initial (rint_op_into rc o k args None "rax" "eax") u (delivered u RAX value).

(** A word move into EAX clears the high half of RAX. A proof about
    the low bits alone would not justify reading the full result. *)
Lemma move_trace half x p : locate rc x = Some p -> allowed rc c (lc_mem initial) u (width half) p ->
  trace a c lo initial (rload_into rc x half "rax" "eax") u (delivered u RAX (read_input (width half) p u)).
Proof.
  intros A Left.
  pose proof (SelectScratch.stage_operand a c lo initial rc x p half "a" RAX u A Left (or_introl (conj eq_refl eq_refl))) as Load.
  assert (Lines : rload_into rc x half "rax" "eax" = rload rc x (int_class half) "a").
  { destruct half,x; try reflexivity; cbn [int_class class_half rload_into rload];
      destruct (nm_find _ _) as [r|]; try reflexivity; destruct r; reflexivity. }
  rewrite Lines. eapply trace_move; [exact Load|]. split.
  - split; [reflexivity|]. split; [reflexivity|]. intros. now apply get_set_reg_other.
  - rewrite get_set_reg_same by easy. rewrite <- (input_range (width half) p u) at 1.
    rewrite wrap_wider by (destruct half; cbn; lia). apply input_range.
Qed.

Lemma pointer_prefix x src cap : locate rc x = Some src -> allowed rc c (lc_mem initial) u S64 src ->
  value_x ge (view pm st) P x = Some (WPtr (mkPtr (read_input S64 src u) cap)) -> computes L Ptoi [x].
Proof.
  intros Loc Access Read. exists (read_input S64 src u). split.
  - unfold pm in Read. cbn -[value_x view lo_place read_input]. now rewrite Read.
  - exact (move_trace false x src Loc Access).
Qed.

(** The emitter drops a shift whose immediate count masks to zero.
    The source still passes through the same width-specific load. *)
Lemma shift_result_trace kind half x y p q :
  locate rc x = Some p -> locate rc y = Some q ->
  allowed rc c (lc_mem initial) u (width half) p -> allowed rc c (lc_mem initial) u S32 q ->
  trace a c lo initial (SelectCount.shift_core rc kind half x y None) u (delivered u RAX
    (SelectCount.shifted kind half (read_input (width half) p u) (SelectCount.count half (read_input S32 q u)))).
Proof.
  intros X Y Left Right. destruct (SelectCount.active_count half y) eqn:Active.
  - exact (proj2 (SelectCount.shift_trace a c lo initial rc kind half x y p q None u X Y Active Left Right)).
  - destruct y as [|i|]; try discriminate. injection Y as <-.
    apply negb_false_iff in Active. unfold SelectCount.shift_core,rshift_into.
    replace (i mod (if half then 32 else 64)) with (SelectCount.count half i) by (destruct half; reflexivity).
    rewrite Active,app_nil_r. apply Z.eqb_eq in Active.
    cbn [read_input]. rewrite (proj2 (SelectCount.count_mask half i)),Active.
    destruct kind; unfold SelectCount.shifted; rewrite Z.pow_0_r,?Z.mul_1_r,?Z.div_1_r,?wrap_signed_at,?input_range;
      exact (move_trace half x p X Left).
Qed.

(** The emitter can load a wide left literal into RCX after moving the
    right operand into RAX. We can reuse the reversed trace only when
    the operation commutes and the two instruction lists agree. *)
Definition reversed_stage half t x y p q := SelectStaged.commutative t &&
  SelectStaged.staged rc half t y x None q p &&
  (if same_lines (core rc half t x y None) (core rc half t y x None) then true else false).

Lemma reversed_trace half t x y p q :
  locate rc x = Some p -> locate rc y = Some q ->
  allowed rc c (lc_mem initial) u (width half) p -> allowed rc c (lc_mem initial) u (width half) q ->
  reversed_stage half t x y p q = true ->
  let z := width half in trace a c lo initial (core rc half t x y None) u
    (delivered u RAX (result_of t z (read_input z p u) (read_input z q u))).
Proof.
  intros X Y Left Right Check z. unfold reversed_stage in Check.
  rewrite !andb_true_iff in Check. destruct Check as [[Comm Stage] Same].
  destruct (same_lines _ _) as [Eq|]; [rewrite Eq|discriminate].
  assert (Swap : forall i j, result_of t z i j = result_of t z j i).
  { intros. destruct t as [|[]]; try discriminate; cbn [result_of answer];
      [now rewrite Z.add_comm|apply Z.land_comm|apply Z.lor_comm|apply Z.lxor_comm|now rewrite Z.mul_comm]. }
  rewrite Swap. exact (SelectStaged.staged_trace a c lo initial rc half t y x None q p u Y X Right Left Stage).
Qed.

Definition arithmetic_ok half t x y left right :=
  check_rhs rc half t x y None right || SelectThree.three rc half t x y None left right ||
  SelectStaged.staged rc half t x y None left right || reversed_stage half t x y left right ||
  SelectShortcut.shortcut rc half t x y None left right.

Lemma arithmetic_prefix half t x y left right :
  locate rc x = Some left -> locate rc y = Some right -> (t = Calc Opposite -> y = Const 0) ->
  allowed rc c (lc_mem initial) u (width half) left -> allowed rc c (lc_mem initial) u (width half) right ->
  arithmetic_ok half t x y left right = true ->
  value_x ge (view pm st) (int_class half) x = Some (WInt (read_input (width half) left u)) ->
  value_x ge (view pm st) (int_class half) y = Some (WInt (read_input (width half) right u)) ->
  computes (int_class half) (operator t) (arguments t x y).
Proof.
  intros X Y Unary Left Right Check A B. eexists. split.
  2: { unfold arithmetic_ok in Check. rewrite !orb_true_iff in Check. destruct Check as [[[[Direct|Three]|Staged]|Rev]|Short].
       - exact (spill_trace a c lo initial rc half t x y None left right u X Y Unary Left Right Direct).
       - exact (SelectThree.three_trace a c lo initial rc half t x y None left right u Left Right Three).
       - exact (SelectStaged.staged_trace a c lo initial rc half t x y None left right u X Y Left Right Staged).
       - exact (reversed_trace half t x y left right X Y Left Right Rev).
       - exact (SelectShortcut.shortcut_trace a c lo initial rc half t x y None left right u Y Right Short). }
  unfold pm in *. destruct t as [|[]],half;
    cbn -[value_x view lo_place read_input] in A,B |- *; rewrite A,?B; reflexivity.
Qed.
End Prefix.

(** We check that the emitter reads the register or spill slot that
    holds each input. A word comparison can also read the low half
    of a long temporary. *)
Definition declares pm n k := existsb (fun nk => name_eqb n (fst nk) && class_eqb k (snd nk)) (pm_temps pm).
Definition physical pm rc n := match locate rc (Tmp n) with
  | Some (FromReg r) => SelectHomes.same_home (pm_home pm n) (HReg r)
  | Some (FromSlot off) => SelectHomes.same_home (pm_home pm n) (HSlot off)
  | _ => false end.
Definition source_ok pm rc half arg := match arg with
  | Tmp n => physical pm rc n && (declares pm n (int_class half) || (half && declares pm n L))
  | Const _ => true | _ => false end.

Lemma physical_read pm rc s st u c m n k half : within c s -> free_slots pm rc s u ->
  body pm rc s st u -> In (n,k) (pm_temps pm) -> physical pm rc n = true ->
  exists p, locate rc (Tmp n) = Some p /\ allowed rc c m u (width half) p /\
    encodes (st (pm_home pm n)) (read_input S64 p u) /\
    read_input (width half) p u = wrap (width half) (read_input S64 p u).
Proof.
  intros Bounds Free Body Decl. unfold physical.
  pose proof (body_homes _ _ _ _ _ Body n k _ Decl (or_introl eq_refl)) as Bits.
  destruct (locate _ _) as [[r|off|]|]; try discriminate; intro Home; apply SelectHomes.same_home_eq in Home;
    rewrite Home in Bits |- *; eexists; split; [reflexivity| |reflexivity|].
  - split; [exact I|]. split; [exact (proj2 Bits)|]. unfold read_input,get_reg.
    now rewrite wrap_narrower by (destruct half; cbn; lia).
  - pose proof (proj1 (body_frame _ _ _ _ _ Body)) as BP.
    split; [exists s; exact (slot_accessible _ _ _ _ _ _ _ _ Bounds (Free n k off Decl Home) BP)|].
    unfold read_input. rewrite BP. split; [exact (proj2 (proj2 (proj2 Bits)))|].
    apply read_at_narrower. destruct half; cbn; lia.
Qed.

Lemma source_read lo rc s ge fn st locals cs b d k o args rest j m fuel u half arg c :
  let pm := lo_place lo fn in
  within c s -> free_slots pm rc s u ->
  source_ok pm rc half arg = true -> In arg args -> body pm rc s st u ->
  located_operands lo (cursor fn st locals cs b (Let d k o args :: rest) j m fuel) ->
  exists src, locate rc arg = Some src /\ allowed rc c m u (width half) src /\
    value_x ge (view pm st) (int_class half) arg = Some (WInt (read_input (width half) src u)).
Proof.
  intros pm Bounds Free Test Use Body Reads. destruct arg as [n|z|]; [|exists (Literal z); destruct half; easy|discriminate].
  apply andb_true_iff in Test as [Reg Kind].
  assert (Class : exists t, declares pm n t = true /\ (t = int_class half \/ half = true /\ t = L)).
  { apply orb_true_iff in Kind as [K|K]; [exists (int_class half); auto|].
    apply andb_true_iff in K as [H K]. exists L. auto. }
  destruct Class as (t & Decl & Fits). apply SelectPhi.member_class in Decl.
  destruct (physical_read pm rc s st u c m n t half Bounds Free Body Decl Reg) as (p & Find & Safe & Bits & Narrow).
  exists p. split; [exact Find|]. split; [exact Safe|]. rewrite Narrow.
  destruct (Reads n t (proj2 (Amd64EmitFusion.value_names n args) Use) Decl) as (v & Lookup & Read & _).
  change (lookup n (view pm st) = Some v) in Lookup.
  assert (Width : t = W \/ t = L) by (destruct half; unfold int_class in Fits; intuition congruence).
  rewrite (integer_read pm st n t v _ Width Read Bits) in Lookup.
  destruct Fits as [->|[-> ->]]; [now apply integer_operand|]. unfold value_x. now rewrite Lookup.
Qed.

(** The processor can add two registers or subtract a constant with
    one address calculation. We check which instruction the emitter
    chose before we read the result from RAX. *)
Definition binary_ok pm rc half t x y := source_ok pm rc half x && source_ok pm rc half y &&
  match locate rc x,locate rc y with
  | Some p,Some q => arithmetic_ok rc half t x y p q
  | _,_ => false end.

Definition operation_ok pm rc half o args := match args with
  | [x] => match o,x with
    | Neg,_ => binary_ok pm rc half (Calc Opposite) x (Const 0)
    | Ptoi,Tmp n => negb half && physical pm rc n && declares pm n P
    | Ptoi,Const _ => negb half
    | Copy,_ => source_ok pm rc half x
    | Ext t,_ => match ext_op t (int_class half) with Some _ => source_ok pm rc true x | _ => false end
    | _,_ => false end
  | [x;y] => match SelectCount.chosen_shift o with
    | Some _ => source_ok pm rc half x && source_ok pm rc true y
    | None => match math_op o with
    | Some (Calc Opposite) | None => false
    | Some t => binary_ok pm rc half t x y end end
  | _ => false end.

Definition prefix_ok pm rc k o args := match k with
  | W => operation_ok pm rc true o args | L => operation_ok pm rc false o args | _ => false end.

Lemma prefix_run {rt code} (a : addresses rt code) c ge lo initial rc fn st locals cs b rest j m fuel d u s k o args :
  let pm := lo_place lo fn in
  prefix_ok pm rc k o args = true -> body pm rc s st u -> within c s -> free_slots pm rc s u -> lc_mem initial = m ->
  located_operands lo (cursor fn st locals cs b (Let d k o args :: rest) j m fuel) ->
  computes a c ge lo initial rc fn st locals cs b rest j m fuel d u k o args.
Proof.
  intros pm Check Body Bounds Free Mem Reads. subst m.
  assert (Width : exists half, k = int_class half /\ operation_ok pm rc half o args = true).
  { destruct k; try discriminate; [exists true|exists false]; auto. }
  clear Check. destruct Width as (half & -> & Check). unfold operation_ok in Check.
  destruct args as [|x [|y [|]]]; try discriminate.
  - destruct o; try discriminate.
    + unfold binary_ok in Check. rewrite !andb_true_iff in Check. destruct Check as [[X _] Test].
      destruct (source_read _ _ _ ge _ _ _ _ _ _ _ _ [x] _ _ _ _ _ _ _ c Bounds Free X (or_introl eq_refl) Body Reads)
        as (p & A & Left & First).
      rewrite A in Test. exact (arithmetic_prefix a c ge lo initial rc fn st locals cs b rest j _ fuel d u half
        (Calc Opposite) x (Const 0) p (Literal 0) A eq_refl (fun _ => eq_refl) Left I Test First ltac:(destruct half; reflexivity)).
    + destruct (source_read _ _ _ ge _ _ _ _ _ _ _ _ [x] _ _ _ _ _ _ _ c Bounds Free Check (or_introl eq_refl) Body Reads)
        as (p & A & Left & First).
      exists (read_input (width half) p u). split.
      * destruct half; cbn -[value_x view lo_place read_input] in First |- *; rewrite First; reflexivity.
      * pose proof (move_trace a c lo initial rc u half x p A Left) as Load. destruct half; exact Load.
    + destruct x as [n|z|],half; try discriminate.
      2: { apply pointer_prefix with (src:=Literal z) (cap:=CNone); easy. }
      rewrite !andb_true_iff in Check.
      destruct Check as [[_ Reg] Test]. apply SelectPhi.member_class in Test.
      destruct (physical_read pm rc s st u c (lc_mem initial) n P false Bounds Free Body Test Reg) as (p & Find & Safe & Bits & _).
      destruct (Reads n P (or_introl eq_refl) Test) as (v & Lookup & Read & _).
      change (lookup n (view (lo_place lo fn) st) = Some v) in Lookup.
      change (read_temp pm st n P = Some v) in Read. unfold read_temp in Read.
      destruct (st (pm_home pm n)) as [[addr| |]| |] eqn:Word; try discriminate.
      destruct (st (pm_lower pm n)) as [| |cap]; try discriminate. injection Read as <-.
      eapply pointer_prefix with (src:=p) (cap:=cap); [exact Find|exact Safe|].
      unfold encodes in Bits. cbn [value_x]. now rewrite Bits,Lookup.
    + match type of Check with context [ext_op ?tag _] => rename tag into ext end.
      destruct (ext_op ext _) as [[[op suf] to_a]|] eqn:Form; [|discriminate].
      destruct (source_read _ _ _ ge _ _ _ _ _ _ _ _ [x] _ _ _ _ _ _ _ c Bounds Free Check (or_introl eq_refl) Body Reads)
        as (p & A & Left & First).
      exists (wrap (width half) (extension ext (read_input S32 p u))). split.
      { destruct half; cbn -[value_x view lo_place read_input] in First |- *; rewrite First; reflexivity. }
      replace (rint_op_into rc (Ext ext) (int_class half) [x] None "rax" "eax") with
        (rext_into rc ext (int_class half) x "rax" "eax") by (destruct half; reflexivity).
      destruct x as [n|z|]; try discriminate.
      * exact (proj2 (SelectWiden.widen_trace a c lo initial rc ext half op suf to_a n p None u Form A Left)).
      * unfold rext_into. rewrite Form.
        eapply trace_app; [exact (load_first a c lo initial rc (Const z) p true None u A Left)|].
        intros v [Same [Value _]]. apply trace_register.
        exact (SelectWiden.widen_last a ext half op suf to_a None None u v _ Form Same Value).
  - destruct (SelectCount.chosen_shift o) as [kind|] eqn:Shift.
    + assert (o = SelectCount.shift_op kind) as -> by (destruct o; inversion Shift; reflexivity).
      apply andb_true_iff in Check as [X Y].
      destruct (source_read _ _ _ ge _ _ _ _ _ _ _ _ [x;y] _ _ _ _ _ _ _ c Bounds Free X (or_introl eq_refl) Body Reads) as (p & A & Left & First).
      destruct (source_read _ _ _ ge _ _ _ _ _ _ _ _ [x;y] _ _ _ _ _ _ _ c Bounds Free Y (or_intror (or_introl eq_refl)) Body Reads) as (q & B & Right & Second).
      pose proof (shift_result_trace a c lo initial rc u kind half x y p q A B Left Right) as Run.
      exists (SelectCount.shifted kind half (read_input (width half) p u) (SelectCount.count half (read_input S32 q u))). split.
      * destruct kind,half; cbn -[value_x view lo_place read_input] in First,Second |- *; rewrite First,Second; reflexivity.
      * destruct kind,half; exact Run.
    + destruct (math_op o) as [t|] eqn:Op; [|discriminate].
      assert (o = operator t) as -> by (destruct o; inversion Op; reflexivity).
      assert (Binary : t <> Calc Opposite) by (intro Eq; subst t; discriminate).
      assert (Checked : binary_ok pm rc half t x y = true) by (destruct t as [|[]]; auto; discriminate).
      unfold binary_ok in Checked. rewrite !andb_true_iff in Checked. destruct Checked as [[X Y] Test].
      destruct (source_read _ _ _ ge _ _ _ _ _ _ _ _ [x;y] _ _ _ _ _ _ _ c Bounds Free X (or_introl eq_refl) Body Reads) as (p & A & Left & First).
      destruct (source_read _ _ _ ge _ _ _ _ _ _ _ _ [x;y] _ _ _ _ _ _ _ c Bounds Free Y (or_intror (or_introl eq_refl)) Body Reads) as (q & B & Right & Second).
      rewrite A,B in Test. assert (Args : arguments t x y = [x;y]) by (destruct t as [|[]]; congruence || reflexivity).
      rewrite <- Args. exact (arithmetic_prefix a c ge lo initial rc fn st locals cs b rest j _ fuel d u half t
        x y p q A B ltac:(contradiction) Left Right Test First Second).
Qed.

(** A wide constant can require a load before the comparison.
    We count both the arithmetic and the comparison lines to find
    the conditional jump. *)
Lemma pair_window os md x n eb b gs q k o args cc half y t f suffix :
  let rc := context x in let next := following (lowered x) n in
  let prefix := rint_op_into rc o k args None "rax" "eax" in
  let lines := rselected_branch rc cc t f (eb_label eb) next in
  let test := rcompare_with_reg rc half (reg_name "a" half) y in
  let pc := (start os x + List.length prefix + List.length test)%nat in let stop := (pc + List.length lines)%nat in
  force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  In x (items md) -> listing os (index x) (fn x) (lowered x) rc -> action x = Terminator n eb ->
  nth_error (allocated_blocks (lowered x)) n = Some eb -> aligned (lowered x) b eb gs ->
  runtime_only x = true -> eb_jump eb = EJumpLetCmp q k o args cc (int_class half) y t f ->
  cond_code cc = Some suffix -> emitted x = prefix ++ test ++ lines /\
  (forall j, (start os x < j <= pc)%nat -> cuts os md j = false) /\
  (forall j, (pc < j < stop)%nat -> cuts os md j = false) /\
  forall target j, label_pc (output_lines os) (edge_name rc target) = Some j -> to_next target next = true ->
    cuts os md stop = false /\ nth_error (output_lines os) stop = Some (label (edge_name rc target)) /\ j = S stop.
Proof.
  intros rc next prefix lines test pc stop Built Unique X Listed Act E Aligned Calls Jump Cond.
  assert (Code : emitted x = prefix ++ test ++ lines).
  { unfold emitted. rewrite Act,Jump. destruct half; reflexivity. }
  split; [exact Code|]. rewrite app_assoc in Code.
  pose proof (branch_window os md x n eb b gs _ cc suffix t f Built Unique X Listed Act E Aligned Calls Code
    ltac:(intro Nil; apply app_eq_nil in Nil; exact (right_nonempty _ _ _ _ (proj2 Nil))) Cond) as Window.
  rewrite length_app,Nat.add_assoc in Window. exact Window.
Qed.

(** The processor can compute a 64-bit result and compare only its
    low 32 bits. We check each width separately, even though neither
    result needs a register after the jump. *)
Definition pair_ok pm rc q k o args half y :=
  SelectHomes.same_home (pm_home pm q) (HGhost q false) && declares pm q k &&
  prefix_ok pm rc k o args && source_ok pm rc half y.

Lemma checked_route_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} md c {rt code} (a : addresses rt code) (mode : routing a) ge cut inv pc rc s fn st locals cs b xs d t f m fuel
    half cc suffix n y u next jt jf k o args :
  let lo := layout_of md in let pm := lo_place lo fn in
  let jump := JBranch (Tmp d) t f in let initial := cursor fn st locals cs b xs jump m fuel in
  let prefix := rint_op_into rc o k args None "rax" "eax" in
  let test := rcompare_with_reg rc half (reg_name "a" half) y in
  let lines := rselected_branch rc cc t f b next in let branch := (pc + List.length prefix + List.length test)%nat in
  let dst := fun target last => mkLConfig (mkLFrame fn last locals None (Enter (edge_label target) (Some b))) cs m fuel in
  stays_on mode prefix -> stays_on mode test -> reaches mode c pc u -> pair_ok pm rc n k o args half y = true -> unique_labels code = true ->
  prepared_insts xs = [Let n k o args; Let d W (Cmp cc (int_class half)) [Tmp n;y]] ->
  cond_code cc = Some suffix -> NoDup (map fst (pm_temps pm)) ->
  In (d,W) (pm_temps pm) -> pm_home pm d = HGhost d false -> body pm rc s st u ->
  within c s -> free_slots pm rc s u -> (forall l, lreachable ge lo initial l -> located_operands lo l) ->
  placed_at code pc (prefix ++ test ++ lines) ->
  (forall j, (pc < j <= branch)%nat -> cut j = false) ->
  label_pc code (edge_name rc t) = Some jt -> label_pc code (edge_name rc f) = Some jf ->
  (forall (take : bool) last v, let target := if take then t else f in
    local_path ge lo [] initial (dst target last) -> body pm rc s last v -> inherits st last ->
    bytes v = bytes u -> mapped v = mapped u ->
    arm_by (result:=result) a mode ge lo cut inv c (dst target last) branch (branch + List.length lines)%nat v
      (redge_moves rc b target (if take then "t" else "f")) (edge_name rc target)
      (if take then jt else jf) (to_next target next)) ->
  run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut inv c false initial pc u.
Proof.
  intros lo pm jump initial prefix test lines branch dst Local TestLocal Machine Ok Unique Pair Cond Names D Hidden Body Bounds Free Typed Here Open T F End.
  unfold pair_ok in Ok. rewrite !andb_true_iff in Ok. destruct Ok as [[[Ghost N] Check] Y].
  apply SelectHomes.same_home_eq in Ghost. apply SelectPhi.member_class in N.
  assert (Width : k = W \/ k = L) by (destruct k; auto; discriminate).
  destruct (pair_point _ _ _ _ _ _ _ _ _ Width Pair) as (pre & mid & tail & Eq & Before & Mid & Empty).
  set (cmp := Let d W (Cmp cc (int_class half)) [Tmp n;y]). set (rest := mid ++ cmp::tail).
  assert (Skip : local_path ge lo [] initial (cursor fn st locals cs b (Let n k o args :: rest) jump m fuel)).
  { unfold initial. rewrite Eq. now apply local_locations. }
  destruct (prefix_run a c ge lo initial rc fn st locals cs b rest jump m fuel n u s k o args Check Body Bounds Free eq_refl
    (Typed _ (local_run _ _ _ _ _ Skip))) as (value & Eval & Trace).
  refine (pair_route_by md c a mode ge cut inv pc rc s fn st locals cs b mid tail d t f m fuel half cc suffix n y u next jt jf
    initial k o args value Local TestLocal Machine Skip Unique Mid Empty Cond Width Names N Ghost D Hidden Body Eval Trace _ Here Open T F End).
  intros last v Reach Rep Map.
  exact (source_read lo rc s ge fn last locals cs b d W _ [Tmp n;y] tail jump m fuel v half _ c Bounds
    (fun name kind off Decl Home => SelectCarry.slot_still _ _ _ _ _ Map (Free name kind off Decl Home)) Y
    (or_intror (or_introl eq_refl)) Rep (Typed _ Reach)).
Qed.

(** The two arms use the same checks as a branch that fuses only
    the comparison. The caller supplies those checks so that a new
    edge schedule can serve both kinds of branch. *)
Section Check.
Variable edge : plan_item -> eblock -> Syntax.target -> string -> bool.
Definition accepts_pair x n eb q k o args cc half y t f :=
  let pm := allocated_placement (fn x) (lowered x) (context x) in
  match cond_code cc with
  | Some _ => hidden_result pm (fn_blocks (fn x)) n && pair_ok pm (context x) q k o args half y &&
      edge x eb t "t" && edge x eb f "f" && runtime_only x
  | _ => false end.

Definition fam_pair x := match action x with
  | Terminator n eb => match eb_jump eb with
    | EJumpLetCmp q k o args cc W y t f => accepts_pair x n eb q k o args cc true y t f
    | EJumpLetCmp q k o args cc L y t f => accepts_pair x n eb q k o args cc false y t f
    | _ => false end
  | _ => false end.

Lemma pair_form x : fam_pair x = true -> exists n eb q k o args cc half y t f,
  action x = Terminator n eb /\ eb_jump eb = EJumpLetCmp q k o args cc (int_class half) y t f /\
  accepts_pair x n eb q k o args cc half y t f = true.
Proof.
  unfold fam_pair. destruct (action x) as [| | |n eb|]; try discriminate.
  destruct (eb_jump eb) as [| |q k o args cc h y t f] eqn:Jump; try discriminate.
  destruct h; try discriminate; intro Ok; [exists n,eb,q,k,o,args,cc,true|exists n,eb,q,k,o,args,cc,false].
  all: exists y,t,f; split; [reflexivity|]; split; [exact Jump|exact Ok].
Qed.
End Check.

From Nanofil Require IRNotation.
Import IRNotation.

(** Both functions branch on zero. The first one must use the full
    pointer address, while the second compares only the masked word. *)
Definition pointer_branch := [IFunc ir_fn{ "export" "is_null"(P %"p") -> (RClass W) {
  @"start": %"x" : L = Ptoi %"p"; %"test" : W = (Cmp Eq L) %"x", #0 => br %"test" ? "yes" : "no";
  @"yes": => ret #1;
  @"no": => ret #0
} }].
Definition mask_branch := [IFunc ir_fn{ "export" "masked"(W %"p") -> (RClass W) {
  @"start": %"x" : W = And %"p", #7; %"test" : W = (Cmp Eq W) %"x", #0 => br %"test" ? "yes" : "no";
  @"yes": => ret #1;
  @"no": => ret #0
} }].

(** The processor reads a word count but shifts a long. The following
    comparison needs another register for its constant. *)
Definition shifted_branch := [IFunc ir_fn{ "export" "high"(L %"p", W %"n") -> (RClass W) {
  @"start": %"x" : L = Shr %"p", %"n"; %"test" : W = (Cmp Eq L) %"x", #4294967297 => br %"test" ? "yes" : "no";
  @"yes": => ret #1;
  @"no": => ret #0
} }].

(** The subtraction becomes a single address calculation. The branch
    compares its low word with the width of the interval. *)
Definition interval_branch := [IFunc ir_fn{ "export" "inside"(W %"p") -> (RClass W) {
  @"start": %"x" : W = Sub %"p", #57344; %"test" : W = (Cmp Ule W) %"x", #8191 => br %"test" ? "yes" : "no";
  @"yes": => ret #1;
  @"no": => ret #0
} }].

(** The mask and the comparison each need a wide constant. The
    processor can reuse RCX once RAX holds the masked value. *)
Definition exponent_branch := [IFunc ir_fn{ "export" "exponent"(L %"p") -> (RClass W) {
  @"start": %"x" : L = And %"p", #9218868437227405312;
            %"test" : W = (Cmp Eq L) %"x", #9218868437227405312 => br %"test" ? "yes" : "no";
  @"yes": => ret #1;
  @"no": => ret #0
} }].

Example recognized : forall md, md = pointer_branch \/ md = mask_branch \/ md = shifted_branch \/
  md = interval_branch \/ md = exponent_branch ->
  validated md /\ existsb (fam_pair (fun _ _ _ _ => true)) (items md) = true.
Proof. intros md [->|[->|[->|[->| ->]]]]; vm_compute; easy. Qed.

(** In a single file every instruction follows the file machine.
    We use its schedule and its original reachability test. *)
Definition finish_trace {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt code} (a : addresses rt code) hs ge lo cut inv c l pc u lines post :=
  @finish_trace_by OutsideStep result rt code a (FileRun a hs) ge lo cut inv c l pc u lines post (file_stays a hs lines).
Definition run_trace_from {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt code} (a : addresses rt code) hs ge lo cut inv c l pc u lines post :=
  @run_trace_from_by OutsideStep result rt code a (FileRun a hs) ge lo cut inv c l pc u lines post (file_stays a hs lines).
Definition run_trace {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt code} (a : addresses rt code) hs ge lo cut inv c l pc u lines post :=
  @run_trace_by OutsideStep result rt code a (FileRun a hs) ge lo cut inv c l pc u lines post (file_stays a hs lines).
Definition compare_run {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} md c {rt code} (a : addresses rt code) hs
    ge cut inv pc rc s fn st locals cs b locs d t f m fuel half cc suffix x y u vx vy next jt jf initial prefix :=
  @compare_run_by OutsideStep result md c rt code a (FileRun a hs) ge cut inv pc rc s fn st locals cs b locs d t f m fuel
    half cc suffix x y u vx vy next jt jf initial prefix (file_stays a hs prefix).
Definition pair_route {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} md c {rt code} (a : addresses rt code) hs
    ge cut inv pc rc s fn st locals cs b mid locs d t f m fuel half cc suffix n y u next jt jf initial k o args value :=
  @pair_route_by OutsideStep result md c rt code a (FileRun a hs) ge cut inv pc rc s fn st locals cs b mid locs d t f m fuel
    half cc suffix n y u next jt jf initial k o args value (file_stays a hs _) (file_stays a hs _).
Definition checked_route {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} md c {rt code} (a : addresses rt code) hs
    ge cut inv pc rc s fn st locals cs b xs d t f m fuel half cc suffix n y u next jt jf k o args :=
  @checked_route_by OutsideStep result md c rt code a (FileRun a hs) ge cut inv pc rc s fn st locals cs b xs d t f m fuel
    half cc suffix n y u next jt jf k o args (file_stays a hs _) (file_stays a hs _).
