(** The processor can branch directly on the comparison flags. The
    IR assigns the result to a temporary first. We follow that assignment
    without requiring the adapter to give the temporary a register. *)
From Stdlib Require Import List String Bool ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics Dominance.
From Backend Require Import Asm Plan Layout Emit EmitOps Regs Amd64Word Amd64Machine Amd64Step
  Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64AuditDecode
  Amd64Labels Amd64File Amd64AllocatedHome Amd64StaticUsesLines Amd64Survives Located LocatedAllocation
  LocatedTyped LocatedNeed Gimso SelectRep SelectFile SelectCompare SelectJump SelectFragment
  SelectMoves SelectLayout SelectEdges SelectWindows SelectDriver SelectRoutes SelectFlight Fuse Amd64AuditCompiler
  SelectFused SelectALU SelectSpill SelectMemoryALU Amd64Compiled SelectLiveness SelectFlags SelectLet Amd64Memory.
From Backend Require SelectHomes SelectPhi SelectCarry BufferEntry PacketTransfer.
From Backend Require Import SelectPair SelectRouting RootRoutes.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** The private stack supplies the operands. The selected arm starts
    with a public execution that includes the comparison. *)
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
  prefix <> [] -> trace a (PacketTransfer.physical c) lo initial prefix u (comparison_result u half cc vx vy) ->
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
  run_by mode (OutsideStep:=OutsideStep) BufferEntry.owned result ge lo cut inv c false initial pc u.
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
  trace a (PacketTransfer.physical c) lo initial prefix u (delivered u RAX value) ->
  (forall last v, lreachable ge lo initial (atcmp last) -> body pm rc s last v -> mapped v = mapped u ->
    exists p, locate rc y = Some p /\ allowed rc (PacketTransfer.physical c) (lc_mem initial) v (width half) p /\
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
  run_by mode (OutsideStep:=OutsideStep) BufferEntry.owned result ge lo cut inv c false initial pc u.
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
  pose proof (right_trace a (PacketTransfer.physical c) lo initial rc half cc suffix None y p v v Code
    (conj eq_refl (conj eq_refl (fun _ _ _ => eq_refl))) Loc Access) as Flags.
  eapply (compare_run_by md c a mode ge cut inv _ rc s fn last locals cs b locs d t f m fuel half cc suffix (Tmp n) y v
    _ _ next jt jf initial test TestLocal (Advance Machine) Reach Unique Skip Code X Y (right_nonempty _ _ _ _) Flags
    Names D Hidden Rep Tail ltac:(intros; apply Open; lia) T F).
  intros take final w target Land Homes From Bytes Map. apply End; try assumption.
  - intros h cap Cell Nonnull. destruct (From h cap Cell Nonnull) as [q Old]. exact (Keep q cap Old Nonnull).
  - now rewrite Bytes,(proj1 Same).
  - now rewrite Map,(proj1 (proj2 Same)).
Qed.

(** The first binding can change a register before the comparison reads
    its second operand. We check that read in the resulting frame. *)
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
  within (PacketTransfer.physical c) s -> free_slots pm rc s u -> (forall l, lreachable ge lo initial l -> located_operands lo l) ->
  placed_at code pc (prefix ++ test ++ lines) ->
  (forall j, (pc < j <= branch)%nat -> cut j = false) ->
  label_pc code (edge_name rc t) = Some jt -> label_pc code (edge_name rc f) = Some jf ->
  (forall (take : bool) last v, let target := if take then t else f in
    local_path ge lo [] initial (dst target last) -> body pm rc s last v -> inherits st last ->
    bytes v = bytes u -> mapped v = mapped u ->
    arm_by (result:=result) a mode ge lo cut inv c (dst target last) branch (branch + List.length lines)%nat v
      (redge_moves rc b target (if take then "t" else "f")) (edge_name rc target)
      (if take then jt else jf) (to_next target next)) ->
  run_by mode (OutsideStep:=OutsideStep) BufferEntry.owned result ge lo cut inv c false initial pc u.
Proof.
  intros lo pm jump initial prefix test lines branch dst Local TestLocal Machine Ok Unique Pair Cond Names D Hidden Body Bounds Free Typed Here Open T F End.
  unfold pair_ok in Ok. rewrite !andb_true_iff in Ok. destruct Ok as [[[Ghost N] Check] Y].
  apply SelectHomes.same_home_eq in Ghost. apply SelectPhi.member_class in N.
  assert (Width : k = W \/ k = L) by (destruct k; auto; discriminate).
  destruct (pair_point _ _ _ _ _ _ _ _ _ Width Pair) as (pre & mid & tail & Eq & Before & Mid & Empty).
  set (cmp := Let d W (Cmp cc (int_class half)) [Tmp n;y]). set (rest := mid ++ cmp::tail).
  assert (Skip : local_path ge lo [] initial (cursor fn st locals cs b (Let n k o args :: rest) jump m fuel)).
  { unfold initial. rewrite Eq. now apply local_locations. }
  destruct (prefix_run a (PacketTransfer.physical c) ge lo initial rc fn st locals cs b rest jump m fuel n u s k o args Check Body Bounds Free eq_refl
    (Typed _ (local_run _ _ _ _ _ Skip))) as (value & Eval & Trace).
  refine (pair_route_by md c a mode ge cut inv pc rc s fn st locals cs b mid tail d t f m fuel half cc suffix n y u next jt jf
    initial k o args value Local TestLocal Machine Skip Unique Mid Empty Cond Width Names N Ghost D Hidden Body Eval Trace _ Here Open T F End).
  intros last v Reach Rep Map.
  exact (source_read lo rc s ge fn last locals cs b d W _ [Tmp n;y] tail jump m fuel v half _ (PacketTransfer.physical c) Bounds
    (fun name kind off Decl Home => SelectCarry.slot_still _ _ _ _ _ Map (Free name kind off Decl Home)) Y
    (or_intror (or_introl eq_refl)) Rep (Typed _ Reach)).
Qed.
