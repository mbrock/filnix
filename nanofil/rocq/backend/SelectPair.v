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
  SelectFused SelectALU SelectSpill SelectMemoryALU.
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

(** The first binding can use several lines. Until its last line
    finishes, each memory operand belongs to the same located state.
    The comparison starts at the very next line, without a cut. *)
Lemma run_trace {rt code} (a : addresses rt code) hs ge lo cut inv c l pc u lines post :
  let run := segment FileCall.owned FileCall.result a hs ge lo cut inv c in
  trace a c lo l lines u post -> placed_at code pc lines ->
  (forall j, (pc < j <= pc + List.length lines)%nat -> cut j = false) ->
  (forall v, post v -> run false l (pc + List.length lines)%nat v) -> run false l pc u.
Proof.
  intros run. revert pc u. induction lines as [|[| |op suf args|] lines IH]; intros pc u Exec Here Open End; try contradiction.
  - rewrite Nat.add_0_r in End. now apply End.
  - destruct (placed_cons _ _ _ _ Here) as [At More]. destruct Exec as [Access Step].
    eapply line_rule; [exact At|exact Access|]. intro h. destruct (Step h pc) as (v & Next & Rest).
    rewrite Next. exists l. split; [apply rt_refl|]. cbn [List.length] in Open,End.
    rewrite (Open (S pc) ltac:(lia)). apply (IH _ _ Rest More); [intros; apply Open; lia|].
    rewrite Nat.add_succ_r in End. exact End.
Qed.

(** RAX holds the first result, even when the comparison reads only
    its low word. The located machine reads the other operand after
    the first binding, just as it would without fusion. *)
Lemma pair_route md c {rt code} (a : addresses rt code) hs ge cut inv pc rc s fn st locals cs b mid locs d t f m fuel
    half cc suffix n y u op src next jt jf initial k o args value :
  let lo := layout_of md in let pm := lo_place lo fn in
  let i := Let n k o args in let cmp := Let d W (Cmp cc (int_class half)) [Tmp n;y] in
  let jump := JBranch (Tmp d) t f in let l := cursor fn st locals cs b (i::mid ++ cmp::locs) jump m fuel in
  let atcmp := fun last => cursor fn last locals cs b (cmp::locs) jump m fuel in
  let prefix := rint_op_into rc o k args None "rax" "eax" in
  let lines := rselected_branch rc cc t f b next in let branch := S (pc + List.length prefix)%nat in
  let dst := fun target last => mkLConfig (mkLFrame fn last locals None (Enter (edge_label target) (Some b))) cs m fuel in
  lreachable ge lo initial l -> unique_labels code = true -> prepared_insts mid = [] -> prepared_insts locs = [] ->
  cond_code cc = Some suffix -> rhs rc half y = Some (op,src) -> (k = W \/ k = L) ->
  NoDup (map fst (pm_temps pm)) -> In (n,k) (pm_temps pm) -> pm_home pm n = HGhost n false ->
  In (d,W) (pm_temps pm) -> pm_home pm d = HGhost d false -> body pm rc s st u ->
  inst_step ge (frame_of lo (lc_frame l)) m i = Some (IContinue (put n (WInt value) (view pm st)) locals m) ->
  trace a c lo initial prefix u (delivered u RAX value) ->
  (forall last v, lreachable ge lo initial (atcmp last) -> body pm rc s last v ->
    forall q, y = Tmp q -> forall r, nm_find q (rc_reg rc) = Some r ->
      value_x ge (view pm last) (int_class half) (Tmp q) = Some (WInt (get_reg (width half) (home_register r) v))) ->
  placed_at code pc (prefix ++ compare_lines rc half n y None ++ lines) ->
  (forall j, (pc < j <= branch)%nat -> cut j = false) ->
  label_pc code (edge_name rc t) = Some jt -> label_pc code (edge_name rc f) = Some jf ->
  (forall (take : bool) last v, let target := if take then t else f in
    lreachable ge lo initial (dst target last) -> body pm rc s last v -> inherits st last ->
    bytes v = bytes u -> mapped v = mapped u ->
    arm a hs ge lo cut inv c (dst target last) branch (branch + List.length lines)%nat v
      (redge_moves rc b target (if take then "t" else "f")) (edge_name rc target)
      (if take then jt else jf) (to_next target next)) ->
  segment FileCall.owned FileCall.result a hs ge lo cut inv c false initial pc u.
Proof.
  intros lo pm i cmp jump l atcmp prefix lines branch dst Start Unique Mid Skip Code Right Width Names N Ghost D Hidden
    Body Eval Trace Input Here Open T F End.
  destruct (placed_split _ _ _ _ Here) as [First Tail].
  destruct (hidden_let md ge fn st locals cs b mid (cmp::locs) jump m fuel n k o args value rc s u
    Mid Width Names N Ghost Body Eval) as (last & Path & Read & New & Keep).
  assert (Reach : lreachable ge lo initial (atcmp last)) by (eapply rt_trans; eassumption).
  unfold branch in Open. eapply run_trace; [exact Trace|exact First|intros; apply Open; lia|].
  intros v [Same Result]. pose proof (preserve_body _ _ _ _ _ _ Same New) as Rep.
  assert (Inputs : compare_inputs rc half n y None ge (view pm last) v).
  { split; [|exact (Input last v Reach Rep)]. unfold value_x,pm,lo. rewrite Read, <- Result. unfold get_reg.
    destruct half; [exact (f_equal (fun z => Some (WInt z)) (wrap_narrower S32 S64 (regs v RAX) ltac:(cbn; lia)))|
      exact (f_equal (fun z => Some (WInt z)) (wrap_wrap S64 (regs v RAX)))]. }
  eapply (compare_from md c a hs ge cut inv _ rc s fn last locals cs b locs d t f m fuel half cc suffix n y v None
    op src next jt jf initial Reach Unique Skip Code I Right Names D Hidden Rep Inputs Tail (Open branch ltac:(unfold branch; lia)) T F).
  intros take final w target Land Homes From Bytes Map. apply End; try assumption.
  - intros h cap Cell. destruct (From h cap Cell) as [q Old]. exact (Keep q cap Old).
  - now rewrite Bytes,(proj1 Same).
  - now rewrite Map,(proj1 (proj2 Same)).
Qed.

(** A pointer conversion copies the address. The located read still
    checks the [[capability]] cell, even though RAX needs only the
    address word. Arithmetic uses the same reloads as a spilled result
    but leaves the answer in RAX instead of storing it. *)
Section Prefix.
Context {rt code} (a : addresses rt code) (c : function_call) (ge : genv) (lo : layout) (initial : lconfig)
  (rc : rctx) (fn : func) (st : store) (locals : list (name * option Z)) (cs : list (lframe * pending))
  (b : name) (rest : list inst) (j : jump) (m : Memory.mem) (fuel : Z) (d : name) (u : machine).
Let pm := lo_place lo fn.

Definition computes k o args :=
  let i := Let d k o args in let l := cursor fn st locals cs b (i::rest) j m fuel in
  exists value, inst_step ge (frame_of lo (lc_frame l)) m i = Some (IContinue (put d (WInt value) (view pm st)) locals m) /\
    trace a c lo initial (rint_op_into rc o k args None "rax" "eax") u (delivered u RAX value).

Lemma pointer_prefix n src cap : locate rc (Tmp n) = Some src -> allowed rc c (lc_mem initial) u S64 src ->
  lookup n (view pm st) = Some (WPtr (mkPtr (read_input S64 src u) cap)) -> computes L Ptoi [Tmp n].
Proof.
  intros Loc Access Read. exists (read_input S64 src u). split.
  - unfold pm in Read. cbn -[value_x view lo_place read_input]. cbn [value_x]. now rewrite Read.
  - pose proof (load_first a c lo initial rc (Tmp n) src false None u Loc Access) as Load.
    change (trace a c lo initial (rload_into rc (Tmp n) false "rax" "eax") u (delivered u RAX (read_input S64 src u))).
    rewrite <- (app_nil_r (rload_into _ _ _ _ _)). eapply trace_app; [exact Load|].
    intros v [Same [Value _]]. exact (conj Same Value).
Qed.

Lemma arithmetic_prefix half t x y left right :
  locate rc x = Some left -> locate rc y = Some right -> (t = Calc Opposite -> y = Const 0) ->
  allowed rc c (lc_mem initial) u (width half) left -> allowed rc c (lc_mem initial) u (width half) right ->
  check_rhs rc half t x y None right = true ->
  value_x ge (view pm st) (int_class half) x = Some (WInt (read_input (width half) left u)) ->
  value_x ge (view pm st) (int_class half) y = Some (WInt (read_input (width half) right u)) ->
  computes (int_class half) (operator t) (arguments t x y).
Proof.
  intros X Y Unary Left Right Check A B. eexists. split.
  2: exact (spill_trace a c lo initial rc half t x y None left right u X Y Unary Left Right Check).
  unfold pm in *. destruct t as [|[]],half;
    cbn -[value_x view lo_place read_input] in A,B |- *; rewrite A,?B; reflexivity.
Qed.
End Prefix.
