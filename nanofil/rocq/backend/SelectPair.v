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
  SelectFused SelectALU SelectSpill SelectMemoryALU Amd64Compiled SelectLiveness.
From Backend Require SelectHomes SelectPhi Amd64EmitFusion.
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
Lemma finish_trace {rt code} (a : addresses rt code) hs ge lo cut inv c l pc u lines post :
  let run := segment FileCall.owned FileCall.result a hs ge lo cut inv c in
  lines <> [] -> trace a c lo l lines u post -> placed_at code pc lines ->
  (forall j, (pc < j <= pc + List.length lines)%nat -> cut j = false) ->
  (forall v, post v -> (amd64_reaches a c pc u -> amd64_reaches a c (pc + List.length lines)%nat v) ->
    exists next, lreachable ge lo l next /\ run false next (pc + List.length lines)%nat v) -> run false l pc u.
Proof.
  intros run. revert pc u. induction lines as [|[| |op suf args|] lines IH]; intros pc u Nonempty Exec Here Open End; try contradiction.
  destruct (placed_cons _ _ _ _ Here) as [At More]. destruct Exec as [Access Step].
  eapply line_rule; [exact At|exact Access|]. intro h. destruct (Step h pc) as (v & Next & Rest).
  rewrite Next. cbn [List.length] in Open,End. rewrite (Open (S pc) ltac:(lia)).
  destruct lines as [|op' lines].
  - cbn [List.length] in End. rewrite Nat.add_1_r in End. apply End; [exact Rest|]. intro Start. eapply reaches_step; eassumption.
  - exists l. split; [apply rt_refl|]. apply (IH _ _ ltac:(discriminate) Rest More); [intros; apply Open; lia|].
    rewrite Nat.add_succ_r in End. intros last Done Reach. apply End; [exact Done|].
    intro Start. apply Reach. eapply reaches_step; eassumption.
Qed.

Lemma run_trace_from {rt code} (a : addresses rt code) hs ge lo cut inv c l pc u lines post :
  let run := segment FileCall.owned FileCall.result a hs ge lo cut inv c in
  trace a c lo l lines u post -> placed_at code pc lines ->
  (forall j, (pc < j <= pc + List.length lines)%nat -> cut j = false) ->
  (forall v, post v -> (amd64_reaches a c pc u -> amd64_reaches a c (pc + List.length lines)%nat v) ->
    run false l (pc + List.length lines)%nat v) -> run false l pc u.
Proof.
  intros run Trace Here Open End. destruct lines; [rewrite Nat.add_0_r in End; apply End; auto|].
  eapply finish_trace; [|exact Trace|exact Here|exact Open|]; [discriminate|].
  intros v Done Reach. exists l. split; [apply rt_refl|exact (End v Done Reach)].
Qed.

Lemma run_trace {rt code} (a : addresses rt code) hs ge lo cut inv c l pc u lines post :
  let run := segment FileCall.owned FileCall.result a hs ge lo cut inv c in
  trace a c lo l lines u post -> placed_at code pc lines ->
  (forall j, (pc < j <= pc + List.length lines)%nat -> cut j = false) ->
  (forall v, post v -> run false l (pc + List.length lines)%nat v) -> run false l pc u.
Proof.
  intros run Trace Here Open End. eapply run_trace_from; [exact Trace|exact Here|exact Open|].
  intros v Done _. exact (End v Done).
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
  amd64_reaches a c pc u -> local_path ge lo [] initial l -> unique_labels code = true -> prepared_insts mid = [] -> prepared_insts locs = [] ->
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
    local_path ge lo [] initial (dst target last) -> body pm rc s last v -> inherits st last ->
    bytes v = bytes u -> mapped v = mapped u ->
    arm a hs ge lo cut inv c (dst target last) branch (branch + List.length lines)%nat v
      (redge_moves rc b target (if take then "t" else "f")) (edge_name rc target)
      (if take then jt else jf) (to_next target next)) ->
  segment FileCall.owned FileCall.result a hs ge lo cut inv c false initial pc u.
Proof.
  intros lo pm i cmp jump l atcmp prefix lines branch dst Machine Start Unique Mid Skip Code Right Width Names N Ghost D Hidden
    Body Eval Trace Input Here Open T F End.
  destruct (placed_split _ _ _ _ Here) as [First Tail].
  destruct (hidden_let md ge fn st locals cs b mid (cmp::locs) jump m fuel n k o args value rc s u
    Mid Width Names N Ghost Body Eval) as (last & Path & Read & New & Keep).
  assert (Reach : local_path ge lo [] initial (atcmp last)) by (eapply rt_trans; eassumption).
  unfold branch in Open. eapply run_trace_from; [exact Trace|exact First|intros; apply Open; lia|].
  intros v [Same Result] Advance. pose proof (preserve_body _ _ _ _ _ _ Same New) as Rep.
  assert (Inputs : compare_inputs rc half n y None ge (view pm last) v).
  { split; [|exact (Input last v (local_run _ _ _ _ _ Reach) Rep)]. unfold value_x,pm,lo. rewrite Read, <- Result. unfold get_reg.
    destruct half; [exact (f_equal (fun z => Some (WInt z)) (wrap_narrower S32 S64 (regs v RAX) ltac:(cbn; lia)))|
      exact (f_equal (fun z => Some (WInt z)) (wrap_wrap S64 (regs v RAX)))]. }
  eapply (compare_from md c a hs ge cut inv _ rc s fn last locals cs b locs d t f m fuel half cc suffix n y v None
    op src next jt jf initial (Advance Machine) Reach Unique Skip Code I Right Names D Hidden Rep Inputs Tail (Open branch ltac:(unfold branch; lia)) T F).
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

(** The register check ties the emitter's choice to the located
    home. A comparison of word width can also read the low half
    of a long temporary. *)
Definition declares pm n k := existsb (fun nk => name_eqb n (fst nk) && class_eqb k (snd nk)) (pm_temps pm).
Definition register pm rc n := match nm_find n (rc_reg rc) with
  | Some r => SelectHomes.same_home (pm_home pm n) (HReg r)
  | None => false end.
Definition source_ok pm rc half arg := match arg with
  | Tmp n => register pm rc n && (declares pm n (int_class half) || (half && declares pm n L))
  | Const _ => true | _ => false end.

Lemma register_home pm rc n : register pm rc n = true ->
  exists r, nm_find n (rc_reg rc) = Some r /\ pm_home pm n = HReg r.
Proof.
  unfold register. destruct (nm_find _ _) as [r|]; [|discriminate].
  intro H. exists r. split; [reflexivity|now apply SelectHomes.same_home_eq].
Qed.

Lemma source_read lo rc s ge fn st locals cs b d k o args rest j m fuel u half arg :
  let pm := lo_place lo fn in
  source_ok pm rc half arg = true -> In arg args -> body pm rc s st u ->
  located_operands lo (cursor fn st locals cs b (Let d k o args :: rest) j m fuel) ->
  exists src, locate rc arg = Some src /\ (forall c, allowed rc c m u (width half) src) /\
    value_x ge (view pm st) (int_class half) arg = Some (WInt (read_input (width half) src u)).
Proof.
  intros pm Test Use Body Reads. destruct arg as [n|z|]; [|exists (Literal z); destruct half; easy|discriminate].
  apply andb_true_iff in Test as [Reg Kind]. destruct (register_home _ _ _ Reg) as (r & Find & Home).
  exists (FromReg r). split; [unfold locate; now rewrite Find|]. split; [easy|].
  assert (Input : forall t, declares pm n t = true -> t = W \/ t = L ->
    lookup n (view pm st) = Some (WInt (integer_bits t (get_reg S64 (home_register r) u)))).
  { intros t Test Width. apply SelectPhi.member_class in Test.
    destruct (Reads n t (proj2 (Amd64EmitFusion.value_names n args) Use) Test) as (v & Lookup & Read & _).
    pose proof (body_homes _ _ _ _ _ Body n t _ Test (or_introl eq_refl)) as Bits.
    rewrite Home in Bits.
    assert (Encoded : encodes (st (pm_home pm n)) (get_reg S64 (home_register r) u)) by (rewrite Home; exact (proj2 Bits)).
    rewrite (integer_read pm st n t v _ Width Read Encoded) in Lookup. exact Lookup. }
  apply orb_true_iff in Kind as [Kind|Kind].
  - unfold int_class. rewrite (integer_operand ge _ n half _ (Input _ Kind ltac:(destruct half; auto))).
    cbn [read_input]. unfold get_reg,width. rewrite wrap_narrower by (destruct half; cbn; lia). reflexivity.
  - apply andb_true_iff in Kind as [-> Kind]. unfold value_x. rewrite (Input _ Kind (or_intror eq_refl)).
    change (Some (WInt (wrap S32 (get_reg S64 (home_register r) u))) = Some (WInt (get_reg S32 (home_register r) u))).
    unfold get_reg. rewrite wrap_narrower by (cbn; lia). reflexivity.
Qed.

(** A mask may use either the word or the long form. The emitter
    sometimes simplifies a mask, so we also check the particular
    instruction that it chose before applying the arithmetic rule. *)
Definition mask_ok pm rc half x y := source_ok pm rc half x && source_ok pm rc half y &&
  match locate rc y with Some q => check_rhs rc half (Calc Mask) x y None q | None => false end.

Definition prefix_ok pm rc k o args := match k,o,args with
  | L,Ptoi,[Tmp n] => register pm rc n && declares pm n P
  | W,And,[x;y] => mask_ok pm rc true x y
  | L,And,[x;y] => mask_ok pm rc false x y
  | _,_,_ => false end.

Lemma prefix_run {rt code} (a : addresses rt code) c ge lo initial rc fn st locals cs b rest j m fuel d u s k o args :
  let pm := lo_place lo fn in
  prefix_ok pm rc k o args = true -> body pm rc s st u -> lc_mem initial = m ->
  located_operands lo (cursor fn st locals cs b (Let d k o args :: rest) j m fuel) ->
  computes a c ge lo initial rc fn st locals cs b rest j m fuel d u k o args.
Proof.
  intros pm Check Body Mem Reads. subst m.
  assert (Cases : (exists n, k = L /\ o = Ptoi /\ args = [Tmp n] /\ register pm rc n = true /\ declares pm n P = true) \/
    (exists half x y, k = int_class half /\ o = And /\ args = [x;y] /\ mask_ok pm rc half x y = true)).
  { clear Reads. destruct k,o; try discriminate; destruct args as [|x [|y [|]]]; try discriminate.
    - right. exists true,x,y. auto.
    - right. exists false,x,y. auto.
    - destruct x as [n| |]; try discriminate. left. exists n. apply andb_true_iff in Check. tauto.
    - destruct x; discriminate.
    - destruct x; discriminate. }
  destruct Cases as [(n & -> & -> & -> & Reg & Test)|(half & x & y & -> & -> & -> & Masked)].
  - destruct (register_home _ _ _ Reg) as (r & Find & Home). apply SelectPhi.member_class in Test.
    destruct (Reads n P (or_introl eq_refl) Test) as (v & Lookup & Read & _).
    change (read_temp pm st n P = Some v) in Read. unfold read_temp in Read.
    pose proof (body_homes _ _ _ _ _ Body n P _ Test (or_introl eq_refl)) as Bits. rewrite Home in Bits,Read.
    destruct (st (HReg r)) as [[addr| |]| |] eqn:Word; try discriminate.
    destruct (st (pm_lower pm n)) as [| |cap]; try discriminate. injection Read as <-.
    eapply pointer_prefix with (src:=FromReg r) (cap:=cap); [unfold locate; now rewrite Find|exact I|].
    cbn [read_input]. rewrite (proj2 Bits). exact Lookup.
  - unfold mask_ok in Masked. rewrite !andb_true_iff in Masked. destruct Masked as [[X Y] Test].
    destruct (source_read _ _ _ ge _ _ _ _ _ _ _ _ [x;y] _ _ _ _ _ _ _ X (or_introl eq_refl) Body Reads) as (p & A & Left & First).
    destruct (source_read _ _ _ ge _ _ _ _ _ _ _ _ [x;y] _ _ _ _ _ _ _ Y (or_intror (or_introl eq_refl)) Body Reads) as (q & B & Right & Second).
    rewrite B in Test. exact (arithmetic_prefix a c ge lo initial rc fn st locals cs b rest j _ fuel d u half (Calc Mask)
      x y p q A B ltac:(discriminate) (Left c) (Right c) Test First Second).
Qed.

(** The conditional jump starts one line after the arithmetic prefix.
    The compiler emits that one comparison line when its right operand
    fits directly in the instruction. *)
Lemma pair_window os md x n eb b gs q k o args cc half y t f suffix op src :
  let rc := context x in let next := following (lowered x) n in
  let prefix := rint_op_into rc o k args None "rax" "eax" in
  let lines := rselected_branch rc cc t f (eb_label eb) next in
  let pc := S (start os x + List.length prefix)%nat in let stop := (pc + List.length lines)%nat in
  force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  In x (items md) -> listing os (index x) (fn x) (lowered x) rc -> action x = Terminator n eb ->
  nth_error (allocated_blocks (lowered x)) n = Some eb -> aligned (lowered x) b eb gs ->
  runtime_only x = true -> eb_jump eb = EJumpLetCmp q k o args cc (int_class half) y t f ->
  cond_code cc = Some suffix -> rhs rc half y = Some (op,src) ->
  emitted x = prefix ++ compare_lines rc half q y None ++ lines /\
  (forall j, (start os x < j <= pc)%nat -> cuts os md j = false) /\
  (forall j, (pc < j < stop)%nat -> cuts os md j = false) /\
  forall target j, label_pc (output_lines os) (edge_name rc target) = Some j -> to_next target next = true ->
    cuts os md stop = false /\ nth_error (output_lines os) stop = Some (label (edge_name rc target)) /\ j = S stop.
Proof.
  intros rc next prefix lines pc stop Built Unique X Listed Act E Aligned Calls Jump Cond Right.
  assert (Code : emitted x = prefix ++ compare_lines rc half q y None ++ lines).
  { unfold emitted. rewrite Act,Jump. destruct half; reflexivity. }
  split; [exact Code|]. rewrite app_assoc in Code.
  assert (Len : List.length (prefix ++ compare_lines rc half q y None) = S (List.length prefix)).
  { rewrite length_app. unfold compare_lines,rcompare_with_reg. destruct y; cbn [rhs direct_src_operand] in Right |- *;
      try discriminate; match type of Right with context [option_map _ ?v] => destruct v end;
      try discriminate; apply Nat.add_1_r. }
  pose proof (branch_window os md x n eb b gs _ cc suffix t f Built Unique X Listed Act E Aligned Calls Code
    ltac:(intro Nil; rewrite Nil in Len; discriminate) Cond) as Window.
  rewrite Len,Nat.add_succ_r in Window. exact Window.
Qed.

(** The processor can compute a 64-bit result and compare only its
    low 32 bits. We check each width separately, even though neither
    result needs a register after the jump. *)
Definition pair_ok pm rc q k o args half y :=
  SelectHomes.same_home (pm_home pm q) (HGhost q false) && declares pm q k &&
  prefix_ok pm rc k o args && source_ok pm rc half y.

Lemma checked_route md c {rt code} (a : addresses rt code) hs ge cut inv pc rc s fn st locals cs b xs d t f m fuel
    half cc suffix n y u op src next jt jf k o args :
  let lo := layout_of md in let pm := lo_place lo fn in
  let jump := JBranch (Tmp d) t f in let initial := cursor fn st locals cs b xs jump m fuel in
  let prefix := rint_op_into rc o k args None "rax" "eax" in
  let lines := rselected_branch rc cc t f b next in let branch := S (pc + List.length prefix)%nat in
  let dst := fun target last => mkLConfig (mkLFrame fn last locals None (Enter (edge_label target) (Some b))) cs m fuel in
  amd64_reaches a c pc u -> pair_ok pm rc n k o args half y = true -> unique_labels code = true ->
  prepared_insts xs = [Let n k o args; Let d W (Cmp cc (int_class half)) [Tmp n;y]] ->
  cond_code cc = Some suffix -> rhs rc half y = Some (op,src) -> NoDup (map fst (pm_temps pm)) ->
  In (d,W) (pm_temps pm) -> pm_home pm d = HGhost d false -> body pm rc s st u ->
  (forall l, lreachable ge lo initial l -> located_operands lo l) ->
  placed_at code pc (prefix ++ compare_lines rc half n y None ++ lines) ->
  (forall j, (pc < j <= branch)%nat -> cut j = false) ->
  label_pc code (edge_name rc t) = Some jt -> label_pc code (edge_name rc f) = Some jf ->
  (forall (take : bool) last v, let target := if take then t else f in
    local_path ge lo [] initial (dst target last) -> body pm rc s last v -> inherits st last ->
    bytes v = bytes u -> mapped v = mapped u ->
    arm a hs ge lo cut inv c (dst target last) branch (branch + List.length lines)%nat v
      (redge_moves rc b target (if take then "t" else "f")) (edge_name rc target)
      (if take then jt else jf) (to_next target next)) ->
  segment FileCall.owned FileCall.result a hs ge lo cut inv c false initial pc u.
Proof.
  intros lo pm jump initial prefix lines branch dst Machine Ok Unique Pair Cond Right Names D Hidden Body Typed Here Open T F End.
  unfold pair_ok in Ok. rewrite !andb_true_iff in Ok. destruct Ok as [[[Ghost N] Check] Y].
  apply SelectHomes.same_home_eq in Ghost. apply SelectPhi.member_class in N.
  assert (Width : k = W \/ k = L) by (destruct k; auto; discriminate).
  destruct (pair_point _ _ _ _ _ _ _ _ _ Width Pair) as (pre & mid & tail & Eq & Before & Mid & Empty).
  set (cmp := Let d W (Cmp cc (int_class half)) [Tmp n;y]). set (rest := mid ++ cmp::tail).
  assert (Skip : local_path ge lo [] initial (cursor fn st locals cs b (Let n k o args :: rest) jump m fuel)).
  { unfold initial. rewrite Eq. now apply local_locations. }
  destruct (prefix_run a c ge lo initial rc fn st locals cs b rest jump m fuel n u s k o args Check Body eq_refl
    (Typed _ (local_run _ _ _ _ _ Skip))) as (value & Eval & Trace).
  refine (pair_route md c a hs ge cut inv pc rc s fn st locals cs b mid tail d t f m fuel half cc suffix n y u op src next jt jf
    initial k o args value Machine Skip Unique Mid Empty Cond Right Width Names N Ghost D Hidden Body Eval Trace _ Here Open T F End).
  intros last v Reach Rep q EqY r Find. subst y.
  destruct (source_read lo rc s ge fn last locals cs b d W _ [Tmp n;Tmp q] tail jump m fuel v half _ Y
    (or_intror (or_introl eq_refl)) Rep (Typed _ Reach)) as (p & Loc & _ & Read).
  unfold locate in Loc. rewrite Find in Loc. now injection Loc as <-.
Qed.

(** The two arms use the same checks as a branch that fuses only
    the comparison. The caller supplies those checks so that a new
    edge schedule can serve both kinds of branch. *)
Section Check.
Variable edge : plan_item -> eblock -> Syntax.target -> string -> bool.
Definition accepts_pair x n eb q k o args cc half y t f :=
  let pm := allocated_placement (fn x) (lowered x) (context x) in
  match cond_code cc,rhs (context x) half y with
  | Some _,Some _ => hidden_result pm (fn_blocks (fn x)) n && pair_ok pm (context x) q k o args half y &&
      edge x eb t "t" && edge x eb f "f" && runtime_only x
  | _,_ => false end.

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

Example recognized : forall md, md = pointer_branch \/ md = mask_branch ->
  validated md /\ existsb (fam_pair (fun _ _ _ _ => true)) (items md) = true.
Proof. intros md [->| ->]; vm_compute; easy. Qed.
