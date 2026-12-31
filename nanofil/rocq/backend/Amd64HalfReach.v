(** A [[half_check|half check]] omits one comparison because a
    previous check established the bound. We recover that earlier
    check from a run of the [[interpreter]]. We then use the
    pointer in its allocated home to run the shorter native test. *)

From Stdlib Require Import ZArith List Bool Lia.
From Nanofil Require Import Term Maps Syntax Cfg Values Memory Semantics Validate
  Runtime Identity Coverage Evidence Walk Steps Invariant Single Persistence Chain.
From Nanofil Require Renew.
From Backend Require Import Plan Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Frame Amd64Checks Amd64Access Amd64IR Amd64AllocatedHome Amd64AllocatedCheck
  Amd64ReusePosition Amd64ReuseCursor.
Import ListNotations.
Import InterpHull.P.I.RM.
Local Open Scope Z_scope.

(** ## Moving the start of the earlier span

    The earlier check can start at any offset from its pointer.
    The native proof measures the distance from the first byte
    of that span. The validator bounds this distance tightly
    enough that reading it back as a signed word preserves it. *)

Local Lemma normalized_half side n d0 lo hi :
  let d := (d0 + 2 ^ 63) mod 2 ^ 64 - 2 ^ 63 in
  let delta := d + 0 - lo in
  half_known side 0 n d0 lo hi = true ->
  half_known side 0 n delta 0 (hi - lo) = true.
Proof.
  intros d delta Known. unfold half_known in *. cbv zeta in *.
  fold d delta in Known.
  assert (Near : near_offset delta = true) by (repeat rewrite andb_true_iff in Known; tauto).
  unfold near_offset in Near. rewrite andb_true_iff, !Z.leb_le in Near.
  rewrite Z.mod_small by lia.
  replace (delta + 2 ^ 63 - 2 ^ 63 + 0 - 0) with delta by lia.
  replace (delta + 2 ^ 63 - 2 ^ 63 + n - (hi - lo)) with (d + n - hi)
    by (unfold delta; lia).
  exact Known.
Qed.

Lemma half_prior m before old a c lo hi r al d side n :
  access_res before (raw_address old lo) c (hi - lo) r al = Some ok ->
  objects_fit (m_regions before) -> persists before m -> freed_empty (m_regions m) ->
  a mod 2 ^ 64 = (old + d) mod 2 ^ 64 ->
  lo < hi -> half_known side 0 n d lo hi = true ->
  prior_access (Some side) m a c n.
Proof.
  intros Pass Fit Keep Empty Distance Size Known.
  exists before, (raw_address old lo), (hi - lo), r, al,
    ((d + 2 ^ 63) mod 2 ^ 64 - 2 ^ 63 + 0 - lo).
  split.
  - unfold raw_address. rewrite Z.add_0_r, Z.mod_mod by lia. exact Pass.
  - split; [exact Fit|]. split; [exact Keep|]. split; [exact Empty|].
    split; [|split; [lia|exact (normalized_half _ _ _ _ _ Known)]].
    pose proof (Renew.half_address _ _ _ 0 lo Distance) as Shift.
    unfold raw_address in Shift. now rewrite Z.add_0_r in Shift.
Qed.

(** Even if the object has since died, the earlier success
    identifies its region in the current memory. *)
Lemma half_object side m a c n :
  prior_access (Some side) m a c n ->
  exists base ro reg, c = object_cap base ro /\ object_region base (m_regions m) = Some reg.
Proof.
  intros (before & old & span & r & al & delta & Pass & _ & Keep & _).
  destruct c as [|base|base|f|sym|token|]; try discriminate.
  all: unfold access_res, cap_access_res in Pass;
    destruct (object_region base (m_regions before)) as [reg|] eqn:Found; [|discriminate].
  1: exists base, false. 2: exists base, true.
  all: destruct (Keep _ _ Found) as [R|R]; (eexists; split; [reflexivity|exact R]).
Qed.

(** ## The reached check

    A check starts a pair. It cannot consume a check at the
    preceding position. This determines where the validator
    started its step even though the interpreter advances one
    instruction at a time. *)

Lemma special_cursor s i rest before next :
  pass_special i = true -> cursor_step s i rest before next ->
  exists live raw tail after,
    before = Some (live,None) /\ rest = raw :: tail /\
    checked_inst_rest s i rest live = Some (tail,after).
Proof.
  intros Special Step.
  destruct Step as [live after Valid|live raw tail after Shape Valid|live check after Valid].
  - pose proof (checked_width _ _ _ _ _ _ Valid) as Width. rewrite Special in Width.
    destruct Width as [a [Eq _]]. apply (f_equal (@length inst)) in Eq. simpl in Eq. lia.
  - exists live, raw, tail, after. auto.
  - pose proof (checked_width _ _ _ _ _ _ Valid) as Width.
    destruct (pass_special check).
    + destruct Width as [a [Eq Plain]]. injection Eq as <-. congruence.
    + apply (f_equal (@length inst)) in Width. simpl in Width. lia.
Qed.

Lemma current_half_inputs ge md fr m l p q earlier side n rights al rest j :
  let i := aligned_test p q earlier (Some side) n rights al in
  checked_module md -> running ge md m fr -> freed_empty (m_regions m) ->
  fr_doomed fr = None -> fr_at fr = Exec l (i :: rest) j ->
  exists a c, test_inputs (fr_env fr) p earlier (Some side) a c /\
    prior_access (Some side) m a c n.
Proof.
  intros i Md [Shape [Doomed|Scope]] Empty Clear At; [contradiction|].
  destruct (shaped_exec _ _ _ _ _ Shape At)
    as [Fn [Reach [b [k [Found [Bound [Tail Jump]]]]]]].
  pose proof (proj1 (find_block_in _ _ _ Found)) as Block.
  pose proof (position_step _ _ _ _ _ _ Md Fn Block (eq_sym Tail)) as Advance.
  destruct (special_cursor _ i _ _ _ eq_refl Advance)
    as [live [raw [tail [after [_ [_ Valid]]]]]].
  destruct (skipn_cons _ _ _ _ _ (eq_sym Tail)) as [Index _].
  assert (Point : point_site (fr_fn fr) (fr_at fr) = Some (l,Z.of_nat k)).
  { rewrite At, Tail. exact (point_site_exec _ _ _ _ _ Found Bound). }
  unfold i, aligned_test, aligned_check, checked_inst_rest in Valid.
  cbn beta iota zeta in Valid.
  destruct (lookup earlier (s_renews (fn_src md (fr_fn fr))))
    as [[[[p1 lo] hi] align]|] eqn:Source; [|discriminate Valid].
  destruct (pointer_distance (s_once (fn_src md (fr_fn fr))) (Tmp p) (Tmp p1))
    as [d|] eqn:Distance; [|discriminate Valid].
  destruct (half_known side 0 n d lo hi) eqn:Known; [clear Valid|discriminate Valid].
  destruct (Renew.reuse_operands ge md fr m l (Z.of_nat k) Md Fn Reach Scope Point
    b k i earlier (Tmp p) p1 lo hi align d Found Index eq_refl ltac:(simpl; auto)
    ltac:(intros y Eq; injection Eq as <-; simpl; auto) Source Distance)
    as ([old cap] & [a c] & before & r & Old & New & Pass & Keep & Fit & Size & Same & Offset).
  cbn [ptr_cap] in Same. subst cap.
  exists a, c. split.
  - split; [|now exists old]. cbn [value_x] in New.
    destruct (lookup p (fr_env fr)); exact New.
  - exact (half_prior m before old a c lo hi r align d side n
      Pass Fit Keep Empty Offset Size Known).
Qed.

(** We can recover both pointers without an assumption about the
    environment. The earlier access can precede the current
    block or even an intervening call. *)
Theorem reached_half_check md globals main args initial m fuel s0 cfg s
    l p q earlier side n rights al rest j :
  let ge := mkGenv md globals InterpRuntime.free in
  let fr := c_frame cfg in
  let i := aligned_test p q earlier (Some side) n rights al in
  checked_module md -> In (IFunc main) md -> call_frame main args = Some initial ->
  InterpRuntime.ready s0 m -> mreachable ge (mkConfig initial [] m fuel,s0) (cfg,s) ->
  fr_doomed fr = None -> fr_at fr = Exec l (i :: rest) j ->
  exists a base ro reg,
    let c := object_cap base ro in
    test_inputs (fr_env fr) p earlier (Some side) a c /\
    prior_access (Some side) (c_mem cfg) a c n /\
    object_region base (m_regions (c_mem cfg)) = Some reg.
Proof.
  intros ge fr i Md Main Call Ready Run Clear At.
  destruct (InterpHull.S.run_sinv ge md _ _ _ _ _ _ _ Md eq_refl eq_refl Main Call Ready
    (InterpHull.mreachable_same _ _ _ Run)) as [Active _].
  pose proof (InterpRuntime.freed_bounds _ _ (mreachable_ready ge _ _ eq_refl Run Ready))
    as Empty.
  destruct (current_half_inputs ge md fr (c_mem cfg) l p q earlier side n rights al rest j
    Md Active Empty Clear At) as [a [c [Inputs Prior]]].
  destruct (half_object _ _ _ _ _ Prior) as [base [ro [reg [-> Region]]]].
  exists a, base, ro, reg. auto.
Qed.

(** The lookup identifies the operand used by the native proof.
    The validator has already supplied the older pointer and its
    relation to the new address. *)
Corollary reached_half_inputs md globals main args initial m fuel s0 cfg s
    l p q earlier side n rights al rest j a c :
  let ge := mkGenv md globals InterpRuntime.free in
  let fr := c_frame cfg in
  let i := aligned_test p q earlier (Some side) n rights al in
  checked_module md -> In (IFunc main) md -> call_frame main args = Some initial ->
  InterpRuntime.ready s0 m -> mreachable ge (mkConfig initial [] m fuel,s0) (cfg,s) ->
  fr_doomed fr = None -> fr_at fr = Exec l (i :: rest) j ->
  lookup p (fr_env fr) = Some (WPtr (mkPtr a c)) ->
  test_inputs (fr_env fr) p earlier (Some side) a c /\
  prior_access (Some side) (c_mem cfg) a c n.
Proof.
  intros ge fr i Md Main Call Ready Run Clear At Ptr.
  destruct (reached_half_check md globals main args initial m fuel s0 cfg s
    l p q earlier side n rights al rest j Md Main Call Ready Run Clear At)
    as [a' [base [ro [reg [[Now Old] [Prior _]]]]]].
  fold fr in Now, Old. rewrite Ptr in Now. injection Now as <- ->.
  exact (conj (conj Ptr Old) Prior).
Qed.

(** ## Running the allocated check

    A full check and a half check need the same physical
    description of memory. For a half check the earlier
    success also rules out a null [[capability]]. *)

Lemma with_prior cx s m a n base c side :
  heap_operand cx s m a n base c None -> prior_access side m a c n ->
  heap_operand cx s m a n base c side.
Proof.
  intros Obj Prior. destruct Obj as [|base reg ro ignored Header Region Data _].
  - destruct side as [bd|]; [|constructor].
    destruct (half_object _ _ _ _ _ Prior) as [b [[] [r [Eq _]]]]; discriminate.
  - exact (ObjectOperand _ _ _ _ _ _ _ _ _ Header Region Data Prior).
Qed.

Theorem reached_test_inputs md globals main args initial m fuel s0 cfg s
    l p q earlier side n rights al rest j a c cx u base :
  let ge := mkGenv md globals InterpRuntime.free in
  let fr := c_frame cfg in
  let i := aligned_test p q earlier side n rights al in
  checked_module md -> In (IFunc main) md -> call_frame main args = Some initial ->
  InterpRuntime.ready s0 m -> mreachable ge (mkConfig initial [] m fuel,s0) (cfg,s) ->
  fr_doomed fr = None -> fr_at fr = Exec l (i :: rest) j ->
  lookup p (fr_env fr) = Some (WPtr (mkPtr a c)) ->
  heap_operand cx u (c_mem cfg) a n base c None ->
  test_inputs (fr_env fr) p earlier side a c /\
  heap_operand cx u (c_mem cfg) a n base c side.
Proof.
  intros ge fr i Md Main Call Ready Run Clear At Ptr Obj.
  destruct side as [bd|]; [|exact (conj (conj Ptr I) Obj)].
  destruct (reached_half_inputs md globals main args initial m fuel s0 cfg s
    l p q earlier bd n rights al rest j a c Md Main Call Ready Run Clear At Ptr)
    as [Inputs Prior].
  exact (conj Inputs (with_prior _ _ _ _ _ _ _ _ Obj Prior)).
Qed.

Lemma current_code cfg l ins j :
  let fr := c_frame cfg in
  fr_doomed fr = None -> fr_at fr = Exec l ins j ->
  at_code cfg l ins j (fr_env fr) (c_mem cfg) = cfg.
Proof.
  destruct cfg as [[f e locals doom at_] callers m fuel]. cbn. now intros -> ->.
Qed.

(** The next step of the actual configuration binds the pointer
    or traps. The native prefix makes the same choice. Success
    leaves the full span ready for the following access. *)
Theorem reached_check_span md globals main args initial m fuel s0 cfg s
    l p q earlier side n rights al rest j a c rc u base hs :
  let ge := mkGenv md globals InterpRuntime.free in
  let fr := c_frame cfg in
  let i := aligned_test p q earlier side n rights al in
  let cx := rc_cx rc in
  checked_module md -> In (IFunc main) md -> call_frame main args = Some initial ->
  InterpRuntime.ready s0 m -> mreachable ge (mkConfig initial [] m fuel,s0) (cfg,s) ->
  fr_doomed fr = None -> fr_at fr = Exec l (i :: rest) j ->
  lookup p (fr_env fr) = Some (WPtr (mkPtr a c)) ->
  supported_check n al -> slots_laid_out cx -> frame_encodable cx -> frame_placed cx u ->
  allocated_pointer rc u p a base -> heap_operand cx u (c_mem cfg) a n base c None ->
  span_run cx u (c_mem cfg) (allocated_prefix rc p side n rights al) a base c n rights al hs /\
  match access_res (c_mem cfg) a c n rights al with
  | Some (RVal _) =>
      step ge cfg = Next (at_code cfg l rest j
        (put q (WPtr (mkPtr a c)) (fr_env fr)) (c_mem cfg))
  | Some (RTrap why) => step ge cfg = Done (Trap why)
  | _ => False
  end.
Proof.
  intros ge fr i cx Md Main Call Ready Run Clear At Ptr N L E F Home Obj.
  destruct (reached_test_inputs md globals main args initial m fuel s0 cfg s
    l p q earlier side n rights al rest j a c cx u base Md Main Call Ready Run Clear At Ptr Obj)
    as [Inputs Operand].
  pose proof (allocated_checked_span rc u (c_mem cfg) p a base c side n rights al hs
    N L E F Home Operand) as Native.
  split; [exact Native|].
  pose proof (test_step ge cfg l rest j (fr_env fr) (c_mem cfg) p q earlier side a c n rights al)
    as IR.
  fold i in IR. unfold fr in IR. rewrite (current_code cfg _ _ _ Clear At) in IR.
  destruct Native as [t [_ [_ [_ [_ Verdict]]]]].
  destruct (access_res (c_mem cfg) a c n rights al) as [result|]; [|exact Verdict].
  specialize (IR result Inputs (allocated_address_exact _ _ _ _ _ Home) (proj1 (proj1 N))
    (operand_prior _ _ _ _ _ _ _ _ Operand) eq_refl).
  destruct result; [exact IR|exact IR|exact Verdict].
Qed.
