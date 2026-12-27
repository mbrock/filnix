(** The machine can start a [[check]] with a pointer in a
    register or a spill. It can also compute the address as
    part of the same instruction. We follow the emitted lines
    from those inputs to the first instruction of the raw
    access or to the jump that skips it.

    The proof needs the object's header but no mapping for
    the payload. This lets us reason about a failed check
    without assuming that the rejected access could execute. *)

From Stdlib Require Import String List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Cfg Values Memory Semantics Walk
  Runtime Single Chain.
From Nanofil Require Validate.
From Backend Require Import Text Asm Plan Abi Layout Regs EmitInst Amd64Word Amd64Memory
  Amd64Machine Amd64Frame Amd64Checks Amd64Access Amd64Flow Amd64IR Amd64Pair
  Amd64Covering Amd64ReusedCheck Amd64AllocatedHome Amd64AllocatedCheck
  Amd64FlightAdd Amd64FlightIndex Amd64FlightSub Amd64Survives Amd64SelectedAccess
  Amd64CheckedSlice Amd64HalfReach Amd64ReachedInteger Amd64Guarded Amd64Gimso.
From Backend Require Fuse.
Import ListNotations.
Import InterpHull.P.I.RM.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Entering the check

    The instructions that prepare the pointer preserve all
    bytes and every register the allocator can use. The lower
    bound must agree with the header once the machine has
    loaded it into the count register. *)

Definition setup_run rt hs setup s a base :=
  exists u, run_flow rt hs setup s = Some (None,u,[]) /\
    get_reg S64 RAX u = a /\ get_reg S64 RCX u = base /\
    bytes u = bytes s /\ scratch_only s u.

Local Lemma loaded_input s u m base c :
  guard_input (set_reg S64 RCX base s) m base c ->
  bytes u = bytes s -> mapped u = mapped s -> get_reg S64 RCX u = base ->
  guard_input u m base c.
Proof.
  remember (set_reg S64 RCX base s) as before.
  intros Input B M Lower. destruct Input as [|base r ro Header Region]; [constructor|].
  subst before. econstructor; [eapply header_reloaded; eassumption|exact Region].
Qed.

Lemma guarded_setup rt hs cx s setup raw m a base c side n rights al x need :
  let prefix := setup ++ guard_lines cx side n rights al in
  let failure := failure_label_aligned cx n rights al in
  supported_check n al -> covers_operand x need n rights al ->
  guard_input (set_reg S64 RCX base s) m base c ->
  setup_run rt hs setup s a base -> prior_access side m a c n ->
  avoids failure raw = true ->
  guarded rt hs s prefix raw failure m a base c n rights al x need.
Proof.
  intros prefix failure Span Cover Input [u [Go [A [B [Bytes Keep]]]]] Prior Skip.
  destruct (guarded_registers rt (advance hs setup) cx u raw m a base c side n rights al x need
    Span Cover (loaded_input _ _ _ _ _ Input Bytes (proj1 Keep) B) A B Prior Skip)
    as [t [Next [Same [Addr [Lower Test]]]]].
  exists t. split; [exact (scratch_trans _ _ _ Keep Next)|].
  split; [exact (eq_trans Same Bytes)|]. split; [exact Addr|]. split; [exact Lower|].
  destruct (access_res m a c n rights al) as [[[]|why|why]|]; try contradiction.
  - destruct Test as [Run [Allowed _]].
    assert (Pass : run_flow rt hs prefix s = Some (None,t,[]))
      by exact (flow_continue _ _ _ _ _ _ _ [] [] _ Go Run).
    split; [exact Pass|]. split; [exact Allowed|].
    rewrite run_flow_app, Pass, record_empty. reflexivity.
  - destruct Test as [Run _].
    assert (Jump : run_flow rt hs prefix s = Some (Some failure,t,[]))
      by exact (flow_continue _ _ _ _ _ _ _ [] [] _ Go Run).
    split; [exact Jump|]. split; [exact Skip|]. eapply flow_exit; eassumption.
Qed.

(** ## Computing the address

    A fused instruction can add or subtract an index or copy
    its input pointer. The [[validator]] identifies the offset
    and its sign. The emitted arithmetic uses that displacement
    and leaves the original root available in the frame. *)

Definition flight_setup rc o args src :=
  rflight_addr_into rc o args None "rax" ++ rlower_load rc (Tmp src) "rcx".

Lemma flight_setup_run rt hs rc s src o args v sign delta a base :
  let cx := rc_cx rc in
  Validate.flight_term o args (Tmp src) = Some (v,sign) ->
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  allocated_pointer rc s src a base -> offset_home rc s v delta ->
  setup_run rt hs (flight_setup rc o args src) s (raw_address a (sign * delta)) base.
Proof.
  intros cx Term L E F [Word [root [Slot Value]]] Index.
  apply flight_term_form in Term as [form [-> [-> [-> ->]]]].
  destruct (flight_form_address rt hs rc s src a form delta L E F Word Index)
    as [mid [Go [A [Bytes Keep]]]].
  assert (BP : regs mid RBP = regs s RBP) by (apply (proj2 Keep); discriminate).
  pose proof (frame_placed_preserved _ _ _ F BP (proj1 Keep)) as Placed.
  exists (set_reg S64 RCX base mid). split.
  - refine (flow_continue _ _ _ _ _ _ _ [] [] _ Go _).
    apply checked_flow. apply allocated_lower_load; [reflexivity|exact L|exact E|exact Placed|].
    exists root. split; [exact Slot|]. unfold slot_address. now rewrite Bytes, BP.
  - rewrite get_set_reg_other by discriminate. rewrite get_set_reg_same by reflexivity.
    split.
    + rewrite A. destruct form; cbn [form_sign form_delta form_offset offset_home] in *;
        f_equal; lia.
    + split; [rewrite <- Value; apply wrap_small, read_at_range|].
      split; [exact Bytes|]. apply (scratch_trans _ mid _); [exact Keep|].
      split; [reflexivity|]. intros. now apply regs_set_reg_other.
Qed.

(** The check may use a temporary that was never assigned a
    home. For a combined instruction we instead relate the
    checked pointer to the homes of the calculation's inputs.
    The offset can be an integer constant or a temporary. *)
Definition setup_inputs rc s p ei addr base :=
  match ei with
  | EPlain _ _ => allocated_pointer rc s p addr base
  | EFlightFused _ _ _ o args (LowerOf (Tmp src)) _ _ =>
      exists v sign delta a, Validate.flight_term o args (Tmp src) = Some (v,sign) /\
        allocated_pointer rc s src a base /\ offset_home rc s v delta /\
        addr = raw_address a (sign * delta)
  | _ => False
  end.

Lemma selected_setup rc b reads body ei p side n rights al ac :
  let cx := rc_cx rc in
  access_place ac = AtValue (Tmp p) ->
  access_choice reads body (aligned_check side n rights al) ac ei ->
  exists setup i, reinst_lines rc b ei =
      (setup ++ guard_lines cx side n rights al) ++ rraw_access rc b (decimal i) ac /\
    forall rt hs s addr base,
      slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
      setup_inputs rc s p ei addr base ->
      setup_run rt hs setup s addr base.
Proof.
  intros cx Place Choice.
  destruct Choice as [i|i d o args lower size r align before after Pair Full Ptr Call Once].
  - exists (rflight_load rc (Tmp p)), i. split.
    + now apply allocated_access_lines.
    + intros rt hs s addr base L E F Home.
      destruct (allocated_flight_load rc s p addr base hs L E F Home)
        as [u [Go [A [B [Bytes [M G]]]]]].
      exists u. split; [now apply checked_flow|]. split; [exact A|]. split; [exact B|].
      split; [exact Bytes|]. split; [exact M|]. intros. now apply G.
  - destruct side; [discriminate|]. injection Full as -> -> ->.
    cbn [reinst_lines]. rewrite !app_assoc. eexists. exists (i+1). split; [reflexivity|].
    intros rt hs s addr base L E F Home.
    destruct lower as [|[src| |]]; try contradiction.
    destruct Home as [v [sign [delta [a [Term [Word [Index ->]]]]]]].
    exact (flight_setup_run _ _ _ _ _ _ _ _ _ _ _ _ Term L E F Word Index).
Qed.

(** ## Agreement with the IR

    The machine enters the raw instructions only after the
    corresponding IR check binds the same pointer. On failure
    the IR traps and the machine skips the entire access. *)

Local Lemma guarded_test ge cfg b rest j e m p q earlier side n rights al addr c
    rt hs s prefix raw failure base x need :
  let test := aligned_test p q earlier side n rights al in
  supported_check n al -> test_inputs e p earlier side addr c ->
  prior_access side m addr c n ->
  guarded rt hs s prefix raw failure m addr base c n rights al x need ->
  match access_res m addr c n rights al with
  | Some (RVal _) => step ge (at_code cfg b (test :: rest) j e m) =
      Next (at_code cfg b rest j (put q (WPtr (mkPtr addr c)) e) m)
  | Some (RTrap why) => step ge (at_code cfg b (test :: rest) j e m) = Done (Trap why)
  | _ => False
  end.
Proof.
  intros test Span Inputs Prior [t [_ [_ [A [_ Verdict]]]]].
  assert (Exact : raw_address addr 0 = addr).
  { rewrite <- A. unfold raw_address. rewrite Z.add_0_r. apply Z.mod_small, get_reg_range. }
  destruct (access_res m addr c n rights al) as [[[]|why|why]|] eqn:Decision;
    try contradiction; exact (test_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Inputs Exact (proj1 (proj1 Span)) Prior Decision).
Qed.

(** Here we start at the [[flight]] in the IR. The source
    and offset agree with their allocated homes. We need
    no home for the intermediate pointer or the check result. *)
Theorem guarded_flight ge cfg b rest j e m src p o args v sign delta q n rights al
    ac x need rt hs rc i s a base c :
  let cx := rc_cx rc in
  let addr := raw_address a (sign * delta) in
  let ptr := WPtr (mkPtr addr c) in
  let test := aligned_test p q p None n rights al in
  let start := at_code cfg b (Flight p o args (LowerOf (Tmp src)) :: test :: rest) j e m in
  let ei := EFlightFused i (i+1) p o args (LowerOf (Tmp src))
              (mkKind n (rights_write rights) al) ac in
  let prefix := flight_setup rc o args src ++ guard_lines cx None n rights al in
  let raw := rraw_access rc b (decimal (i+1)) ac in
  Validate.flight_term o args (Tmp src) = Some (v,sign) ->
  lookup src e = Some (WPtr (mkPtr a c)) -> flight_offset rc s e v delta ->
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  allocated_pointer rc s src a base -> guard_input (set_reg S64 RCX base s) m base c ->
  supported_check n al -> covers_operand x need n rights al ->
  access_place ac = AtValue (Tmp p) ->
  reinst_lines rc b ei = prefix ++ raw /\
  guarded rt hs s prefix raw (failure_label_aligned cx n rights al)
    m addr base c n rights al x need /\
  match access_res m addr c n rights al with
  | Some (RVal _) => two_steps ge start =
      Next (at_code cfg b rest j (put q ptr (put p ptr e)) m)
  | Some (RTrap why) => two_steps ge start = Done (Trap why)
  | _ => False
  end.
Proof.
  intros cx addr ptr test start ei prefix raw Term Env Index L E F Ptr Input Span Cover Place.
  split.
  - unfold prefix, flight_setup. rewrite <- !app_assoc. reflexivity.
  - pose proof (flight_setup_run rt hs rc s src o args v sign delta a base
      Term L E F Ptr (proj2 Index)) as Run.
    pose proof (guarded_setup rt hs cx s _ raw m addr base c None n rights al x need
      Span Cover Input Run I (skips_access rc b _ p ac n rights al Span Place)) as Guard.
    split; [exact Guard|].
    pose proof (proj1 (recognized_flight ge cfg b (test :: rest) j e m src p o args v sign
      delta a c rt hs rc s Term Env Index L E F (proj1 Ptr))) as IR.
    assert (Inputs : test_inputs (put p ptr e) p p None addr c).
    { split; [|exact I]. rewrite lookup_put_name. unfold name_eqb. now rewrite term_eqb_refl. }
    pose proof (guarded_test ge cfg b rest j (put p ptr e) m p q p None n rights al addr c
      _ _ _ _ _ _ _ _ _ Span Inputs I Guard) as Check.
    unfold two_steps, start. rewrite IR. exact Check.
Qed.

(** ## A reached check in the allocated function

    Reachability supplies the comparison that a half check
    omits. We recover the chosen instruction from the emitted
    function and describe its inputs before any of its lines
    run. For a combined instruction the IR has already computed
    the pointer that the machine is about to compute. *)

Definition setup_site ge cfg l rest j p q side n rights al ac x need
    (rc : rctx) ei (lines : list line) :=
  let cx := rc_cx rc in
  let fr := c_frame cfg in
  let m := c_mem cfg in
  exists setup i,
    let prefix := setup ++ guard_lines cx side n rights al in
    let raw := rraw_access rc l (decimal i) ac in
    lines = prefix ++ raw /\
    forall rt hs u addr base c,
      lookup p (fr_env fr) = Some (WPtr (mkPtr addr c)) ->
      frame_encodable cx -> frame_placed cx u -> setup_inputs rc u p ei addr base ->
      guard_input (set_reg S64 RCX base u) m base c ->
      guarded rt hs u prefix raw (failure_label_aligned cx n rights al)
        m addr base c n rights al x need /\
      match access_res m addr c n rights al with
      | Some (RVal _) => step ge cfg =
          Next (at_code cfg l rest j (put q (WPtr (mkPtr addr c)) (fr_env fr)) m)
      | Some (RTrap why) => step ge cfg = Done (Trap why)
      | _ => False
      end.

(** Both entry points refer to the same instruction in the
    selected block. The register result applies to all choices.
    The earlier entry point covers separate reloads and the
    combined calculations recognized by [flight_term] with a
    temporary as the source of the lower bound. Other fused
    expressions have no instances of [setup_inputs]. *)
Definition guarded_choice ge cfg l rest j p q side n rights al ac x need rc ei lines :=
  guarded_site ge cfg l rest j p q side n rights al ac x need rc lines /\
  setup_site ge cfg l rest j p q side n rights al ac x need rc ei lines.

Theorem reached_guard_and_setup md globals main args initial m fuel s0 cfg s l rest j
    p q earlier side n rights al raw x need sy pl code :
  let ge := mkGenv md globals InterpRuntime.free in
  let fr := c_frame cfg in
  let test := aligned_test p q earlier side n rights al in
  checked_module md -> In (IFunc main) md -> call_frame main args = Some initial ->
  InterpRuntime.ready s0 m -> mreachable ge (mkConfig initial [] m fuel,s0) (cfg,s) ->
  fr_doomed fr = None -> fr_at fr = Exec l (test :: raw :: rest) j ->
  Validate.raw_access raw = Some (q,x,0,need) ->
  lower_function sy (fr_fn fr) = Some pl -> function_code_allocated sy (fr_fn fr) pl = Some code ->
  exists ac, Fuse.proven_access Fuse.Heap raw q (AtValue (Tmp p)) = Some ac /\
    exists b, In b (fn_blocks (fr_fn fr)) /\ b_label b = l /\
      at_access sy (fr_fn fr) pl code b side n rights al ac
        (guarded_choice ge cfg l (raw :: rest) j p q side n rights al ac x need).
Proof.
  intros ge fr test Md Main Call Ready Run Clear At Raw Lower Emit.
  destruct (reached_position md globals main args initial m fuel s0 cfg s l _ j
    Md Main Call Ready Run At) as [Fn [b [k [Block [Label [Here _]]]]]].
  destruct (lowered_access sy md (fr_fn fr) pl b k raw rest p q earlier side n rights al x need
    Md Fn Block Here Raw Lower) as [ac [Select [Zero Place]]].
  exists ac. split; [exact Select|]. exists b. split; [exact Block|]. split; [exact Label|].
  refine (proj2 (proj2 (checked_slice sy md (fr_fn fr) pl code b k raw rest p q earlier
    side n rights al ac x need
    (guarded_choice ge cfg l (raw :: rest) j p q side n rights al ac x need)
    Md Fn Block Here Raw Select Zero Lower Emit _))).
  intros rc body ei Context Layout Origin Span Cover Choice. rewrite Label.
  destruct (selected_setup rc l _ _ _ _ _ _ _ _ _ Place Choice) as [setup [i [Lines Setup]]].
  assert (Known : forall addr c, lookup p (fr_env fr) = Some (WPtr (mkPtr addr c)) ->
      test_inputs (fr_env fr) p earlier side addr c /\ prior_access side (c_mem cfg) addr c n).
  { intros addr c Ptr. destruct side as [bd|]; [|exact (conj (conj Ptr I) I)].
    exact (reached_half_inputs md globals main args initial m fuel s0 cfg s
      l p q earlier bd n rights al (raw :: rest) j addr c Md Main Call Ready Run Clear At Ptr). }
  pose proof (guarded_test ge cfg l (raw :: rest) j (fr_env fr) (c_mem cfg) p q earlier side
    n rights al) as Check.
  cbv zeta in Check. fold test in Check. unfold fr in Check.
  rewrite (current_code cfg _ _ _ Clear At) in Check.
  pose proof (skips_access rc l (decimal i) p ac n rights al Span Place) as Skip.
  split; exists setup, i.
  - split; [now rewrite app_assoc|]. intros rt hs u addr base c Ptr A B Input.
    destruct (Known _ _ Ptr) as [Inputs Prior].
    pose proof (guarded_registers rt hs (rc_cx rc) u _ (c_mem cfg) addr base c side n rights al
      x need Span Cover Input A B Prior Skip) as Guard.
    split; [exact Guard|]. exact (Check addr c _ _ _ _ _ _ _ _ _ Span Inputs Prior Guard).
  - split; [exact Lines|]. intros rt hs u addr base c Ptr E F Home Input.
    destruct (Known _ _ Ptr) as [Inputs Prior].
    pose proof (guarded_setup rt hs (rc_cx rc) u setup _ (c_mem cfg) addr base c side n rights al
      x need Span Cover Input (Setup rt hs u addr base Layout E F Home) Prior Skip) as Guard.
    split; [exact Guard|]. exact (Check addr c _ _ _ _ _ _ _ _ _ Span Inputs Prior Guard).
Qed.

(** A caller that starts with allocated operands can use
    just the second entry point. *)
Corollary reached_setup md globals main args initial m fuel s0 cfg s l rest j
    p q earlier side n rights al raw x need sy pl code :
  let ge := mkGenv md globals InterpRuntime.free in
  let fr := c_frame cfg in
  let test := aligned_test p q earlier side n rights al in
  checked_module md -> In (IFunc main) md -> call_frame main args = Some initial ->
  InterpRuntime.ready s0 m -> mreachable ge (mkConfig initial [] m fuel,s0) (cfg,s) ->
  fr_doomed fr = None -> fr_at fr = Exec l (test :: raw :: rest) j ->
  Validate.raw_access raw = Some (q,x,0,need) ->
  lower_function sy (fr_fn fr) = Some pl -> function_code_allocated sy (fr_fn fr) pl = Some code ->
  exists ac, Fuse.proven_access Fuse.Heap raw q (AtValue (Tmp p)) = Some ac /\
    exists b, In b (fn_blocks (fr_fn fr)) /\ b_label b = l /\
      at_access sy (fr_fn fr) pl code b side n rights al ac
        (setup_site ge cfg l (raw :: rest) j p q side n rights al ac x need).
Proof.
  intros ge fr test Md Main Call Ready Run Clear At Raw Lower Emit.
  destruct (reached_guard_and_setup md globals main args initial m fuel s0 cfg s l rest j
    p q earlier side n rights al raw x need sy pl code Md Main Call Ready Run Clear At Raw Lower Emit)
    as (ac & Select & b & Block & Label & pb & ei & rc & pre & post & InPlan & Name & Selected &
      Seen & Choice & Context & Homes & Lines & _ & Setup).
  exists ac. split; [exact Select|]. exists b. split; [exact Block|]. split; [exact Label|].
  exists pb, ei, rc, pre, post.
  exact (conj InPlan (conj Name (conj Selected (conj Seen (conj Choice
    (conj Context (conj Homes (conj Lines Setup)))))))).
Qed.
