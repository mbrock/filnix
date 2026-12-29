(** A pointer exchange calls the runtime. The allocator keeps the
    address calculation separate from the [[check]] and the exchange.
    We locate that pair in the allocated code of a running function.

    Validation identifies which operands are pointer temporaries.
    For each one we recover both the address home and the offset of
    its [[root]]. The caller supplies the values in those locations
    at the start of the selected instructions. *)

From Stdlib Require Import List ZArith Bool.
From Nanofil Require Import Term Maps Syntax Cfg Values Memory Semantics Walk Runtime Single Chain.
From Nanofil Require Validate.
From Backend Require Import Asm Plan Abi Layout Regs EmitInst Amd64Word Amd64Memory
  Amd64Machine Amd64Frame Amd64Layout Amd64Checks Amd64Access Amd64Flow Amd64IR Amd64Pair
  Amd64Lowering Amd64PointerLoad Amd64Shadow Amd64Origin Amd64AtomicSlot Amd64Reload
  Amd64AllocatedHome Amd64Callee Amd64AllocatedPointerLoad Amd64AllocatedDestination
  Amd64AllocatedSpill Amd64Survives Amd64SelectedAccess Amd64CheckedSlice Amd64HalfReach Amd64ReachedInteger
  Amd64PointerCas Amd64PointerCasPair.
From Backend Require Fuse PizlonateProof.
Import ListNotations.
Import InterpHull.P.I.RM.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The input locations

    A constant has no root and supplies a zero lower bound. A temporary
    has a register or spill slot for the address and a separate slot for
    the lower bound. Neither operand can use the proof temporary that
    disappears during [[fusion]]. *)

Definition cas_home rc q v (home : option (pm_loc * Z)) :=
  match v, home with
  | Const _, None => True
  | Tmp p, Some (l,root) => name_eqb p q = false /\ pointer_destination rc p l root
  | _, _ => False
  end.

Definition reads_pointer s l root addr lower :=
  read_home s l = addr /\ read_at S64 (bytes s) (slot_address root s) = lower.

Definition cas_operand_value e s symbols v (home : option (pm_loc * Z)) x :=
  match v, home with
  | Const n, None => x = mkPtr (wrap S64 n) CNone
  | Tmp p, Some (l,root) =>
      lookup p e = Some (WPtr x) /\
      reads_pointer s l root (ptr_addr x) (native_lower symbols (ptr_cap x))
  | _, _ => False
  end.

Local Lemma pointer_use defs p :
  Validate.valid_use defs P (Tmp p) = true -> lookup p defs = Some P.
Proof.
  unfold Validate.valid_use. destruct (lookup p defs) as [[]|]; try discriminate; reflexivity.
Qed.

Local Lemma chosen_input md sy f pl rc p :
  Validate.valid md = Some true -> In (IFunc f) md ->
  lower_function sy f = Some pl -> context_selection sy f pl rc ->
  Validate.valid_use (Validate.temp_defs f) P (Tmp p) = true ->
  exists l root, pointer_destination rc p l root.
Proof.
  intros Valid Fn Lower Context Use.
  exact (selected_pointer_destination _ _ _ _ _ _ Valid Fn Lower Context
    (PizlonateProof.lookup_member _ _ _ (pointer_use _ _ Use))).
Qed.

Lemma selected_cas_home md sy f pl rc q v :
  Validate.valid md = Some true -> In (IFunc f) md ->
  lower_function sy f = Some pl -> context_selection sy f pl rc ->
  Validate.valid_use (Validate.temp_defs f) A (Tmp q) = true ->
  Validate.valid_use (Validate.temp_defs f) P v = true ->
  exists home, cas_home rc q v home.
Proof.
  intros Valid Fn Lower Context Proof Use. destruct v as [p|n|g].
  - destruct (chosen_input _ _ _ _ _ _ Valid Fn Lower Context Use) as [l [root Home]].
    exists (Some (l,root)). split; [|exact Home].
    destruct (name_eqb p q) eqn:Same; [|reflexivity].
    apply term_eqb_eq in Same. subst p. apply pointer_use in Use.
    unfold Validate.valid_use in Proof. rewrite Use in Proof. discriminate.
  - exists None. exact I.
  - discriminate Use.
Qed.

Lemma read_input rc p s l root addr lower :
  pointer_destination rc p l root -> reads_pointer s l root addr lower ->
  allocated_pointer rc s p addr lower.
Proof.
  intros [Home [Slot _]] [A B]. split.
  - exists l. now split.
  - exists root. now split.
Qed.

Lemma read_cas_operand ge e q checked rc s symbols v home x :
  cas_home rc q v home -> cas_operand_value e s symbols v home x ->
  value_x ge (put q checked e) P v = Some (WPtr x) /\
  allocated_source rc s v (ptr_addr x) (native_lower symbols (ptr_cap x)).
Proof.
  destruct v as [p|n|g], home as [[l root]|]; try contradiction.
  - intros [Apart Home] [Lookup Read]. split.
    + cbn [value_x]. now rewrite lookup_put_name, Apart, Lookup.
    + exact (read_input _ _ _ _ _ _ _ Home Read).
  - intros _ Value. cbn [cas_operand_value] in Value. subst x. repeat split.
Qed.

(** Validation checks the destination pointer in the guard, then
    the proof operand and both values in the raw instruction. *)
Local Lemma exchange_uses md defs p q earlier side n rights al d expect new :
  Validate.valid_inst md defs (aligned_test p q earlier side n rights al) = true ->
  Validate.valid_inst md defs (Let d P (RawCas CasP 0) [Tmp q; expect; new]) = true ->
  Validate.valid_use defs P (Tmp p) = true /\
  Validate.valid_use defs A (Tmp q) = true /\
  Validate.valid_use defs P expect = true /\
  Validate.valid_use defs P new = true.
Proof.
  intros Test Raw. destruct side;
    cbn [Validate.valid_inst aligned_test aligned_check op_arg_classes combine forallb fst snd]
      in Test, Raw;
    rewrite !andb_true_iff in Test; rewrite !andb_true_iff in Raw; tauto.
Qed.

Lemma separate_pointer_cas reads p side d expect new :
  requires_separate reads p side (ACas d P CasP 0 (AtValue (Tmp p)) expect new).
Proof. right; left; discriminate. Qed.

(** ## Saving the thread

    The lowering pass reserves a thread slot and a scratch slot
    for the [[aux]] pointer in every plan. The allocator keeps both
    slots even if it puts all ordinary temporaries in registers. *)

Local Lemma lowered_call_slots sy f pl k :
  lower_function sy f = Some pl -> In k [KThread; KAux] ->
  In k (fr_plain (pl_frame (entry_plan f pl))).
Proof.
  unfold lower_function. destruct (Fuse.fused_blocks _ _); [|discriminate].
  destruct (signature _ _); [|discriminate].
  destruct (return_protocol _); [|discriminate].
  destruct (frame_of _ _ _ _) as [[[fr payload] count]|] eqn:Frame; [|discriminate].
  destruct (all_some _ _); [|discriminate].
  destruct (public_object _); [|discriminate]. intros Lower Key. injection Lower as <-.
  assert (Member : In k (fr_plain fr)).
  { unfold frame_of in Frame.
    destruct (temp_storage _ _ _ _) as [[[keys lowers] aliases]|] in Frame;
      [|discriminate].
    injection Frame as <- _ _. cbn [fr_plain].
    apply in_or_app. right. apply in_or_app. right.
    destruct Key as [<-|[<-|[]]]; auto using in_eq, in_cons. }
  unfold entry_plan, share_param_lowers. destruct (shared_flights _); exact Member.
Qed.

Lemma selected_call_slots sy f pl rc k :
  lower_function sy f = Some pl -> context_selection sy f pl rc ->
  In k [KThread; KAux] -> exists off, slot (rc_cx rc) k = Some off.
Proof.
  intros Lower Context Key.
  pose proof (lowered_call_slots _ _ _ _ Lower Key) as Plain.
  unfold context_selection in Context.
  destruct (number_func_blocks _ _) as [[[tm cm] ns] count].
  destruct Context as [rm [_ Choice]]. rewrite Choice. cbn [rc_cx].
  set (fr := pl_frame (entry_plan f pl)) in *.
  set (reg := build_name_reg_map (rev' ns) O rm nm_empty).
  assert (Kept : In k (rplain_keys reg fr)).
  { apply filter_In. split; [exact Plain|]. destruct Key as [<-|[<-|[]]]; reflexivity. }
  assert (Nonlocal : forall n size, k <> KLocal n size).
  { intros. destruct Key as [<-|[<-|[]]]; discriminate. }
  pose proof (Amd64AllocatedSpill.plain_present _ nm_empty nm_empty 0 k Nonlocal
    (or_intror Kept)) as Here.
  unfold build_rctx. fold fr reg.
  destruct (fold_left plain_slot _ _) as [[slots locals] used].
  destruct (place_callee_saves _ _ _) as [saves plain].
  set (base := plain + sixteen + eight * Zlength (fr_roots fr)).
  pose proof (Amd64AllocatedSpill.roots_preserve (fr_roots fr) base slots 0 k Here) as Root.
  destruct (fold_left (lower_slot base) _ _) as [roots idx].
  apply Amd64AllocatedSpill.aliases_present. now left.
Qed.

(** ## Execution at the selected site

    The interpreter's current block identifies the two instructions.
    A half check also gets its missing bound from the interpreter
    run. We need the expected and replacement values only when the
    check succeeds and reaches the helper. *)

Definition exchange_runtime_ready rt cx u mem a base symbols origin thread x y :=
  let old := loaded_ptr mem a in
  call_origin rt cx origin /\ cas_space cx u /\
  (a + 8 <= get_reg S64 RSP u - 16 \/ get_reg S64 RSP u <= a) /\
  stable_shadow cx (without_arguments u) mem base a (ptr_addr old) (native_lower symbols (ptr_cap old)) /\
  cas_contract rt cx u a base origin thread old x y symbols.

Theorem reached_pointer_cas md globals main args initial m fuel s0 cfg s l rest j
    p q earlier side n rights al d expect new sy pl code :
  let ge := mkGenv md globals InterpRuntime.free in
  let fr := c_frame cfg in
  let e := fr_env fr in
  let test := aligned_test p q earlier side n rights al in
  let raw := Let d P (RawCas CasP 0) [Tmp q; expect; new] in
  let ac := ACas d P CasP 0 (AtValue (Tmp p)) expect new in
  checked_module md -> In (IFunc main) md -> call_frame main args = Some initial ->
  InterpRuntime.ready s0 m -> mreachable ge (mkConfig initial [] m fuel,s0) (cfg,s) ->
  fr_doomed fr = None -> fr_at fr = Exec l (test :: raw :: rest) j ->
  lower_function sy (fr_fn fr) = Some pl -> function_code_allocated sy (fr_fn fr) pl = Some code ->
  at_reached_access sy cfg pl code l side n rights al ac (fun rc lines =>
    let cx := rc_cx rc in
    let mem := c_mem cfg in
    exists loc root addr lower expected_home new_home off,
      slot cx KThread = Some off /\
      pointer_destination rc d loc root /\ pointer_destination rc p addr lower /\
      cas_home rc q expect expected_home /\ cas_home rc q new new_home /\
      forall rt hs u a base c symbols origin x y,
        let thread := read_at S64 (bytes u) (slot_address off u) in
        lookup p e = Some (WPtr (mkPtr a c)) ->
        frame_encodable cx -> frame_placed cx u -> reads_pointer u addr lower a base ->
        heap_operand cx u mem a n base c None ->
        (access_res mem a c n rights al = Some ok ->
          cas_operand_value e u symbols expect expected_home x /\
          cas_operand_value e u symbols new new_home y /\
          exchange_runtime_ready rt cx u mem a base symbols origin thread x y) ->
        let old := loaded_ptr mem a in
        let out := put d (WPtr old) (put q (WPtr (mkPtr a c)) e) in
        agree (access_res mem a c n rights al) (two_steps ge cfg)
          (run_flow rt hs lines u) u (failure_label_aligned cx n rights al)
          (at_code cfg l rest j out (cas_memory mem a x y))
          (cas_post rt rc u d loc root mem a base origin thread old x y symbols)).
Proof.
  intros ge fr e test raw ac Md Main Call Ready Run Clear At Lower Emit.
  assert (Select : Fuse.proven_access Fuse.Heap raw q (AtValue (Tmp p)) = Some ac).
  { cbn [raw Fuse.proven_access]. unfold name_eqb. rewrite term_eqb_refl. reflexivity. }
  destruct (reached_position md globals main args initial m fuel s0 cfg s l _ j
    Md Main Call Ready Run At) as [Fn [b [k [Block [_ [Here _]]]]]].
  assert (Guard : In test (b_insts b)).
  { rewrite <- (firstn_skipn k (b_insts b)). apply in_or_app. right.
    rewrite Here. now left. }
  assert (Member : In raw (b_insts b)).
  { rewrite <- (firstn_skipn k (b_insts b)). apply in_or_app. right.
    rewrite Here. right. now left. }
  pose proof (validated_inst _ _ _ _ (proj1 Md) Fn Block Guard) as Test.
  pose proof (validated_inst _ _ _ _ (proj1 Md) Fn Block Member) as Raw.
  destruct (exchange_uses _ _ _ _ _ _ _ _ _ _ _ _ Test Raw) as [PUse [QUse [XUse YUse]]].
  refine (reached_separate md globals main args initial m fuel s0 cfg s l rest j
    p q earlier side n rights al raw ac (Validate.XCas CasP) Write sy pl code _
    Md Main Call Ready Run Clear At eq_refl Select eq_refl eq_refl
    (separate_pointer_cas _ _ _ _ _ _) Lower Emit _).
  intros rc i Context Origin Slots N Cover Inputs cx mem.
  destruct (selected_let_destination md sy (fr_fn fr) pl rc b d _ _
    (proj1 Md) Fn Lower Context Block Member) as [loc [root Dest]].
  destruct (chosen_input _ _ _ _ _ _ (proj1 Md) Fn Lower Context PUse) as [addr [lower Home]].
  destruct (selected_cas_home _ _ _ _ _ _ _ (proj1 Md) Fn Lower Context QUse XUse) as [xloc X].
  destruct (selected_cas_home _ _ _ _ _ _ _ (proj1 Md) Fn Lower Context QUse YUse) as [yloc Y].
  destruct (selected_call_slots _ _ _ _ KThread Lower Context (or_introl eq_refl))
    as [off Thread].
  exists loc, root, addr, lower, xloc, yloc, off. split; [exact Thread|].
  split; [exact Dest|]. split; [exact Home|]. split; [exact X|]. split; [exact Y|].
  intros rt hs u a base c symbols origin x y thread Ptr E F Actual Obj Good.
  destruct (Inputs u a base c Ptr Obj) as [Env Operand].
  refine (Amd64ReachedInteger.current_pair ge cfg l rest j p q earlier side n rights al raw ac
    rt hs rc i u _ _ _ _ _ Clear At N Select eq_refl _).
  refine (allocated_pointer_cas_pair ge cfg l rest j e mem p q earlier side d expect new
    rt hs rc i u a base c symbols origin thread loc root x y n rights al
    N Cover Env Slots E F (read_input _ _ _ _ _ _ _ Home Actual) Operand _).
  intro Pass. destruct (Good Pass) as [ReadX [ReadY [Link Runtime]]].
  destruct (read_cas_operand ge e q (WPtr (mkPtr a c)) rc u symbols expect xloc x X ReadX)
    as [Vx Sx].
  destruct (read_cas_operand ge e q (WPtr (mkPtr a c)) rc u symbols new yloc y Y ReadY)
    as [Vy Sy].
  split; [exact Vx|]. split; [exact Vy|]. split; [exact Sx|]. split; [exact Sy|].
  split; [exact Dest|]. split; [exact Origin|]. split; [exact Link|].
  split; [exists off; now split|exact Runtime].
Qed.
