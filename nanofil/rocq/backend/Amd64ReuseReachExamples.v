(** The first block checks two words and loads the first.
    The second block loads a pointer from the second word
    using the earlier [[proof]]. We follow the [[interpreter]]
    from the initial call and compare its pointer with the
    result of the allocated code, including a boxed [[lower]]
    bound in the [[aux]] array. *)

From Stdlib Require Import String ZArith List Bool Lia Relations.Relation_Operators.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics Walk Runtime Chain.
From Nanofil Require Validate.
From Backend Require Import Asm Plan PlanTerm Layout Abi EmitInst Emit Regs
  Amd64Word Amd64Memory Amd64Machine Amd64Frame Amd64Access Amd64Flow
  Amd64Checks Amd64IR Amd64Pair Amd64AllocatedPair Amd64AllocatedLoad
  Amd64Shadow Amd64AllocatedHome Amd64AllocatedPointerLoad Amd64AllocatedReused
  Amd64AllocatedExamples Amd64ReusedExamples Amd64ReusedPlan Amd64ReuseReach.
Import ListNotations.
Import InterpHull.P.I.RM.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The path to the second block

    The interpreter starts with a pointer to a sixteen-byte
    object. A pointer in the second word addresses byte eight
    of another object. We use both units of fuel to enter the
    two blocks. *)

Definition successor_module := [IFunc successor_load].
Definition successor_ge := mkGenv successor_module [] InterpRuntime.free.
Definition successor_read :=
  Let (TAtom "d") P (RawLoadPointer 8 load_effects) [Tmp (TAtom "q")].
Definition next_block :=
  mkBlock (TAtom "next") [] [successor_read] (JRet (Tmp (TAtom "d"))).
Definition successor_ptr := mkPtr 8192 (Obj (global_id 8192)).
Definition successor_arg := WPtr successor_ptr.
Definition successor_result := WPtr (mkPtr 28680 (Obj (global_id 28672))).
Definition successor_data (a : Z) :=
  if a =? 8200 then 8 else if a =? 8201 then 112 else 0.
Definition successor_memory :=
  mkMem successor_data [mkRegion (global_id 8192) 8208 Heap Live; mkRegion (global_id 28672) 28688 Heap Live]
    (fun a => if a =? 8200 then Obj (global_id 28672) else CNone).
Definition successor_input := [(TAtom "p",successor_arg)].
Definition successor_env :=
  put (TAtom "v") (WInt 0) (put (TAtom "q") successor_arg successor_input).
Definition successor_initial :=
  Semantics.mkFrame successor_load successor_input [] None (Enter (TAtom "entry") None).
Definition successor_start := mkConfig successor_initial [] successor_memory 2.
Definition next_frame ins e :=
  Semantics.mkFrame successor_load e [] None (Exec (TAtom "next") ins (b_jump next_block)).
Definition pending_read := next_frame [successor_read] successor_env.
Definition successor_stop :=
  mkConfig (next_frame [] (put (TAtom "d") successor_result successor_env))
    [] successor_memory 0.

Local Lemma ready_memory : InterpRuntime.ready 32768 successor_memory.
Proof.
  split; [unfold InterpRuntime.address_end; lia|]. split.
  - intros base r Region. cbn [successor_memory m_regions object_region r_id] in Region.
    destruct (oid_eqb (global_id 8192) base) eqn:B;
      [|destruct (oid_eqb (global_id 28672) base) eqn:C; [|discriminate]].
    + apply oid_eqb_eq in B. subst base. injection Region as <-. cbn [r_end r_life addr global_id]. split; [lia|].
      split; [lia|discriminate].
    + apply oid_eqb_eq in C. subst base. injection Region as <-. cbn [r_end r_life addr global_id]. split; [lia|].
      split; [lia|discriminate].
  - intros a Above. cbn [m_bytes m_aux successor_memory]. unfold successor_data.
    destruct (a =? 8200) eqn:B; [apply Z.eqb_eq in B; lia|].
    destruct (a =? 8201) eqn:C; [apply Z.eqb_eq in C; lia|]. now split.
Qed.

Local Fixpoint following n c :=
  match n with
  | O => Some c
  | S k => match step successor_ge c with Next c' => following k c' | _ => None end
  end.

Local Lemma following_steps n c c' :
  following n c = Some c' -> mreachable successor_ge (c,32768) (c',32768).
Proof.
  induction n as [|n IH] in c |- *.
  - intro Done. injection Done as <-. apply rt_refl.
  - cbn [following]. destruct (step successor_ge c) as [next| | |] eqn:Step;
      try discriminate.
    intro Done. eapply rt_trans; [|exact (IH next Done)].
    apply rt_step, mstep_next. exact Step.
Qed.

Lemma second_block_site :
  let c := mkConfig pending_read [] successor_memory 0 in
  mreachable successor_ge (successor_start,32768) (c,32768) /\
  objects_fit (m_regions successor_memory) /\
  reuse_site successor_ge successor_module pending_read successor_memory
    next_block successor_read (TAtom "q") (TAtom "p").
Proof.
  intro c.
  assert (Path : mreachable successor_ge (successor_start,32768) (c,32768)).
  { apply (following_steps 5). vm_compute. reflexivity. }
  split; [exact Path|].
  refine (reached_reuse_site successor_module [] successor_load [successor_arg]
    successor_initial successor_memory 2 32768 c 32768 next_block 0 successor_read []
    (TAtom "q") Validate.XPtr 8 Read (TAtom "p") _ _ _ ready_memory Path
    eq_refl eq_refl _ eq_refl eq_refl _).
  - split; vm_compute; reflexivity.
  - now left.
  - reflexivity.
  - right. now left.
  - vm_compute. reflexivity.
Qed.

(** ## The allocated instructions

    Register R10 holds the input address. The input dies at
    the second load, so R10 can receive the result. The input
    and result still have distinct [[root]] slots in the frame. *)

Definition successor_context :=
  let slots := nm_of_list [(key_term (KLower (KTmp (TAtom "p"))),32);
                            (key_term (KLower (KTmp (TAtom "d"))),24)] in
  let cx := mkCtx "successor_load" slots nm_empty 48 48 nm_empty in
  let homes := nm_of_list [(TAtom "p",HR10); (TAtom "v",HR11); (TAtom "d",HR10)] in
  mkRCtx cx homes nm_empty [] false (module_symbols successor_module).

Definition successor_first := EPlain 0 (PInst (FFused (Check 0 16 Read 8)
  (ALoad (TAtom "v") L LdL 0 (AtValue (Tmp (TAtom "p")))))).
Definition successor_access :=
  ALoadPointer (TAtom "d") 8 load_effects (AtValue (Tmp (TAtom "p"))).
Definition successor_second := EPlain 0 (PInst (FReused successor_access)).

Definition first_segment :=
  reinst_lines successor_context (TAtom "entry") successor_first ++
    [label (block_label (rc_cx successor_context) (TAtom "next"))].
Definition second_segment := reinst_lines successor_context (TAtom "next") successor_second.

Example allocated_successor :
  block_choices successor_load = [[successor_first];[successor_second]] /\
  exists pre post, allocated_function successor_load =
    Some (pre ++ first_segment ++ second_segment ++ post).
Proof.
  split; [vm_compute; reflexivity|].
  set (code := match allocated_function successor_load with Some ls => ls | _ => [] end).
  exists (firstn 14 code),
    (skipn (14 + List.length (first_segment ++ second_segment)) code).
  vm_compute. reflexivity.
Qed.

Local Lemma second_source :
  reused_source pending_read successor_memory successor_read (TAtom "q") (TAtom "p")
    successor_ptr successor_access.
Proof.
  assert (Plan : exists pl, lower_function (module_symbols [IFunc successor_load])
    (fr_fn pending_read) = Some pl) by (vm_compute; eexists; reflexivity).
  destruct Plan as [pl Lower].
  destruct (selected_reuse (module_symbols [IFunc successor_load]) pl successor_ge successor_module
    pending_read successor_memory next_block successor_read (TAtom "q") (TAtom "p")
    Validate.XPtr 8 Read Lower (proj2 (proj2 second_block_site)) eq_refl)
    as [eb [i [pp [ac [_ [_ [_ Source]]]]]]].
  pose proof (proj1 Source) as P.
  pose proof (proj1 (proj2 (proj2 (proj2 Source)))) as Access.
  change (Some (WPtr successor_ptr) = Some (WPtr pp)) in P.
  change (Some successor_access = Some ac) in Access.
  injection P as <-. injection Access as <-.
  exact Source.
Qed.

(** The object header points to an array at 12288. Its second
    entry contains 16385, so the load must follow the tag to
    the box at 16384 and read its second word. *)
Definition successor_bytes (a : Z) :=
  if (8192 <=? a) && (a <? 8208) then successor_data a else
  if (a =? 4065) || (a =? 8177) then 32 else if a =? 8176 then 16 else
  if a =? 8185 then 48 else if a =? 12296 then 1 else if a =? 12297 then 64 else
  if a =? 16393 then 112 else 0.

Definition successor_map (a : Z) :=
  ((4048 <=? a) && (a <? 4096)) || ((8176 <=? a) && (a <? 8208)) ||
  ((12288 <=? a) && (a <? 12304)) || ((16384 <=? a) && (a <? 16400)).

Definition successor_state :=
  mkMachine (fun r => match r with RBP => 4096 | R10 => 8192 | _ => 0 end)
    (fun _ => false) successor_bytes successor_map.

Local Lemma successor_layout : slots_laid_out (rc_cx successor_context).
Proof.
  intros key off. unfold slot, successor_context. cbn [rc_cx cx_slots nm_of_list fold_left fst snd].
  rewrite !nm_find_add, nm_find_empty. repeat destruct (name_eqb _ _); try discriminate.
  all: intro Eq; injection Eq as <-; cbn [cx_size]; split; [lia|reflexivity].
Qed.

(** The check and the later load read the same object. The first
    load leaves memory intact, so the frame, payload and pointer
    home satisfy the same conditions at the two loads. *)
Local Lemma successor_inputs s :
  bytes s = successor_bytes -> mapped s = successor_map ->
  regs s RBP = 4096 -> regs s R10 = 8192 ->
  let cx := rc_cx successor_context in
  payload cx s successor_memory 8192 (mkRegion (global_id 8192) 8208 Heap Live) /\
  frame_encodable cx /\ frame_placed cx s /\
  allocated_pointer successor_context s (TAtom "p") 8192 8192.
Proof.
  intros Bytes Map Frame Address cx. unfold cx. split.
  - split; [right; lia|]. intros x Range. cbn [r_end] in Range. split.
    + rewrite Map. unfold successor_map. apply orb_true_iff. left. apply orb_true_iff. left.
      apply orb_true_iff. right. rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. lia.
    + rewrite Bytes. split.
      * unfold successor_bytes. rewrite (proj2 (Z.leb_le 8192 x) (proj1 Range)).
        rewrite (proj2 (Z.ltb_lt x 8208) (proj2 Range)). reflexivity.
      * cbn [m_bytes successor_memory]. unfold successor_data.
        destruct (x =? 8200), (x =? 8201); lia.
  - split; [change (48 <= 2147483648); lia|]. split.
    + unfold frame_placed. rewrite Frame. split; [change (48 <= 4096 < 2 ^ 64); lia|].
      intros a Range. change (4096 - 48 <= a < 4096) in Range.
      rewrite Map. unfold successor_map. repeat (apply orb_true_iff; left).
      rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. lia.
    + split.
      * exists (PmReg HR10). split; [reflexivity|]. cbn [read_home home_register].
        unfold get_reg. now rewrite Address.
      * exists 32. split; [reflexivity|]. unfold slot_address. now rewrite Frame, Bytes.
Qed.

Local Lemma first_segment_runs hs :
  exists s, run_flow no_helpers hs first_segment successor_state = Some (None,s,[]) /\
    bytes s = successor_bytes /\ mapped s = successor_map /\
    regs s RBP = 4096 /\ regs s R10 = 8192.
Proof.
  destruct (successor_inputs successor_state eq_refl eq_refl eq_refl eq_refl)
    as [Data [Enc [Frame Addr]]].
  unshelve refine (let Pair := allocated_load_pair successor_ge successor_start (TAtom "entry")
    [] (JGoto (To (TAtom "next"))) successor_input successor_memory (TAtom "p") (TAtom "q")
    (TAtom "q") None (TAtom "v") no_helpers hs successor_context 0 successor_state
    8192 8192 (Obj (global_id 8192)) (fun _ => False) (PmReg HR11) LdL L S64 16 Read 8
    eq_refl _ _ eq_refl (conj eq_refl I) successor_layout Enc Frame Addr _ _ in _).
  - unfold supported_check. lia.
  - cbn. lia.
  - apply (ObjectOperand _ _ _ _ _ (global_id 8192) (mkRegion (global_id 8192) 8208 Heap Live) false).
    + constructor; try reflexivity; try discriminate; cbn [addr global_id]; lia.
    + reflexivity.
    + exact Data.
    + exact I.
  - intros _. split; [intros n v H; contradiction|reflexivity].
  - specialize (Pair nm_empty Fuse.proofs_empty).
    destruct Pair as [_ [s [trace [Run [-> [Home [Map _]]]]]]].
    destruct Home as [_ _ Bytes Base Keep].
    exists s. split.
    + unfold first_segment. rewrite run_flow_app.
      change (run_flow no_helpers hs (reinst_lines successor_context (TAtom "entry")
        successor_first) successor_state = Some (None,s,[])) in Run.
      rewrite Run. reflexivity.
    + split; [exact Bytes|]. split; [exact Map|]. split; [exact Base|].
      exact (Keep HR10 ltac:(discriminate)).
Qed.

Local Lemma second_segment_runs hs s :
  bytes s = successor_bytes -> mapped s = successor_map ->
  regs s RBP = 4096 -> regs s R10 = 8192 ->
  inst_step successor_ge pending_read successor_memory successor_read =
    Some (IContinue (put (TAtom "d") successor_result successor_env) [] successor_memory) /\
  exists u, run_flow no_helpers hs second_segment s = Some (None,u,[]) /\
    allocated_pointer successor_context u (TAtom "d") 28680 28672.
Proof.
  intros Bytes Map Frame Address.
  destruct (successor_inputs s Bytes Map Frame Address) as [Data [Enc [Placed Addr]]].
  destruct second_source as [_ [Q [Evidence [_ [pr [rest Step]]]]]].
  unshelve refine (let Result := allocated_reused_pointer_load_correct no_helpers hs
    successor_context (TAtom "next") 0 _ pr rest successor_ge pending_read s successor_memory
    (TAtom "p") successor_ptr (global_id 8192) (TAtom "q") (TAtom "d") 8 (PmReg HR10) 24 (fun _ => 0)
    Step Q Evidence (proj1 (proj2 second_block_site)) _ successor_layout Enc Placed _ Addr _ _ in _).
  - exists false, (mkRegion (global_id 8192) 8208 Heap Live). split; [reflexivity|]. split; [reflexivity|].
    exact Data.
  - repeat split; discriminate.
  - cbn [addr global_id]; lia.
  - eapply shadow_kept with (s := successor_state); [exact Bytes|exact Map|].
    vm_compute. repeat split; try reflexivity; discriminate.
  - destruct Result as [IR [u [Run Out]]]. split; [exact IR|].
    exists u. split; [exact Run|]. exact (saved_pointer _ _ _ _ _ _ _ _ Out).
Qed.

(** We compare the same two blocks from the first instruction
    through the second load. The IR binds the returned pointer.
    The native load puts its address in R10 and its lower bound
    in the destination root. *)
Example successor_pointer_result hs :
  let body := first_segment ++ second_segment in
  (exists pre post, allocated_function successor_load = Some (pre ++ body ++ post)) /\
  mreachable successor_ge (successor_start,32768) (successor_stop,32768) /\
  exists u, run_flow no_helpers hs body successor_state = Some (None,u,[]) /\
    allocated_pointer successor_context u (TAtom "d") 28680 28672.
Proof.
  intro body. split.
  - destruct (proj2 allocated_successor) as [xs [ys Code]].
    exists xs, ys. unfold body. now rewrite <- app_assoc.
  - destruct (first_segment_runs hs) as [s [First [Bytes [Map [Frame Address]]]]].
    destruct (second_segment_runs (advance hs first_segment) s Bytes Map Frame Address)
      as [IR [u [Second Result]]].
    split.
    + eapply rt_trans; [exact (proj1 second_block_site)|]. apply rt_step, mstep_next.
      cbn [step c_frame c_mem fr_at fr_doomed pending_read next_frame].
      rewrite IR. reflexivity.
    + exists u. split; [|exact Result]. exact (flow_continue _ _ _ _ _ _ _ _ _ _ First Second).
Qed.
