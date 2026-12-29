(** The first load in [read_back] adds eight to its argument.
    We pass the address of the last word. The machine starts
    with the argument in its allocated register and the lower
    bound in its root slot. We prove that it computes the address
    just past the object and jumps over the load. *)

From Stdlib Require Import String ZArith List Bool Lia Relations.Relation_Operators.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Walk Runtime Chain.
From Nanofil Require Validate.
From Backend Require Import Text Asm Plan Layout Abi EmitInst Emit Regs Amd64Word
  Amd64Machine Amd64Frame Amd64Checks Amd64Access Amd64Flow Amd64IR Amd64AllocatedHome
  Amd64AllocatedExamples Amd64Survives Amd64SelectedAccess Amd64Guarded Amd64Gimso
  Amd64HalfReachExamples Amd64FlightGuard.
Import HalfIR ListNotations.
Import InterpHull.P.I.RM.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Local Definition last_input := [(TAtom "p",half_pointer 8200)].
Local Definition last_initial :=
  Semantics.mkFrame read_back last_input [] None (Enter (TAtom "entry") None).
Local Definition last_start := mkConfig last_initial [] half_memory 1.
Local Definition next_load := Let (TAtom "v") L (RawLoad LdL 0) [Tmp (TAtom "q")].
Local Definition next_pending :=
  let check := aligned_test (TAtom "x") (TAtom "q") (TAtom "x") None 8 Read 8 in
  at_code (mkConfig last_initial [] half_memory 0) (TAtom "entry")
    (check :: next_load :: half_rest) (JRet (Tmp (TAtom "y")))
    (put (TAtom "x") (half_pointer 8208) last_input) half_memory.

Local Lemma next_reached :
  mreachable half_ge (last_start,16384) (next_pending,16384).
Proof.
  eapply rt_trans; [eapply rt_step, mstep_next; reflexivity|].
  apply rt_step, mstep_next. vm_compute. reflexivity.
Qed.

(** The two checks in this block have different shapes.
    The second uses a half check, so only the fused instruction
    can implement the first one. *)
Local Opaque lower_function function_code_allocated.

Local Lemma next_selected pl eb ei body ac :
  lower_function half_symbols read_back = Some pl -> In eb (allocated_blocks pl) ->
  In ei (eb_insts eb) -> access_choice (plan_reads pl) body (Check 0 8 Read 8) ac ei ->
  ei = next_choice.
Proof.
  intros Lower Block Member Choice.
  pose proof (proj1 (proj2 read_back_compiled)) as Blocks.
  unfold block_choices in Blocks. fold half_module half_symbols in Blocks. rewrite Lower in Blocks.
  pose proof (in_map eb_insts _ _ Block) as Selected.
  unfold allocated_blocks in Selected. rewrite Blocks in Selected.
  destruct Selected as [Eq|[]]. rewrite <- Eq in Member.
  destruct Member as [<-|[<-|[]]]; [reflexivity|].
  inversion Choice.
Qed.

Local Definition last_machine := set_reg S64 R10 8200 (half_state true).

Local Lemma next_inputs rc :
  back_layout rc -> let cx := rc_cx rc in
  frame_encodable cx /\ frame_placed cx last_machine /\
  setup_inputs rc last_machine (TAtom "x") next_choice 8208 8192 /\
  guard_input (set_reg S64 RCX 8192 last_machine) half_memory 8192 (Obj (global_id 8192)).
Proof.
  intros [Size [P [Root _]]] cx. unfold cx.
  split; [unfold frame_encodable; lia|]. split.
  - unfold frame_placed. rewrite Size. split; [change (64 <= 4096 < 2 ^ 64); lia|].
    intros x Range. change (4096 - 64 <= x < 4096) in Range.
    change (half_map x = true). unfold half_map. apply orb_true_iff. left.
    rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. lia.
  - split.
    + exists (Const 8), 1, 8, 8200. split; [reflexivity|]. split; [|now split].
      split; [exists (PmReg HR10)|exists 40]; now split.
    + apply (GuardObject _ _ (global_id 8192) (mkRegion (global_id 8192) 8208 Heap Live) false); [|reflexivity].
      constructor; try reflexivity; try discriminate; cbn [addr global_id]; lia.
Qed.

(** We recover the load from the emitted function. Its first
    instruction would read the address in the accumulator.
    The branch leaves that address and its lower bound in
    registers for the failure block. *)
Example skips_next_word rt hs :
  step half_ge next_pending = Done (Trap OutOfBounds) /\
  exists pre prefix raw post dst tail t,
    allocated_function read_back = Some (pre ++ (prefix ++ raw) ++ post) /\
    raw = ins "mov" "q" [mem 0 "rax"; reg dst] :: tail /\
    run_flow rt hs (prefix ++ raw) last_machine = Some (Some half_failure,t,[]) /\
    get_reg S64 RAX t = 8208 /\ get_reg S64 RCX t = 8192 /\
    bytes t = half_bytes /\ scratch_only last_machine t.
Proof.
  destruct (proj2 (proj2 read_back_compiled)) as [start [finish Emit]].
  pose proof Emit as Compiled.
  unfold allocated_function in Emit. cbv zeta in Emit. fold half_module half_symbols in Emit.
  destruct (lower_function half_symbols read_back) as [pl|] eqn:Lower; [|discriminate Emit].
  pose proof (reached_setup half_module [] read_back [half_pointer 8200] last_initial
    half_memory 1 16384 next_pending 16384 (TAtom "entry") half_rest (JRet (Tmp (TAtom "y")))
    (TAtom "x") (TAtom "q") (TAtom "x") None 8 Read 8 next_load (Validate.XLoad LdL) Read
    half_symbols pl (start ++ next_lines ++ back_lines ++ finish)
    (proj1 read_back_compiled) (or_introl eq_refl) eq_refl
    half_memory_ready next_reached eq_refl eq_refl eq_refl Lower Emit) as Site.
  destruct Site as (ac & Select & b & _ & _ & pb & ei & rc & pre & post & _ & _ & Block &
    Member & Choice & Context & _ & Code & setup & i & Lines & Run).
  change (Some (ALoad (TAtom "v") L LdL 0 (AtValue (Tmp (TAtom "x")))) = Some ac) in Select.
  injection Select as <-.
  rewrite (next_selected _ _ _ _ _ Lower Block Member Choice) in Run.
  pose proof (read_back_layout pl rc Lower Context) as Layout.
  destruct (next_inputs _ Layout) as [E [F [Home Input]]].
  destruct Layout as [_ [_ [_ [_ [Fail _]]]]].
  destruct (Run rt hs last_machine 8208 8192 (Obj (global_id 8192)) eq_refl E F Home Input)
    as [[t [Keep [Bytes [A [B [_ [_ Skip]]]]]]] Trap].
  split; [exact Trap|].
  rewrite Lines in Code. rewrite Code in Compiled. rewrite Fail in Skip.
  assert (Move : exists dst tail, rraw_load rc LdL L (TAtom "v") =
      ins "mov" "q" [mem 0 "rax"; reg dst] :: tail).
  { cbn [rraw_load EmitOps.load_op]. destruct (nm_find (TAtom "v") (rc_reg rc));
      do 2 eexists; reflexivity. }
  destruct Move as [dst [tail First]].
  exists pre. do 2 eexists. exists post, dst, tail, t.
  exact (conj Compiled (conj First (conj Skip (conj A (conj B (conj Bytes Keep)))))).
Qed.
