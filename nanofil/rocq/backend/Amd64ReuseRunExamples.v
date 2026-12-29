(** These checked functions reuse a [[proof]] in the same block
    or across a jump. We compute the operand that the [[validator]]
    tracked at each access. For the scheduled check we also run
    the IR and the allocated code through the final byte store. *)

From Stdlib Require Import String ZArith List Bool Lia Relations.Relation_Operators.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics Walk.
From Nanofil Require Runtime Validate.
From Backend Require Import Asm Plan PlanTerm Layout Abi EmitInst Emit Regs
  Amd64Word Amd64Memory Amd64Machine Amd64Access Amd64Flow Amd64Frame
  Amd64AllocatedHome Amd64AllocatedExamples Amd64ReusedExamples Amd64AheadExamples
  Amd64ReusedPlan Amd64ReusePosition Amd64ReuseRun Amd64AllocatedReused.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** The load directly after the scheduled check belongs to
    that check. The following store reuses the proof. *)
Definition scheduled_block :=
  mkBlock (TAtom "entry") [] [ahead_check; ahead_load; last_store] ahead_return.

Example scheduled_positions :
  position_facts [IFunc ahead_store] ahead_store scheduled_block 1 =
    Some ([],Some ahead_check) /\
  reuse_operand [IFunc ahead_store] ahead_store scheduled_block 1 (TAtom "q") = None /\
  reuse_operand [IFunc ahead_store] ahead_store scheduled_block 2 (TAtom "q") =
    Some (Tmp (TAtom "p")).
Proof. vm_compute. auto. Qed.

(** The load with a negative offset uses the second pointer
    even though its proof also relies on the earlier check.
    The load in a successor finds the pointer at block entry. *)
Definition operand_at f block_index k q :=
  match nth_error (fn_blocks f) block_index with
  | Some b => reuse_operand [IFunc f] f b k (TAtom q)
  | None => None
  end.

Example reused_positions :
  operand_at hull_load 0 5 "r" = Some (Tmp (TAtom "v")) /\
  operand_at successor_load 1 0 "q" = Some (Tmp (TAtom "p")).
Proof. vm_compute. auto. Qed.

(** ## A scheduled check that succeeds

    The pointer here starts at 8192, the base of a sixteen-byte
    object. The first load reads zero and the store changes the
    final byte at 8207. The pointer remains in register R10. *)

Definition first_word := mkPtr 8192 (Obj (global_id 8192)).
Definition first_env := [(TAtom "p",WPtr first_word)].
Definition store_env :=
  put (TAtom "v") (WInt 0) (put (TAtom "q") (WPtr first_word) first_env).
Definition store_frame := block_frame ahead_store scheduled_block [] [last_store] store_env.
Definition first_state := set_reg S64 R10 8192 ahead_state.

Local Lemma memory_fits : Runtime.objects_fit (m_regions ahead_memory).
Proof.
  intros base r Region. cbn [ahead_memory m_regions object_region r_id] in Region.
  destruct (oid_eqb (global_id 8192) base) eqn:B; [|discriminate]. apply oid_eqb_eq in B. subst base.
  injection Region as <-. cbn [r_end addr global_id]. lia.
Qed.

Lemma store_site ge :
  reuse_site ge [IFunc ahead_store] store_frame ahead_memory scheduled_block
    last_store (TAtom "q") (TAtom "p").
Proof.
  refine (entry_reuse_site ge [IFunc ahead_store] ahead_store scheduled_block [] [] 2
    first_env ahead_memory store_env ahead_memory last_store [] (TAtom "q")
    (Validate.XWidth Wb) 15 Write (TAtom "p") _ _ _ memory_fits _ _ _ _ _).
  - split; [exact (proj1 allocated_ahead_code)|reflexivity].
  - now left.
  - reflexivity.
  - discriminate.
  - reflexivity.
  - reflexivity.
  - exact (proj2 (proj2 scheduled_positions)).
  - reflexivity.
Qed.

Local Lemma first_load_runs hs :
  exists s, run_flow no_helpers hs (ahead_lines ahead_first) first_state = Some (None,s,[]) /\
    bytes s = ahead_bytes /\ mapped s = mapped ahead_state /\
    regs s RBP = 4096 /\ regs s R10 = 8192 /\ regs s R11 = 0.
Proof. vm_compute. eexists. repeat split; reflexivity. Qed.

Local Lemma store_source ge :
  reuse_site ge [IFunc ahead_store] store_frame ahead_memory scheduled_block
    last_store (TAtom "q") (TAtom "p") ->
  reused_source store_frame ahead_memory last_store (TAtom "q") (TAtom "p")
    first_word (AStore Wb 15 (Const 255) (AtValue (Tmp (TAtom "p")))).
Proof.
  intro Site. destruct (proj2 (proj2 (proj2 allocated_ahead_code))) as [xs [ys Code]].
  unfold allocated_function in Code.
  destruct (lower_function _ _) as [pl|] eqn:Lower; [|discriminate].
  destruct (selected_reuse (module_symbols [IFunc ahead_store]) pl ge [IFunc ahead_store]
    store_frame ahead_memory scheduled_block last_store (TAtom "q") (TAtom "p")
    (Validate.XWidth Wb) 15 Write
    Lower Site eq_refl) as [eb [i [pp [ac [_ [_ [_ Source]]]]]]].
  destruct Source as [P [Q [Evidence [Access Step]]]].
  change (Some (WPtr first_word) = Some (WPtr pp)) in P.
  change (Some (AStore Wb 15 (Const 255) (AtValue (Tmp (TAtom "p")))) = Some ac) in Access.
  injection P as <-. injection Access as <-.
  split; [reflexivity|]. split; [exact Q|]. split; [exact Evidence|]. now split.
Qed.

Definition stored_memory := store_bytes ahead_memory 8207 1 255.

Local Lemma last_store_runs ge hs s :
  bytes s = ahead_bytes -> mapped s = mapped ahead_state ->
  regs s RBP = 4096 -> regs s R10 = 8192 ->
  inst_step ge store_frame ahead_memory last_store =
    Some (IContinue store_env [] stored_memory) /\
  exists u, run_flow no_helpers hs (ahead_lines ahead_second) s = Some (None,u,[]) /\
    regs u R11 = regs s R11 /\ forall x, bytes u x = m_bytes stored_memory x.
Proof.
  intros Bytes Map Frame Address.
  destruct (store_source ge (store_site ge)) as [_ [Q [Evidence [_ [pr [rest Step]]]]]].
  unshelve refine (let Result := allocated_reused_store_correct no_helpers hs ahead_context (TAtom "entry") 1
    _ pr rest ge store_frame (fun _ => False) s ahead_memory (TAtom "p") first_word (global_id 8192)
    (TAtom "q") Wb 15 (Const 255) 255 W S8 Step eq_refl eq_refl Q Evidence memory_fits
    _ _ _ _ _ I eq_refl _ in _).
  - exists false, (mkRegion (global_id 8192) 8208 Heap Live). split; [reflexivity|]. split; [reflexivity|].
    split; [right; cbn [addr global_id]; lia|]. intros x Range. cbn [r_end addr global_id] in Range. split.
    + rewrite Map. cbn [mapped ahead_state]. apply orb_true_iff. right.
      rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. lia.
    + rewrite Bytes. split; [reflexivity|]. cbn [m_bytes ahead_memory]. unfold ahead_bytes.
      repeat match goal with |- context [if ?c then _ else _] => destruct c end; lia.
  - intros k off. unfold slot, ahead_context. cbn [rc_cx cx_slots nm_of_list fold_left fst snd].
    rewrite nm_find_add, nm_find_empty. destruct (name_eqb _ _); [|discriminate].
    intro H. injection H as <-. cbn [cx_size]. split; [lia|reflexivity].
  - change (48 <= 2147483648). lia.
  - unfold frame_placed. rewrite Frame. split; [change (48 <= 4096 < 2 ^ 64); lia|].
    intros a Range. change (4096 - 48 <= a < 4096) in Range.
    rewrite Map. cbn [mapped ahead_state]. apply orb_true_iff. left.
    rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. lia.
  - intros n v F. contradiction.
  - exists (PmReg HR10). split; [reflexivity|]. cbn [read_home home_register get_reg].
    unfold get_reg. now rewrite Address.
  - destruct Result as [IR [u [Run [[_ Keep] [_ [Data _]]]]]].
    split; [exact IR|]. exists u. split; [exact Run|]. split.
    + apply Keep; discriminate.
    + intro x. apply Data. now rewrite Bytes.
Qed.

(** The execution starts at the entry label with the argument
    already in its home and ends before the return. The IR and
    native memories agree at every address after the store. *)
Example ahead_store_succeeds ge hs callers fuel :
  let cfg := fun ins e m => mkConfig (block_frame ahead_store scheduled_block [] ins e)
    callers m fuel in
  let code := ahead_lines ahead_first ++ ahead_lines ahead_second in
  (exists pre post, allocated_function ahead_store = Some (pre ++ code ++ post)) /\
  reachable ge (cfg (b_insts scheduled_block) first_env ahead_memory)
    (cfg [] store_env stored_memory) /\
  exists u, run_flow no_helpers hs code first_state = Some (None,u,[]) /\
    regs u R11 = 0 /\ bytes u 8207 = 255 /\ forall x, bytes u x = m_bytes stored_memory x.
Proof.
  intros cfg code.
  destruct (first_load_runs hs) as [s [Load [Bytes [Map [Frame [Address Value]]]]]].
  destruct (last_store_runs ge (advance hs (ahead_lines ahead_first)) s Bytes Map Frame Address)
    as [IR [u [Store [Keep Data]]]].
  split.
  - destruct (proj2 (proj2 (proj2 allocated_ahead_code))) as [xs [ys Code]].
    exists xs, ys. unfold code. now rewrite <- app_assoc.
  - split.
    + destruct (prefix_reachable ge ahead_store scheduled_block [] 2 (b_insts scheduled_block)
        first_env ahead_memory store_env ahead_memory callers fuel eq_refl) as [Steps _].
      eapply rt_trans; [exact Steps|]. apply rt_step, step_next.
      change (step ge (mkConfig store_frame callers ahead_memory fuel) =
        Next (cfg [] store_env stored_memory)).
      cbn [step c_frame c_mem fr_at fr_doomed store_frame block_frame]. rewrite IR.
      reflexivity.
    + exists u. split.
      * exact (flow_continue _ _ _ _ _ _ _ _ _ _ Load Store).
      * split; [congruence|]. split; [now rewrite Data|exact Data].
Qed.
