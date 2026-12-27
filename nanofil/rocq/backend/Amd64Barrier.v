(** A pointer store can make another object reachable while the
    collector is marking. The backend calls a write barrier when
    the pointer has a nonzero [[lower]] bound and marking is active.
    The two tests happen in that order. A null lower bound skips
    even the read of the runtime's marking state.

    We prove which executions make the call and which arguments
    they pass. The caller supplies the rule for the helper's return
    state. An execution that skips the call preserves all memory. *)

From Stdlib Require Import String ZArith List Bool.
From Nanofil Require Import Term Syntax.
From Backend Require Import Asm Plan Layout EmitInst Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Frame Amd64Checks Amd64Reload Amd64Flow.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Testing the lower bound and marking state

    The first comparison uses the lower bound in `%rsi`. The
    second comparison reads the 32-bit flag at a symbol that the
    linker resolves. Both branches target the label after the call. *)

Definition marking_symbol := "filc_current_marking_state".
Definition barrier_helper := "filc_store_barrier_for_lower_slow".

(** Testing a register against itself sets the zero flag exactly
    when the register holds zero. *)
Local Lemma barrier_test rt h s :
  exists t, flow_step rt h (ins "test" "q" [reg "rsi"; reg "rsi"]) s = Some (None, t, []) /\
    flags t ZF = (get_reg S64 RSI s =? 0) /\
    bytes t = bytes s /\ mapped t = mapped s /\ regs t = regs s.
Proof.
  set (v := get_reg S64 RSI s).
  exists (set_flags h (binary_flags BTest S64 v v) s).
  split; [reflexivity|]. split; [|repeat split].
  change ((Z.land v v =? 0) = (v =? 0)). now rewrite Z.land_diag.
Qed.

(** The address of the flag arrives through the global offset table.
    Loading that address leaves the lower bound in its argument register. *)
Local Lemma marking_address rt h s marking :
  symbol_address rt marking_symbol = Some marking ->
  flow_step rt h (ins "mov" "q" [gotpcrel marking_symbol; reg "rax"]) s =
    Some (None, set_reg S64 RAX marking s, []).
Proof.
  intro H. change (symbolic_address rt marking_symbol "rax" s =
    Some (None, set_reg S64 RAX marking s, [])).
  unfold symbolic_address. now rewrite H.
Qed.

(** The comparison subtracts zero from the 32-bit flag. The value
    read from memory already fits the width of that subtraction. *)
Local Lemma marking_test rt h s marking :
  get_reg S64 RAX s = marking -> accessible S32 marking s = true ->
  exists t, flow_step rt h (ins "cmp" "l" [imm 0; mem 0 "rax"]) s = Some (None, t, []) /\
    flags t ZF = (read_at S32 (bytes s) marking =? 0) /\
    bytes t = bytes s /\ mapped t = mapped s /\ regs t = regs s.
Proof.
  intros A M.
  assert (E : effective_address (mkAddress RAX 0) s = marking).
  { unfold effective_address. rewrite Z.add_0_r. unfold get_reg. rewrite wrap_wrap. exact A. }
  set (v := read_at S32 (bytes s) marking).
  exists (set_flags h (binary_flags BCmp S32 v 0) s).
  split.
  - change ((if accessible S32 (effective_address (mkAddress RAX 0) s) s
      then Some (@None string, set_flags h (binary_flags BCmp S32
        (read_at S32 (bytes s) (effective_address (mkAddress RAX 0) s)) 0) s, @nil (string * machine))
      else None) = Some (None, set_flags h (binary_flags BCmp S32 v 0) s, [])).
    now rewrite E, M.
  - split; [|repeat split].
    change ((wrap S32 (v - 0) =? 0) = (v =? 0)).
    now rewrite Z.sub_0_r, wrap_small by apply read_at_range.
Qed.

(** These five lines can transfer control past the call or fall
    through to the load of the thread pointer. *)
Local Definition barrier_tests (done : string) :=
  [ins "test" "q" [reg "rsi"; reg "rsi"]; ins0 "jz" [sym done];
   ins "mov" "q" [gotpcrel marking_symbol; reg "rax"];
   ins "cmp" "l" [imm 0; mem 0 "rax"]; ins0 "je" [sym done]].

(** No symbol or mapped marking flag is needed on the first exit.
    On the other two paths the marking state decides the branch. *)
Local Lemma barrier_branches rt hs done s lower marking :
  let needed := negb (lower =? 0) && negb (read_at S32 (bytes s) marking =? 0) in
  get_reg S64 RSI s = lower ->
  (lower <> 0 -> symbol_address rt marking_symbol = Some marking /\
                 0 <= marking < size_modulus S64 /\ accessible S32 marking s = true) ->
  exists t, run_flow rt hs (barrier_tests done) s =
    Some ((if needed then None else Some done), t, []) /\
    bytes t = bytes s /\ mapped t = mapped s /\ regs t RBP = regs s RBP /\
    get_reg S64 RSI t = lower /\ (forall g, g <> RAX -> regs t g = regs s g).
Proof.
  intros needed L Symbol.
  destruct (barrier_test rt (hs O) s) as [u [Test [Z [B [M R]]]]].
  assert (J : flow_step rt (hs 1%nat) (ins0 "jz" [sym done]) u =
    Some ((if flags u ZF then Some done else None), u, [])).
  { reflexivity. }
  unfold run_flow, barrier_tests, needed. cbn [forward]. rewrite Test, record_empty, J, Z, L.
  destruct (lower =? 0) eqn:Zero.
  - exists u. split; [reflexivity|]. rewrite B, M, R.
    unfold get_reg. rewrite R. repeat split; assumption.
  - apply Z.eqb_neq in Zero. destruct (Symbol Zero) as [Address [Range Access]].
    set (w := set_reg S64 RAX marking u).
    assert (A : get_reg S64 RAX w = marking).
    { unfold w. rewrite get_set_reg_same by reflexivity. now apply wrap_small. }
    assert (W : accessible S32 marking w = true).
    { unfold accessible, w. now rewrite mapped_set_reg, M. }
    destruct (marking_test rt (hs 3%nat) w marking A W)
      as [t [Cmp [Flag [Bytes [Map Reg]]]]].
    assert (K : flow_step rt (hs 4%nat) (ins0 "je" [sym done]) t =
      Some ((if flags t ZF then Some done else None), t, [])) by reflexivity.
    exists t. split.
    + rewrite (marking_address rt _ u marking Address). fold w.
      rewrite Cmp, K, Flag. change (bytes w) with (bytes u). rewrite B.
      destruct (read_at S32 (bytes s) marking =? 0); reflexivity.
    + unfold get_reg. rewrite Bytes, Map, Reg. unfold w.
      rewrite bytes_set_reg, mapped_set_reg, !regs_set_reg_other by discriminate.
      rewrite B, M, R. repeat split; [exact L|].
      intros g H. now rewrite regs_set_reg_other, R by assumption.
Qed.

(** ## Passing arguments to the helper

    A taken branch skips the thread load and the call. When both
    tests fall through, the call receives the current thread and
    the lower bound of the pointer about to be stored. *)

Local Definition barrier_call cx done :=
  slot_load cx KThread "rdi" ++ [ins0 "call" [plt barrier_helper]; label done].

(** The target label comes after the call. The branch does not
    evaluate a memory operand in the skipped instructions. *)
Local Lemma barrier_skipped rt hs cx done s :
  forward rt hs (barrier_call cx done) (Some done) s = Some (None, s, []).
Proof.
  unfold barrier_call, slot_load, with_slot.
  destruct (slot cx KThread); cbn [app forward seek label ins ins0 todo];
    now rewrite String.eqb_refl.
Qed.

(** The thread load changes only the first argument. The trace
    records the complete state at the call instruction. *)
Local Lemma barrier_called rt hs cx done s thread t :
  let call := set_reg S64 RDI thread s in
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  thread_slot cx s thread ->
  call_helper rt barrier_helper call = Some t ->
  forward rt hs (barrier_call cx done) None s =
    Some (None, t, [(barrier_helper, call)]).
Proof.
  intros call L E F Thread H.
  unfold barrier_call. rewrite forward_app.
  pose proof (checked_flow rt _ _ _ _ (thread_load cx s thread hs L E F Thread)) as Load.
  unfold run_flow in Load. rewrite Load, record_empty. fold call.
  assert (C : forall h, flow_step rt h (ins0 "call" [plt barrier_helper]) call =
              Some (None, t, [(barrier_helper, call)])).
  { intro h. change (match call_helper rt barrier_helper call with
                     | Some out => Some (@None string, out, [(barrier_helper, call)])
                     | None => None end = Some (None, t, [(barrier_helper, call)])).
    now rewrite H. }
  cbn [forward]. rewrite C. reflexivity.
Qed.

(** The code calls the barrier once exactly when both tests succeed.
    The helper contract applies to that call alone. It can describe
    a change in the collector's state independently of the tests. *)
Theorem lower_barrier_correct rt cx b index s v a lower marking thread
    (P : machine -> Prop) hs :
  let needed := negb (lower =? 0) && negb (read_at S32 (bytes s) marking =? 0) in
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  0 <= lower < size_modulus S64 ->
  run_check hs (lower_load cx v "rsi") s = Some (None,set_reg S64 RSI lower s) ->
  (lower <> 0 -> symbol_address rt marking_symbol = Some marking /\
                 0 <= marking < size_modulus S64 /\ accessible S32 marking s = true) ->
  (needed = true -> thread_slot cx s thread) ->
  (needed = true -> forall call, bytes call = bytes s -> mapped call = mapped s ->
     regs call RBP = regs s RBP -> get_reg S64 RDI call = thread ->
     get_reg S64 RSI call = lower ->
     exists t, call_helper rt barrier_helper call = Some t /\ P t) ->
  exists t trace,
    run_flow rt hs (pointer_store_effect cx b index v a LowerBarrier) s =
      Some (None, t, trace) /\
    saved_through rt trace s t /\
    if needed then
      P t /\ exists call, trace = [(barrier_helper, call)] /\
        get_reg S64 RDI call = thread /\ get_reg S64 RSI call = lower
    else trace = [] /\ bytes t = bytes s /\ mapped t = mapped s /\ regs t RBP = regs s RBP.
Proof.
  intros needed L E F Range Root Symbol Thread Helper.
  set (done := local_label cx b index "nobarrier").
  set (u := set_reg S64 RSI lower s).
  assert (I : get_reg S64 RSI u = lower).
  { unfold u. rewrite get_set_reg_same by reflexivity.
    now apply wrap_small. }
  pose proof (checked_flow rt _ _ _ _ Root) as Load.
  fold u in Load.
  destruct (barrier_branches rt (advance hs (lower_load cx v "rsi")) done u lower marking I Symbol)
    as [w [Tests [B [M [R [Lower Keep]]]]]].
  change (bytes u) with (bytes s) in B, Tests. fold needed in Tests.
  change (mapped u) with (mapped s) in M. change (regs u RBP) with (regs s RBP) in R.
  change (pointer_store_effect cx b index v a LowerBarrier) with
    (lower_load cx v "rsi" ++ barrier_tests done ++ barrier_call cx done).
  rewrite run_flow_app, Load, record_empty, forward_app. unfold run_flow in Tests.
  rewrite Tests, record_empty. destruct needed.
  - specialize (Thread eq_refl).
    assert (Tw : thread_slot cx w thread).
    { unfold thread_slot, slot_address. rewrite B, R. exact Thread. }
    assert (T : 0 <= thread < size_modulus S64).
    { destruct Thread as [off [_ <-]]. apply read_at_range. }
    set (call := set_reg S64 RDI thread w).
    assert (Arg1 : get_reg S64 RDI call = thread).
    { unfold call. rewrite get_set_reg_same by reflexivity. now apply wrap_small. }
    assert (Arg2 : get_reg S64 RSI call = lower) by exact Lower.
    destruct (Helper eq_refl call B M R Arg1 Arg2) as [t [H Q]].
    exists t, [(barrier_helper, call)]. split.
    + apply barrier_called; try assumption. exact (frame_placed_preserved cx s w F R M).
    + split.
      * intros g X _ I' J ABI.
        rewrite (ABI barrier_helper call t (or_introl eq_refl) H).
        unfold call. rewrite regs_set_reg_other, Keep by assumption.
        unfold u. now rewrite regs_set_reg_other by assumption.
      * split; [exact Q|]. exists call. auto.
  - exists w, []. split; [apply barrier_skipped|]. split; [|auto].
    intros g X _ I' _ _. rewrite Keep by assumption.
    unfold u. now rewrite regs_set_reg_other by assumption.
Qed.
