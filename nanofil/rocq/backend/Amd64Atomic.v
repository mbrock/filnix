(** Fil-C calls a [[runtime]] helper to move an atomic pointer as
    one unit. The compiler must pass both words of each pointer
    in the right registers and record the call's [[origin]] before
    control reaches the helper.

    We execute the instructions up to the call for any implementation
    of the helper. If it returns, we resume with the machine it
    supplies. For a load we also follow the returned address and
    [[lower]] bound into the destination slots. *)

From Stdlib Require Import String ZArith List Bool.
From Nanofil Require Import Term Syntax.
From Nanofil Require Validate.
From Backend Require Import Asm Plan Layout EmitInst Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Frame Amd64Layout Amd64Checks Amd64Flight
  Amd64Flow Amd64Reload Amd64Origin.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Calling the helper

    A helper call contributes one event to the execution trace.
    The event identifies the callee and the state in which the
    callee receives its arguments. *)

Definition atomic_load_symbol := "filc_load_ptr_atomic_with_manual_tracking_outline".
Definition atomic_store_symbol := "filc_store_ptr_atomic_outline".

Lemma helper_call rt hs name s ret :
  call_helper rt name s = Some ret ->
  run_flow rt hs [ins0 "call" [plt name]] s = Some (None, ret, [(name,s)]).
Proof.
  intro Return.
  assert (Call : flow_step rt (hs O) (ins0 "call" [plt name]) s =
                 Some (None, ret, [(name,s)])).
  { change (match call_helper rt name s with
            | Some u => Some (@None string, u, [(name,s)])
            | None => None
            end = Some (None, ret, [(name,s)])).
    now rewrite Return. }
  unfold run_flow. cbn [forward]. rewrite Call. reflexivity.
Qed.

(** ## Loading a pointer

    The helper takes the address and lower bound in `%rdi` and
    `%rsi`. It returns a pointer in `%rax` and `%rdx`, so the
    backend moves the lower bound to `%rcx` before saving the pair. *)

Definition atomic_load_args cx s a base origin call :=
  get_reg S64 RDI call = a /\ get_reg S64 RSI call = base /\
  origin_saved cx s origin call.

Definition atomic_load_setup_lines cx :=
  [ins "mov" "q" [reg "rax"; reg "rdi"]; ins "mov" "q" [reg "rcx"; reg "rsi"]]
  ++ origin_store cx "c".

(** The emitter moves the address out of `%rax` before the
    origin store uses that register. *)
Lemma atomic_load_setup rt hs cx s a base origin :
  frame_encodable cx -> frame_placed cx s -> origin_layout cx ->
  call_origin rt cx origin -> get_reg S64 RAX s = a -> get_reg S64 RCX s = base ->
  exists call, run_flow rt hs (atomic_load_setup_lines cx) s = Some (None, call, []) /\
    atomic_load_args cx s a base origin call /\ saved_through rt [] s call.
Proof.
  intros E F O C <- <-.
  set (u := set_reg S64 RSI (get_reg S64 RCX s)
              (set_reg S64 RDI (get_reg S64 RAX s) s)).
  pose proof (frame_placed_preserved cx s u F eq_refl eq_refl) as U.
  exists (with_origin cx u origin). split; [|split].
  - unfold atomic_load_setup_lines.
    eapply flow_continue with (t := u) (events := []) (more := []).
    + reflexivity.
    + apply origin_store_correct; assumption.
  - split.
    + unfold with_origin, u. rewrite get_reg_set_bytes.
      rewrite !get_set_reg_other by discriminate.
      rewrite get_set_reg_same by reflexivity. apply wrap_small, get_reg_range.
    + split.
      * unfold with_origin, u. rewrite get_reg_set_bytes, get_set_reg_other by discriminate.
        rewrite get_set_reg_same by reflexivity. apply wrap_small, get_reg_range.
      * exact (with_origin_saved rt cx u origin C).
  - intros g A D I J _. unfold with_origin, u. rewrite regs_set_bytes.
    now rewrite !regs_set_reg_other by assumption.
Qed.

(** Once the helper returns, the backend saves its result without
    calling any other helper. The stack slots must still be mapped
    in the machine that the helper returns. *)
Lemma atomic_load_return rt hs cx ret d off root :
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx ret ->
  slot cx (KTmp d) = Some off -> slot cx (KLower (KTmp d)) = Some root ->
  off <> root ->
  exists t,
    run_flow rt hs (ins "mov" "q" [reg "rdx"; reg "rcx"] :: flight_store cx d) ret =
      Some (None, t, []) /\
    pointer_slot cx t d (get_reg S64 RAX ret) (get_reg S64 RDX ret) /\
    bytes t = flight_bytes ret off root (get_reg S64 RAX ret) (get_reg S64 RDX ret) /\
    mapped t = mapped ret /\ regs t RBP = regs ret RBP.
Proof.
  intros L E F P Q N.
  set (u := set_reg S64 RCX (get_reg S64 RDX ret) ret).
  pose proof (frame_placed_preserved cx ret u F eq_refl eq_refl) as U.
  destruct (flight_store_correct cx u d off root (fun i => hs (S i)) L E U P Q N)
    as [t [Run [Pair [Bytes [Map Reg]]]]].
  assert (Lower : get_reg S64 RCX u = get_reg S64 RDX ret).
  { unfold u. rewrite get_set_reg_same by reflexivity. apply wrap_small, get_reg_range. }
  rewrite Lower in Pair, Bytes.
  exists t. split.
  - apply checked_flow. exact Run.
  - split; [exact Pair|]. split; [exact Bytes|]. split; [exact Map|].
    rewrite Reg. reflexivity.
Qed.

(** The argument state is independent of the helper's return value.
    The trace records exactly that state when the helper returns. *)
Theorem raw_atomic_load_correct rt hs cx b index s p a base origin d off root :
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  origin_layout cx -> call_origin rt cx origin ->
  get_reg S64 RAX s = a -> get_reg S64 RCX s = base ->
  slot cx (KTmp d) = Some off -> slot cx (KLower (KTmp d)) = Some root ->
  off <> root ->
  exists call, atomic_load_args cx s a base origin call /\
    forall ret, call_helper rt atomic_load_symbol call = Some ret ->
      frame_placed cx ret ->
      exists t,
        run_flow rt hs (raw_access cx b index
          (ALoadPointer d 0 Validate.atomic_load_effects (AtValue (Tmp p)))) s =
          Some (None, t, [(atomic_load_symbol,call)]) /\
        pointer_slot cx t d (get_reg S64 RAX ret) (get_reg S64 RDX ret) /\
        bytes t = flight_bytes ret off root (get_reg S64 RAX ret) (get_reg S64 RDX ret) /\
        mapped t = mapped ret /\ regs t RBP = regs ret RBP.
Proof.
  intros L E F O C A B P Q N.
  destruct (atomic_load_setup rt hs cx s a base origin E F O C A B)
    as [call [Run [Args _]]].
  exists call. split; [exact Args|]. intros ret Return Frame.
  set (invoke := [ins0 "call" [plt atomic_load_symbol]]).
  set (after := advance (advance hs (atomic_load_setup_lines cx)) invoke).
  destruct (atomic_load_return rt after cx ret d off root L E Frame P Q N)
    as [t [Save Result]].
  exists t. split; [|exact Result].
  change (run_flow rt hs (atomic_load_setup_lines cx ++ invoke ++
    ins "mov" "q" [reg "rdx"; reg "rcx"] :: flight_store cx d) s =
    Some (None, t, [(atomic_load_symbol,call)])).
  eapply flow_continue with (events := []) (more := [(atomic_load_symbol,call)]);
    [exact Run|].
  eapply flow_continue with (events := [(atomic_load_symbol,call)]) (more := []);
    [apply helper_call; exact Return|exact Save].
Qed.

(** ## Storing a pointer

    The store helper takes five arguments. The code moves the
    destination into `%rsi` and `%rdx`, then records the origin.
    It loads the thread and the new pointer from the frame last. *)

Definition atomic_store_args cx s a base origin thread addr lower call :=
  get_reg S64 RDI call = thread /\ get_reg S64 RSI call = a /\
  get_reg S64 RDX call = base /\ get_reg S64 RCX call = addr /\
  get_reg S64 R8 call = lower /\ origin_saved cx s origin call.

Definition atomic_store_setup_lines cx v :=
  [ins "mov" "q" [reg "rax"; reg "rsi"]; ins "mov" "q" [reg "rcx"; reg "rdx"]]
  ++ origin_store cx "c" ++ slot_load cx KThread "rdi"
  ++ load cx v L "c" ++ lower_load cx v "r8".

(** A temporary supplies both words of the new pointer. A constant
    supplies its address as an immediate and its lower bound as zero. *)
Local Lemma store_arguments hs cx s thread v addr lower :
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  thread_slot cx s thread -> stored_pointer cx s v addr lower ->
  run_check hs (slot_load cx KThread "rdi" ++ load cx v L "c" ++ lower_load cx v "r8") s =
    Some (None, set_reg S64 R8 lower (set_reg S64 RCX addr (set_reg S64 RDI thread s))).
Proof.
  intros Layout E F T V.
  set (u := set_reg S64 RDI thread s).
  set (w := set_reg S64 RCX addr u).
  pose proof (frame_placed_preserved cx s u F eq_refl eq_refl) as U.
  pose proof (frame_placed_preserved cx s w F eq_refl eq_refl) as W.
  pose proof (stored_pointer_preserved cx s u v addr lower eq_refl eq_refl V) as Vu.
  pose proof (stored_pointer_preserved cx s w v addr lower eq_refl eq_refl V) as Vw.
  rewrite run_check_app, (thread_load _ _ _ _ Layout E F T). fold u.
  rewrite run_check_app, (stored_address_load_to _ _ _ _ _ _ "c" RCX eq_refl Layout E U Vu).
  apply (stored_lower_load_to _ _ _ _ _ _ "r8" R8 eq_refl Layout E W Vw).
Qed.

(** The origin store preserves the slots of the thread and the
    source pointer. Their reloads leave the destination registers
    intact, so all five arguments are ready at the call. *)
Lemma atomic_store_setup rt hs cx s a base origin thread v addr lower :
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  origin_layout cx -> call_origin rt cx origin ->
  get_reg S64 RAX s = a -> get_reg S64 RCX s = base ->
  thread_slot cx s thread -> stored_pointer cx s v addr lower ->
  exists call, run_flow rt hs (atomic_store_setup_lines cx v) s = Some (None,call,[]) /\
    atomic_store_args cx s a base origin thread addr lower call.
Proof.
  intros Layout E F O C <- <- T V.
  set (u := set_reg S64 RDX (get_reg S64 RCX s)
              (set_reg S64 RSI (get_reg S64 RAX s) s)).
  set (w := with_origin cx u origin).
  pose proof (frame_placed_preserved cx s u F eq_refl eq_refl) as U.
  pose proof (frame_placed_preserved cx s w F eq_refl eq_refl) as W.
  assert (Tw : thread_slot cx w thread) by (apply thread_after_origin; assumption).
  assert (Vw : stored_pointer cx w v addr lower).
  { apply stored_after_origin; [exact O|].
    exact (stored_pointer_preserved cx s u v addr lower eq_refl eq_refl V). }
  exists (set_reg S64 R8 lower (set_reg S64 RCX addr (set_reg S64 RDI thread w))).
  split.
  - unfold atomic_store_setup_lines.
    eapply flow_continue with (t := u) (events := []) (more := []); [reflexivity|].
    eapply flow_continue with (t := w) (events := []) (more := []).
    + apply origin_store_correct; assumption.
    + apply checked_flow. apply store_arguments; assumption.
  - assert (Thread : 0 <= thread < size_modulus S64).
    { destruct T as [off [_ <-]]. apply read_at_range. }
    destruct (stored_pointer_range _ _ _ _ _ V) as [Addr Lower].
    unfold atomic_store_args, w, with_origin, u.
    do 5 (split;
      [ repeat first [rewrite get_set_reg_other by discriminate | rewrite get_reg_set_bytes];
        rewrite get_set_reg_same by reflexivity;
        apply wrap_small; auto using get_reg_range
      | ]).
    exact (with_origin_saved rt cx u origin C).
Qed.

(** The helper returns the final machine of the atomic store. No
    further instruction in the store changes the helper's result. *)
Theorem raw_atomic_store_correct rt hs cx b index s p a base origin thread v addr lower :
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  origin_layout cx -> call_origin rt cx origin ->
  get_reg S64 RAX s = a -> get_reg S64 RCX s = base ->
  thread_slot cx s thread -> stored_pointer cx s v addr lower ->
  exists call, atomic_store_args cx s a base origin thread addr lower call /\
    forall ret, call_helper rt atomic_store_symbol call = Some ret ->
      run_flow rt hs (raw_access cx b index
        (AStorePointer 0 v (AtValue (Tmp p)) Validate.atomic_store_effects)) s =
        Some (None, ret, [(atomic_store_symbol,call)]).
Proof.
  intros Layout E F O C A B T V.
  destruct (atomic_store_setup rt hs cx s a base origin thread v addr lower
    Layout E F O C A B T V) as [call [Run Args]].
  exists call. split; [exact Args|]. intros ret Return.
  assert (Code : raw_access cx b index
     (AStorePointer 0 v (AtValue (Tmp p)) Validate.atomic_store_effects) =
     atomic_store_setup_lines cx v ++ [ins0 "call" [plt atomic_store_symbol]]).
  { cbn [raw_access Validate.atomic_store_effects flat_map pointer_store_effect].
    rewrite app_nil_r. unfold atomic_store_setup_lines. rewrite !app_assoc. reflexivity. }
  rewrite Code.
  eapply flow_continue with (events := []) (more := [(atomic_store_symbol,call)]);
    [exact Run|now apply helper_call].
Qed.

(** ## Leaving through a failed check

    The instructions that call the atomic helpers contain no local
    labels. A failing check can therefore skip the entire access
    without reaching either call. *)

Lemma avoids_atomic_load dst cx b index p d :
  avoids dst (raw_access cx b index
    (ALoadPointer d 0 Validate.atomic_load_effects (AtValue (Tmp p)))) = true.
Proof.
  cbn [raw_access Validate.atomic_load_effects flat_map pointer_load_effect].
  unfold flight_store, slot_store, with_slot.
  destruct (slot cx (KTmp d)), (slot cx (KLower (KTmp d))); reflexivity.
Qed.

Lemma avoids_atomic_store dst cx b index p v :
  avoids dst (raw_access cx b index
    (AStorePointer 0 v (AtValue (Tmp p)) Validate.atomic_store_effects)) = true.
Proof.
  cbn [raw_access Validate.atomic_store_effects flat_map pointer_store_effect].
  destruct v as [x|n|g]; unfold load, lower_load, slot_load, with_slot;
    destruct (slot cx KThread); try reflexivity;
    destruct (slot cx (KTmp x)), (slot cx (KLower (KTmp x))); reflexivity.
Qed.
