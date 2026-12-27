(** On a loop edge the register emitter polls the thread for
    work. A slow poll passes the location of the poll to the
    runtime. After the call, the code restores the [[origin]]
    that later helper calls expect in this [[frame]]. *)

From Stdlib Require Import String ZArith List.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Frame Amd64Layout Amd64Checks
  Amd64Flow Amd64Reload Amd64Origin.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition poll_helper := "filc_pollcheck_slow".
Definition poll_clear s thread :=
  Z.land (read_at S8 (bytes s) (thread + thread_state)) 14 =? 0.

(** The caller supplies the thread and the poll location. It
    leaves memory intact while preparing the arguments. *)
Definition poll_arguments s call thread location :=
  bytes call = bytes s /\ mapped call = mapped s /\
  (forall g, g <> RDI -> g <> RSI -> regs call g = regs s g) /\
  get_reg S64 RDI call = thread /\ get_reg S64 RSI call = location.

(** The test sets the zero flag when all masked bits are clear. *)
Local Lemma poll_branch rt h h' thread s target :
  0 <= thread < size_modulus S64 ->
  0 <= thread + thread_state < size_modulus S64 ->
  accessible S8 (thread + thread_state) s = true ->
  let u := set_reg S64 RDI thread s in
  exists t, flow_step rt h (ins "test" "b" [imm 14; mem thread_state "rdi"]) u =
             Some (None,t,[]) /\
    flow_step rt h' (ins0 "jz" [sym target]) t =
      Some ((if poll_clear s thread then Some target else None),t,[]) /\
    regs t = regs u /\ bytes t = bytes s /\ mapped t = mapped s.
Proof.
  intros Thread Range Access u.
  set (addr := thread + thread_state).
  assert (W : effective_address (mkAddress RDI thread_state) u = addr).
  { unfold effective_address, u. cbn [address_base address_displacement].
    rewrite get_set_reg_same by reflexivity. rewrite (wrap_small S64 thread) by exact Thread.
    now apply wrap_small. }
  set (t := set_flags h (binary_flags BTest S8 (read_at S8 (bytes s) addr) 14) u).
  exists t. split.
  - assert (Test : check_step h (ins "test" "b" [imm 14; mem thread_state "rdi"]) u =
                     Some (None,t)).
    { set (p := effective_address (mkAddress RDI thread_state) u).
      change ((if accessible S8 p s then Some (@None string,set_flags h
                  (binary_flags BTest S8 (read_at S8 (bytes s) p) 14) u)
               else None) = Some (None,t)).
      unfold p. rewrite W. unfold addr. now rewrite Access. }
    unfold flow_step. now rewrite Test.
  - split; [|repeat split; reflexivity].
    reflexivity.
Qed.

(** A clear poll preserves the saved origin. On the slow path
    the helper may overwrite it. We require the helper to return
    with a usable frame and prove the origin write from the code. *)
Theorem rpollcheck_correct rt hs cx block tag s thread location origin (P : machine -> Prop) :
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  origin_layout cx -> thread_slot cx s thread ->
  0 <= thread + thread_state < size_modulus S64 ->
  accessible S8 (thread + thread_state) s = true ->
  read_at S64 (bytes s) (origin_address cx s) = origin ->
  (poll_clear s thread = false ->
    call_origin rt cx origin /\
    symbol_address rt (origin_label (cx_name cx) "n") = Some location /\
    0 <= location < size_modulus S64 /\
    forall call, poll_arguments s call thread location ->
      exists ret, call_helper rt poll_helper call = Some ret /\ frame_placed cx ret /\ P ret) ->
  exists t trace,
    run_flow rt hs (rpollcheck cx block tag) s = Some (None,t,trace) /\
    read_at S64 (bytes t) (origin_address cx t) = origin /\
    (if poll_clear s thread then
       trace = [] /\ bytes t = bytes s /\ mapped t = mapped s /\
       regs t = regs (set_reg S64 RDI thread s)
     else exists call ret,
       trace = [(poll_helper,call)] /\ poll_arguments s call thread location /\
       call_helper rt poll_helper call = Some ret /\ P ret /\ t = with_origin cx ret origin).
Proof.
  intros L E F Layout Slot Range Access Saved Slow.
  assert (Thread : 0 <= thread < size_modulus S64).
  { destruct Slot as [off [_ <-]]. apply read_at_range. }
  set (next := advance hs (slot_load cx KThread "rdi")).
  set (dst := local_label cx block tag "poll").
  destruct (poll_branch rt (next O) (next 1%nat) thread s dst Thread Range Access)
    as [u [Test [Jump [Regs [Bytes Map]]]]].
  pose proof (checked_flow rt _ _ _ _ (thread_load cx s thread hs L E F Slot)) as Load.
  unfold rpollcheck. fold dst.
  destruct (poll_clear s thread) eqn:Clear.
  - exists u, []. split.
    + rewrite run_flow_app, Load, record_empty. fold next.
      cbn [app forward]. rewrite Test, Jump.
      cbn [origin_store app forward seek ins ins0 label]. now rewrite String.eqb_refl.
    + split.
      * unfold origin_address. rewrite Bytes, Regs. exact Saved.
      * now repeat split.
  - destruct (Slow eq_refl) as [Origin [Resolved [Loc Contract]]].
    set (call := set_reg S64 RSI location u).
    assert (Args : poll_arguments s call thread location).
    { split; [exact Bytes|]. split; [exact Map|]. split.
      - intros g D I. unfold call. rewrite regs_set_reg_other by exact I.
        rewrite Regs. now apply regs_set_reg_other.
      - split.
        + unfold call. rewrite get_set_reg_other by discriminate.
          unfold get_reg. rewrite Regs. fold (get_reg S64 RDI (set_reg S64 RDI thread s)).
          rewrite get_set_reg_same by reflexivity. now apply wrap_small.
        + unfold call. rewrite get_set_reg_same by reflexivity. now apply wrap_small. }
    destruct (Contract call Args) as [ret [Helper [Placed Post]]].
    assert (Arg : flow_step rt (next 2%nat)
       (ins "lea" "q" [rip (origin_label (cx_name cx) "n"); reg "rsi"]) u =
       Some (None,call,[])).
    { change (symbolic_address rt (origin_label (cx_name cx) "n") "rsi" u =
              Some (None,call,[])).
      unfold symbolic_address. now rewrite Resolved. }
    assert (Call : flow_step rt (next 3%nat) (ins0 "call" [plt poll_helper]) call =
                   Some (None,ret,[(poll_helper,call)])).
    { change (match call_helper rt poll_helper call with
              | Some x => Some (None,x,[(poll_helper,call)]) | None => None end =
              (Some (None,ret,[(poll_helper,call)]) : flow_result)).
      now rewrite Helper. }
    exists (with_origin cx ret origin), [(poll_helper,call)]. split.
    + rewrite run_flow_app, Load, record_empty. fold next poll_helper.
      cbn [app forward]. rewrite Test, Jump, Arg, Call, !record_empty.
      fold (run_flow rt (fun i => next (S (S (S (S i)))))
            (origin_store cx "c" ++ [label dst]) ret).
      rewrite run_flow_app, (origin_store_correct _ _ _ _ _ E Placed Layout Origin).
      reflexivity.
    + split.
      * destruct (with_origin_saved rt cx ret origin Origin) as [_ [_ [_ Read]]]. exact Read.
      * exists call, ret. split; [reflexivity|]. split; [exact Args|].
        split; [exact Helper|]. now split.
Qed.
