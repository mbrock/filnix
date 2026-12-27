(** A pointer store needs an [[aux]] array before it can record the
    new pointer's [[lower]] bound. When the object already has an
    array, the emitted code jumps over the allocation call. Otherwise
    the code passes the current thread and the object header to a
    runtime helper. Both paths save the array address in the frame. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Nanofil Require Import Term Syntax.
From Backend Require Import Asm Plan Layout EmitInst Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Frame Amd64Checks Amd64Flight Amd64Flow
  Amd64Reload Amd64Aux.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The helper call

    The second argument points at the beginning of the object
    header, sixteen bytes below the lower bound. We describe the
    state at the call so that a caller can supply a contract for
    the runtime helper. *)

Definition ensure_helper := "filc_object_ensure_aux_ptr_outline".

(** The code prepares the arguments without changing memory, mappings
    or the frame pointer. *)
Definition ensure_arguments (s call : machine) (thread base : Z) :=
  bytes call = bytes s /\ mapped call = mapped s /\
  regs call RBP = regs s RBP /\ get_reg S64 RDI call = thread /\
  get_reg S64 RSI call = base - 16.

(** The address calculation does not access memory. Subtracting the
    header size cannot wrap because the object starts above its header. *)
Local Lemma header_argument rt h s base :
  get_reg S64 RCX s = base -> 16 <= base < 2 ^ 48 ->
  flow_step rt h (ins "lea" "q" [mem (-16) "rcx"; reg "rsi"]) s =
    Some (None, set_reg S64 RSI (base - 16) s, []).
Proof.
  intros P R.
  change (Some (@None string, set_reg S64 RSI (wrap S64 (get_reg S64 RCX s + -16)) s,
                @nil (string * machine)) =
          Some (None, set_reg S64 RSI (base - 16) s, [])).
  rewrite P, wrap_small; [reflexivity|]. change (0 <= base + -16 < 2 ^ 64). lia.
Qed.

(** At the join, the auxiliary address is in `%rdx` on either path.
    The following store overwrites only the slot reserved for it. *)
Local Definition save_aux (s : machine) (off : Z) :=
  set_bytes (write_at S64 (bytes s) (slot_address off s) (get_reg S64 RDX s)) s.

Local Lemma save_aux_step rt hs cx s off :
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  slot cx KAux = Some off ->
  forward rt hs (slot_store cx "rdx" KAux) None s = Some (None, save_aux s off, []).
Proof.
  intros L E F S. apply checked_flow.
  exact (slot_store_word cx s KAux off "rdx" RDX hs L E F S eq_refl).
Qed.

(** A helper can change the caller's scratch registers. The code only
    needs its return value in `%rax` and a frame it can still address. *)
Local Lemma ensure_return rt hs cx call ret dst off :
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx ret ->
  slot cx KAux = Some off -> call_helper rt ensure_helper call = Some ret ->
  let u := set_reg S64 RDX (get_reg S64 RAX ret) ret in
  forward rt hs
    ([ins0 "call" [plt ensure_helper]; ins "mov" "q" [reg "rax"; reg "rdx"]; label dst]
     ++ slot_store cx "rdx" KAux) None call =
    Some (None, save_aux u off, [(ensure_helper, call)]).
Proof.
  intros L E F A Call u.
  assert (C : flow_step rt (hs O) (ins0 "call" [plt ensure_helper]) call =
              Some (None, ret, [(ensure_helper, call)])).
  { change (match call_helper rt ensure_helper call with
            | Some t => Some (@None string, t, [(ensure_helper, call)])
            | None => None end = Some (None, ret, [(ensure_helper, call)])).
    now rewrite Call. }
  cbn [app forward]. rewrite C.
  assert (Move : flow_step rt (hs 1%nat) (ins "mov" "q" [reg "rax"; reg "rdx"]) ret =
                 Some (None, u, [])) by reflexivity.
  assert (Label : flow_step rt (hs 2%nat) (label dst) u =
                  Some (None, u, [])) by reflexivity.
  pose proof (frame_placed_preserved cx ret u F eq_refl eq_refl) as U.
  rewrite Move, Label, (save_aux_step rt _ cx u off L E U A). reflexivity.
Qed.

(** The branch skips the entire call sequence when the object
    already has an auxiliary array. *)
Local Definition ensure_tail cx dst :=
  slot_load cx KThread "rdi" ++
  [ins "lea" "q" [mem (-16) "rcx"; reg "rsi"];
   ins0 "call" [plt ensure_helper];
   ins "mov" "q" [reg "rax"; reg "rdx"]; label dst]
  ++ slot_store cx "rdx" KAux.

Local Lemma ensure_skip rt hs cx s dst off thread :
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  slot cx KAux = Some off -> thread_slot cx s thread ->
  forward rt hs (ensure_tail cx dst) (Some dst) s = Some (None, save_aux s off, []).
Proof.
  intros L E F A [pos [Th _]].
  unfold ensure_tail, slot_load, with_slot. rewrite Th.
  cbn [app forward seek ins ins0 label]. rewrite String.eqb_refl.
  exact (save_aux_step rt _ cx s off L E F A).
Qed.

(** In the absence of an array, the code passes the current thread
    in `%rdi` and the object header in `%rsi`. *)
Local Definition ensure_site (s : machine) thread base :=
  set_reg S64 RSI (base - 16) (set_reg S64 RDI thread s).

Local Lemma ensure_call rt hs cx s base thread dst off ret :
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  get_reg S64 RCX s = base -> 16 <= base < 2 ^ 48 ->
  thread_slot cx s thread -> slot cx KAux = Some off ->
  let call := ensure_site s thread base in
  call_helper rt ensure_helper call = Some ret -> frame_placed cx ret ->
  let u := set_reg S64 RDX (get_reg S64 RAX ret) ret in
  forward rt hs (ensure_tail cx dst) None s =
    Some (None, save_aux u off, [(ensure_helper, call)]).
Proof.
  intros L E F P R T A call H M u.
  pose proof (checked_flow rt _ _ _ _ (thread_load cx s thread hs L E F T)) as Load.
  unfold run_flow in Load.
  unfold ensure_tail. rewrite forward_app, Load, record_empty.
  set (v := set_reg S64 RDI thread s).
  assert (Rc : get_reg S64 RCX v = base) by exact P.
  cbn [app forward]. rewrite (header_argument rt _ v base Rc R), record_empty.
  exact (ensure_return rt (fun i => advance hs (slot_load cx KThread "rdi") (S i))
    cx call ret dst off L E M A H).
Qed.

(** ## Choosing the path

    The masking instruction sets the zero flag from the address
    alone. The code calls the helper only for a zero address, even
    when the object's flags occupy the high bits of the same word. *)

(** The branch targets the label just before the store to the
    auxiliary slot. Both cases execute that store. *)
Local Lemma ensure_branch rt hs cx b index v a s u old :
  run_flow rt hs aux_of_lower s = Some (None, u, []) ->
  flags u ZF = (old =? 0) ->
  let dst := local_label cx b index "haveaux" in
  run_flow rt hs (pointer_store_effect cx b index v a AuxEnsure) s =
    forward rt (fun i => advance hs aux_of_lower (S i))
      (ensure_tail cx dst) (if old =? 0 then None else Some dst) u.
Proof.
  intros Read Z dst. cbn [pointer_store_effect]. fold dst.
  rewrite run_flow_app, Read, record_empty.
  assert (Jump : flow_step rt (advance hs aux_of_lower O) (ins0 "jnz" [sym dst]) u =
    Some ((if negb (flags u ZF) then Some dst else None), u, [])) by reflexivity.
  cbn [app forward]. rewrite Jump, Z, record_empty. destruct (old =? 0); reflexivity.
Qed.

(** The postcondition P describes the state returned by the helper.
    On a fast path the original state already supplies the array.
    We record the helper's exact arguments so that the trace can
    serve as evidence of which path the code took. *)
Theorem ensure_correct rt hs cx b index v a s base thread off (P : machine -> Prop) :
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  get_reg S64 RCX s = base -> 16 <= base < 2 ^ 48 ->
  accessible S64 (base - 8) s = true ->
  thread_slot cx s thread -> slot cx KAux = Some off ->
  let old := aux_address (bytes s) base in
  (old = 0 -> forall call, ensure_arguments s call thread base ->
    exists ret, call_helper rt ensure_helper call = Some ret /\ frame_placed cx ret /\ P ret) ->
  exists mid aux t trace,
    run_flow rt hs (pointer_store_effect cx b index v a AuxEnsure) s =
      Some (None, t, trace) /\
    saved_through rt trace s t /\ 0 <= aux < size_modulus S64 /\
    bytes t = write_at S64 (bytes mid) (slot_address off mid) aux /\
    mapped t = mapped mid /\ regs t RBP = regs mid RBP /\
    (if old =? 0
     then P mid /\ aux = get_reg S64 RAX mid /\
          exists call, trace = [(ensure_helper, call)] /\
            ensure_arguments s call thread base /\ call_helper rt ensure_helper call = Some mid
     else trace = [] /\ aux = old /\ mid = s).
Proof.
  intros L E F Rc R M T A old Contract.
  destruct (aux_of_lower_correct rt hs s base Rc R M) as [u [Run [D [Z [B [Map Keep]]]]]].
  assert (U : regs u RBP = regs s RBP) by (apply Keep; discriminate).
  pose proof (frame_placed_preserved cx s u F U Map) as Placed.
  assert (Tu : thread_slot cx u thread).
  { unfold thread_slot, slot_address. now rewrite U, B. }
  assert (Cu : get_reg S64 RCX u = base).
  { unfold get_reg. rewrite Keep by discriminate. exact Rc. }
  change (get_reg S64 RDX u = old) in D.
  rewrite (ensure_branch rt hs cx b index v a s u old Run Z).
  destruct (old =? 0) eqn:Zero.
  - set (call := ensure_site u thread base).
    assert (Args : ensure_arguments s call thread base).
    { split; [exact B|]. split; [exact Map|]. split; [exact U|].
      unfold call, ensure_site. split.
      - rewrite get_set_reg_other by discriminate.
        rewrite get_set_reg_same by reflexivity. apply wrap_small.
        destruct T as [pos [_ <-]]. apply read_at_range.
      - rewrite get_set_reg_same by reflexivity. apply wrap_small.
        change (0 <= base - 16 < 2 ^ 64). lia. }
    apply Z.eqb_eq in Zero.
    destruct (Contract Zero call Args) as [ret [H [Fret Post]]].
    set (w := set_reg S64 RDX (get_reg S64 RAX ret) ret).
    exists ret, (get_reg S64 RAX ret), (save_aux w off), [(ensure_helper, call)].
    split.
    + exact (ensure_call rt _ cx u base thread _ off ret L E Placed Cu R Tu A H Fret).
    + split.
      * intros g _ D' I J ABI.
        unfold save_aux, w. rewrite regs_set_bytes, regs_set_reg_other by assumption.
        rewrite (ABI ensure_helper call ret (or_introl eq_refl) H).
        unfold call, ensure_site. now rewrite !regs_set_reg_other, Keep by assumption.
      * split; [apply get_reg_range|]. split.
        -- unfold save_aux, w. rewrite bytes_set_bytes, get_set_reg_same by reflexivity.
           rewrite wrap_small by apply get_reg_range. reflexivity.
        -- split; [reflexivity|]. split; [reflexivity|]. split; [exact Post|].
           split; [reflexivity|]. exists call. auto.
  - exists s, old, (save_aux u off), [].
    split.
    + exact (ensure_skip rt _ cx u _ off thread L E Placed A Tu).
    + split.
      * intros g _ D' I _ _. exact (Keep g D' I).
      * split; [rewrite <- D; apply get_reg_range|]. split.
        -- unfold save_aux, slot_address. now rewrite bytes_set_bytes, D, B, U.
        -- split; [exact Map|]. split; [exact U|]. repeat split.
Qed.
