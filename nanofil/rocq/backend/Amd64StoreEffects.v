(** A non-atomic pointer store first obtains an [[aux]] array and
    runs a write barrier if needed. Either step may call the runtime.
    The code then reloads the destination and the value from the
    frame before writing the [[lower]] bound and the address.

    We compose these steps from the state just after a successful
    access check. The result describes the calls, the surviving
    frame slots and the bytes a later pointer load will read. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Nanofil Require Import Term Syntax Values Memory.
From Backend Require Import Asm Plan Layout EmitInst Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Frame Amd64Checks Amd64Flight Amd64Reload
  Amd64Flow Amd64Aux Amd64Ensure Amd64Barrier Amd64Shadow Amd64Publish
  Amd64Published Amd64StoreFrame Amd64StoreContracts.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Before the barrier

    Both paths save the array address in the same slot. We keep
    the state just before that save because it determines the
    marking flag that the barrier will observe. *)

Local Lemma store_ensure rt hs cx b index s m p a base r ro v lower thread off marking extra :
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  get_reg S64 RCX s = base -> 16 <= base < 2 ^ 48 ->
  store_requirements_for rt cx s m p a base r ro v lower thread off marking extra ->
  exists mid aux u trace,
    run_flow rt hs (pointer_store_effect cx b index v (Tmp p) AuxEnsure) s =
      Some (None, u, trace) /\
    saved_through rt trace s u /\ 0 <= aux < size_modulus S64 /\ store_frame cx s u off aux /\
    bytes u = saved_bytes mid off aux /\ mapped u = mapped mid /\
    regs u RBP = regs mid RBP /\
    (slot_address off mid + 8 <= base - 16 \/ r_end r <= slot_address off mid) /\
    barrier_contract rt cx mid m base r ro a aux lower thread off marking extra /\
    if aux_address (bytes s) base =? 0 then
      exists call ret, trace = [(ensure_helper, call)] /\
        ensure_arguments s call thread base /\ call_helper rt ensure_helper call = Some ret /\
        bytes mid = bytes ret
    else trace = [] /\ bytes mid = bytes s.
Proof.
  intros L E F C Low [O T _ _ _ Gap Mapped Existing Allocate].
  set (post := fun t => helper_frame cx s t /\
         barrier_contract rt cx t m base r ro a (get_reg S64 RAX t) lower thread off marking extra).
  assert (Contract : aux_address (bytes s) base = 0 ->
    forall call, ensure_arguments s call thread base ->
      exists ret, call_helper rt ensure_helper call = Some ret /\ frame_placed cx ret /\ post ret).
  { intros Zero call Args. destruct (Allocate Zero call Args) as [ret [H [Same Ready]]].
    exists ret. split; [exact H|]. split; [exact (proj1 (proj2 Same))|]. now split. }
  destruct (ensure_correct rt hs cx b index v (Tmp p) s base thread off post
              L E F C Low Mapped T O Contract)
    as [mid [aux [u [trace [Run [Keep [Range [B [M [R Path]]]]]]]]]].
  exists mid, aux, u, trace. split; [exact Run|]. split; [exact Keep|]. split; [exact Range|].
  destruct (aux_address (bytes s) base =? 0) eqn:Zero.
  - destruct Path as [[Same Ready] [-> [call [Trace [Args Return]]]]].
    split; [exact (store_frame_save _ _ _ _ _ _ Same R M B)|].
    split; [exact B|]. split; [exact M|]. split; [exact R|]. split.
    + unfold slot_address. now rewrite (proj1 Same).
    + split; [exact Ready|]. exists call, mid. auto.
  - destruct Path as [-> [-> ->]]. apply Z.eqb_neq in Zero.
    assert (Same : helper_frame cx s s) by (split; [reflexivity|auto]).
    split; [exact (store_frame_save _ _ _ _ _ _ Same R M B)|].
    split; [exact B|]. split; [exact M|]. split; [exact R|]. split; [exact Gap|].
    split; [now apply Existing|auto].
Qed.

(** The scratch slot cannot affect the marking flag. A null lower
    bound skips the read even when the flag has no mapping. *)
Local Lemma marking_after_save rt cx mid m base r ro a aux lower thread off marking extra :
  barrier_contract rt cx mid m base r ro a aux lower thread off marking extra ->
  barrier_needed (saved_bytes mid off aux) lower marking =
  barrier_needed (bytes mid) lower marking.
Proof.
  intros [_ Flag _ _]. unfold barrier_needed.
  destruct (lower =? 0) eqn:Zero; [reflexivity|].
  apply Z.eqb_neq in Zero. destruct (Flag Zero) as [_ [_ [_ Gap]]].
  unfold saved_bytes. now rewrite read_write_at_apart by exact Gap.
Qed.

(** The marking flag can change during allocation. The second test
    therefore uses the state after the first helper has returned. *)
Local Lemma store_barrier rt hs cx b index s mid u m p a base r ro v lower
    aux thread off marking extra :
  slots_laid_out cx -> frame_encodable cx -> slot cx KAux = Some off ->
  slot cx KAux <> slot cx KThread -> thread_slot cx s thread ->
  0 <= lower < size_modulus S64 ->
  run_check hs (lower_load cx v "rsi") u = Some (None,set_reg S64 RSI lower u) ->
  store_frame cx s u off aux ->
  bytes u = saved_bytes mid off aux -> mapped u = mapped mid ->
  regs u RBP = regs mid RBP ->
  (slot_address off mid + 8 <= base - 16 \/ r_end r <= slot_address off mid) ->
  barrier_contract rt cx mid m base r ro a aux lower thread off marking extra ->
  exists w trace,
    run_flow rt hs (pointer_store_effect cx b index v (Tmp p) LowerBarrier) u =
      Some (None, w, trace) /\
    saved_through rt trace u w /\ store_frame cx s w off aux /\ publish_space cx w m base r ro a aux /\ extra w aux /\
    if barrier_needed (bytes mid) lower marking then
      exists call, trace = [(barrier_helper, call)] /\
        get_reg S64 RDI call = thread /\ get_reg S64 RSI call = lower
    else trace = [].
Proof.
  intros L E O D T Bounds Load Frame B M R Gap Contract.
  pose proof (marking_after_save _ _ _ _ _ _ _ _ _ _ _ _ _ _ Contract) as Flag.
  destruct Contract as [Space Mark Skip Return].
  pose proof (proj1 (proj2 Frame)) as F.
  pose proof (store_frame_thread _ _ _ _ _ _ L O Frame D T) as Thread.
  set (post := fun t => helper_frame cx u t /\ publish_space cx t m base r ro a aux /\ extra t aux).
  assert (Symbol : lower <> 0 -> symbol_address rt marking_symbol = Some marking /\
                       0 <= marking < size_modulus S64 /\ accessible S32 marking u = true).
  { intros N. destruct (Mark N) as [Sym [Range [Mapped _]]].
    split; [exact Sym|]. split; [exact Range|]. unfold accessible. now rewrite M. }
  assert (Slow : barrier_needed (bytes u) lower marking = true ->
    forall call, bytes call = bytes u -> mapped call = mapped u -> regs call RBP = regs u RBP ->
      get_reg S64 RDI call = thread -> get_reg S64 RSI call = lower ->
      exists t, call_helper rt barrier_helper call = Some t /\ post t).
  { intros H call Bytes Map BP A I. rewrite B, Flag in H.
    destruct (Return H call (eq_trans Bytes B) (eq_trans Map M) (eq_trans BP R) A I)
      as [t [Run [Same Ready]]].
    exists t. split; [exact Run|]. split; [|exact Ready].
    unfold helper_frame in Same. now rewrite BP, Bytes in Same. }
  destruct (lower_barrier_correct rt cx b index u v (Tmp p) lower marking thread
    post hs L E F Bounds Load Symbol (fun _ => Thread) Slow) as [w [trace [Run [Keep Path]]]].
  exists w, trace. split; [exact Run|]. split; [exact Keep|].
  fold (barrier_needed (bytes u) lower marking) in Path. rewrite B, Flag in Path.
  destruct (barrier_needed (bytes mid) lower marking) eqn:Need.
  - destruct Path as [[Same [Ready More]] Trace].
    split; [eapply store_frame_keep; eassumption|]. auto.
  - destruct Path as [Trace [Bytes [Map BP]]].
    assert (Same : helper_frame cx u w).
    { split; [exact BP|]. split; [eapply frame_placed_preserved; eassumption|].
      intros. now rewrite Bytes, B. }
    split; [eapply store_frame_keep; eassumption|].
    rewrite M in Map. rewrite R in BP.
    split; [exact (publish_space_save _ _ _ _ _ _ _ _ _ _ Gap BP Map Bytes Space)|].
    split; [exact (Skip eq_refl w Bytes Map BP)|exact Trace].
Qed.

(** The stack and register emitters agree up to the point where
    they reload the addresses. Both obtain the lower from the same
    root. Each caller shows that the root survives the first call. *)
Definition prepare_lines cx b index v p :=
  pointer_store_effect cx b index v (Tmp p) AuxEnsure ++
  pointer_store_effect cx b index v (Tmp p) LowerBarrier.

Theorem store_prepare rt hs cx b index s m p a base r ro v lower thread off marking extra :
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  get_reg S64 RCX s = base -> 16 <= base < 2 ^ 48 ->
  0 <= lower < size_modulus S64 ->
  store_requirements_for rt cx s m p a base r ro v lower thread off marking extra ->
  (forall u aux flags, store_frame cx s u off aux ->
     run_check flags (lower_load cx v "rsi") u = Some (None,set_reg S64 RSI lower u)) ->
  exists w aux trace,
    run_flow rt hs (prepare_lines cx b index v p) s = Some (None,w,trace) /\
    store_trace rt s base thread lower marking trace /\ saved_through rt trace s w /\
    0 <= aux < size_modulus S64 /\ store_frame cx s w off aux /\
    publish_space cx w m base r ro a aux /\ extra w aux.
Proof.
  intros L E F C Low Value Require Load.
  destruct (store_ensure rt hs cx b index _ _ _ _ _ _ _ _ _ _ _ _ _ L E F C Low Require)
    as [mid [aux [u [first [Ensure [S1 [Range [Frame [B [M [R [Gap [Contract Before]]]]]]]]]]]]].
  destruct Require as [O T D _ _ _ _ _ _].
  set (next := advance hs (pointer_store_effect cx b index v (Tmp p) AuxEnsure)).
  destruct (store_barrier rt next cx b index s mid u m p a base r ro v lower aux
              thread off marking extra L E O D T Value (Load u aux next Frame)
              Frame B M R Gap Contract)
    as [w [second [Barrier [S2 [Fw [Space [Extra After]]]]]]].
  exists w, aux, (first ++ second). split.
  - exact (flow_continue rt hs _ _ _ _ _ _ _ _ Ensure Barrier).
  - split; [exists (bytes mid), first, second; auto|].
    split; [exact (saved_through_app _ _ _ _ _ _ S1 S2)|]. auto.
Qed.

(** ## Reloading and writing the pointer

    Both calls are now behind us. The two pointers can be recovered
    from their slots even if the calls changed all scratch registers.
    We use the address saved between the calls for the shadow write. *)

(** Saving the aux pointer and publishing the two words account
    for every change to the frame, object and shadow slot. This
    argument is independent of where the addresses were kept. *)
Lemma store_finished cx s w t m a base r ro addr symbols c off aux :
  encodable_cap symbols c -> 0 <= addr < size_modulus S64 ->
  store_frame cx s w off aux -> publish_space cx w m base r ro a aux ->
  bytes t = write_at S64 (write_at S64 (bytes w) (aux + (a - base)) (native_lower symbols c))
                a addr ->
  mapped t = mapped w -> regs t RBP = regs w RBP ->
  store_result cx s t m a base r ro addr symbols c off.
Proof.
  intros Cap Address Frame Space B M R. pose proof (proj1 (proj2 Frame)) as F.
  exists aux. split.
  - apply (store_frame_keep cx s w t off aux Frame).
    split; [exact R|]. split; [exact (frame_placed_preserved _ _ _ F R M)|].
    exact (published_frame _ _ _ _ _ _ _ _ _ _ _ Space B).
  - split; [exact (proj2 (published_header _ _ _ _ _ _ _ _ _ _ _ Space B M))|].
    exact (published_correct _ _ _ _ _ _ _ _ _ _ _ _ Space Cap
             Address B M R).
Qed.

Local Lemma store_publish rt hs cx b index s w m p a base r ro v addr symbols c off aux :
  slots_laid_out cx -> frame_encodable cx -> slot cx KAux = Some off ->
  away_from_flight cx p KAux -> source_away_from_aux cx v ->
  pointer_slot cx s p a base -> stored_pointer cx s v addr (native_lower symbols c) ->
  encodable_cap symbols c -> 0 <= aux < size_modulus S64 ->
  store_frame cx s w off aux -> publish_space cx w m base r ro a aux ->
  exists t, run_flow rt hs (flat_map (pointer_store_effect cx b index v (Tmp p))
              [RootedReload; LowerWrite; AddressWrite]) w = Some (None, t, []) /\
    bytes t = write_at S64 (write_at S64 (bytes w) (aux + (a - base)) (native_lower symbols c))
                a addr /\
    mapped t = mapped w /\ regs t RBP = regs w RBP /\
    store_result cx s t m a base r ro addr symbols c off.
Proof.
  intros L E O D N Dest Value Cap Range Frame Space.
  pose proof (store_frame_pointer _ _ _ _ _ _ _ _ L O Frame D Dest) as P.
  pose proof (store_frame_source _ _ _ _ _ _ _ _ L O Frame N Value) as V.
  pose proof (store_frame_aux _ _ _ _ _ L O Frame Range) as Saved.
  pose proof (proj1 (proj2 Frame)) as F.
  destruct (publish_correct rt cx b index w p a base aux v addr (native_lower symbols c) hs
              L E F P Saved V (publish_ready _ _ _ _ _ _ _ _ Space)
              (publish_shadow_mapped _ _ _ _ _ _ _ _ Space)
              (publish_shadow_range _ _ _ _ _ _ _ _ Space))
    as [t [Run [B [M Keep]]]].
  assert (R : regs t RBP = regs w RBP) by (apply Keep; discriminate).
  exists t. split; [exact Run|]. split; [exact B|]. split; [exact M|]. split; [exact R|].
  exact (store_finished _ _ _ _ _ _ _ _ _ _ _ _ _ _ Cap
           (proj1 (stored_pointer_range _ _ _ _ _ Value)) Frame Space B M R).
Qed.

(** The optional postcondition concerns the same two writes. This
    lets us account for other shadow slots when the caller provides
    the additional facts about the layout of the array and boxes. *)
Local Theorem store_effects_with rt hs cx b index s m p a base r ro v addr symbols c
    thread off marking extra (post : machine -> Prop) :
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  get_reg S64 RCX s = base -> 16 <= base < 2 ^ 48 ->
  pointer_slot cx s p a base -> stored_pointer cx s v addr (native_lower symbols c) ->
  encodable_cap symbols c ->
  store_requirements_for rt cx s m p a base r ro v (native_lower symbols c)
                         thread off marking extra ->
  (forall w aux t, publish_space cx w m base r ro a aux -> extra w aux ->
     bytes t = write_at S64 (write_at S64 (bytes w) (aux + (a - base)) (native_lower symbols c))
                 a addr ->
     mapped t = mapped w -> regs t RBP = regs w RBP -> post t) ->
  exists t trace,
    run_flow rt hs (flat_map (pointer_store_effect cx b index v (Tmp p))
                [AuxEnsure; LowerBarrier; RootedReload; LowerWrite; AddressWrite]) s =
      Some (None, t, trace) /\
    store_trace rt s base thread (native_lower symbols c) marking trace /\
    store_result cx s t m a base r ro addr symbols c off /\ post t.
Proof.
  intros L E F C Low Dest Value Cap Require More.
  pose proof Require as [O T D P V _ _ _ _].
  assert (Load : forall u aux flags, store_frame cx s u off aux ->
    run_check flags (lower_load cx v "rsi") u =
      Some (None,set_reg S64 RSI (native_lower symbols c) u)).
  { intros u aux flags Frame. apply (stored_lower_load cx u v addr _ flags L E (proj1 (proj2 Frame))).
    exact (store_frame_source _ _ _ _ _ _ _ _ L O Frame V Value). }
  destruct (store_prepare rt hs cx b index s m p a base r ro v _ thread off marking extra
              L E F C Low (proj2 (stored_pointer_range _ _ _ _ _ Value)) Require Load)
    as [w [aux [trace [Prepare [Calls [_ [Range [Fw [Space Extra]]]]]]]]].
  set (final := advance hs (prepare_lines cx b index v p)).
  destruct (store_publish rt final cx b index _ _ _ _ _ _ _ _ _ _ _ _ _ _
              L E O P V Dest Value Cap Range Fw Space)
    as [t [Write [Bytes [Mapped [BP Result]]]]].
  exists t, trace. split.
  - cbn [flat_map]. rewrite app_assoc. fold (prepare_lines cx b index v p).
    rewrite <- (app_nil_r trace). eapply flow_continue; [exact Prepare|exact Write].
  - split; [exact Calls|]. split; [exact Result|]. exact (More w aux t Space Extra Bytes Mapped BP).
Qed.

(** The emitted sequence stores the address and the capability that
    the IR prescribes. The recorded helper calls appear in program
    order, and each occurs only on the path that needs it. *)
Theorem store_effects_correct rt hs cx b index s m p a base r ro v addr symbols c
    thread off marking :
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  get_reg S64 RCX s = base -> 16 <= base < 2 ^ 48 ->
  pointer_slot cx s p a base -> stored_pointer cx s v addr (native_lower symbols c) ->
  encodable_cap symbols c ->
  store_requirements rt cx s m p a base r ro v (native_lower symbols c) thread off marking ->
  exists t trace,
    run_flow rt hs (flat_map (pointer_store_effect cx b index v (Tmp p))
                [AuxEnsure; LowerBarrier; RootedReload; LowerWrite; AddressWrite]) s =
      Some (None, t, trace) /\
    store_trace rt s base thread (native_lower symbols c) marking trace /\
    store_result cx s t m a base r ro addr symbols c off.
Proof.
  intros L E F C Low Dest Value Cap Require.
  destruct (store_effects_with rt hs cx b index s m p a base r ro v addr symbols c
              thread off marking _ (fun _ => True) L E F C Low Dest Value Cap Require
              ltac:(intros; exact I))
    as [t [trace [Run [Trace [Result _]]]]].
  exists t, trace. auto.
Qed.

(** ## Preserving the rest of the array

    A later access may use another offset in the same object.
    To reason about that load, the caller must know where the
    other shadow entries and any boxes they point to reside. *)

(** The two stores may overwrite the old shadow entry outright.
    Other entries must still represent their original capabilities
    when the runtime returns control to the generated code. *)
Definition other_entries m base r a symbols w aux :=
  (aux + (r_end r - base) <= base \/ r_end r <= aux) /\
  forall x, pointer_position base r x -> x <> a ->
    shadow_at w base x (native_lower symbols (aux_at m x)) /\
    box_away (read_at S64 (bytes w) (aux + (x - base))) a (aux + (a - base)).

(** With these additional facts, the entire array represents the
    updated IR shadow map at every aligned pointer position. *)
Theorem store_effects_array rt hs cx b index s m p a base r ro v addr symbols c
    thread off marking :
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  get_reg S64 RCX s = base -> 16 <= base < 2 ^ 48 -> a mod 8 = 0 ->
  pointer_slot cx s p a base -> stored_pointer cx s v addr (native_lower symbols c) ->
  encodable_cap symbols c ->
  store_requirements_for rt cx s m p a base r ro v (native_lower symbols c)
    thread off marking (other_entries m base r a symbols) ->
  let m' := store_aux (store_bytes m a 8 addr) a c in
  exists t trace,
    run_flow rt hs (flat_map (pointer_store_effect cx b index v (Tmp p))
                [AuxEnsure; LowerBarrier; RootedReload; LowerWrite; AddressWrite]) s =
      Some (None, t, trace) /\
    store_trace rt s base thread (native_lower symbols c) marking trace /\
    store_result cx s t m a base r ro addr symbols c off /\
    forall x, pointer_position base r x -> shadow_at t base x (native_lower symbols (aux_at m' x)).
Proof.
  intros L E F C Low Align Dest Value Cap Require m'.
  eapply (store_effects_with rt hs cx b index s m p a base r ro v addr symbols c
            thread off marking _ _ L E F C Low Dest Value Cap Require).
  intros w aux t Space [Gap Other] B M R.
  exact (published_array cx w t m base r ro a aux symbols addr c Space Cap
    (proj1 (stored_pointer_range _ _ _ _ _ Value)) B M R Align Gap Other).
Qed.
