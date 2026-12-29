(** An atomic pointer load asks the runtime for both words of
    the pointer. The allocator keeps the addition and the
    checked load separate. We follow the pointer through its
    intermediate home, the helper call and the destination
    chosen for the result. *)

From Stdlib Require Import String ZArith List Bool.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Nanofil Require Validate.
From Backend Require Fuse.
From Backend Require Import Text Asm Plan Layout EmitInst Regs Amd64Survives Amd64Word Amd64Memory
  Amd64Machine Amd64Frame Amd64Layout Amd64Checks Amd64Access Amd64Flow
  Amd64IR Amd64Pair Amd64Shadow Amd64PointerLoad Amd64Origin Amd64Atomic
  Amd64AtomicSlot Amd64AtomicAccess Amd64ReusedCheck Amd64PointerSpan
  Amd64Covering Amd64AllocatedHome Amd64AllocatedCheck Amd64AllocatedPair
  Amd64AllocatedPointerLoad Amd64Callee Amd64AllocatedAtomicLoad
  Amd64FlightHome Amd64FlightMemory Amd64FlightSeparate Amd64FlightStore.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The atomic read

    The [[flight]] writes only frame slots. This keeps the
    object and any box in its [[aux]] array intact. The helper
    contract applies to that stable representation. *)

Definition atomic_read_instruction d side n rights al dst :=
  PInst (FFused (aligned_check side n rights al)
    (ALoadPointer dst 0 Validate.atomic_load_effects (AtValue (Tmp d)))).

Definition flight_read_agreement rc b i p d delta side n rights al dst :=
  let cx := rc_cx rc in
  let pi := atomic_read_instruction d side n rights al dst in
  let lines := reinst_lines rc b (EPlain (i+1) pi) in
  let add := add_lines rc p d delta in
  forall rt hs s ge cfg rest j e m q earlier a base c l root out slot origin symbols,
    let addr := raw_address a delta in
    let x := loaded_ptr m addr in
    let lower := native_lower symbols (ptr_cap x) in
    let e1 := put d (WPtr (mkPtr addr c)) e in
    let e2 := put q (WPtr (mkPtr addr c)) e1 in
    supported_check n al -> covers_operand Validate.XPtr Read n rights al ->
    lookup p e = Some (WPtr (mkPtr a c)) ->
    (match side with
     | None => True
     | Some _ => exists old, lookup earlier e1 = Some (WPtr (mkPtr old c))
     end) ->
    frame_encodable cx -> frame_placed cx s ->
    allocated_pointer rc s p a base -> pointer_destination rc d l root ->
    key_pm_loc rc (KTmp p) <> Some (PmSlot root) ->
    header_clear cx s base -> heap_operand cx s m addr n base c side ->
    (access_res m addr c n rights al = Some ok ->
      call_origin rt cx origin /\ pointer_destination rc dst out slot /\
      atomic_slot cx s m base addr symbols /\
      forall u, run_flow rt hs add s = Some (None,u,[]) ->
        flight_home rc s u d l root addr base ->
        atomic_load_contract rt cx u addr base origin) ->
    let first := aligned_test d q earlier side n rights al in
    let raw := Let dst P (RawLoadPointer 0 Validate.atomic_load_effects) [Tmp q] in
    separate_agreement ge cfg b rest j e m p d delta first raw rt hs rc s l root addr base
      lines (access_res m addr c n rights al) (failure_label_aligned cx n rights al)
      (at_code cfg b rest j (put dst (WPtr x) e2) m)
      (fun u t trace => exists call ret,
        trace = [(atomic_load_symbol,call)] /\
        atomic_load_args cx u addr base origin call /\ callee_preserved u call /\
        call_helper rt atomic_load_symbol call = Some ret /\
        restored_slots cx u ret /\ allocated_load_result rc ret t dst out slot (ptr_addr x) lower /\
        atomic_slot cx t m base addr symbols).

Lemma flight_atomic_read_correct rc b i p d delta side n rights al dst :
  let cx := rc_cx rc in
  slots_laid_out cx -> origin_layout cx ->
  flight_read_agreement rc b i p d delta side n rights al dst.
Proof.
  intros cx L O rt hs s ge cfg rest j e m q earlier a base c l root out slot origin symbols
    addr x lower e1 e2 N Cover Input Prior E F Ptr Home Apart Clear Heap Valid first raw.
  refine (separate_access ge cfg b rest j e m p d delta q earlier side n rights al raw
            rt hs rc s l root a base c _ _ _ Input Prior L E F Ptr Home Apart Clear Heap _).
  intros u Run Written Env Placed Now Operand.
  assert (Ready : access_res m addr c n rights al = Some ok ->
    origin_layout cx /\ call_origin rt cx origin /\ pointer_destination rc dst out slot /\
    stable_shadow cx u m base addr (ptr_addr x) lower /\ atomic_load_contract rt cx u addr base origin).
  { intro Pass. destruct (Valid Pass) as [Link [Dest [[Same Slot] Helper]]].
    pose proof (flight_home_keeps_words _ _ _ _ _ _ _ _ L Written) as Keep.
    destruct (atomic_pair_kept _ _ _ _ _ _ _ Keep Slot) as [_ [_ Shadow]].
    exact (conj O (conj Link (conj Dest (conj (conj Same Shadow) (Helper u Run Written))))). }
  pose proof (allocated_atomic_load_pair ge cfg b rest j e1 m d q earlier side dst rt
    (advance hs (add_lines rc p d delta)) rc (i+1) u addr base c symbols origin out slot
    n rights al N Cover Env L E Placed Now Operand Ready nm_empty Fuse.proofs_empty) as Pair.
  set (ac := ALoadPointer dst 0 Validate.atomic_load_effects (AtValue (Tmp d))).
  assert (Select : Fuse.proven_access Fuse.Heap raw q (AtValue (Tmp d)) = Some ac).
  { unfold raw. cbn [Fuse.proven_access]. unfold name_eqb. now rewrite term_eqb_refl. }
  unfold emitted_allocated_pair in Pair.
  rewrite select_check, (fuse_check_access _ _ _ _ _ _ _ _ _ _ N Select eq_refl) in Pair.
  exact Pair.
Qed.

(** We find both instructions in the same function. The call
    that reads the pointer makes this a framed function even
    when the check fails at run time. *)
Theorem allocated_flight_atomic_read sy f plan code block p d delta side n rights al dst
    before after :
  let pi := atomic_read_instruction d side n rights al dst in
  let b := pb_label block in
  function_code_allocated sy f plan = Some code -> locals_sized plan ->
  In block (pl_blocks plan) ->
  pb_insts block = before ++ separate_add p d delta :: pi :: after ->
  exists rc i pre mid post,
    code = pre ++ rentry_lines rc (entry_plan f plan) ++ mid ++
           add_lines rc p d delta ++ reinst_lines rc b (EPlain (i+1) pi) ++ post /\
    rc_framed rc = true /\ slots_laid_out (rc_cx rc) /\ origin_layout (rc_cx rc) /\
    flight_read_agreement rc b i p d delta side n rights al dst.
Proof.
  intros pi b Run Sized Block Inst.
  destruct (separate_call_code sy f plan code block p d delta (aligned_check side n rights al)
    _ before after Run Block Inst (atomic_read_calls _ _ _))
    as [rc [i [start [body [post [Eq [Layout [_ Calls]]]]]]]].
  destruct (Layout Sized) as [L O].
  exists rc, i, start, body, post. split; [exact Eq|]. split.
  - apply Calls. intro ctx. apply existsb_exists. exists (ins0 "call" [plt atomic_load_symbol]).
    split; [|reflexivity].
    destruct side; cbn [reinst_lines rpinst_lines aligned_check access_place];
      apply in_or_app; right; apply in_or_app; right; apply in_or_app; left;
      cbn [Validate.atomic_load_effects flat_map pointer_load_effect];
      rewrite !in_app_iff; cbn [In]; tauto.
  - split; [exact L|]. split; [exact O|]. now apply flight_atomic_read_correct.
Qed.
