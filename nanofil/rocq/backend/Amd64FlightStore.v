(** An ordinary or atomic pointer store can call the runtime.
    The allocator gives the preceding pointer addition a home
    so the store can reload its operand after each call. We
    relate the two emitted instructions to the three IR steps
    that compute, check and use the pointer. *)

From Stdlib Require Import ZArith List Bool.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Nanofil Require Validate.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Frame Amd64Layout Amd64Checks Amd64Flow Amd64Origin
  Amd64Access Amd64IR Amd64Pair Amd64Shadow Amd64PointerStore Amd64ReusedCheck
  Amd64PointerSpan Amd64Covering Amd64AllocatedHome Amd64AllocatedCheck
  Amd64AllocatedPointerLoad Amd64Callee Amd64Survives Amd64AllocatedOrigin
  Amd64FunctionStore Amd64FlightAdd Amd64FlightPair Amd64FlightSeparate
  Amd64FlightHome Amd64FlightMemory.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Running the addition first

    The [[flight]] can write frame slots even on a path that
    later traps. We describe these writes separately. The check
    starts in the resulting state, so a rejection leaves those
    slots as the addition wrote them. *)

Definition separate_agreement ge cfg b rest j e m p d delta first raw rt hs rc s
    l root addr base lines verdict failure next post :=
  let add := add_lines rc p d delta in
  exists u, run_flow rt hs add s = Some (None,u,[]) /\
    flight_home rc s u d l root addr base /\
    agree verdict (three_steps ge (at_code cfg b (flight_add p d delta :: first :: raw :: rest)
                                             j e m))
      (run_flow rt hs (add ++ lines) s) u failure next (post u).

Lemma separate_access ge cfg b rest j e m p d delta q earlier side n rights al raw
    rt hs rc s l root a base c lines next post :
  let cx := rc_cx rc in
  let addr := raw_address a delta in
  let e1 := put d (WPtr (mkPtr addr c)) e in
  let add := add_lines rc p d delta in
  let first := aligned_test d q earlier side n rights al in
  let verdict := access_res m addr c n rights al in
  let failure := failure_label_aligned cx n rights al in
  lookup p e = Some (WPtr (mkPtr a c)) ->
  (match side with
   | None => True
   | Some _ => exists old, lookup earlier e1 = Some (WPtr (mkPtr old c))
   end) ->
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  allocated_pointer rc s p a base -> pointer_destination rc d l root ->
  key_pm_loc rc (KTmp p) <> Some (PmSlot root) ->
  header_clear cx s base -> heap_operand cx s m addr n base c side ->
  (forall u, run_flow rt hs add s = Some (None,u,[]) ->
    flight_home rc s u d l root addr base -> test_inputs e1 d earlier side addr c ->
    frame_placed cx u -> allocated_pointer rc u d addr base ->
    heap_operand cx u m addr n base c side ->
    agree verdict (two_steps ge (at_code cfg b (first :: raw :: rest) j e1 m))
      (run_flow rt (advance hs add) lines u) u failure next (post u)) ->
  separate_agreement ge cfg b rest j e m p d delta first raw rt hs rc s
    l root addr base lines verdict failure next post.
Proof.
  intros cx addr e1 add first verdict failure Input Prior L E F Ptr Dest Apart H Heap Access.
  destruct (separate_add_correct rt hs rc s p d a delta base l root L E F Ptr Dest Apart)
    as [u [Run Home]]. fold addr in Home.
  destruct (flight_home_frame _ _ _ _ _ _ _ _ Home) as [BP M].
  exists u. split; [exact Run|]. split; [exact Home|].
  unfold three_steps. rewrite (flight_add_step _ _ _ _ _ _ _ _ _ _ _ _ Input).
  rewrite run_flow_app, Run, record_empty.
  apply (Access u Run Home).
  - split; [|exact Prior]. unfold e1. rewrite lookup_put_name.
    unfold name_eqb. now rewrite term_eqb_refl.
  - exact (frame_placed_preserved _ _ _ F BP M).
  - exact (flight_home_pointer _ _ _ _ _ _ _ _ L Home).
  - exact (flight_home_operand _ _ _ _ _ _ _ _ _ _ _ _ L Home H Heap).
Qed.

(** ## Storing through the new pointer

    The source of a store may be the new pointer itself. If
    the store writes a different value, we show that the
    addition preserves its address and lower bound. Only a
    successful [[check]] needs a runtime contract. *)

Definition flight_store_agreement rc b i p d delta atomic side n rights al v :=
  let cx := rc_cx rc in
  let pi := store_instruction atomic d side n rights al v in
  let lines := reinst_lines rc b (EPlain (i+1) pi) in
  let add := add_lines rc p d delta in
  forall rt hs s ge cfg rest j e m q earlier a base c l root thread origin x symbols off marking,
    let addr := raw_address a delta in
    let e1 := put d (WPtr (mkPtr addr c)) e in
    let e2 := put q (WPtr (mkPtr addr c)) e1 in
    let lower := native_lower symbols (ptr_cap x) in
    supported_check n al -> covers_operand Validate.XPtr Write n rights al ->
    lookup p e = Some (WPtr (mkPtr a c)) ->
    (match side with
     | None => True
     | Some _ => exists old, lookup earlier e1 = Some (WPtr (mkPtr old c))
     end) ->
    frame_encodable cx -> frame_placed cx s ->
    allocated_pointer rc s p a base -> pointer_destination rc d l root ->
    key_pm_loc rc (KTmp p) <> Some (PmSlot root) ->
    header_clear cx s base -> heap_operand cx s m addr n base c side ->
    call_origin rt cx origin -> read_at S64 (bytes s) (origin_address cx s) = origin ->
    (access_res m addr c n rights al = Some ok ->
      value_x ge e2 P v = Some (WPtr x) /\
      flight_source rc s d l root addr base v (ptr_addr x) lower /\
      (atomic = false -> encodable_cap symbols (ptr_cap x)) /\
      forall u, run_flow rt hs add s = Some (None,u,[]) ->
        flight_home rc s u d l root addr base ->
        store_runtime atomic rt rc u m d addr base origin thread v lower (ptr_addr x) off marking) ->
    let first := aligned_test d q earlier side n rights al in
    let raw := RawStorePointer 0 v (Tmp q) (store_protocol atomic) in
    separate_agreement ge cfg b rest j e m p d delta first raw rt hs rc s l root addr base
      lines (access_res m addr c n rights al) (failure_label_aligned cx n rights al)
      (at_code cfg b rest j e2 (if atomic then store_atomic m addr x else stored_mem m addr x))
      (fun u => store_observation atomic rt cx u m addr base c origin thread x symbols off marking).

Lemma flight_store_correct rc b i p d delta atomic side n rights al v :
  let cx := rc_cx rc in
  slots_laid_out cx -> origin_layout cx -> survives_call rc d -> source_survives_call rc v ->
  flight_store_agreement rc b i p d delta atomic side n rights al v.
Proof.
  intros cx L O Dest Val rt hs s ge cfg rest j e m q earlier a base c l root thread
    origin x symbols off marking addr e1 e2 lower N Cover Input Prior E F Ptr Home Apart
    Clear Heap Link Saved Valid first raw.
  refine (separate_access ge cfg b rest j e m p d delta q earlier side n rights al raw
            rt hs rc s l root a base c _ _ _ Input Prior L E F Ptr Home Apart Clear Heap _).
  intros u Run Written Env Placed Now Operand.
  pose proof (flight_home_origin _ _ _ _ _ _ _ _ O Written) as Origin.
  rewrite Saved in Origin.
  refine (agree_at_store atomic rt (advance hs (add_lines rc p d delta)) rc b (i+1) u
    d side n rights al v thread origin L E Dest Val Link Origin
    ge cfg rest j e1 m q earlier addr base c x symbols off marking N Cover Env Placed Now Operand _).
  intro Pass. destruct (Valid Pass) as [Value [Source [Cap Helpers]]].
  exact (conj Value (conj (flight_home_source _ _ _ _ _ _ _ _ _ _ _ L Written Source)
                           (conj Cap (Helpers u Run Written)))).
Qed.

(** We locate the addition and the store together in the
    allocated function. The same allocation supplies the frame
    layout and protects both operands across helper calls. *)
Theorem allocated_flight_store sy f plan code block p d delta atomic side n rights al v
    before after :
  let pi := store_instruction atomic d side n rights al v in
  let b := pb_label block in
  function_code_allocated sy f plan = Some code -> locals_sized plan ->
  In block (pl_blocks plan) ->
  pb_insts block = before ++ separate_add p d delta :: pi :: after ->
  exists rc i pre mid post,
    code = pre ++ link_lines (rc_cx rc) false ++ mid ++
           add_lines rc p d delta ++ reinst_lines rc b (EPlain (i+1) pi) ++ post /\
    rc_framed rc = true /\ survives_call rc d /\ source_survives_call rc v /\
    slots_laid_out (rc_cx rc) /\ origin_layout (rc_cx rc) /\
    flight_store_agreement rc b i p d delta atomic side n rights al v.
Proof.
  intros pi b Run Sized Block Inst.
  destruct (separate_call_code sy f plan code block p d delta (aligned_check side n rights al)
    _ before after Run Block Inst (store_pointer_calls _ _ _ _))
    as [rc [i [start [body [post [Eq [Layout [Saved Calls]]]]]]]].
  destruct (Layout Sized) as [L O]. specialize (Saved eq_refl).
  assert (Frame : rc_framed rc = true).
  { apply Calls. intro ctx. apply pointer_store_calls. destruct atomic; [right|left]; now left. }
  assert (Dest : survives_call rc d).
  { apply Saved. cbn [pinst_uses finst_uses access_uses]. apply in_or_app. right. now left. }
  assert (Val : source_survives_call rc v).
  { destruct v; [apply Saved; now left|exact I|exact I]. }
  destruct (entry_links rc (entry_plan f plan) Frame) as [pre [rest Link]].
  exists rc, i, (start ++ pre), (rest ++ body), post. split.
  - rewrite Eq, Link. now rewrite !app_assoc.
  - split; [exact Frame|]. split; [exact Dest|]. split; [exact Val|].
    split; [exact L|]. split; [exact O|]. now apply flight_store_correct.
Qed.
