(** We run a pointer load or store at a position reached by
    the [[interpreter]]. The [[check]] may compare one bound or
    both. On success we track the address and the [[capability]]
    together, including the calls that handle an atomic access.

    The check and the raw instruction form one instruction in
    the allocated block. A store or an atomic load always keeps
    its address calculation separate. For an ordinary load we
    require that the selector keep it separate as well. *)

From Stdlib Require Import List ZArith Bool.
From Nanofil Require Import Term Maps Syntax Cfg Values Memory Semantics Walk Runtime Single Chain.
From Nanofil Require Validate.
From Backend Require Import Asm Plan Abi Layout Regs EmitInst Amd64Word Amd64Memory
  Amd64Machine Amd64Frame Amd64Layout Amd64Checks Amd64Access Amd64Flow Amd64IR Amd64Pair
  Amd64PointerLoad Amd64PointerStore Amd64Shadow Amd64Origin Amd64Atomic Amd64AtomicAccess
  Amd64AtomicSlot Amd64ReusedCheck Amd64AllocatedHome Amd64AllocatedCheck Amd64Callee
  Amd64AllocatedPointerLoad Amd64AllocatedAtomicLoad Amd64AllocatedReload
  Amd64AllocatedPointerStore Amd64AllocatedOrigin Amd64Reload Amd64CheckedPlan
  Amd64FunctionStore Amd64Survives Amd64SelectedAccess
  Amd64CheckedSlice Amd64HalfReach Amd64ReachedInteger Amd64AllocatedDestination.
From Backend Require Fuse.
Import ListNotations.
Import InterpHull.P.I.RM.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Loading both words

    For an ordinary load the code resolves the [[aux]] entry
    before reading the address. An atomic load delegates both
    reads to one runtime helper. Both paths use the same pair of
    destination homes, which we recover from the allocation. *)

Definition load_protocol (atomic : bool) :=
  if atomic then Validate.atomic_load_effects else load_effects.

Definition load_runtime (atomic : bool) rt cx u m a base symbols origin :=
  let x := loaded_ptr m a in
  let lower := native_lower symbols (ptr_cap x) in
  if atomic then
    call_origin rt cx origin /\ stable_shadow cx u m base a (ptr_addr x) lower /\
    atomic_load_contract rt cx u a base origin
  else shadow_at u base a lower.

Definition load_observation (atomic : bool) rt rc u m a base d loc root symbols origin t trace :=
  let cx := rc_cx rc in
  let x := loaded_ptr m a in
  let lower := native_lower symbols (ptr_cap x) in
  let saved := fun s => allocated_load_result rc s t d loc root (ptr_addr x) lower in
  if atomic then exists call ret,
    trace = [(atomic_load_symbol,call)] /\
    atomic_load_args cx u a base origin call /\ callee_preserved u call /\
    call_helper rt atomic_load_symbol call = Some ret /\
    restored_slots cx u ret /\ saved ret /\ atomic_slot cx t m base a symbols
  else trace = [] /\ saved u.

Theorem reached_pointer_load md globals main args initial m fuel s0 cfg s l rest j
    p q earlier side n rights al d atomic sy pl code :
  let ge := mkGenv md globals InterpRuntime.free in
  let fr := c_frame cfg in
  let e := fr_env fr in
  let test := aligned_test p q earlier side n rights al in
  let raw := Let d P (RawLoadPointer 0 (load_protocol atomic)) [Tmp q] in
  let ac := ALoadPointer d 0 (load_protocol atomic) (AtValue (Tmp p)) in
  checked_module md -> In (IFunc main) md -> call_frame main args = Some initial ->
  InterpRuntime.ready s0 m -> mreachable ge (mkConfig initial [] m fuel,s0) (cfg,s) ->
  fr_doomed fr = None -> fr_at fr = Exec l (test :: raw :: rest) j ->
  (atomic = false -> requires_separate (plan_reads pl) p side ac) ->
  lower_function sy (fr_fn fr) = Some pl -> function_code_allocated sy (fr_fn fr) pl = Some code ->
  at_reached_access sy cfg pl code l side n rights al ac (fun rc lines =>
    let cx := rc_cx rc in
    let mem := c_mem cfg in
    exists loc root, pointer_destination rc d loc root /\
    forall rt hs u a base c symbols origin,
      lookup p e = Some (WPtr (mkPtr a c)) ->
      frame_encodable cx -> frame_placed cx u -> allocated_pointer rc u p a base ->
      heap_operand cx u mem a n base c None ->
      (access_res mem a c n rights al = Some ok ->
        load_runtime atomic rt cx u mem a base symbols origin) ->
      let out := put d (WPtr (loaded_ptr mem a)) (put q (WPtr (mkPtr a c)) e) in
      agree (access_res mem a c n rights al) (two_steps ge cfg)
        (run_flow rt hs lines u) u (failure_label_aligned cx n rights al)
        (at_code cfg l rest j out mem)
        (load_observation atomic rt rc u mem a base d loc root symbols origin)).
Proof.
  intros ge fr e test raw ac Md Main Call Ready Run Clear At Apart Lower Emit.
  assert (Select : Fuse.proven_access Fuse.Heap raw q (AtValue (Tmp p)) = Some ac).
  { cbn [raw Fuse.proven_access]. unfold name_eqb. rewrite term_eqb_refl.
    destruct atomic; reflexivity. }
  assert (Separate : requires_separate (plan_reads pl) p side ac).
  { destruct atomic; [right; left; discriminate|now apply Apart]. }
  destruct (reached_position md globals main args initial m fuel s0 cfg s l _ j
    Md Main Call Ready Run At) as [Fn [b [k [Block [_ [Here _]]]]]].
  assert (Member : In raw (b_insts b)).
  { rewrite <- (firstn_skipn k (b_insts b)). apply in_or_app. right.
    rewrite Here. right. now left. }
  refine (reached_separate md globals main args initial m fuel s0 cfg s l rest j
    p q earlier side n rights al raw ac Validate.XPtr Read sy pl code _
    Md Main Call Ready Run Clear At eq_refl Select eq_refl eq_refl Separate Lower Emit _).
  intros rc i Context Origin Slots N Cover Inputs cx mem.
  destruct (selected_let_destination md sy (fr_fn fr) pl rc b d _ _
    (proj1 Md) Fn Lower Context Block Member) as [loc [root Dest]].
  exists loc, root. split; [exact Dest|].
  intros rt hs u a base c symbols origin Ptr E F Home Obj Good.
  destruct (Inputs u a base c Ptr Obj) as [Env Operand].
  refine (Amd64ReachedInteger.current_pair ge cfg l rest j p q earlier side n rights al raw ac
    rt hs rc i u _ _ _ _ _ Clear At N Select eq_refl _).
  destruct atomic.
  - refine (allocated_atomic_load_pair ge cfg l rest j e mem p q earlier side d rt hs rc i u
      a base c symbols origin loc root n rights al N Cover Env Slots E F Home Operand _).
    intro Pass. destruct (Good Pass) as [Link Helpers]. exact (conj Origin (conj Link (conj Dest Helpers))).
  - refine (allocated_pointer_load_pair ge cfg l rest j e mem p q earlier side d rt hs rc i u
      a base c loc root symbols n rights al N Cover Env Slots E F Home Operand _).
    intro Pass. exact (conj Dest (Good Pass)).
Qed.

(** ## Storing both words

    We start the native run where the prologue links its frame.
    If the intervening code arrives at the store with the saved
    [[origin]] intact, we can compare the emitted store with the
    two actual IR steps. The source and runtime contracts matter
    only on a successful check. *)

Theorem reached_pointer_store md globals main args initial m fuel s0 cfg s l rest j
    p q earlier side n rights al v atomic sy pl code :
  let ge := mkGenv md globals InterpRuntime.free in
  let fr := c_frame cfg in
  let e := fr_env fr in
  let mem := c_mem cfg in
  let test := aligned_test p q earlier side n rights al in
  let raw := RawStorePointer 0 v (Tmp q) (store_protocol atomic) in
  let pi := store_instruction atomic p side n rights al v in
  checked_module md -> In (IFunc main) md -> call_frame main args = Some initial ->
  InterpRuntime.ready s0 m -> mreachable ge (mkConfig initial [] m fuel,s0) (cfg,s) ->
  fr_doomed fr = None -> fr_at fr = Exec l (test :: raw :: rest) j ->
  lower_function sy (fr_fn fr) = Some pl -> function_code_allocated sy (fr_fn fr) pl = Some code ->
  exists rc i pre mid post,
    let cx := rc_cx rc in
    let link := link_lines cx false in
    let store := reinst_lines rc l (EPlain i pi) in
    code = pre ++ link ++ mid ++ store ++ post /\
    forall rt hs entry thread origin,
      frame_encodable cx -> frame_placed cx entry -> call_origin rt cx origin ->
      get_reg S64 RDI entry = thread -> top_access cx entry thread ->
      exists u, run_flow rt hs link entry = Some (None,u,[]) /\
        linked_frame cx entry u thread origin /\
        forall t prior,
          run_flow rt (advance hs link) mid u = Some (None,t,prior) ->
          read_at S64 (bytes t) (origin_address cx t) =
          read_at S64 (bytes u) (origin_address cx u) ->
          let next := advance (advance hs link) mid in
          run_flow rt hs (link ++ mid ++ store) entry =
            record_calls prior (run_flow rt next store t) /\
          forall a base c x symbols off marking,
            lookup p e = Some (WPtr (mkPtr a c)) ->
            frame_placed cx t -> allocated_pointer rc t p a base ->
            heap_operand cx t mem a n base c None ->
            let e' := put q (WPtr (mkPtr a c)) e in
            let lower := native_lower symbols (ptr_cap x) in
            (access_res mem a c n rights al = Some ok ->
              value_x ge e' P v = Some (WPtr x) /\
              allocated_source rc t v (ptr_addr x) lower /\
              (atomic = false -> encodable_cap symbols (ptr_cap x)) /\
              store_runtime atomic rt rc t mem p a base origin thread v lower (ptr_addr x) off marking) ->
            agree (access_res mem a c n rights al) (two_steps ge cfg)
              (run_flow rt next store t) t (failure_label_aligned cx n rights al)
              (at_code cfg l rest j e' (if atomic then store_atomic mem a x else stored_mem mem a x))
              (store_observation atomic rt cx t mem a base c origin thread x symbols off marking).
Proof.
  intros ge fr e mem test raw pi Md Main Call Ready Run Clear At Lower Emit.
  destruct (reached_position md globals main args initial m fuel s0 cfg s l _ j
    Md Main Call Ready Run At) as [Fn [b [k [Block [Label [Here _]]]]]].
  destruct (compiled_pointer_store sy md (fr_fn fr) pl code b k atomic p q earlier side
    n rights al v rest Md Fn Block Here Lower Emit) as [Span [Cover [Store _]]].
  rewrite Label in Store.
  destruct Store as [rc [i [pre [mid [post [Lines [_ [_ [_ [_ [_ Start]]]]]]]]]]].
  exists rc, i, pre, mid, post. split; [exact Lines|].
  intros rt hs entry thread origin E F Link Thread Top.
  destruct (Start rt hs entry thread origin E F Link Thread Top) as [u [Begin [Frame Resume]]].
  exists u. split; [exact Begin|]. split; [exact Frame|].
  intros t prior Mid Preserved next.
  destruct (Resume t prior Mid Preserved) as [_ [Whole Agree]]. split; [exact Whole|].
  intros a base c x symbols off marking Ptr Placed Home Obj e' lower Good.
  destruct (reached_test_inputs md globals main args initial m fuel s0 cfg s
    l p q earlier side n rights al (raw :: rest) j a c _ t base
    Md Main Call Ready Run Clear At Ptr Obj) as [Inputs Heap].
  specialize (Agree ge cfg rest j e mem q earlier a base c x symbols off marking
    Span Cover Inputs Placed Home Heap Good).
  fold test raw in Agree. unfold mem, e, fr in Agree.
  now rewrite (current_code cfg _ _ _ Clear At) in Agree.
Qed.
