(** The public thunk calls the C library's free through a function
    object. We assume the behavior of the library built by the pinned
    reference compiler. This assumption covers neither nanofil's
    output nor the Fil-C runtime core. *)

From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Backend Require Import Asm Plan Abi Layout Amd64Word Amd64Memory Amd64Machine
  Amd64Flow Amd64File Amd64Checks Amd64NativeHeap SelectFile SelectTerms SelectRep SelectFootprint SelectRuntime.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition implementation := impl_symbol 1065 "free".

Definition argument src := match src with Tmp _ | Const 0 => true | _ => false end.

Definition required (md : Syntax.module) :=
  find_direct free_name md = None /\ find_alias free_name md = None /\
  getter_target (module_symbols md) free_name = GetExternal free_name /\
  (forall lk align items, In (IData free_name lk align items) md -> lk = LExternVariadic) /\
  exists f b src, In (IFunc f) md /\ In b (fn_blocks f) /\
    In (Call CVoid (Global free_name) [Arg P src]) (b_insts b) /\ argument src = true.

(** A successful free changes the upper bound and sets bit 50 of the
    [[aux]] word. It leaves the old bytes and shadow array in place.
    The library can also use the stack below the return address. *)
Definition header_write v t b := b <> 0 ->
  Z.testbit (word_at v (b-8)) 50 = false /\ word_at t (b-16) = b /\
  word_at t (b-8) = Z.lor (word_at v (b-8)) (2^50).

Definition writes v t b := header_write v t b /\
  forall x, ~ (limit v - stack_slack <= x < stack v) ->
    ~ (b <> 0 /\ b-16 <= x < b) -> bytes t x = bytes v x.

Definition adapter_writes v t b := header_write v t b /\
  let data := tls v + thread_cc_inline_buffer in let aux := tls v + thread_cc_inline_aux_buffer in
  forall x, ~ (limit v - stack_slack <= x < stack v) -> ~ (b <> 0 /\ b-16 <= x < b) ->
    ~ (data <= x < data+8 \/ aux <= x < aux+8) -> bytes t x = bytes v x.

(** With eager binding, the wrapper makes no other call on success.
    The null path returns immediately. The other path checks the
    object, writes its bound and sets the flag without polling or
    leaving the runtime. We model an isolated mutator and assume that
    no concurrent sweep changes its footprint. See filc_runtime.c:4074–4084,
    4030–4041, 3321–3344, 1082–1098 and 1165–1175. *)
Definition returns w c K m ro arrays v p t := exists m',
  free_res (WPtr p) m = Some (ok,m') /\ thread_call 0 None v t /\
  Z.land (get_reg S8 RAX t) 1 = 0 /\ mapped t = mapped v /\ writes v t (ptr_addr p) /\
  borrowed_storage w c implementation v t /\ frame_unchanged (registered_frame w) v t /\
  represents_memory w t m' /\ keeps_heap w K (fun d => d = c) v t m ro arrays K m' ro arrays.

Definition stops_at m v p stop := stop = Exhausted \/ exists why,
  free_res (WPtr p) m = Some (RTrap why,m) /\
  (stop = FailedCheck (reg64_at v RCX) (Some why) \/
    (stop = FailedFreeGlobal (reg64_at v RCX) /\ runtime_trap m v stop why)).

Definition offered w c K m ro arrays v p :=
  let s := call_machine c in
  limit s - stack_slack + 8 <= stack v <= stack s /\ stack v mod 16 = 0 /\ reg64_at v RDI = tls s /\
  limit v = limit s /\ reg64_at v RBP + 16 <= stack s + 8 /\
  function_lower w free_name = Some (reg64_at v RSI) /\ reg64_at v RDX = ptr_addr p /\
  home_lower w K m ro v (reg64_at v RCX) (ptr_cap p) /\
  represents_memory w v m /\ heap_on K m ro arrays v /\ authorized w K /\ protected_apart w s K m arrays v /\
  separated (registered_frame w) K m arrays v /\ (forall x, private (registered_frame w) x -> ~ lent c x).

(** Every object [[capability]] in the packet has a region, even when
    the collector has redirected its lower to the free singleton.
    The other two cases carry no object and need no table lookup. *)
Lemma offered_total w c K m ro arrays v p : offered w c K m ro arrays v p ->
  (exists m', free_res (WPtr p) m = Some (ok,m')) \/
  free_res (WPtr p) m = Some (RTrap InvalidFree,m) \/ free_res (WPtr p) m = Some (RTrap DoubleFree,m).
Proof.
  intros (_ & _ & _ & _ & _ & _ & _ & Home & _). cbn [free_res].
  set (total := fun r => (exists m', r = Some (ok,m')) \/ r = Some (RTrap InvalidFree,m) \/
    r = Some (RTrap DoubleFree,m)).
  change (total (cap_free_res (ptr_cap p) (ptr_addr p) m)).
  assert (Obj : forall b obj flag, object_region b (m_regions m) = Some obj ->
    total (cap_free_res (object_cap b flag) (ptr_addr p) m)).
  { intros b obj flag Found. replace (cap_free_res (object_cap b flag) (ptr_addr p) m)
      with (object_free_res b (ptr_addr p) m) by now destruct flag.
    unfold total.
    unfold object_free_res,replace_region. rewrite Found.
    destruct (ptr_addr p =? 0), (negb (kind_eqb (r_kind obj) Heap)),
      (negb (ptr_addr p =? addr b)), (r_life obj); eauto. }
  destruct Home as [[[Root _]|(b & obj & Found & _ & _ & E & _)]|[(n & E & _)|[(opaque & E & _)|(k & i & E & _)]]].
  - destruct Root as [|b obj Found].
    + unfold total. cbn [cap_free_res]. destruct (ptr_addr p =? 0); eauto.
    + exact (Obj b obj (ro b) Found).
  - rewrite E. exact (Obj b obj (ro b) Found).
  - rewrite E. unfold total. cbn [cap_free_res]. destruct (ptr_addr p =? 0); eauto.
  - rewrite E. unfold total. cbn [cap_free_res]. destruct (ptr_addr p =? 0); eauto.
  - rewrite E. unfold total. cbn [cap_free_res]. destruct (ptr_addr p =? 0); eauto.
Qed.

(** Direct calls and calls through a pointer reach the same library
    function. Both use the same rule for its return and its errors. *)
Definition free_library w {rt code} (a : addresses rt code) ge :=
  find_fn ge free_name = None /\ external_target ge free_name = true /\
  (forall p m, ge_free ge (WPtr p) m = free_res (WPtr p) m) /\
  imported w free_name = true /\ (exists b, function_lower w free_name = Some b) /\
  (exists target, fast_object w free_name = Some (1065,target) /\
    line_at a target = None /\ external_at a target = Some implementation) /\
  forall c K m ro arrays v p, offered w c K m ro arrays v p ->
    match call_helper rt implementation v with
    | Some t => returns w c K m ro arrays v p t
    | None => exists stop, helper_stop rt implementation v = Some stop /\ stops_at m v p stop
    end.

Definition free_links w {rt code} (a : addresses rt code) md ge := required md -> free_library w a ge.

Lemma stopped m v p stop : stops_at m v p stop -> stop = Exhausted \/ exists why,
  free_res (WPtr p) m = Some (RTrap why,m) /\ runtime_trap m v stop why.
Proof.
  intros [->|(why & Trap & [->|[_ Match]])]; [now left| |right; now exists why].
  right. exists why. split; [exact Trap|]. exists (fun _ => false),CNone. now left.
Qed.
