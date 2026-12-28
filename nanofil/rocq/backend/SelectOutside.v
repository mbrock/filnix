(** This file states the contract an outside callee must meet. We have
    not proved any results about it yet. The linked entry must implement
    the [[external-call]] contract that the IR registry assigns to the
    symbol, even when the caller lends a pointer to a local object. *)

From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics ExternalCalls ExternalMachine.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Asm Amd64Step Amd64Flow Amd64AuditTransfer Amd64AuditRegisters Amd64NativeHeap
  Gimso SelectHeap SelectRep SelectFootprint SelectRuntime.
Import ListNotations.
Local Open Scope Z_scope.

(** ## Authority at the call

    A registry entry chooses its own spans. We separately require the
    caller to justify each span from argument or global [[capability|capabilities]],
    following only readable pointer slots. A contract may grant less access
    than this closure permits. *)

Inductive supplied (xs : list Values.word) (globals : list ptr) (m : Memory.mem) : cap -> Prop :=
| argument_cap p : In (WPtr p) xs -> supplied xs globals m (ptr_cap p)
| global_cap p : In p globals -> supplied xs globals m (ptr_cap p)
| loaded_cap c a : supplied xs globals m c -> access_res m a c 8 Read 8 = Some ok ->
    supplied xs globals m (m_aux m a).

Definition authorized {Wld} (spec : ExternalCalls.contract Wld) xs globals m w :=
  (forall s, In s (contract_sources spec xs m w ++ contract_writes spec xs m w) ->
    supplied xs globals m (ptr_cap (span_ptr s))) /\
  forall b, In b (contract_releases spec xs m w) -> supplied xs globals m (Obj b).

(** A loan describes one frame in the caller's chain. Its argument range
    runs from the stack pointer after staging the words to the one before
    staging them. The active frame can use an empty range. *)
Record loan := Loan { layout : rctx; entry : machine; low : Z; high : Z }.

Definition private_byte f x := low f <= x < high f \/
  exists a, private_word (layout f) (entry f) a /\ a <= x < a+8.

(** A caller cannot declare an arbitrary byte of the callee's scratch
    space private. Its loans run from the call stack pointer through
    the outer return address. *)
Definition fits outer frames v := forall f, In f frames ->
  let s := entry f in tls s = tls v /\ stack s <= stack (call_machine outer) /\
  stack v <= at_slot s (depth (layout f)) /\
  forall x, private_byte f x -> stack v <= x < stack s + 8.

(** Selection supplies one loan per frame and proves separation before
    the call. We require the entire private interval, even when the
    callee receives a pointer into the same caller's stack. *)
Definition apart frames m v := forall f, In f frames ->
  let rc := layout f in let s := entry f in
  forall x, private_byte f x \/ at_slot s (depth rc) <= x < stack s + 8 \/
    tls s <= x < tls s + 24 \/ (exists a y, saved rc s a y /\ a <= x < a+8) ->
    outside m (arrays_of v) x.

Definition restored outer frames v t := kept_regs v t caller_saved /\
  word_at t (tls v) = limit v /\ word_at t (tls v + 16) = top v /\
  (forall x, lent outer x -> mapped t x = mapped v x) /\
  forall f, In f frames -> forall x, private_byte f x -> bytes t x = bytes v x.

(** ## Words at the native boundary

    We describe the integer and pointer fragment with a register return
    or a generic packet. The machine models an external call before the
    processor pushes the return address, so stack word zero starts at RSP.
    Buffered fast returns and floating-point registers need other channels. *)

Inductive channel := Fast (object : Z) | Generic (object : Z).

Definition at_input v loc x := match loc with
  | LocReg short => exists r, sized_register S64 (reg (reg64 short)) = Some r /\ reg64_at v r = x
  | LocStack i => accessible S64 (stack v + 8*i) v = true /\ word_at v (stack v + 8*i) = x
  | LocXmm _ => False
  end.

Fixpoint fast_inputs K m ro v (args : list arg) (xs : list Values.word) (ls : list location) : Prop :=
  match args, xs, ls with
  | [], [], [] => True
  | Arg P _ :: rest, WPtr p :: ys, a :: l :: tail =>
      at_input v a (ptr_addr p) /\ (exists lw, at_input v l lw /\ lower_on K m ro v lw (ptr_cap p)) /\
      fast_inputs K m ro v rest ys tail
  | Arg W _ :: rest, WInt n :: ys, a :: tail =>
      (exists x, at_input v a x /\ wrap S32 x = n) /\ fast_inputs K m ro v rest ys tail
  | Arg L _ :: rest, WInt n :: ys, a :: tail => at_input v a n /\ fast_inputs K m ro v rest ys tail
  | _, _, _ => False
  end.

(** RDI is caller-saved. We locate both result buffers through the
    original thread address, even if the callee changed RDI. *)
Definition packet_values K m ro v th xs := forall i x, nth_error xs i = Some x ->
  let cell := packet v th (8 * Z.of_nat i) in
  accessible S64 (cell false) v = true /\ accessible S64 (cell true) v = true /\
  packet_word K m ro (set_reg S64 RDI th v) i x.

Definition inputs_at ch K m ro v args xs := stack v mod 16 = 0 /\
  match ch with
  | Fast obj => reg64_at v RSI = obj /\
      fast_inputs K m ro v args xs (fst (fst (typed_locations (fast_args args) Registers)))
  | Generic obj => reg64_at v RSI = obj /\ reg64_at v RDX = 8 * Z.of_nat (List.length xs) /\
      packet_values K m ro v (tls v) xs
  end.

Definition outputs_at ch K m ro v t ty xs := Z.land (reg64_at t RAX) 1 = 0 /\
  match ch with
  | Fast _ => match ty, xs with
    | RVoid, [] => True
    | RClass W, [WInt n] => get_reg S32 RDX t = n
    | RClass L, [WInt n] => reg64_at t RDX = n
    | RClass P, [WPtr p] => reg64_at t RDX = ptr_addr p /\ lower_on K m ro t (reg64_at t RCX) (ptr_cap p)
    | _, _ => False
    end
  | Generic _ => 8 * Z.of_nat (List.length xs) <= reg64_at t RDX /\ packet_values K m ro t (tls v) xs
  end.

(** ## A returning linked entry

    The linker supplies the resolved entry and its IR name. The library
    world identifies the visible globals, including thread-local cells
    such as errno. The state relation connects that world and the allocator
    across successive calls. *)

Module OutsideCalls (R : Runtime).
Module M := ExternalMachine R.
Section Boundary.
Variable Wld : Type.
Variable registry : name -> option (ExternalCalls.contract Wld).
Variable resolves : string -> name -> channel -> Wld -> list ptr -> Prop.
Variable reflects : machine -> R.state -> Wld -> Prop.
Variable w : SelectRuntime.world.

(** A callee may sever the last heap edge to a target. We keep direct
    roots and registered globals across the call, without demanding that
    every object reachable before the call still has a path afterwards. *)
Definition anchor globals v b := traced_slot w v (saved_origin v) b \/
  exists p, In p globals /\ (ptr_cap p = Obj b \/ ptr_cap p = Ro b).

Definition supported ch ty := match ch, ty with
  | _, (RVoid | RClass (W | L | P)) => True
  | Generic _, RTuple ks => Forall (fun k => k = W \/ k = L \/ k = P) ks
  | _, _ => False
  end.

(** This statement covers normal returns. A proof that every reachable
    call can step must also supply progress or model the callee's exit. *)
Definition honest_outside (rt : Amd64Flow.linkage) :=
  forall symbol ch globals ge c site spec xs s u outer frames K ro v t,
    resolves symbol (site_name site) ch u globals -> external_site ge c site ->
    registry (site_name site) = Some spec ->
    map_option (arg_x ge (fr_env (c_frame c))) (site_args site) = Some xs ->
    let m := c_mem c in
    contract_abi spec (site_result site) (site_args site) -> contract_pre spec xs m u ->
    authorized spec xs globals m u -> R.ready s m -> reflects v s u ->
    represents_memory w v m -> heap_on K m ro (arrays_of v) v ->
    (forall b, anchor globals v b -> b <> 0 -> K b /\ exists obj, object_region b (m_regions m) = Some obj) ->
    (forall b, K b -> traced w K v (saved_origin v) m b \/ supplied xs globals m (Obj b) \/ supplied xs globals m (Ro b)) ->
    supported ch (contract_returns spec) ->
    inputs_at ch K m ro v (site_args site) xs -> tls v = tls (call_machine outer) ->
    backed outer v -> fits outer frames v -> apart frames m v -> call_helper rt symbol v = Some t ->
    exists trace ys s' m' u' e K' ro',
      M.E.invoke spec (site_result site) (site_args site) xs s m u trace (CallReturn ys) s' m' u' /\
      external_env spec site ys (fr_env (c_frame c)) = Some e /\
      reflects t s' u' /\ represents_memory w t m' /\
      (forall b, anchor globals v b -> b <> 0 -> K' b) /\ heap_on K' m' ro' (arrays_of t) t /\
      (forall lw cap, native_root m ro lw cap -> native_root m' ro' lw cap) /\
      outputs_at ch K' m' ro' v t (contract_returns spec) ys /\
      restored outer frames v t /\ apart frames m' t.
End Boundary.
End OutsideCalls.
