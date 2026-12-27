(** A pointer store can enter the runtime twice. The first helper
    allocates an [[aux]] array if the object lacks one. After that
    call the collector may already be in a different marking phase.
    The second helper runs only if the stored [[lower]] bound and
    the marking flag are then both nonzero.

    These contracts specify the memory that the emitted code needs
    after each call. The helpers can change unrelated objects,
    mappings and scratch registers. A path that skips a helper
    makes no assumption about its implementation. *)

From Stdlib Require Import ZArith List Bool.
From Nanofil Require Import Term Syntax Values Memory.
From Backend Require Import Plan Layout Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Frame Amd64Checks Amd64Access Amd64Flight Amd64Reload Amd64Flow Amd64Aux
  Amd64Ensure Amd64Barrier Amd64Shadow Amd64Published Amd64StoreFrame.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The two decisions

    The backend saves the array address in a scratch slot before
    testing the marking flag. The slot cannot overlap that flag.
    A zero lower bound skips the read entirely. *)

Definition barrier_needed (b : byte_map) (lower marking : Z) :=
  negb (lower =? 0) && negb (read_at S32 b marking =? 0).

(** These are the bytes just before the barrier. The runtime can
    rely on the saved address even after a call clobbers registers. *)
Definition saved_bytes s off aux :=
  write_at S64 (bytes s) (slot_address off s) aux.

(** The barrier must leave the destination writable, with both
    pointers still in the frame. The extra predicate lets callers
    track other shadow entries as well. *)
Record barrier_contract rt cx s m base r ro a aux lower thread off marking
    (extra : machine -> Z -> Prop) : Prop := {
  barrier_space : publish_space cx s m base r ro a aux;
  barrier_marking : lower <> 0 ->
    symbol_address rt marking_symbol = Some marking /\
    0 <= marking < size_modulus S64 /\ accessible S32 marking s = true /\
    (marking + 4 <= slot_address off s \/ slot_address off s + 8 <= marking);
  barrier_skip : barrier_needed (bytes s) lower marking = false ->
    forall t, bytes t = saved_bytes s off aux -> mapped t = mapped s ->
      regs t RBP = regs s RBP -> extra t aux;
  barrier_return : barrier_needed (bytes s) lower marking = true ->
    forall call, bytes call = saved_bytes s off aux -> mapped call = mapped s ->
      regs call RBP = regs s RBP -> get_reg S64 RDI call = thread ->
      get_reg S64 RSI call = lower ->
      exists t, call_helper rt barrier_helper call = Some t /\ helper_frame cx call t /\
        publish_space cx t m base r ro a aux /\ extra t aux
}.

(** The allocator's return value must name the installed array.
    When the array already exists the caller supplies the same
    memory facts directly, without invoking the allocator. *)
Record store_requirements_for rt cx s m p a base r ro v lower thread off marking
    (extra : machine -> Z -> Prop) : Prop := {
  store_aux_slot : slot cx KAux = Some off;
  store_thread_slot : thread_slot cx s thread;
  store_thread_distinct : slot cx KAux <> slot cx KThread;
  store_destination_distinct : away_from_flight cx p KAux;
  store_value_distinct : source_away_from_aux cx v;
  store_object_distinct : slot_address off s + 8 <= base - 16 \/ r_end r <= slot_address off s;
  store_aux_mapped : accessible S64 (base - 8) s = true;
  store_existing : aux_address (bytes s) base <> 0 ->
    barrier_contract rt cx s m base r ro a (aux_address (bytes s) base)
                     lower thread off marking extra;
  store_allocate : aux_address (bytes s) base = 0 ->
    forall call, ensure_arguments s call thread base ->
      exists t, call_helper rt ensure_helper call = Some t /\ helper_frame cx s t /\
        barrier_contract rt cx t m base r ro a (get_reg S64 RAX t)
                         lower thread off marking extra
}.

(** For a subsequent load of this particular slot, the caller
    does not need facts about any other shadow entry. *)
Definition store_requirements rt cx s m p a base r ro v lower thread off marking :=
  store_requirements_for rt cx s m p a base r ro v lower thread off marking
    (fun _ _ => True).

(** ## What the caller observes

    Each test can contribute at most one call to the trace. We
    use the memory after allocation to predict the second call,
    and we keep the state of the frame for the next instruction. *)

(** The trace records each helper's arguments in execution order.
    If no array existed initially, the recorded allocation call
    determines which bytes supply the collector's marking flag. *)
Definition store_trace rt s base thread lower marking (trace : calls) :=
  exists observed first second,
    trace = first ++ second /\
    (if aux_address (bytes s) base =? 0 then
       exists call ret, first = [(ensure_helper, call)] /\
         ensure_arguments s call thread base /\
         call_helper rt ensure_helper call = Some ret /\ observed = bytes ret
     else first = [] /\ observed = bytes s) /\
    (if barrier_needed observed lower marking then
       exists call, second = [(barrier_helper, call)] /\
         get_reg S64 RDI call = thread /\ get_reg S64 RSI call = lower
     else second = []).

(** A later check sees the same object header, including the
    address saved in the auxiliary slot. A load of the updated
    pointer finds the IR address and capability in the two arrays. *)
Definition store_result cx s t m a base r ro addr symbols c off :=
  let m' := store_aux (store_bytes m a 8 addr) a c in
  exists aux,
    store_frame cx s t off aux /\ aux_address (bytes t) base = aux /\
    header_at (set_reg S64 RCX base t) base r ro /\ payload cx t m' base r /\
    shadow_at t base a (native_lower symbols (aux_at m' a)) /\
    read_at S64 (bytes t) a = addr.

(** ## Before and after the access check

    The preceding [[check]] can change scratch registers and flags.
    All preconditions and results here depend on the initial state
    only through its memory, mappings and frame pointer. *)

Local Lemma barrier_contract_kept rt cx s u m base r ro a aux lower thread off marking extra :
  bytes u = bytes s -> mapped u = mapped s -> regs u RBP = regs s RBP ->
  barrier_contract rt cx s m base r ro a aux lower thread off marking extra ->
  barrier_contract rt cx u m base r ro a aux lower thread off marking extra.
Proof.
  intros B M R [Space Mark Skip Return]. constructor.
  - eapply publish_space_transport; try eassumption. now rewrite B.
  - unfold accessible, slot_address. now rewrite R, M.
  - unfold saved_bytes, slot_address. now rewrite B, M, R.
  - unfold saved_bytes, slot_address. now rewrite B, M, R.
Qed.

Lemma store_requirements_for_kept rt cx s u m p a base r ro v lower thread off marking extra :
  bytes u = bytes s -> mapped u = mapped s -> regs u RBP = regs s RBP ->
  store_requirements_for rt cx s m p a base r ro v lower thread off marking extra ->
  store_requirements_for rt cx u m p a base r ro v lower thread off marking extra.
Proof.
  intros B M R [O T D P V Gap Mapped Existing Allocate]. constructor; try assumption.
  - unfold thread_slot, slot_address. now rewrite B, R.
  - unfold slot_address. now rewrite R.
  - unfold accessible. now rewrite M.
  - rewrite B. intro H. exact (barrier_contract_kept _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                              B M R (Existing H)).
  - unfold ensure_arguments, helper_frame. now rewrite B, M, R.
Qed.

Lemma store_requirements_kept rt cx s u m p a base r ro v lower thread off marking :
  bytes u = bytes s -> mapped u = mapped s -> regs u RBP = regs s RBP ->
  store_requirements rt cx s m p a base r ro v lower thread off marking ->
  store_requirements rt cx u m p a base r ro v lower thread off marking.
Proof. apply store_requirements_for_kept. Qed.

Lemma store_trace_kept rt s u base thread lower marking trace :
  bytes u = bytes s -> mapped u = mapped s -> regs u RBP = regs s RBP ->
  store_trace rt u base thread lower marking trace ->
  store_trace rt s base thread lower marking trace.
Proof. intros B M R. unfold store_trace, ensure_arguments. now rewrite B, M, R. Qed.

Lemma store_result_kept cx s u t m a base r ro addr symbols c off :
  bytes u = bytes s -> mapped u = mapped s -> regs u RBP = regs s RBP ->
  store_result cx u t m a base r ro addr symbols c off ->
  store_result cx s t m a base r ro addr symbols c off.
Proof. intros B _ R. unfold store_result, store_frame, slot_address. now rewrite B, R. Qed.
