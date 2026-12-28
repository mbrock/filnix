(** A call into the runtime may destroy scratch registers and let the
    collector run. Selection must show where the caller left its [[root]]
    words. The runtime must preserve the objects those words reach and
    implement the particular operation that the caller requested. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Ops Semantics.
From Backend Require Import Asm Plan Abi Layout Emit EmitObject EmitData Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Flow Amd64AuditTransfer Amd64AuditRegisters Amd64Poll Amd64Published
  Amd64NativeHeap Amd64Checks Amd64GetterCold Amd64Step SelectFootprint Located LocatedNeed Amd64LoopGuard Amd64Aux.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The caller's frame

    The machine calls the helper before pushing a native return address.
    Stack arguments start at RSP. The caller owns the rest of its frame,
    except for the [[origin]] that the helper may install in the top frame. *)

Definition reg64_at v r := get_reg S64 r v.
Definition word_at v a := read_at S64 (bytes v) a.
Definition top v := word_at v (reg64_at v RDI + thread_top_frame).

Definition stack_word v args hole a :=
  reg64_at v RSP + args <= a /\ a + 8 <= reg64_at v RBP + 16 /\
  match hole with None => True | Some p => a + 8 <= p \/ p + 8 <= a end.

Record convention args hole v t : Prop := {
  registers_kept : kept_regs v t caller_saved;
  stack_kept : forall a, stack_word v args hole a -> word_at t a = word_at v a /\
    accessible S64 a t = accessible S64 a v
}.

Definition thread_call args hole v t := convention args hole v t /\
  word_at t (reg64_at v RDI + thread_top_frame) = top v.

(** A partial helper need not return after a failed check. The old
    [StoreInputs] and [AllocationInputs] audits likewise constrain only
    normal returns. A slow [[poll]] also needs a progress guarantee. *)
Definition contract (rt : Amd64Flow.linkage) (valid : string -> machine -> Prop) name
    (effect : machine -> machine -> Prop) :=
  forall v t, valid name v -> call_helper rt name v = Some t -> effect v t.

(** ## The retained objects

    A suspended caller still needs its roots when the callee polls.
    We follow the parent links, using the incoming origin for the
    top frame and the saved origins for the others. *)

Inductive linked_frame v origin : Z -> Z -> Prop :=
| current : top v <> 0 -> linked_frame v origin (top v) origin
| parent p o : linked_frame v origin p o -> word_at v p <> 0 ->
    linked_frame v origin (word_at v p) (word_at v (word_at v p + 8)).

(** The function origin counts the lower words and two suffixes.
    Stack auxiliary entries point to counted arrays, not heap objects.
    We use only ordinary entries before both suffixes as witnesses. *)
Definition traced_slot v origin b :=
  exists p o, linked_frame v origin p o /\ o <> 0 /\
  let info := word_at v o in
  let count off := read_at S32 (bytes v) (info + off) in
  exists i, 0 <= i < count 16 - count 36 - count 40 /\
    accessible S64 (p + 16 + 8*i) v = true /\ word_at v (p + 16 + 8*i) = b.

Inductive traced (K : Z -> Prop) v origin m : Z -> Prop :=
| direct b : traced_slot v origin b -> traced K v origin m b
| through_shadow b obj a d target : traced K v origin m b -> K b ->
    object_region b (m_regions m) = Some obj -> pointer_position b obj a ->
    (aux_at m a = Obj d \/ aux_at m a = Ro d) ->
    object_region d (m_regions m) = Some target -> r_life target = Live -> traced K v origin m d.

(** A direct frame root keeps even a freed object. The collector may
    redirect a heap edge to the free singleton instead. We need not
    rely on additional roots in native frames or registered globals. *)
Definition rooted (K : Z -> Prop) v origin m :=
  forall b obj, K b -> object_region b (m_regions m) = Some obj -> traced K v origin m b.

(** A live home with an original lower needs its object even after
    free. A redirected shadow instead supplies [singleton_at] through
    [lower_on]. The old home representation admits only original lowers. *)
Definition consumed (K : Z -> Prop) m c := match c with
  | Obj b | Ro b => exists obj, object_region b (m_regions m) = Some obj /\ K b
  | _ => True
  end.

(** At a polling edge the store already contains the destination
    [[phi]] values. [needed] also includes the hidden variadic snapshot.
    Selection must connect each live lower to a traced slot, including
    shared parameter slots. [classify_slots] and [slots_sound] control
    sharing, but the ghost fallback in [lower_home] alone proves
    nothing about the words the collector will see. *)
Definition roots_at_exit K lo l v origin (inputs : list cap) :=
  rooted K v origin (lc_mem l) /\ Forall (consumed K (lc_mem l)) inputs /\
  forall fr, In fr (lc_frame l :: map fst (lc_callers l)) ->
    forall n p, needed (lf_fn fr) (lf_at fr) n ->
      read_temp (lo_place lo (lf_fn fr)) (lf_store fr) n P = Some (WPtr p) ->
      consumed K (lc_mem l) (ptr_cap p).

Section Footprint.
Variable K : Z -> Prop.
Variable history : machine -> Memory.mem -> Prop.

(** The caller supplies the frame and the origin in effect at the
    handshake. These contracts describe an isolated mutator: a callback
    that changes user memory needs its own IR transition. *)
Definition survives origin v t := forall m ro arrays,
  history v m -> rooted K v origin m -> heap_on K m ro arrays v -> history t m /\ heap_on K m ro arrays t.

Definition poll_effect v t := thread_call 0 (Some (top v + 8)) v t /\
  survives (reg64_at v RSI) v t.

(** Ensuring an [[aux]] array changes the header but not the logical
    memory. The barrier runs before the caller writes either word. *)
Definition ensure_effect v t := thread_call 0 None v t /\
  forall m ro arrays obj, let b := reg64_at v RSI + 16 in
  history v m -> rooted K v (word_at v (top v + 8)) m -> heap_on K m ro arrays v -> K b ->
  object_region b (m_regions m) = Some obj -> r_life obj = Live ->
  reg64_at t RAX <> 0 /\ history t m /\ heap_on K m ro (fun d => if d =? b then reg64_at t RAX else arrays d) t.

(** The allocator returns a header. [fresh] requires a base unused in
    the whole IR history, even after collection. The real allocator can
    reuse reclaimed addresses. We therefore need a history witness for
    the call, not just the bytes of the retained objects. *)
Definition allocation_effect (aligned : bool) v t :=
  thread_call 0 None v t /\ forall m ro arrays, history v m ->
  rooted K v (word_at v (top v + 8)) m -> heap_on K m ro arrays v ->
  let q := heap_req (if aligned then reg64_at v RDX else 8) (reg64_at v RSI) in
  let base := reg64_at t RAX + 16 in
  reg64_at v RSI <= max_allocation_size /\ fresh m q base /\ history t (allocated m q base) /\
  heap_on (fun x => K x \/ x = base) (allocated m q base) (fun x => if x =? base then false else ro x)
    (fun x => if x =? base then 0 else arrays x) t.
End Footprint.

(** ## A generation of global initializers

    A recursive [[getter]] can return a payload before the cache is
    published. The owner keeps the lock through nested calls. The last
    end publishes every pending pair, including those of nested getters. *)

Record cache := Cache { address : Z; payload_base : Z }.
Definition cache_pair v c x := accessible S64 (address c) v = true /\
  accessible S64 (address c + 8) v = true /\
  word_at v (address c) = x /\ word_at v (address c + 8) = x.
Definition published v c := cache_pair v c (payload_base c).

(** We index the current generation by its owning thread. An empty
    stack of unfinished initializers means this thread holds no lock.
    The pending list also includes initializers that have finished. *)
Record generation := Generation { active : list cache; pending : list cache }.
Definition released := Generation [] [].
Definition coherent v g := NoDup (map address (pending g)) /\
  incl (active g) (pending g) /\ (active g = [] -> pending g = []) /\
  Forall (fun c => cache_pair v c 0 /\ payload_base c <> 0) (pending g).

Definition begin_pair v := Cache (reg64_at v RDX) (reg64_at v RCX + 16).
Definition owner t := Z.land (get_reg S8 RAX t) 1 = 1.
Definition started v t g g' :=
  let c := begin_pair v in
  coherent v g /\ coherent t g' /\
  ((owner t /\ ~ In (address c) (map address (pending g)) /\
    g' = Generation (c :: active g) (c :: pending g)) \/
   (~ owner t /\ g' = g /\ (published t c \/ In c (pending g)))).

Definition ended v t g g' := coherent v g /\ coherent t g' /\
  exists c rest, active g = c :: rest /\
    match rest with
    | [] => g' = released /\ Forall (published t) (pending g)
    | _ :: _ => g' = Generation rest (pending g)
    end.

(** Both names use one interpretation of the native lock and pending
    map. It depends on memory, so changing an argument register cannot
    manufacture or discard ownership. *)
Definition generations := byte_map -> Z -> generation.
Definition transition (view : generations) (step : machine -> machine -> generation -> generation -> Prop) v t :=
  step v t (view (bytes v) (reg64_at v RDI)) (view (bytes t) (reg64_at v RDI)).

Lemma nonowner v t g g' : started v t g g' -> ~ owner t ->
  g' = g /\ (published t (begin_pair v) \/ In (begin_pair v) (pending g)).
Proof. intros (_ & _ & [[Yes _]|[_ Result]]) No; [contradiction|exact Result]. Qed.

Lemma publish_outermost v t g g' c : ended v t g g' -> active g = [c] ->
  g' = released /\ forall entry, In entry (pending g) -> published t entry.
Proof.
  intros (_ & _ & head & rest & Stack & Finish) Last. rewrite Last in Stack.
  injection Stack as _ E. subst rest. now rewrite <- Forall_forall.
Qed.

(** The slow path tests exactly the ownership bit. The branch skips
    both the optional relocation call and the matching end. The return
    path constructs the pair from the object even on a recursive visit. *)
Lemma getter_protocol n lk align items linkage flags payload size entries :
  linkage_flags lk = Some (linkage, flags) -> payload_items items 0 [] = (payload,size,entries) ->
  let name := name_text n in let obj := data_object_symbol name in
  let done := (".Lpizlonated_" ++ name ++ "..inited")%string in
  exists pre, data_object n lk align items = pre ++
    [ins "lea" "q" [rip (".LpizlonatedGP_" ++ name)%string; reg "rdx"];
     ins "lea" "q" [rip obj; reg "rcx"]; ins0 "call" [plt begin_name];
     ins "test" "b" [imm 1; reg "al"]; ins0 "jz" [sym done]] ++
    relocations_call (rev' entries) obj (".Lpizlonated_" ++ name ++ "..relocs")%string ++
    [ins "mov" "q" [reg "rbx"; reg "rdi"]; ins0 "call" [plt end_name]; label done;
     ins "pop" "q" [reg "rbx"]; ins "lea" "q" [ORip (payload_of obj); reg "rax"];
     ins "mov" "q" [reg "rax"; reg "rdx"]; ins0 "ret" []].
Proof.
  intros Link Items name obj done. unfold data_object. rewrite Link, Items.
  repeat rewrite app_assoc.
  match goal with
  | |- exists _, (((?prefix ++ ?ls) ++ _) ++ _) = _ => exists (prefix ++ firstn 12 ls)
  end.
  rewrite <- !app_assoc. reflexivity.
Qed.

(** A position proof supplies the placement of the chosen actions.
    This offset picks out the local getter call after the thread and
    catching origin have been loaded. *)
Lemma getter_site code pc rc b index n d rest :
  placed_at code pc (raction_lines rc b index (AGetter (GetLocal n) d) ++ rest) ->
  nth_error code (pc + (List.length (slot_load (rc_cx rc) KThread "rdi") + 1))%nat =
    Some (ins0 "call" [sym (getter_symbol (name_text n))]).
Proof.
  intro Here. apply Here. unfold raction_lines, rgetter_call. rewrite <- !app_assoc.
  rewrite nth_error_app2 by lia. rewrite Nat.add_comm, Nat.add_sub. reflexivity.
Qed.

(** ## Relocations and argument packets

    Selection supplies the IR history, the valid native call sites and
    the meaning of a linked getter address. These are input obligations,
    not existential witnesses the runtime may choose after a call. *)

Record world := World {
  valid_call : string -> machine -> Prop;
  represents_memory : machine -> Memory.mem -> Prop;
  lock_state : generations;
  getter_pair : Z -> Z * Z
}.

Section Calls.
Variable w : world.
Local Abbreviation history := (represents_memory w).
Local Abbreviation view := (lock_state w).

Definition unchanged v t := forall K m ro arrays, history v m -> heap_on K m ro arrays v ->
  history t m /\ heap_on K m ro arrays t.

(** A relocation names a getter directly or adds a displacement to
    its raw address. Nested getters can extend the pending list but
    must leave the enclosing initializer in charge. The retained heap
    here excludes the objects still under construction. *)
Definition relocated v t i :=
  let entry := reg64_at v RDX + 24*i in let off := word_at v entry in
  let target := word_at v (entry + 16) in let b := reg64_at v RSI + 16 in
  let array := aux_address (bytes v) b in
  let kind := read_at S32 (bytes v) (entry + 8) in
  let '(a,lw) := if kind =? 0 then getter_pair w target else
    let '(p,l) := getter_pair w (word_at v (target + 8)) in
    ((p + word_at v (target + 16)) mod 2^64,l) in
  array <> 0 /\ word_at v (b + off) = 0 /\ word_at v (array + off) = 0 /\
  word_at t (b + off) = a /\ word_at t (array + off) = lw.

Definition relocation_effect v t := thread_call 0 (Some (top v + 8)) v t /\
  (forall K, survives K history (word_at v (top v + 8)) v t) /\
  (forall i, 0 <= i < reg64_at v RCX -> relocated v t i) /\
  transition view (fun s u g g' => coherent s g /\ coherent u g' /\
    active g' = active g /\ incl (pending g) (pending g')) v t.

(** The first 256 bytes live in the thread. Growth replaces both
    outline buffers, so the old mapping need not survive. *)
Definition packet v thread off (shadow : bool) :=
  if off <? 256 then thread + (if shadow then thread_cc_inline_aux_buffer else thread_cc_inline_buffer) + off
  else word_at v (thread + (if shadow then thread_cc_outline_aux_buffer else thread_cc_outline_buffer)) + off - 256.

Definition growth v t := thread_call 0 None v t /\ unchanged v t /\
  let th := reg64_at v RDI in let size := word_at t (th + thread_cc_outline_size) in
  reg64_at v RSI <= size /\ forall i shadow, 0 <= i < size ->
    let a := packet t th (256+i) shadow in mapped t a = true /\ bytes t a = 0.

Definition packet_word K m ro v i x :=
  let slot := packet v (reg64_at v RDI) (8 * Z.of_nat i) in
  let raw := word_at v (slot false) in let lower := word_at v (slot true) in
  match x with
  | WInt z => raw = z /\ lower = 0
  | WPtr p => raw = ptr_addr p /\ lower_on K m ro v lower (ptr_cap p)
  | _ => False
  end.

(** Promotion copies even the unnamed arguments before any exit.
    Unlike ordinary allocation it returns a read-only payload pair. *)
Definition promote v t := thread_call 0 None v t /\
  let size := reg64_at v RSI in let b := reg64_at t RAX in
  reg64_at t RDX = b /\ if size =? 0 then b = 0 /\ unchanged v t else
  forall K m ro arrays xs, history v m -> heap_on K m ro arrays v ->
    size = 8 * Z.of_nat (List.length xs) ->
    (forall i x, nth_error xs i = Some x -> packet_word K m ro v i x) ->
    let q := heap_req 16 size in let next := snapshot_values xs b (allocated m q b) in
    fresh m q b /\ history t next /\ exists array,
    heap_on (fun x => K x \/ x = b) next (fun x => if x =? b then true else ro x)
      (fun x => if x =? b then array else arrays x) t.

(** The variadic helper advances the raw cursor alone. RDX gives
    the address of the shadow slot, not the lower stored there. *)
Definition advance_cursor v t := convention 0 None v t /\
  forall K m ro arrays p k b, history v m -> heap_on K m ro arrays v ->
  ptr_addr p = reg64_at v RDI -> lower_on K m ro v (reg64_at v RSI) (ptr_cap p) ->
  va_cell k = Some (reg64_at v RDX,reg64_at v RCX) ->
  aux_at m (ptr_addr p) = object_cap b (ro b) -> K b ->
  let a := align_up (load_bytes m (ptr_addr p) 8) (Z.max 8 (reg64_at v RCX)) in
  reg64_at t RAX = a /\ reg64_at t RDX = (if arrays b =? 0 then 0 else arrays b + (a-b)) /\
  exists x next, va_arg_res k p m = Some (RVal x,next) /\ history t next /\ heap_on K next ro arrays t.

(** A return packet takes the available suffix of the source object.
    The unboxed case copies the raw words and their parallel lowers. *)
Definition return_data v t := thread_call 0 None v t /\ unchanged v t /\
  let a := reg64_at v RSI in let b := reg64_at v RDX in let count := reg64_at t RAX in
  if a =? 0 then count = 0 else
  count = (word_at v (b-16) - a) mod 2^64 /\
  forall i, 0 <= i < count -> i mod 8 = 0 ->
    let slot := packet t (reg64_at v RDI) i in let array := aux_address (bytes v) b in
    word_at t (slot false) = word_at v (a+i) /\
    word_at t (slot true) = (if array =? 0 then 0 else word_at v (array + (a-b) + i)).

(** ## The runtime boundary

    The old store and allocation audits supply the register discipline.
    The local audit also admits reporters, which cannot return here.
    Calls to user constructors and destructors need callback semantics. *)

Definition reporter name := In name ["filc_optimized_stack_access_check_fail"; "filc_error";
  "filc_optimized_access_check_fail"; "filc_cc_args_check_failure"; "filc_cc_rets_check_failure";
  "filc_stack_overflow_failure"; "filc_check_function_call_fail"].

(** The remaining calls have only calling-convention guarantees.
    Atomic loads, stores and CAS need tagged boxes because [shadow_word]
    assumes even lowers. TLS allocation needs the thread's root vector.
    Jump buffers need saved frame identities and a second return rule. *)
Definition partial_helpers := ["filc_allocate_thread_local"; "filc_allocate_thread_local_with_ptrs";
  "filc_jmp_buf_recreate"; "_setjmp"; "filc_load_ptr_atomic_with_manual_tracking_outline";
  "filc_store_ptr_atomic_outline"; "filc_strong_cas_ptr_with_manual_tracking";
  "filc_defer_or_run_global_ctor"; "filc_run_global_dtor"].
Definition partial name := In name partial_helpers.

Record honest (rt : Amd64Flow.linkage) : Prop := {
  start_ok : contract rt (valid_call w) begin_name (fun v t =>
    thread_call 0 (Some (top v + 8)) v t /\ transition view started v t /\
    forall K, survives K history (if reg64_at v RSI =? 0 then word_at v (top v + 8) else reg64_at v RSI) v t);
  end_ok : contract rt (valid_call w) end_name (fun v t =>
    thread_call 0 None v t /\ transition view ended v t /\ unchanged v t);
  promote_ok : contract rt (valid_call w) "filc_promote_args_to_heap" promote;
  relocations_ok : contract rt (valid_call w) "filc_execute_constant_relocations" relocation_effect;
  cursor_ok : contract rt (valid_call w) "filc_get_next_ptr_bytes_for_va_arg" advance_cursor;
  return_ok : contract rt (valid_call w) "filc_prepare_to_return_with_data" return_data;
  growth_ok : contract rt (valid_call w) "filc_thread_ensure_cc_outline_buffer_slow" growth;
  poll_returns : forall v, valid_call w poll_helper v -> exists t, call_helper rt poll_helper v = Some t;
  poll_ok : forall K, contract rt (valid_call w) poll_helper (poll_effect K history);
  ensure_ok : forall K, contract rt (valid_call w) "filc_object_ensure_aux_ptr_outline" (ensure_effect K history);
  barrier_ok : contract rt (valid_call w) "filc_store_barrier_for_lower_slow"
    (fun v t => thread_call 0 None v t /\ forall K, survives K history (word_at v (top v + 8)) v t);
  (** Both contracts assume that the allocator never returns the same base twice in a run,
      although the real Fil-C allocator [reuses addresses after collection](https://filnix.org/stream/b-2026-12-28-allocation-address-reuse.html). *)
  allocate_ok : forall K, contract rt (valid_call w) "filc_allocate" (allocation_effect K history false);
  aligned_ok : forall K, contract rt (valid_call w) "filc_allocate_with_alignment" (allocation_effect K history true);
  stops : forall name, reporter name -> contract rt (valid_call w) name (fun _ _ => False);
  partial_ok : forall name, partial name -> contract rt (valid_call w) name
    (convention (if String.eqb name "filc_strong_cas_ptr_with_manual_tracking" then 16 else 0) None)
}.
End Calls.

(** ## Entry from an external caller

    The caller lends us an existing chain of [[frame|frames]]. Its
    youngest frame uses its saved origin until our prologue links a
    new frame. A null link ends the chain without an origin read. *)

From Backend Require Import SelectTerms SelectRep SelectStack Gimso Amd64File.
From Backend Require LocatedMemory.

Definition saved_origin v := if top v =? 0 then 0 else word_at v (top v + 8).

(** A pointer argument can be the last reference to an object that the
    caller needs. The caller must keep that object in its traced set
    until the callee takes responsibility for the argument. *)
Definition caller_roots s m args :=
  (exists links, linked_prefix s 0 (top s) links) /\
  (forall p o, linked_frame s (saved_origin s) p o ->
    accessible S64 p s = true /\ accessible S64 (p+8) s = true /\ o <> 0 /\
    accessible S64 o s = true /\
    let info := word_at s o in let count off := read_at S32 (bytes s) (info+off) in
    accessible S32 (info+16) s = true /\ accessible S32 (info+36) s = true /\
    accessible S32 (info+40) s = true /\ count 36 + count 40 <= count 16 /\
    forall i, 0 <= i < count 16 - count 36 - count 40 -> accessible S64 (p+16+8*i) s = true) /\
  exists K ro, rooted K s (saved_origin s) m /\ heap_on K m ro (arrays_of s) s /\
    (forall p, In (WPtr p) args -> consumed K m (ptr_cap p)) /\
    forall b, traced_slot s (saved_origin s) b -> b <> 0 ->
      K b /\ exists obj, object_region b (m_regions m) = Some obj.

(** Selection must show that the caller's private writes leave the
    runtime's account of memory and the initialization lock alone.
    The thread's frame link is the only thread word in this rule.
    A user store that changes IR memory needs its own update rule. *)
Definition private_change s v t := forall a,
  ~ (limit s - 16 <= a < stack s \/ tls s + 16 <= a < tls s + 24) ->
  bytes t a = bytes v a /\ mapped t a = mapped v a.

Definition site_helpers := [begin_name; end_name; poll_helper;
  "filc_promote_args_to_heap"; "filc_execute_constant_relocations";
  "filc_get_next_ptr_bytes_for_va_arg"; "filc_prepare_to_return_with_data";
  "filc_thread_ensure_cc_outline_buffer_slow"; "filc_object_ensure_aux_ptr_outline";
  "filc_store_barrier_for_lower_slow"; "filc_allocate"; "filc_allocate_with_alignment"].

(** An aligned stack alone cannot authorize an arbitrary call. We
    require an actual external call in this file, reached from this
    entry. Selection still owes the operands and roots of each effect. *)
Definition site s name v :=
  limit s <= stack v <= stack s /\ stack v mod 16 = 0 /\
  (reg64_at v RDI = tls s \/ reporter name \/
   In name ["filc_get_next_ptr_bytes_for_va_arg"; "filc_load_ptr_atomic_with_manual_tracking_outline"; "_setjmp"]) /\
  (reporter name \/ partial name \/ In name site_helpers).

(** This entry condition describes an initial call. [FileCall.ready]
    requires the complete heap. After a collection a caller may have
    only [heap_on] for its retained objects. The stage two export
    adapter must weaken this premise before it can handle reentry. *)
Record ready (w : world) md c : Prop := {
  file_ready : FileCall.ready md c;
  initial_history : represents_memory w (call_machine c) (call_memory c);
  (** A load needs a byte bound even at addresses outside the objects
      that the runtime currently represents. *)
  initial_bytes : LocatedMemory.canonical_memory (call_memory c);
  initial_roots : caller_roots (call_machine c) (call_memory c) (call_arguments c);
  initial_generation : coherent (call_machine c)
    (lock_state w (bytes (call_machine c)) (tls (call_machine c)));
  (** A pending getter publishes into static storage. A cache in a
      borrowed stack slot could instead be overwritten by a spill. *)
  initial_caches : forall cache, In cache (pending (lock_state w (bytes (call_machine c)) (tls (call_machine c)))) ->
    forall x, address cache <= x < address cache + 16 -> ~ reserved (call_machine c) x;
  private_stable : forall v t m, represents_memory w v m -> private_change (call_machine c) v t ->
    represents_memory w t m /\
    lock_state w (bytes t) (tls (call_machine c)) = lock_state w (bytes v) (tls (call_machine c));
  accepts_site : forall rt code (addrs : line_addresses rt code) pc l name v m,
    honest w rt -> compiles_to_amd64 md code -> returns_outside addrs c ->
    amd64_reaches addrs c pc v -> nth_error code pc = Some l ->
    ((local_call code l = None /\ helper_form l = ins0 "call" [plt name]) \/
     (exists a, file_decode code l = Some (Extra (Indirect a)) /\
        let p := effective_address a v in accessible S64 p v = true /\
        line_at addrs (word_at v p) = None /\ external_at addrs (word_at v p) = Some name)) ->
    represents_memory w v m -> site (call_machine c) name v ->
    coherent v (lock_state w (bytes v) (tls (call_machine c))) -> valid_call w name v
}.

Lemma ready_file w md c : ready w md c -> FileCall.ready md c.
Proof. exact (file_ready w md c). Qed.

(** ## A runtime that never collects

    We can test the allocation contracts without assuming a collector.
    Two preinitialized slots hold sixteen bytes each. The byte at address
    eight names the next payload, and 128 marks exhaustion. *)

Section Arena.
Local Open Scope bool_scope.

Definition arena_byte x := if x =? 48 then 80 else if x =? 80 then 112 else 0.
Definition slot_base b := b = 64 \/ b = 96.
Definition slot_object b := mkRegion b (b+16) Heap Live.
Definition cursor v := bytes v 8.

(** Every object sits behind the cursor, even if the caller no longer
    retains it. The history leaves the stack and thread above the arena
    unconstrained. *)
Record arena_history v m : Prop := {
  arena_storage : forall x, 48 <= x < 112 -> bytes v x = arena_byte x /\ mapped v x = true;
  arena_empty : forall x, m_bytes m x = 0 /\ m_aux m x = CNone;
  arena_used : forall b obj, object_region b (m_regions m) = Some obj ->
    slot_base b /\ b < cursor v /\ obj = slot_object b
}.

Definition arena_world := World (fun _ _ => True) arena_history (fun _ _ => released) (fun _ => (0,0)).
Definition bump v b := set_reg S64 RAX (b-16)
  (set_bytes (fun x => if x =? 8 then b+32 else bytes v x) v).
Definition reserve v :=
  if ((cursor v =? 64) || (cursor v =? 96)) && (reg64_at v RSI =? 16) &&
     (128 <=? reg64_at v RSP) && (128 <=? reg64_at v RDI)
  then Some (bump v (cursor v)) else None.

(** The poll returns immediately. Other than the two allocation calls,
    the remaining helpers have no normal return in this model. *)
Definition arena_link := mkLinkage (fun _ => None) (fun name v =>
  if String.eqb name poll_helper then Some v else
  if String.eqb name "filc_allocate" then reserve v else
  if String.eqb name "filc_allocate_with_alignment" then
    if reg64_at v RDX =? 16 then reserve v else None
  else None) (fun _ _ => None).

Lemma arena_slot v m b : arena_history v m -> slot_base b ->
  header_at (set_reg S64 RCX b v) b (slot_object b) false /\
  accessible S64 (b-8) v = true /\ aux_address (bytes v) b = 0.
Proof.
  intros [Store _ _] Slot.
  assert (Read : forall z a, 48 <= a -> a + Z.of_nat (size_bytes z) <= 112 ->
    read_at z (bytes v) a = read_at z arena_byte a).
  { intros z a Lo Hi. apply read_at_agree. intros i Bound. apply Store. lia. }
  assert (Map : forall z a, 48 <= a -> a + Z.of_nat (size_bytes z) <= 112 -> accessible z a v = true).
  { intros z a Lo Hi. apply all_mapped_spec. intros i Bound. apply Store. lia. }
  destruct Slot as [E|E]; subst b; unfold aux_address; split; [constructor|split|constructor|split];
    cbn [bytes mapped set_reg r_life slot_object]; try reflexivity; try discriminate;
    try (apply Map; vm_compute; easy); try (rewrite Read; vm_compute; easy); vm_compute; easy.
Qed.

(** An old retained header fixes the caller's read-only bit and its
    auxiliary address. New slots start writable with no auxiliary array. *)
Lemma arena_heap v m (K : Z -> Prop) ro arrays : arena_history v m ->
  (forall b obj, K b -> object_region b (m_regions m) = Some obj -> ro b = false /\ arrays b = 0) ->
  heap_on K m ro arrays v.
Proof.
  intros Hist Maps. pose proof (arena_used _ _ Hist) as Used.
  constructor.
  2: { intros b obj d other _ _ F G Ne. destruct (Used b obj F) as (Slot & _ & E).
       destruct (Used d other G) as (Other & _ & Eq). subst. destruct Slot, Other; cbn [slot_object r_end]; lia. }
  all: intros b obj Keep Found; destruct (Used b obj Found) as (Slot & _ & E);
    destruct (Maps b obj Keep Found) as [RO Arr].
  - rewrite RO, E. exact (proj1 (arena_slot v m b Hist Slot)).
  - subst obj. intros x Range. cbn [slot_object r_end] in Range.
    assert (Inside : 48 <= x < 112) by (destruct Slot; lia).
    rewrite (proj1 (arena_empty _ _ Hist x)), (proj1 (arena_storage _ _ Hist x Inside)).
    unfold arena_byte. destruct (Z.eqb_spec x 48), (Z.eqb_spec x 80); destruct Slot; lia.
  - subst obj. intros x Range. cbn [slot_object r_end] in Range. apply (arena_storage _ _ Hist). destruct Slot; lia.
  - rewrite Arr. exact (proj2 (arena_slot v m b Hist Slot)).
  - intros x [Nonzero _]. contradiction.
  - intros a _. rewrite Arr. exact (proj2 (arena_empty _ _ Hist a)).
Qed.

Lemma bump_call v b : 128 <= reg64_at v RSP -> 128 <= reg64_at v RDI ->
  thread_call 0 None v (bump v b).
Proof.
  intros Stack Thread.
  assert (Same : forall a, 128 <= a -> word_at (bump v b) a = word_at v a).
  { intros a Hi. apply read_at_agree. intros i Range. cbn [bump set_reg set_bytes bytes].
    destruct (Z.eqb_spec (a+i) 8); [lia|reflexivity]. }
  split.
  - constructor.
    + intros r Outside. destruct r; try reflexivity. exfalso. apply Outside. now left.
    + intros a [Lo _]. split; [apply Same; lia|reflexivity].
  - apply Same. unfold thread_top_frame. lia.
Qed.

Lemma arena_reserve K aligned v t : (aligned = true -> reg64_at v RDX = 16) ->
  reserve v = Some t -> allocation_effect K arena_history aligned v t.
Proof.
  intros Align. unfold reserve. destruct (_ && _) eqn:Test; [|discriminate].
  rewrite !Bool.andb_true_iff, Bool.orb_true_iff, !Z.eqb_eq, !Z.leb_le in Test.
  destruct Test as (((Slot & Size) & Stack) & Thread). intro E. injection E as E. subst t.
  split; [now apply bump_call|]. intros m ro arrays Hist _ Old.
  assert (Base : reg64_at (bump v (cursor v)) RAX + 16 = cursor v).
  { destruct Slot as [E|E]; rewrite E; reflexivity. }
  rewrite Base, Size. assert (Req : heap_req (if aligned then reg64_at v RDX else 8) 16 = mkReq 16 16 Heap).
  { destruct aligned; [rewrite Align by reflexivity|]; reflexivity. }
  rewrite Req. pose proof (arena_used _ _ Hist) as Used.
  split; [vm_compute; easy|]. split.
  - unfold fresh. cbn [req_align req_extent]. repeat split; try (destruct Slot as [E|E]; rewrite E; vm_compute; easy).
    + destruct (object_region (cursor v) (m_regions m)) eqn:F; [|reflexivity].
      destruct (Used _ _ F) as (_ & Lt & _). lia.
    + intros b obj F. destruct (Used _ _ F) as (Other & Lt & Eq). subst obj.
      cbn [slot_object r_end]. destruct Slot, Other; lia.
    + apply (arena_empty _ _ Hist).
    + apply (arena_empty _ _ Hist).
  - assert (Next : arena_history (bump v (cursor v)) (allocated m (mkReq 16 16 Heap) (cursor v))).
    { constructor.
      - intros x Range. cbn [bump bytes mapped set_reg set_bytes].
        destruct (Z.eqb_spec x 8); [lia|now apply (arena_storage _ _ Hist)].
      - exact (arena_empty _ _ Hist).
      - intros b obj. cbn [allocated m_regions object_region r_base].
        change (cursor (bump v (cursor v))) with (cursor v + 32).
        destruct (Z.eqb_spec (cursor v) b) as [Eq|Ne].
        + subst b. intro F. injection F as F. subst obj. split; [exact Slot|]. split; [lia|reflexivity].
        + intro F. destruct (Used _ _ F) as (Other & Lt & Eq). auto with zarith. }
    split; [exact Next|]. apply arena_heap; [exact Next|].
    intros b obj Keep. cbn [allocated m_regions object_region r_base]. rewrite (Z.eqb_sym b (cursor v)).
    destruct (Z.eqb_spec (cursor v) b) as [Eq|Ne]; [auto|].
    intro F. destruct Keep as [Keep|Eq]; [|congruence].
    destruct (Used _ _ F) as (Other & _ & Eq). subst obj.
    destruct (arena_slot _ _ _ Hist Other) as [Header [_ Array]].
    pose proof (headers_on _ _ _ _ _ Old _ _ Keep F) as OldHeader.
    destruct (array_on _ _ _ _ _ Old _ _ Keep F) as [_ A].
    split; [rewrite <- (readonly_flag _ _ _ _ OldHeader); exact (readonly_flag _ _ _ _ Header)|congruence].
Qed.

Theorem arena_honest : honest arena_world arena_link.
Proof.
  constructor; try (unfold contract; intros; discriminate).
  - intros v _. exists v. reflexivity.
  - intros K v t _ E. change (Some v = Some t) in E. injection E as E. subst t.
    split.
    + split; [constructor; unfold kept_regs; auto|reflexivity].
    + intros m ro arrays Hist _ Heap. auto.
  - intros K v t _ Call. apply arena_reserve; [discriminate|exact Call].
  - intros K v t _ Call. change ((if reg64_at v RDX =? 16 then reserve v else None) = Some t) in Call.
    destruct (Z.eqb_spec (reg64_at v RDX) 16); [now apply arena_reserve|discriminate].
  - intros name Report v t _ Call. unfold reporter in Report.
    repeat destruct Report as [E|Report]; try contradiction; subst name; discriminate.
  - intros name Partial v t _ Call. unfold partial in Partial.
    repeat destruct Partial as [E|Partial]; try contradiction; subst name; discriminate.
Qed.

(** The caller keeps its first result at frame offset sixteen while it
    requests the second object. We check the root and both payloads so
    the allocation obligations cannot hold merely because a call fails. *)
Definition arena_start := mkMachine
  (fun r => match r with RSP => 320 | RDI => 128 | RSI | RDX => 16 | _ => 0 end)
  (fun _ => false)
  (fun x => if x =? 8 then 64 else if x <? 128 then arena_byte x else
    match x with 144 => 160 | 168 => 200 | 176 => 64 |
    200 => 224 | 240 => 1 | _ => arena_byte x end) (fun _ => true).

Example arena_run :
  let first := bump arena_start 64 in let last := bump first 96 in
  let empty := mkMem (fun _ => 0) [] (fun _ => CNone) in
  let one := allocated empty (heap_req 8 16) 64 in let two := allocated one (heap_req 16 16) 96 in
  arena_history arena_start empty /\
  call_helper arena_link "filc_allocate" arena_start = Some first /\ reg64_at first RAX + 16 = 64 /\
  call_helper arena_link poll_helper first = Some first /\
  traced_slot first (word_at first (top first + 8)) 64 /\
  call_helper arena_link "filc_allocate_with_alignment" first = Some last /\ reg64_at last RAX + 16 = 96 /\
  call_helper arena_link "filc_allocate" last = None /\ arena_history last two /\
  heap_on slot_base two (fun _ => false) (fun _ => 0) last.
Proof.
  intros first last empty one two.
  assert (Start : arena_history arena_start empty).
  { constructor; [|intros; split; reflexivity|discriminate].
    intros x Range. split; [|reflexivity]. cbn [arena_start mkMachine bytes].
    destruct (Z.eqb_spec x 8), (Z.ltb_spec x 128); try lia; reflexivity. }
  assert (Root : traced_slot first (word_at first (top first + 8)) 64).
  { exists (top first), (word_at first (top first + 8)).
    split; [apply current; vm_compute; easy|]. split; [vm_compute; easy|]. exists 0. vm_compute. easy. }
  destruct (allocate_ok _ _ arena_honest (fun _ => False) arena_start first I eq_refl) as [_ A].
  assert (Init : heap_on (fun _ => False) empty (fun _ => false) (fun _ => 0) arena_start).
  { apply arena_heap; [exact Start|auto]. }
  assert (NoRoots : rooted (fun _ => False) arena_start (word_at arena_start (top arena_start + 8)) empty).
  { intros b obj F. contradiction. }
  destruct (A _ _ _ Start NoRoots Init) as (_ & _ & First & H).
  destruct (aligned_ok _ _ arena_honest (fun b => False \/ b = 64) first last I eq_refl) as [_ B].
  assert (Roots : rooted (fun b => False \/ b = 64) first (word_at first (top first + 8)) one).
  { intros b obj [F|E] _; [contradiction|]. subst b. now apply direct. }
  assert (Last : arena_history last two).
  { exact (proj1 (proj2 (proj2 (B _ _ _ First Roots H)))). }
  split; [exact Start|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [exact Root|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [exact Last|]. apply arena_heap; [exact Last|auto].
Qed.
End Arena.

(** ## Entering a compiled function

    The allocator example starts inside a function with a published
    root. At entry the caller instead supplies an empty stack of roots
    and a stack limit that leaves the arena and thread record separate. *)

From Nanofil Require IRNotation.
From Backend Require Import Amd64AuditInterface Amd64AuditWorld SelectHeap.
Module ArenaEntry.
Import IRNotation.
Definition f := ir_fn{ "export" "f"() -> (RClass L) { @"start": => ret #2 } }.
Definition md := [IFunc f].
Definition s := mkMachine (fun r => match r with RSP => 328 | RDI => 128 | _ => 0 end)
  (fun _ => false) (fun x => if x =? 128 then 176 else if x =? 8 then 64 else arena_byte x)
  (fun _ => true).
Definition m := mkMem (fun _ => 0) [] (fun _ => CNone).
Definition spec : interface.
Proof.
  let value := eval vm_compute in (function_interface (module_symbols md) f) in
  lazymatch value with Some ?x => exact x end.
Defined.
Definition c := mkFunctionCall (symbol spec) f [] m s.
End ArenaEntry.

Section Entry.
Import ArenaEntry.

Example arena_ready : ready arena_world md c.
Proof.
  assert (Range : limit s = 176 /\ stack s = 328 /\ tls s = 128) by (vm_compute; easy).
  destruct Range as (Lim & SP & Th).
  assert (Hist : arena_history s m).
  { constructor; [|intros; split; reflexivity|discriminate].
    intros x Range. split; [|reflexivity]. cbn [s mkMachine bytes].
    destruct (Z.eqb_spec x 128), (Z.eqb_spec x 8); try lia; reflexivity. }
  constructor.
  - split; [|constructor]. split; [now left|].
    exists spec, (Amd64AuditWorld.World s m (fun _ => false) (fun _ => CNone)).
    split; [vm_compute; reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [|split; [reflexivity|split; [intros i Member; contradiction|exact I]]].
    split.
    + constructor.
      * vm_compute. easy.
      * vm_compute. easy.
      * vm_compute. easy.
      * left. vm_compute. easy.
      * intros b obj. discriminate.
      * intros b obj. discriminate.
      * intros b obj d other. discriminate.
      * intros b obj. discriminate.
      * intros b obj. discriminate.
      * intros r Bad. contradiction.
    + split; [constructor; intros; discriminate|]. split; [vm_compute; easy|].
      split; [intros x R b obj; discriminate|]. split; [left; vm_compute; easy|reflexivity].
  - exact Hist.
  - intro x. change (0 <= m_bytes m x < 256). rewrite (proj1 (arena_empty _ _ Hist x)). lia.
  - split; [exists []; reflexivity|].
    assert (Empty : forall p o, linked_frame s (saved_origin s) p o -> False).
    { intros p o Link. induction Link; [apply H; reflexivity|assumption]. }
    split; [intros p o Link; contradiction (Empty p o Link)|].
    exists (fun _ => False), (fun _ => false). split; [intros b obj Bad; contradiction|].
    split; [constructor; intros; contradiction|]. split; [intros p Bad; contradiction|].
    intros b (p & o & Link & _). contradiction (Empty p o Link).
  - split; [constructor|]. split; [intros x Bad; contradiction|]. split; [auto|constructor].
  - intros cache Bad. contradiction.
  - intros v t mem [Store Zero Used] Change. split; [|reflexivity].
    change (private_change s v t) in Change. unfold private_change in Change. rewrite Lim, SP, Th in Change.
    constructor; [|exact Zero|].
    + intros x Inside. destruct (Change x ltac:(lia)) as [B M]. rewrite B, M. now apply Store.
    + unfold cursor in *. rewrite (proj1 (Change 8 ltac:(lia))). exact Used.
  - intros. exact I.
Qed.
End Entry.
