(** A variadic adapter reads arguments from a thread buffer. Using the
    private body's calling convention at that entry would let the adapter
    read words in the caller's frame. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics Machine Steps ExternalMachine.
From Backend Require Import Asm Plan Abi Layout EmitData Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  SelectFootprint Amd64Published Amd64NativeHeap SelectLocalSpace Amd64AllocatedHome
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Amd64AuditInterface Amd64StaticUsesLines
  Amd64AuditCompiler Amd64Compiled Gimso Located LocatedAllocation SelectTerms SelectRep
  SelectStack SelectHeap SelectRuntime SelectContext SelectFramedSafety SelectIndirectLink SelectImport
  SelectCall SelectDriver SelectReturn SelectAdapterFrame SelectReservation.
From Backend Require SelectPacket SelectNamedTarget SelectVariadicDepth SelectSnapshotLayout
  SelectFramed SelectInv SelectRetained SelectFileExit SelectHomes SelectInstall SelectSuspended
  SelectSnapshotLines Amd64LoopGuard LocatedTyped SelectGenericSend SelectFunctionGet
  SelectSnapshotPacket SelectVariadicStep.
Import ListNotations Semantics.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** The private body still contains [VaArgs]. Its label distinguishes
    its stack arguments from the adapter's two inline arrays. *)
Definition adapter c := let f := call_function c in
  variadic_func f && String.eqb (call_label c) (impl_symbol 0 (name_text (fn_name f))).
Definition stack_end c := stack (call_machine c) + 8 + 8 *
  (if adapter c then 0 else Z.max 0
    (snd (fst (typed_locations (Abi.fast_params (fn_params (call_function c))) Registers)))).
Definition lent c x := let s := call_machine c in
  limit s - stack_slack <= x < stack_end c \/ tls s <= x < tls s + 24 \/ cc s x.
Definition backed c v := forall x, lent c x -> mapped v x = mapped (call_machine c) x.
Definition overflow_backed w c := let s := call_machine c in
  forall v m, represents_memory w v m -> forall x, stack s+8 <= x < stack_end c -> mapped v x = mapped s x.
Definition image_owned c m v p n (r : rights) :=
  let s := call_machine c in
  (limit s - stack_slack <= p /\ p + n <= stack s + 8 /\ (r = Write -> p + n <= stack s)) \/
  (tls s <= p /\ p + n <= tls s + 24 /\ (r = Write -> p = tls s + 16 /\ n = 8)) \/
  (adapter c = false /\ r = Read /\ exists i, In (LocStack i) (inputs (call_function c)) /\
    stack s + 8 + 8*i <= p /\ p+n <= stack s + 16 + 8*i) \/
  (r = Read /\ exists K ro arrays lw obj, heap_on K m ro arrays v /\
    object_region lw (m_regions m) = Some obj /\
    lower_on K m ro v (addr lw) (Amd64Checks.object_cap lw (ro lw)) /\ addr lw - 16 <= p /\ p+n <= addr lw) \/
  (exists b obj, object_region b (m_regions m) = Some obj /\
    (exists K ro arrays, heap_on K m ro arrays v /\ K b) /\
    arrays_of v b <> 0 /\ arrays_of v b <= p /\ p+n <= arrays_of v b + (r_end obj-addr b)) \/
  (r = Read /\ n = 8 /\ exists K ro arrays b a q,
    heap_on K m ro arrays v /\ K b /\ box_at m arrays v b a q /\ p = q+8) \/
  (n = 8 /\ exists i, 0 <= i < 32 /\
    (p = tls s + thread_cc_inline_buffer + 8*i \/ p = tls s + thread_cc_inline_aux_buffer + 8*i)).
Definition stack_space w o := forall v m, represents_memory w v m ->
  forall K ro arr, heap_on K m ro arr v -> authorized w K -> forall x, limit (call_machine o) - stack_slack <= x < stack_end o ->
    (forall b obj, K b -> object_region b (m_regions m) = Some obj ->
       (x < addr b-16 \/ Z.max (addr b) (r_end obj) <= x) /\ ~ in_array arr b obj x /\
       forall a q, box_at m arr v b a q -> x < q \/ q+16 <= x) /\
    (forall lw cap, shadow_ref K m arr v lw cap -> ~ (lw-16 <= x < lw)) /\
    ~ handle_word K x.
Definition registration D w c K ro := let s := call_machine c in let m := call_memory c in
  (forall x, private D x -> ~ lent c x /\
    forall n g flag, data_cache w n = Some (g,flag) -> x < address g \/ address g+16 <= x) /\
  numbered_roots D w s /\ separated D K m (arrays_of s) s /\ typed D w K m ro s /\
  (forall i, SelectRuntime.pins D i -> frozen (private D) s (addr i) /\ SelectRuntime.present K m i) /\
  (forall k i, handle_pins D k i -> frozen (private D) s (addr i) /\ handles K k i) /\
  (forall b, hidden D b -> ~ K b) /\
  forall b, hidden D b -> exists e,
    object_region b (m_regions m) = Some (mkRegion b e Stack Live).

Definition confined base c D := forall x, private D x ->
  stack (call_machine c)+8 <= x < stack base+8 /\ ~ lent c x.
Definition data_tables w md c :=
  (forall n lk align items linkage flags, In (IData n lk align items) md ->
    linkage_flags lk = Some (linkage,flags) -> exists g, data_cache w n = Some (g,has_readonly flags) /\
      existsb (name_eqb n) (imported_data_names w) = false) /\
  forall n g ro, data_cache w n = Some (g,ro) ->
    forall x, address g <= x < address g + 16 -> ~ lent c x /\ ~ reserved (call_machine c) x.
Definition prefix_ok f args := let n := List.length (fn_params f) in
  (n <= List.length args <= 32)%nat /\
  map fst (fn_params f) = firstn n (map SelectPacket.arg_class args) /\
  Forall (fun arg => In (SelectPacket.arg_class arg) [W;L;P]) args.
Definition cells w c K ro args := let s := call_machine c in let xs := call_arguments c in
  prefix_ok (call_function c) args /\ get_reg S64 RDX s = 8 * Z.of_nat (List.length args) /\
  SelectGenericSend.packet_at c (home_lower w K (call_memory c) ro s) s 0 args xs /\
  LocatedTyped.pointer_arguments xs /\ LocatedTyped.canonical_args (call_function c) xs.
Definition drop f := stack_bytes (Z.of_nat (SelectSnapshotLayout.spills (List.length (Abi.fast_params (fn_params f))))).
Definition generic_call w md c := let f := call_function c in let s := call_machine c in
  let m := call_memory c in let sy := Abi.module_symbols md in
  In (IFunc f) md /\ adapter c = true /\ local_objects f = [] /\
  In (fn_ret f) [RVoid;RClass W;RClass L;RClass P] /\ SelectNamedTarget.separate f = true /\
  SelectFunctionGet.function_ok md (fn_name f) = true /\
  function_lower w (fn_name f) = Some (get_reg S64 RSI s) /\
  (forall g spec, In (IFunc g) md -> function_interface sy g = Some spec ->
    Amd64AuditWorld.stack_depth (bounds spec) <= limit s) /\
  stack s mod 16 = 8 /\ stack s + 8 <= size_modulus S64 /\
  limit s - stack_slack + 8 <= stack s /\
  exists args pl rc K ro, Abi.lower_function sy f = Some pl /\ allocated_context sy f pl = Some rc /\
    limit s <= stack s - 24 + SelectVariadicDepth.promotion_depth args /\
    SelectVariadicDepth.promotion_depth args + drop f + 16 + Z.max 0 (SelectRep.depth rc) <= stack_slack /\
    backing (limit s - stack_slack) (Amd64AuditWorld.World s m ro (fun _ => CNone)) /\
    private_heap s K m ro (arrays_of s) s /\
    (forall x, reserved s x -> forall b obj, K b -> object_region b (m_regions m) = Some obj ->
      (x < addr b - 16 \/ Z.max (addr b) (r_end obj) <= x) /\ ~ in_array (arrays_of s) b obj x) /\
    caller_roots w K s m /\ cells w c K ro args /\ cache_state w K m ro s /\
    origin_tables w md s /\ shadow_rules w s K m (arrays_of s) s /\
    protected_apart w s K m (arrays_of s) s /\ registration (registered_frame w) w c K ro.

(** Both callers must protect the same objects in memory. They differ
    in where they put their arguments and how much stack space they
    lend. A caller with a fixed argument list can still use the public
    entry test unchanged. *)
Module Generic.
Record ready (w : world) md c : Prop := {
  initial_call : generic_call w md c;
  initial_history : represents_memory w (call_machine c) (call_memory c);
  function_space : forall n b x, function_lower w n = Some b -> function_bytes w n b x -> ~ lent c x;
  (** A load needs a byte bound even at addresses outside the objects
      that the runtime currently represents. *)
  initial_bytes : LocatedMemory.canonical_memory (call_memory c);
  (** A [[renew]] compares addresses within the 48-bit address space.
      Every object must fit there, and a freed object must have empty
      bounds so that even a one-sided check detects the free. *)
  initial_regions : Runtime.objects_fit (m_regions (call_memory c)) /\
    Runtime.freed_empty (m_regions (call_memory c));
  (** This theorem excludes a call made from inside a global initializer. *)
  initial_generation : lock_state w (bytes (call_machine c)) (tls (call_machine c)) = released;
  initial_data : data_tables w md c;
  initial_functions : forall n, local_value md n -> exists b, function_lower w n = Some b;
  initial_fast : forall n g sig, local_fast md n g sig -> exists entry, fast_object w n = Some (sig,entry);
  (** The link must supply a function for every direct outside call.
      A data definition in another file cannot satisfy this requirement. *)
  initial_import : forall n, outside_name md n -> imported w n = true /\ exists b, function_lower w n = Some b;
  initial_imported_value : forall n, value_only_import md n -> exists g flag obj,
    imported_data w n = Some (g,flag) /\ object_region (global_id (payload_base g)) (m_regions (call_memory c)) = Some obj /\
    r_kind obj = GlobalData /\ r_life obj = Live;
  private_stable : forall v t m, represents_memory w v m -> private_change (call_machine c) v t ->
    represents_memory w t m /\
    lock_state w (bytes t) (tls (call_machine c)) = lock_state w (bytes v) (tls (call_machine c));
  (** A scalar store changes the payload on both machines. *)
  payload_stable : forall v t m (K : SelectFootprint.tracked) ro arrays b obj a z value,
    represents_memory w v m -> heap_on K m ro arrays v -> K b -> object_region b (m_regions m) = Some obj ->
    r_life obj = Live -> addr b <= a -> a + Z.of_nat (size_bytes z) <= r_end obj -> mapped t = mapped v ->
    (forall x, bytes t x = write_at z (bytes v) a value x) ->
    represents_memory w t (store_bytes m a (Z.of_nat (size_bytes z)) value) /\
    lock_state w (bytes t) (tls (call_machine c)) = lock_state w (bytes v) (tls (call_machine c));
  (** GIMSO requires the world's memory relation to survive a pointer
      store as well. The processor writes the [[lower]] first and then
      the address. The relation must hold again after both writes. *)
  pointer_stable : forall v t m (K : SelectFootprint.tracked) ro arrays b obj a p lw,
    represents_memory w v m -> heap_on K m ro arrays v -> authorized w K -> K b -> object_region b (m_regions m) = Some obj ->
    r_life obj = Live -> pointer_position (addr b) obj a -> arrays b <> 0 -> ro b = false ->
    access_res m a (Obj b) 8 Write 8 = Some ok -> home_lower w K m ro v lw (ptr_cap p) ->
    0 <= ptr_addr p < 2^64 -> mapped t = mapped v ->
    (forall x, bytes t x = write_at S64 (write_at S64 (bytes v) (arrays b + (a-addr b)) lw) a (ptr_addr p) x) ->
    represents_memory w t (store_aux (store_bytes m a 8 (ptr_addr p)) a (ptr_cap p)) /\
    lock_state w (bytes t) (tls (call_machine c)) = lock_state w (bytes v) (tls (call_machine c));
  initial_locals : local_requirements w md c;
  initial_cc : inline_space c;
  registered_confined : exists thread, stack (call_machine c) <= stack thread /\ confined thread c (registered_frame w)
}.
End Generic.
Import SelectContext.
Definition packet_delivery E (scan : tracked -> Prop) F w ge c k v o t := exists fr fuel ir (K : tracked) ro arrays,
  call_frame (call_function c) (call_arguments c) = Some fr /\ fuel < 0 /\
  ir_runs E ge (mkConfig fr [] (call_memory c) fuel) ir /\ c_callers ir = [] /\ final ge ir o /\
  same_exit (Returned k) o /\ invalidate_locals (fr_locals (c_frame ir)) (c_mem ir) = Some t /\
  (forall n b, In (n,Some b) (fr_locals (c_frame ir)) -> ~ K b) /\
  k = continuation F /\ SelectFramed.restored c k v /\ SelectInv.callers_linked w (outer F) (call_machine c) v /\
  (forall r, fn_ret (call_function c) = Abi.result_ret r -> buffer_result w K t ro c v r o o) /\
  retained w (outer F) t v K ro arrays /\ lock_state w (bytes v) (tls (outer F)) = released /\
  (forall x, loan F x -> mapped v x = mapped (outer F) x) /\ word_at v (tls (outer F)) = limit (outer F) /\
  scan K /\ SelectRetained.holds (registered_frame w) w c t v K ro arrays.

Definition generic_file_result E w ge c k v o t :=
  packet_delivery E (fun K => context_slots w (call_machine c) K t v (stack v))
    (SelectContext.Context (call_machine c) (lent c) (SelectReturn.caller_pc (call_machine c)) []
      (Footprint (fun _ => False) (fun _ _ => False)) (plain (fun _ => False)) (fun _ => false)
      (arrays_of (call_machine c)) []) w ge c k v o t /\
  objects_fit (m_regions t) /\ SelectFileExit.packet (fn_ret (call_function c)) o.

Definition result E w ge c why v o m := if adapter c then
  match why with
  | Returned pc => generic_file_result E w ge c pc v o m
  | StackOverflow => True
  | AccessFailure => SelectRep.result AccessFailure v o m
  end else SelectFileExit.file_result E w ge c why v o m.
