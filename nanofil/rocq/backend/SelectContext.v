(** A caller can describe its suspended frames without giving the
    callee their IR. It supplies the private bytes, the slots that
    hold live [[root]] words and the address where it expects to resume.

    A call into another file can reach a runtime helper that the first
    file never calls. The runtime must accept calls it can reach across
    both files. Each caller chooses which private bytes the runtime must
    preserve. The linker must check the runtime contract for every valid
    choice. It must give both files one set of static names and
    one memory image, or distinguish each module's names and image. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Ops Semantics.
From Backend Require Import Asm Plan Abi Layout EmitData Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Flow Amd64NativeHeap Amd64AuditInterface Amd64AuditWorld Amd64Procedure Amd64File Amd64Published
  Located SelectTerms Gimso SelectHeap SelectFootprint SelectRep SelectStack SelectInstall SelectHomes SelectRuntime
  SelectRetained SelectFramed SelectReturn.
From Backend Require LocatedMemory.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma pins w rt : honest w rt -> data_links w rt /\ origin_links w rt /\
  forall n b, function_lower w n = Some b ->
    symbol_address rt (function_object_symbol (name_text n)) = Some (b-16).
Proof.
  intro H. split; [exact (linked_data _ _ H)|]. split; [exact (linked_origins _ _ H)|].
  intros n b Pin. exact (proj1 (linked_functions _ _ H n b Pin)).
Qed.

(** The linker chooses an image of the immutable [[origin]] records
    and a minimum stack limit. Neither depends on which function runs
    first. *)
Record static_link w md image floor : Prop := {
  functions : forall n, local_value md n -> exists b, function_lower w n = Some b;
  definitions : forall n lk align items linkage flags, In (IData n lk align items) md ->
    linkage_flags lk = Some (linkage,flags) -> exists g, data_cache w n = Some (g,has_readonly flags);
  records : forall f, In (IFunc f) md -> forall which, In which ["c";"n"] ->
    exists o info, In (Some (name_text (fn_name f),which),o,info) (origin_table w) /\
      forall pl, lower_function (module_symbols md) f = Some pl ->
        origin_counts image info (if setjmp_func f then pl else share_param_lowers f pl);
  listed_records : forall o info, listed w o info -> o <> 0 /\ word_at image o = info;
  depths : forall f spec, In (IFunc f) md -> function_interface (module_symbols md) f = Some spec ->
    stack_depth (bounds spec) <= floor
}.

(** Every function uses the stack that the first caller supplied.
    When a function writes to memory, the runtime must still recognize
    the heap and find the same lock in the thread record. *)
Record outermost w o image floor : Prop := {
  initial_floor : floor = limit (call_machine o);
  image_agrees : metadata_kept w image (call_machine o);
  image_space : forall x, metadata w x -> mapped (call_machine o) x = true /\ ~ reserved (call_machine o) x;
  header_space : forall n b x, function_lower w n = Some b -> b-16 <= x < b -> ~ lent o x;
  cache_space : forall n g ro, data_cache w n = Some (g,ro) ->
    forall x, address g <= x < address g + 16 -> ~ lent o x /\ ~ reserved (call_machine o) x;
  reservation : exists sy spec env, function_interface sy (call_function o) = Some spec /\
    symbol spec = call_label o /\ initial env = call_machine o /\
    FileCall.entry_check (function_lower w) (bounds spec) env /\
    limit (initial env) - stack_slack + 8 <= Amd64AuditWorld.sp env /\
    backing (limit (initial env) - stack_slack) env /\
    (exists K, FileCall.stack_inputs_for (call_function o) env K) /\ Amd64AuditWorld.objects env = call_memory o;
  private_writes : forall v t m, represents_memory w v m -> private_change (call_machine o) v t ->
    represents_memory w t m /\
    lock_state w (bytes t) (tls (call_machine o)) = lock_state w (bytes v) (tls (call_machine o));
  scalar_writes : forall v t m (K : SelectFootprint.tracked) ro arrays b obj a z value,
    represents_memory w v m -> heap_on K m ro arrays v -> K b -> object_region b (m_regions m) = Some obj ->
    r_life obj = Live -> addr b <= a -> a + Z.of_nat (size_bytes z) <= r_end obj -> mapped t = mapped v ->
    (forall x, bytes t x = write_at z (bytes v) a value x) ->
    represents_memory w t (store_bytes m a (Z.of_nat (size_bytes z)) value) /\
    lock_state w (bytes t) (tls (call_machine o)) = lock_state w (bytes v) (tls (call_machine o));
  pointer_writes : forall v t m (K : SelectFootprint.tracked) ro arrays b obj a p lw,
    represents_memory w v m -> heap_on K m ro arrays v -> authorized w K -> K b -> object_region b (m_regions m) = Some obj ->
    r_life obj = Live -> pointer_position (addr b) obj a -> arrays b <> 0 -> ro b = false ->
    access_res m a (Obj b) 8 Write 8 = Some ok -> home_lower w K m ro v lw (ptr_cap p) ->
    0 <= ptr_addr p < 2^64 -> mapped t = mapped v ->
    (forall x, bytes t x = write_at S64 (write_at S64 (bytes v) (arrays b + (a-addr b)) lw) a (ptr_addr p) x) ->
    represents_memory w t (store_aux (store_bytes m a 8 (ptr_addr p)) a (ptr_cap p)) /\
    lock_state w (bytes t) (tls (call_machine o)) = lock_state w (bytes v) (tls (call_machine o))
}.

(** The collector sees a memory and a set of retained objects. It
    needs neither the caller's module nor its current IR instruction. *)
Record retained w s m v K ro arrays : Prop := {
  history : represents_memory w v m;
  locks : coherent v (lock_state w (bytes v) (tls s));
  caches : caches_apart s (lock_state w (bytes v) (tls s));
  storage : private_heap s K m ro arrays v;
  published : cache_state w K m ro v;
  apart : protected_apart w s K m arrays v;
  shadows : shadow_rules w s K m arrays v;
  metadata_intact : metadata_kept w s v
}.

Lemma project_heap w md o l v K ro arrays : retained_on w md o l v K ro arrays ->
  retained w (call_machine o) (lc_mem l) v K ro arrays.
Proof. intros []; constructor; assumption. Qed.

(** The caller records the actual argument locations. A private entry
    can use different locations from the public entry of the same function. *)
Record context := Context {
  outer : machine;
  loan : Z -> Prop;
  continuation : Z;
  links : list Z;
  saved : footprint;
  kept : SelectFootprint.tracked;
  readonly : oid -> bool;
  arrays : oid -> Z;
  wire : list (name * argument)
}.

Definition packet_at F w c :=
  let s := call_machine c in let m := call_memory c in
  let env := Amd64AuditWorld.World s m (readonly F) (fun _ => CNone) in
  paired env (fun low cap => exists lw, incoming env low = Some lw /\ home_lower w (kept F) m (readonly F) s lw cap)
    (wire F) (bindings (call_function c) (call_arguments c)).

(** The callee can reach the stack check even when its frame will not
    fit. Every pointer argument already has a physical [[lower]],
    including one that the collector redirected to the free singleton. *)
Definition entered F w c :=
  let s := call_machine c in let m := call_memory c in let base := outer F in
  caller_pc s = continuation F /\ limit s - stack_slack + 8 <= stack s /\ stack s mod 16 = 8 /\
  (forall x, loan F x -> mapped s x = mapped base x) /\
  ((s = base /\ lent c = loan F) \/ forall i, In (LocStack i) (inputs (call_function c)) ->
    limit s - stack_slack <= stack s + 8 + 8*i /\ stack s + 16 + 8*i <= stack base) /\
  limit s = limit base /\ tls s = tls base /\ stack s <= stack base /\
  retained w base m s (kept F) (readonly F) (arrays F) /\ lock_state w (bytes s) (tls s) = released /\
  linked_prefix s (top_link base base) (top_link base s) (links F) /\
  typed (saved F) w (kept F) m (readonly F) s /\ separated (saved F) (kept F) m (arrays F) s /\
  LocatedMemory.canonical_memory m /\ Runtime.objects_fit (m_regions m) /\ Runtime.freed_empty (m_regions m) /\
  Forall2 (fun p x => word_at_class (fst p) x = Some x) (fn_params (call_function c)) (call_arguments c) /\
  packet_at F w c.
