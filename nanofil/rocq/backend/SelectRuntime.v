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

Inductive frame_chain v head origin : Z -> Z -> Prop :=
| current : head <> 0 -> frame_chain v head origin head origin
| parent p o : frame_chain v head origin p o -> word_at v p <> 0 ->
    frame_chain v head origin (word_at v p) (word_at v (word_at v p + 8)).
Definition linked_frame v := frame_chain v (top v).
Definition saved_origin v := if top v =? 0 then 0 else word_at v (top v + 8).

From Backend Require Import SelectTerms SelectRep SelectStack Gimso Amd64File Amd64Procedure SelectFunctionRoot.
From Backend Require SelectFile.
Record cache := Cache { address : Z; payload_base : Z }.
Definition cache_pair v c x := accessible S64 (address c) v = true /\
  accessible S64 (address c + 8) v = true /\
  word_at v (address c) = x /\ word_at v (address c + 8) = x.
Definition published v c := cache_pair v c (payload_base c).

(** The caller names the bytes it needs after the call and the slots
    that hold pointers. It also records which allocation each suspended
    [[lower]] names, since two allocations can share an address.
    The caller hides its stack objects from the callee, but the collector
    still follows the pointers that these objects contain. *)
Record footprint := RegisteredFrame {
  private : Z -> Prop;
  roots : Z -> cap -> Prop;
  pins : oid -> Prop;
  handle_pins : special_kind -> oid -> Prop;
  hidden : oid -> Prop
}.
Definition Footprint bytes slots := RegisteredFrame bytes slots (fun _ => False) (fun _ _ => False) (fun _ => False).
Definition empty_frame := Footprint (fun _ => False) (fun _ _ => False).
Definition frame_unchanged F s v := forall x, private F x ->
  bytes v x = bytes s x /\ mapped v x = mapped s x.
(** An atomic pointer update writes two words in a box. Neither word
    may overwrite the caller's private data. We read the tag on the
    machine to find the box that holds the pointer. *)
Definition separated F (K : tracked) m arrays v := forall x, private F x ->
  ~ handle_word K x /\
  forall b obj, K b -> object_region b (m_regions m) = Some obj ->
    (x < addr b \/ r_end obj <= x) /\ ~ SelectHeap.in_array arrays b obj x /\
    forall a q, box_at m arrays v b a q -> x < q \/ q+16 <= x.

(** We index the current generation by its owning thread. An empty
    stack of unfinished initializers means this thread holds no lock.
    The pending list also includes initializers that have finished. *)
Record generation := Generation { active : list cache; pending : list cache }.
Definition generations := byte_map -> Z -> generation.
Record world := World {
  valid_call : string -> machine -> Prop;
  borrows : function_call -> string -> machine -> Prop;
  represents_memory : machine -> Memory.mem -> Prop;
  lock_state : generations;
  getter_pair : Z -> Z * Z;
  data_cache : name -> option (cache * bool);
  origin_table : list (option (string * string) * Z * Z);
  (** The symbol names the header. A redirected lower points just
      past it, where the runtime sets the upper bound too. *)
  singleton : Z;
  function_lower : name -> option Z;
  outside_function : Z -> Prop;
  issued : special_kind -> oid -> Prop;
  fast_object : name -> option (Z * Z);
  imported : name -> bool;
  (** The link supplies the names it positively classifies as imported data.
      A file that only copies an address cannot make that distinction. *)
  imported_data_names : list name;
  (** A caller registers the private bytes and pointer slots it needs
      in suspended frames after the call and does not lend to the callee.
      The linker must confine these bytes to this thread's stack for
      all three guarantees about writes, allocation and publication.
      The same restriction applies to every counted array reached
      through a stack auxiliary slot, including its header and padding. *)
  registered_frame : footprint;
  (** The IR assigns named locals addresses in this half-open interval.
      A file that calls a function with locals reserves a range above
      the addresses that outside code can allocate. Machine locals use
      stack slots, so their addresses need not match the IR addresses. *)
  local_space : Z * Z
}.

Definition rebind w D := World (valid_call w) (borrows w) (represents_memory w) (lock_state w)
  (getter_pair w) (data_cache w) (origin_table w) (singleton w) (function_lower w)
  (outside_function w) (issued w) (fast_object w) (imported w) (imported_data_names w) D (local_space w).

Definition imported_data w n :=
  if existsb (name_eqb n) (imported_data_names w) then data_cache w n else None.

Definition data_getter w helper := (String.prefix "pizlonated_" helper &&
  existsb (fun n => String.eqb helper (getter_symbol (name_text n))) (imported_data_names w))%bool.

(** A signature mismatch sends the call to the generic entry.
    The linker must protect both addresses and the signature. *)
Definition function_bytes w n b x := b-16 <= x < b \/
  (exists row, fast_object w n = Some row) /\ b <= x < b+24.

(** The linker names both origins of each compiled function. An outer
    caller can supply an anonymous record from another file. Only the
    pointer and the three counts enter the collector's slot calculation. *)
Definition listed w o info := exists key, In (key,o,info) (origin_table w).
Definition metadata w x := singleton w - 16 <= x < singleton w \/ (exists o info, listed w o info /\
  (o <= x < o+8 \/ info+16 <= x < info+20 \/ info+36 <= x < info+44)) \/
  (exists n b, function_lower w n = Some b /\ function_bytes w n b x) \/
  exists b, outside_function w b /\ b-16 <= x < b.

(** The collector reads a [[lower]] directly from each ordinary slot.
    To find where these slots end, it subtracts the number of array
    slots and jump buffers from the total slot count. *)
Definition ordinary v info i :=
  let count off := read_at S32 (bytes v) (info + off) in
  0 <= i < count 16 - count 36 - count 40.

(** The last slots hold jump buffers. Immediately before them, each
    auxiliary slot holds zero or the address of a counted array of
    [[lower]] words. A caller may place its array below the frame
    record. Nanofil places its own arrays above the entire row. *)
Definition aux_index v info i :=
  let count d := read_at S32 (bytes v) (info+d) in
  count 16 < 2^32-1 /\ count 36 + count 40 <= count 16 /\
  count 16 - count 36 - count 40 <= i < count 16 - count 36.

Definition aux_readable v a := 0 <= a /\ a+8 <= 2^64 /\ a mod 8 = 0 /\ accessible S64 a v = true.

Definition valid_aux v floor p info slot :=
  aux_readable v slot /\ let a := word_at v slot in
  a = 0 \/ ((floor <= a \/ p+16+8*read_at S32 (bytes v) (info+16) <= a) /\
    aux_readable v a /\ word_at v a < 2^32-1 /\
    forall j, 0 <= j < word_at v a -> aux_readable v (a+8+8*j)).

Definition aux_locations v slot q := q = slot \/
  let a := word_at v slot in a <> 0 /\ (q = a \/ exists j, 0 <= j < word_at v a /\ q = a+8+8*j).

Definition aux_apart thread q := (q+8 <= thread \/ thread+24 <= q) /\
  forall x, q <= x < q+8 -> ~ cc_at thread x.

Definition aux_storage v floor p o q := exists i, aux_index v (word_at v o) i /\
  let slot := p+16+8*i in valid_aux v floor p (word_at v o) slot /\ aux_locations v slot q.

(** Restoring the top origin overwrites the second word of the frame.
    A local array lies above that word. An older array may lie below
    its own frame, but it still lies above the caller's stack loan. *)
Lemma storage_floor v floor p o q low : low <= floor -> low <= p+16 ->
  aux_storage v floor p o q -> low <= q.
Proof.
  intros F P (i & (_ & Size & Range) & [_ Array] & Loc).
  destruct Loc as [->|[NZ Loc]]; [lia|]. cbn zeta in Array.
  destruct Array as [Zero|[Order _]]; [contradiction|].
  pose proof (read_at_range S32 (bytes v) (word_at v o+16)).
  destruct Loc as [->|(j & J & ->)]; lia.
Qed.

(** The outer caller owns its links, root slots and counted arrays
    above the return address. We identify them at entry so that a store
    cannot change which words we protect. The arrays occupy stack words
    apart from every retained object's header, payload and shadow. *)
Definition outer_word s x := exists p o, linked_frame s (saved_origin s) p o /\ stack s + 8 <= p /\
  ((p <= x < p+16 \/ exists i, ordinary s (word_at s o) i /\ p+16+8*i <= x < p+24+8*i) \/
   exists q, aux_storage s (stack s+8) p o q /\ q <= x < q+8).

(** A shadow can still point at the header of a freed object after
    the collector drops the object from its root set. The collector
    can also substitute the header of the free singleton. We protect
    either header even after the caller changes its private bytes. *)
Inductive protected_word w s (K : tracked) m (arrays : oid -> Z) v (x : Z) : Prop :=
| protect_reserved : reserved s x -> protected_word w s K m arrays v x
| protect_metadata : metadata w x -> protected_word w s K m arrays v x
| protect_frame : outer_word s x -> protected_word w s K m arrays v x
| protect_data n g flag : data_cache w n = Some (g,flag) -> address g <= x < address g+16 ->
    protected_word w s K m arrays v x
| protect_pending g : In g (pending (lock_state w (bytes v) (tls s))) -> address g <= x < address g+16 ->
    protected_word w s K m arrays v x
| protect_shadow u b obj a lw : private_change s v u -> K b -> object_region b (m_regions m) = Some obj ->
    pointer_position (addr b) obj a -> arrays b <> 0 -> lw = resolved u (read_at S64 (bytes u) (arrays b + (a-addr b))) ->
    ~ (exists i r, addr i = lw /\ K i /\ object_region i (m_regions m) = Some r) -> lw-16 <= x < lw ->
    protected_word w s K m arrays v x.

(** A write to a heap object must never overwrite a return address or
    a cache entry. The caller tells us where it keeps the return address,
    thread data, source locations and named caches. We also protect any
    cache the runtime is filling and any header that an [[aux]] array
    still points to after we stop tracking its object. *)
Definition protected_apart w s (K : tracked) m arrays v := forall x, protected_word w s K m arrays v x ->
  forall b obj, K b -> object_region b (m_regions m) = Some obj ->
    (x < addr b-16 \/ Z.max (addr b) (r_end obj) <= x) /\ ~ SelectHeap.in_array arrays b obj x /\
    forall a q, box_at m arrays v b a q -> x < q \/ q+16 <= x.

(** We need not decide membership in the retained set. If a header
    overlaps a payload or array, the ordinary heap separation rules
    already exclude its object from that set. *)
Lemma shadow_apart w s K m ro arrays v u b obj a lw x d other :
  protected_apart w s K m arrays v -> heap_on K m ro arrays v ->
  private_change s v u -> K b -> object_region b (m_regions m) = Some obj ->
  pointer_position (addr b) obj a -> arrays b <> 0 -> lw = resolved u (read_at S64 (bytes u) (arrays b + (a-addr b))) ->
  lw-16 <= x < lw -> K d -> object_region d (m_regions m) = Some other ->
  (x < addr d \/ r_end other <= x) /\ ~ SelectHeap.in_array arrays d other x /\
  forall y q, box_at m arrays v d y q -> x < q \/ q+16 <= x.
Proof.
  intros Apart Heap Change Keep Found Pos NZ Read Range D F.
  assert (External : ~ (exists i r, addr i = lw /\ K i /\ object_region i (m_regions m) = Some r) ->
    (x < addr d-16 \/ Z.max (addr d) (r_end other) <= x) /\ ~ SelectHeap.in_array arrays d other x /\
    forall y q, box_at m arrays v d y q -> x < q \/ q+16 <= x).
  { intro Out. exact (Apart x (protect_shadow _ _ _ _ _ _ _ u b obj a lw Change Keep Found Pos NZ Read Out Range) d other D F). }
  split.
  - destruct (Z_lt_ge_dec x (addr d)), (Z_lt_ge_dec x (r_end other)); try lia.
    exfalso. enough (N : ~ (exists i r, addr i = lw /\ K i /\ object_region i (m_regions m) = Some r)) by (specialize (External N); lia).
    intros (i & r & Lower & L & R). pose proof (disjoint_on _ _ _ _ _ Heap _ _ _ _ L D R F ltac:(intro Eq; subst i; lia)). lia.
  - split.
    + intro Inside. enough (N : ~ (exists i r, addr i = lw /\ K i /\ object_region i (m_regions m) = Some r)) by exact (proj1 (proj2 (External N)) Inside).
      intros (i & r & Lower & L & R). pose proof (space_on _ _ _ _ _ Heap d other D F x Inside i r L R). lia.
    + intros y q Box. destruct (Z_lt_ge_dec x q), (Z_lt_ge_dec x (q+16)); try lia.
      enough (N : ~ (exists i r, addr i = lw /\ K i /\ object_region i (m_regions m) = Some r)) by exact (proj2 (proj2 (External N)) y q Box).
      intros (i & r & Lower & L & R). pose proof (proj1 (boxes_on _ _ _ _ _ Heap d y q D Box) i r x L R ltac:(lia)). lia.
Qed.

(** A private change cannot overwrite a tag or either word in its box. *)
Lemma private_shadow w s K m arrays v t : protected_apart w s K m arrays v ->
  private_change s v t -> forall b obj, K b -> object_region b (m_regions m) = Some obj ->
  forall x, shadow_bytes m arrays v b obj x -> bytes t x = bytes v x.
Proof.
  intros Apart Change b obj B F x Inside. apply Change. intro Private.
  assert (R : reserved s x) by (unfold reserved,cc,cc_at in *; lia).
  destruct (Apart x (protect_reserved _ _ _ _ _ _ _ R) b obj B F) as (_ & Array & Box).
  destruct Inside as [A|(a & q & Q & Range)]; [contradiction|specialize (Box a q Q); lia].
Qed.

(** Writing an integer must not change which object a pointer names.
    The runtime keeps that information in a separate array. Writes to
    the caller's private storage cannot reach the array either. *)
Lemma protected_transport w s K m m' ro arrays v t :
  protected_apart w s K m arrays v -> heap_on K m ro arrays v -> m_regions m' = m_regions m ->
  lock_state w (bytes t) (tls s) = lock_state w (bytes v) (tls s) ->
  (forall b obj, K b -> object_region b (m_regions m) = Some obj ->
    forall x, shadow_bytes m arrays v b obj x -> bytes t x = bytes v x) ->
  protected_apart w s K m' arrays t.
Proof.
  intros Apart Heap Regions Lock Same x Word d other D F. rewrite Regions in F.
  enough (Old : protected_word w s K m arrays v x).
  { destruct (Apart x Old d other D F) as (H & A & B). split; [exact H|]. split; [exact A|].
    intros y q Q. apply (B y q). eapply same_box; [exact Regions| |exact Q].
    intros obj R z Z. exact (Same d obj D R z (or_introl Z)). }
  destruct Word as [R|M|Frame|n g flag Entry Range|g Pending Range|u b obj a lw Change Keep Found Pos NZ Read Out Range].
  - now apply protect_reserved.
  - now apply protect_metadata.
  - now apply protect_frame.
  - eapply protect_data; eassumption.
  - rewrite Lock in Pending. eapply protect_pending; eassumption.
  - rewrite Regions in Found, Out. eapply protect_shadow with (u:=v) (b:=b) (obj:=obj) (a:=a) (lw:=lw); try assumption.
    + intros y _. split; reflexivity.
    + rewrite Read. eapply same_lower; [exact Heap|exact Keep|exact Found|exact Pos|exact NZ|].
      intros x' Inside. rewrite <- (Same b obj Keep Found x' Inside). apply Change. intro Private.
      assert (R : reserved s x') by (unfold reserved,cc,cc_at in *; lia).
      destruct (Apart x' (protect_reserved _ _ _ _ _ _ _ R) b obj Keep Found) as (_ & Array & Box).
      destruct Inside as [A|(y & q & Q & Span)]; [contradiction|specialize (Box y q Q); lia].
Qed.

(** A store inside an object cannot change a pointer in a separate
    array. We use this fact to keep the same bytes under protection
    when the runtime leaves the initialization lock unchanged. *)
Lemma protected_store w s K m ro arrays v t b obj a z value :
  protected_apart w s K m arrays v -> heap_on K m ro arrays v ->
  K b -> object_region b (m_regions m) = Some obj -> addr b <= a -> a + Z.of_nat (size_bytes z) <= r_end obj ->
  (forall x, bytes t x = write_at z (bytes v) a value x) ->
  lock_state w (bytes t) (tls s) = lock_state w (bytes v) (tls s) ->
  protected_apart w s K (store_bytes m a (Z.of_nat (size_bytes z)) value) arrays t.
Proof.
  intros Apart Heap Keep Found Low High Write Lock. eapply protected_transport; [exact Apart|exact Heap|reflexivity|exact Lock|].
  intros d other D F x Inside. rewrite Write. apply write_bytes_outside.
  destruct Inside as [A|(y & q & Q & Span)].
  - pose proof (proj1 (space_on _ _ _ _ _ Heap d other D F x A b obj Keep Found)). lia.
  - pose proof (proj1 (boxes_on _ _ _ _ _ Heap d y q D Q) b obj x Keep Found Span). lia.
Qed.

Definition origin_links w rt := forall n which o info,
  In (Some (n,which),o,info) (origin_table w) ->
  symbol_address rt (origin_label n which) = Some o /\
  symbol_address rt (".L" ++ n ++ "..forigin_" ++ which)%string = Some info.

(** The loader must preserve the three counts used by the collector.
    An allocated function can share parameter lowers. A function that
    uses setjmp instead keeps the original frame plan. *)
Definition origin_counts s info (p : plan) :=
  let count off := read_at S32 (bytes s) (info + off) in
  count 16 = Zlength (fr_roots (pl_frame p)) /\ count 36 = Zlength (pl_sites p) /\ count 40 = pl_nlocals p.

Definition origin_tables w md s :=
  (forall f, In (IFunc f) md -> forall which, In which ["c";"n"] ->
    exists o info, In (Some (name_text (fn_name f),which),o,info) (origin_table w) /\
      forall pl, lower_function (module_symbols md) f = Some pl ->
        origin_counts s info (if setjmp_func f then pl else share_param_lowers f pl)) /\
  (forall o info, listed w o info -> o <> 0 /\ word_at s o = info) /\
  forall x, metadata w x -> mapped s x = true /\ ~ reserved s x.

Definition traced_slot w v origin b :=
  exists p o, linked_frame v origin p o /\ o <> 0 /\ listed w o (word_at v o) /\
  exists i, ordinary v (word_at v o) i /\
    accessible S64 (p + 16 + 8*i) v = true /\ word_at v (p + 16 + 8*i) = b.

(** An array can hold the last pointer to an object across a [[poll]].
    Only an element can keep the object alive. The array address and
    count never serve as roots. *)
Definition aux_target w v origin b :=
  exists p o, linked_frame v origin p o /\ o <> 0 /\ listed w o (word_at v o) /\
    exists i, aux_index v (word_at v o) i /\ let slot := p+16+8*i in
      valid_aux v 0 p (word_at v o) slot /\ let a := word_at v slot in a <> 0 /\
      exists j, 0 <= j < word_at v a /\ word_at v (a+8+8*j) = b /\ b <> 0.

Inductive traced (w : world) (K : tracked) v origin m : oid -> Prop :=
| direct b : traced_slot w v origin (addr b) -> traced w K v origin m b
| auxiliary b : aux_target w v origin (addr b) -> traced w K v origin m b
| registered n g flag : data_cache w n = Some (g,flag) -> published v g ->
    traced w K v origin m (global_id (payload_base g))
| through_shadow b obj a d target : traced w K v origin m b -> K b ->
    object_region b (m_regions m) = Some obj -> pointer_position (addr b) obj a ->
    (aux_at m a = Obj d \/ aux_at m a = Ro d) ->
    object_region d (m_regions m) = Some target -> r_life target = Live -> traced w K v origin m d.

(** How can the collector find an object after the program frees it?
    A pointer on the stack keeps the object itself alive. For a pointer
    in the heap, the collector may instead substitute a shared marker
    for freed objects. We count a global as a root only when its cache
    shows that the runtime has registered it for scanning. *)
(** The collector stops at a handle. A shadow reaches one only from
    a live object that the collector can trace at this handshake. *)
Definition marked w K v origin m k i :=
  traced_slot w v origin (addr i) \/ aux_target w v origin (addr i) \/
  exists b obj a, traced w K v origin m b /\ K b /\
    object_region b (m_regions m) = Some obj /\ r_life obj = Live /\
    pointer_position (addr b) obj a /\ aux_at m a = Special k i.
Definition authorized w K := forall k i, handles K k i -> issued w k i.
Definition scanned w K v origin m := Track (fun b => members K b /\ traced w K v origin m b)
  (fun k i => handles K k i /\ marked w K v origin m k i).
Lemma scanned_plain w K v origin m :
  let J := scanned w (plain K) v origin m in
  (forall b, J b <-> K b /\ traced w (plain K) v origin m b) /\
  (forall k i, handles J k i <-> False).
Proof. cbn. intuition. Qed.

Definition rooted w (K : tracked) v origin m :=
  authorized w K /\ (forall k i, handles K k i -> marked w K v origin m k i) /\
  forall b obj, K b -> object_region b (m_regions m) = Some obj -> traced w K v origin m b.

(** A function can still hold a pointer after it frees the object.
    If the pointer still names that object, we must keep track of it.
    A pointer in shadow memory can instead name the shared marker for
    freed objects. The older representation of local variables does
    not allow that substitution. *)
Definition consumed (K : tracked) m c := match c with
  | Obj b | Ro b => exists obj, object_region b (m_regions m) = Some obj /\ K b
  | Special k i => handles K k i
  | _ => True
  end.

(** When the collector runs between blocks, it must find every pointer
    the next block will use. The function has already copied the [[phi]]
    arguments into their new locations. It may also need a saved copy of
    its variable arguments. Even when parameters share a slot, we must
    show that the collector sees the right pointer in memory. *)
Definition roots_at_exit w K lo l v origin (inputs : list cap) :=
  rooted w K v origin (lc_mem l) /\ Forall (consumed K (lc_mem l)) inputs /\
  forall fr, In fr (lc_frame l :: map fst (lc_callers l)) ->
    forall n p, needed (lf_fn fr) (lf_at fr) n ->
      read_temp (lo_place lo (lf_fn fr)) (lf_store fr) n P = Some (WPtr p) ->
      consumed K (lc_mem l) (ptr_cap p).

From Backend Require LocatedMemory.

(** When the processor loads a pointer, it reads the [[lower]] from a
    shadow array. We match that word with the [[capability]] that the IR
    records at the same offset in the object. *)
Definition shadow_ref (K : tracked) m (arrays : oid -> Z) v lw cap :=
  exists b obj a, K b /\ object_region b (m_regions m) = Some obj /\ pointer_position (addr b) obj a /\
    arrays b <> 0 /\ resolved v (read_at S64 (bytes v) (arrays b + (a-addr b))) = lw /\ aux_at m a = cap.

(** A load can put a freed object back in the retained set. If the
    shadow still points to that object, we need to read both words of
    its header. Neither word may overlap fixed storage or another
    object's header. If the collector changed the pointer, it must now
    point to the runtime's free singleton.

    Two original lowers that point to the same header must name the
    same generation. This applies even before a load puts the target
    back in the retained set. A handle in a caller slot can outlive
    every shadow that points to it, so its header must also stay clear
    of the original lower. Redirected lowers can share the singleton. *)
Definition shadow_rules w s K m arrays v := (forall lw b flag,
  shadow_ref K m arrays v lw (object_cap b flag) ->
  (lw <> addr b -> lw = singleton w) /\
  (lw = addr b -> accessible S64 (addr b-8) v = true /\
    (forall x, addr b-16 <= x < addr b -> ~ protected_word w s (plain (fun _ => False)) m arrays v x) /\
    (forall x, addr b-16 <= x < addr b -> ~ handle_word K x) /\
    (forall d cap, shadow_ref K m arrays v d cap -> addr b <> d -> addr b <= d-16 \/ d <= addr b-16) /\
    (forall d obj, K d -> object_region d (m_regions m) = Some obj -> addr d = lw -> d = b) /\
    (forall d flag', shadow_ref K m arrays v lw (object_cap d flag') -> addr d = lw -> d = b))) /\
  (forall lw n, shadow_ref K m arrays v lw (Fn n) -> function_lower w n = Some lw) /\
  (forall lw b, shadow_ref K m arrays v lw (OpaqueFn b) -> lw = b /\ outside_function w b) /\
  authorized w K /\ forall x, handle_word K x ->
    ~ protected_word w s (plain (fun _ => False)) m arrays v x.

Lemma shadow_transport w s K (K' : tracked) m m' ro arrays v t :
  shadow_rules w s K m arrays v -> heap_on K m ro arrays v -> (forall b, K' b -> K b) ->
  (forall k i, handles K' k i -> handles K k i) ->
  m_regions m' = m_regions m -> m_aux m' = m_aux m -> mapped t = mapped v ->
  lock_state w (bytes t) (tls s) = lock_state w (bytes v) (tls s) ->
  (forall b obj, K' b -> object_region b (m_regions m) = Some obj ->
    forall x, shadow_bytes m arrays v b obj x -> bytes t x = bytes v x) ->
  shadow_rules w s K' m' arrays t.
Proof.
  intros Rules Heap Sub SubHandles Regions Aux Map Lock Same.
  assert (Old : forall lw cap, shadow_ref K' m' arrays t lw cap -> shadow_ref K m arrays v lw cap).
  { intros lw cap (b & obj & a & Keep & Found & Pos & NZ & Read & Cap).
    rewrite Regions in Found. exists b,obj,a. split; [now apply Sub|]. split; [exact Found|].
    split; [exact Pos|]. split; [exact NZ|]. split.
    - rewrite <- Read. symmetry. exact (same_lower _ _ _ _ _ _ _ _ _ Heap (Sub b Keep) Found Pos NZ (Same b obj Keep Found)).
    - unfold aux_at in *. now rewrite Aux in Cap. }
  assert (Protected : forall x, protected_word w s (plain (fun _ => False)) m' arrays t x ->
    protected_word w s (plain (fun _ => False)) m arrays v x).
  { intros x Word. destruct Word as [R|M|Frame|n g flag' Entry Pos|g Pending Pos|u d obj a word Change Bad].
    - now apply protect_reserved.
    - now apply protect_metadata.
    - now apply protect_frame.
    - eapply protect_data; eassumption.
    - rewrite Lock in Pending. eapply protect_pending; eassumption.
    - contradiction. }
  destruct Rules as (Rules & Pin & Outside & Authorized & ApartHandle). split.
  2: { split; [intros; apply Pin; now apply Old|]. split; [intros; apply Outside; now apply Old|]. split.
       - intros k i I. apply Authorized. now apply SubHandles.
       - intros x (k & i & I & Range) Word. apply (ApartHandle x); [exists k,i; split; [now apply SubHandles|exact Range]|now apply Protected]. }
  intros lw b flag Ref. destruct (Rules _ _ _ (Old _ _ Ref)) as [Name Full].
  split; [exact Name|]. intro Eq. destruct (Full Eq) as (Access & Apart & Handles & Other & Retained & Original).
  split; [unfold accessible; now rewrite Map|]. split.
  2: { split.
       { intros x R (k & i & Held & Range). apply (Handles x R). exists k,i. split; [now apply SubHandles|exact Range]. }
       split; [intros; eapply Other; [apply Old|]; eassumption|]. split.
       - intros d obj D R. rewrite Regions in R. exact (Retained d obj (Sub d D) R).
       - intros d flag' Edge. exact (Original d flag' (Old _ _ Edge)). }
  intros x Range Word. apply (Apart x Range). now apply Protected.
Qed.

Section Footprint.
Variable w : world.
Variable K : tracked.
Variable history : machine -> Memory.mem -> Prop.
Variable loan : function_call -> Prop.

(** The allocator must never hand out storage that overlaps protected
    words. The same rule covers a helper that acquires pages for an
    [[aux]] array. The next spill must still preserve the heap. *)
Definition keeps_heap v t m ro arrays K' m' ro' arrays' := heap_on K' m' ro' arrays' t /\
  authorized w K' /\ (forall k i, handles K k i -> handles K' k i /\
    header_target t (addr i) = header_target v (addr i)) /\
  (forall c, loan c -> shadow_rules w (call_machine c) K m arrays v ->
    shadow_rules w (call_machine c) K' m' arrays' t) /\
  (forall c, loan c -> protected_apart w (call_machine c) K m arrays v ->
    protected_apart w (call_machine c) K' m' arrays' t) /\
  (** The allocator takes storage for objects and auxiliary arrays
      from the heap, never from a caller's stack. *)
  (forall c, loan c -> separated (registered_frame w) K m arrays v -> separated (registered_frame w) K' m' arrays' t) /\
  forall c, loan c -> private_heap (call_machine c) K m ro arrays v ->
    private_heap (call_machine c) K' m' ro' arrays' t.

(** The caller supplies the frame and the origin in effect at the
    handshake. These contracts describe an isolated mutator: a callback
    that changes user memory needs its own IR transition. *)
Definition survives origin v t := forall m ro arrays,
  history v m -> rooted w K v origin m -> heap_on K m ro arrays v ->
  history t m /\ keeps_heap v t m ro arrays K m ro arrays.

Definition poll_effect v t := thread_call 0 (Some (top v + 8)) v t /\
  survives (reg64_at v RSI) v t.

(** A pointer store may need a new [[aux]] array. The runtime updates
    the header without changing the contents of the object. It runs
    the write barrier before the caller writes either word. *)
Definition ensure_effect v t := thread_call 0 None v t /\
  forall m ro arrays obj b, addr b = reg64_at v RSI + 16 ->
  history v m -> rooted w K v (word_at v (top v + 8)) m -> heap_on K m ro arrays v -> K b ->
  object_region b (m_regions m) = Some obj -> r_life obj = Live ->
  reg64_at t RAX <> 0 /\ history t m /\
  keeps_heap v t m ro arrays K m ro (fun d => if oid_eqb d b then reg64_at t RAX else arrays d).

(** When can the allocator give an old address to a new object? A
    pointer in a live stack slot keeps the old object at that address.
    If only a shadow pointer to a freed object remains, the collector
    can redirect it to the free singleton before reuse. The collector
    makes this choice in fugc.h:165–182 and 216–234. We check the
    shadow pointers again after adding the new object.

    We assume that an intact [heap_on] witness describes real storage.
    This contract alone does not prove that physical reuse is safe for
    every history the world represents. *)
Definition allocation_effect (aligned : bool) v t :=
  thread_call 0 None v t /\ forall m ro arrays, history v m ->
  rooted w K v (word_at v (top v + 8)) m -> heap_on K m ro arrays v ->
  let q := heap_req (if aligned then reg64_at v RDX else 8) (reg64_at v RSI) in
  let base := reg64_at t RAX + 16 in
  reg64_at v RSI <= max_allocation_size /\ fresh m q base /\ base + req_extent q <= 2^48 /\
  spares K m q base /\ history t (allocated m q base) /\
  keeps_heap v t m ro arrays (grow K (new_id m base)) (allocated m q base)
    (fun x => if oid_eqb x (new_id m base) then false else ro x) (fun x => if oid_eqb x (new_id m base) then 0 else arrays x).
End Footprint.

(** A grant preserves every retained object. It also preserves the
    empty entry for a pointer that now uses the free singleton. *)
Lemma spared_region K m q base b obj : spares K m q base ->
  object_region b (m_regions m) = Some obj -> K b \/ r_life obj = Freed ->
  object_region b (m_regions (allocated m q base)) = Some obj /\ oid_eqb b (new_id m base) = false.
Proof.
  intros Safe F Keep. split.
  - rewrite (lookup_old _ _ _ _ _ F). unfold retire. destruct (victim _ _ _) eqn:V; [|reflexivity].
    destruct Keep as [Kp|Dead]; [exact (False_rect _ (Safe _ _ F V Kp))|].
    unfold victim in V. rewrite Dead in V. destruct (req_kind q),(r_kind obj); discriminate.
  - apply oid_eqb_neq. exact (not_eq_sym (proj1 (oid_eqb_neq _ _) (new_distinct _ base _ _ F))).
Qed.

(** ## A generation of global initializers

    A recursive [[getter]] can return a payload before the cache is
    published. The owner keeps the lock through nested calls. The last
    end publishes every pending pair, including those of nested getters. *)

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

(** A global initializer can ask for the address of the very object
    it is initializing. The [[getter]] tests one bit to see who owns
    the work. A recursive call skips relocation and leaves the first
    call to finish, but still returns both words of the pointer. *)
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

    Before the runtime follows a pointer to a [[getter]], we must show
    which global the address names. The compiler proof must also show
    how the program reached the call and why it may make that call.
    The runtime cannot choose these facts after it returns. *)

Definition caches_apart s g := forall a, In a (pending g) ->
  forall x, address a <= x < address a + 16 -> ~ reserved s x.


(** The linker and the IR environment must name the same payload.
    Only ordinary data definitions emit a cache. Thread-local data,
    weak declarations and initialization entries use other protocols. *)
Definition data_tables w md c :=
  (forall n lk align items linkage flags, In (IData n lk align items) md ->
    linkage_flags lk = Some (linkage,flags) -> exists g, data_cache w n = Some (g,has_readonly flags) /\
      existsb (name_eqb n) (imported_data_names w) = false) /\
  forall n g ro, data_cache w n = Some (g,ro) ->
    forall x, address g <= x < address g + 16 -> ~ lent c x /\ ~ reserved (call_machine c) x.

(** An earlier outside call can read the object before this file calls
    its getter. A returning call fixes that object's identity in advance. *)
Definition data_links w rt := forall n g ro, data_cache w n = Some (g,ro) ->
  let gp := (".LpizlonatedGP_" ++ name_text n)%string in let b := payload_base g in
  if existsb (name_eqb n) (imported_data_names w) then
    16 <= b < 2^48 /\ imported w n = false /\ function_lower w n = None /\
    linked_data_getter rt n b ro
  else
  linked_word rt gp 0 = Some (address g) /\ linked_word rt gp 8 = Some (address g + 8) /\
  symbol_address rt (data_object_symbol (name_text n)) = Some (b - 16) /\ 16 <= b < 2^48.

(** A reader tests the words separately. A zero in either one sends
    it to the slow path. Only a hit promises a retained live object. *)
Definition cache_state w (K : tracked) m (ro : oid -> bool) v :=
  forall n g flag, data_cache w n = Some (g,flag) ->
  let a := address g in let b := payload_base g in
  accessible S64 a v = true /\ accessible S64 (a+8) v = true /\
  (word_at v a <> 0 -> word_at v (a+8) <> 0 ->
    word_at v a = b /\ word_at v (a+8) = b /\ K (global_id b) /\ ro (global_id b) = flag /\
    exists obj, object_region (global_id b) (m_regions m) = Some obj /\ r_kind obj = GlobalData /\ r_life obj = Live).

(** An outermost end can publish several objects together. Nested
    getters run during relocation. The caller must recover its old
    footprint plus the objects that the newly visible pairs name.
    As in [survives], we assume an isolated mutator. In particular,
    no other thread publishes a pair during the begin call. Publishing
    helpers must never publish storage that overlaps protected words. *)
Definition may_publish w helper := (String.eqb helper end_name ||
  String.eqb helper "filc_execute_constant_relocations" || data_getter w helper)%bool.

Definition cache_effect w c helper v t :=
  if may_publish w helper then
    forall K m ro arrays, represents_memory w v m -> represents_memory w t m ->
      cache_state w K m ro v -> private_heap (call_machine c) K m ro arrays t ->
      protected_apart w (call_machine c) K m arrays v ->
      shadow_rules w (call_machine c) K m arrays v ->
      exists (K' : tracked) (ro' : oid -> bool) arrays',
        (forall b, K b -> K' b /\ ro' b = ro b) /\
        (forall k i, handles K k i -> handles K' k i) /\ cache_state w K' m ro' t /\
        (forall b obj, object_region b (m_regions m) = Some obj -> r_life obj = Freed -> ro' b = ro b) /\
        shadow_rules w (call_machine c) K' m arrays' t /\
        private_heap (call_machine c) K' m ro' arrays' t /\ protected_apart w (call_machine c) K' m arrays' t /\
        (** The runtime publishes static data or heap objects, never words on a caller's stack. *)
        (separated (registered_frame w) K m arrays v -> separated (registered_frame w) K' m arrays' t) /\
        (** Publication cannot retain a new IR stack region, even through a shadow pointer,
            because a retained native object needs a header and a stack region has none. *)
        (forall b obj, K' b -> object_region b (m_regions m) = Some obj -> r_kind obj = Stack -> K b)
  else forall n g flag, data_cache w n = Some (g,flag) -> forall x, address g <= x < address g + 16 ->
    bytes t x = bytes v x /\ mapped t x = mapped v x.
(** A direct slot keeps the original object alive even after free.
    The collector can ignore the free singleton and function objects
    because the linker keeps their headers in fixed storage. *)
Definition home_lower w (K : tracked) m ro v lw cap :=
  ((native_root m ro lw cap /\ (cap = CNone \/ exists i, cap = object_cap i (ro i) /\ K i)) \/
  exists b obj, object_region b (m_regions m) = Some obj /\ r_life obj = Freed /\
    r_end obj = addr b /\ cap = object_cap b (ro b) /\ lw <> addr b /\ lw = singleton w /\ singleton_at v lw) \/
  (exists n, cap = Fn n /\ function_lower w n = Some lw /\ function_header v lw) \/
  (exists b, cap = OpaqueFn b /\ lw = b /\ outside_function w b /\ function_header v b) \/
  exists k i, cap = Special k i /\ lw = addr i /\ handles K k i.

Section Calls.
Variable w : world.
Local Abbreviation history := (represents_memory w).
Local Abbreviation view := (lock_state w).

Definition loans name v c := borrows w c name v.

Definition unchanged name v t := forall K m ro arrays, history v m -> authorized w K -> heap_on K m ro arrays v ->
  history t m /\ keeps_heap w K (loans name v) v t m ro arrays K m ro arrays.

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

(** The relocation helper calls ordinary data getters with a null
    [[origin]] (filc_runtime.c, lines 6959–6960). They leave the outer
    origin in place throughout the batch. A relocation that invokes an
    indirect function resolver or user callback falls outside this rule. *)
Definition relocation_effect v t := thread_call 0 (Some (top v + 8)) v t /\
  word_at t (top v + 8) = word_at v (top v + 8) /\
  (forall K, survives w K history (loans "filc_execute_constant_relocations" v) (word_at v (top v + 8)) v t) /\
  (forall i, 0 <= i < reg64_at v RCX -> relocated v t i) /\
  transition view (fun s u g g' => coherent s g /\ coherent u g' /\
    active g' = active g /\ incl (pending g) (pending g')) v t.

(** The first 256 bytes live in the thread. Growth replaces both
    outline buffers, so the old mapping need not survive. *)
Definition packet := FileCall.packet.

Definition growth v t := thread_call 0 None v t /\ unchanged "filc_thread_ensure_cc_outline_buffer_slow" v t /\
  let th := reg64_at v RDI in let size := word_at t (th + thread_cc_outline_size) in
  reg64_at v RSI <= size /\ forall i shadow, 0 <= i < size ->
    let a := packet t th (256+i) shadow in mapped t a = true /\ bytes t a = 0.

Definition packet_word K m ro v := FileCall.packet_word K m ro v (reg64_at v RDI).

(** A caller may pass the last pointer to an object as an unnamed
    argument. While the runtime copies the arguments, that pointer
    protects the object if the packet still holds its original [[lower]].
    A pointer that now names the free singleton no longer protects the
    old address. The copy runs in filc_runtime.c:6416–6425. *)
Inductive carried (K : tracked) v m (xs : list Values.word) : oid -> Prop :=
| packet_root n p i : nth_error xs n = Some (WPtr p) -> (ptr_cap p = Obj i \/ ptr_cap p = Ro i) ->
    word_at v (packet v (reg64_at v RDI) (8 * Z.of_nat n) true) = addr i -> carried K v m xs i
| packet_edge b obj a d target : carried K v m xs b -> K b ->
    object_region b (m_regions m) = Some obj -> pointer_position (addr b) obj a ->
    (aux_at m a = Obj d \/ aux_at m a = Ro d) ->
    object_region d (m_regions m) = Some target -> r_life target = Live -> carried K v m xs d.

Definition promoted K v m xs k i := marked w K v (saved_origin v) m k i \/
  (exists n p, nth_error xs n = Some (WPtr p) /\ ptr_cap p = Special k i /\
    word_at v (packet v (reg64_at v RDI) (8 * Z.of_nat n) true) = addr i) \/
  exists b obj a, carried K v m xs b /\ K b /\ object_region b (m_regions m) = Some obj /\
    r_life obj = Live /\ pointer_position (addr b) obj a /\ aux_at m a = Special k i.
Definition packet_roots (K : tracked) v m xs := authorized w K /\
  (forall k i, handles K k i -> promoted K v m xs k i) /\ forall i obj,
  K i -> object_region i (m_regions m) = Some obj ->
  traced w K v (saved_origin v) m i \/ carried K v m xs i.

(** The caller narrows its footprint to the objects the collector
    traces and those the argument packet keeps alive. *)
Definition promote v t := thread_call 0 None v t /\
  let size := reg64_at v RSI in let b := reg64_at t RAX in
  reg64_at t RDX = b /\ if size =? 0 then b = 0 /\ unchanged "filc_promote_args_to_heap" v t else
  forall K m ro arrays xs, history v m -> heap_on K m ro arrays v ->
    size = 8 * Z.of_nat (List.length xs) ->
    (forall i x, nth_error xs i = Some x -> packet_word K m ro v i x) ->
    packet_roots K v m xs ->
    let q := heap_req 16 size in let next := snapshot_values xs b (allocated m q b) in
    fresh m q b /\ b + req_extent q <= 2^48 /\ spares K m q b /\ history t next /\ exists array,
    keeps_heap w K (loans "filc_promote_args_to_heap" v) v t m ro arrays (grow K (new_id m b)) next
      (fun x => if oid_eqb x (new_id m b) then true else ro x) (fun x => if oid_eqb x (new_id m b) then array else arrays x).

(** The emitter passes the width twice. The helper raises the alignment
    to at least eight, so a four-byte word still starts at an aligned
    address. It loads the pointer without tracking and writes only the
    raw cursor. Neither operation polls or leaves the runtime. See
    filc_runtime.c:2646–2706 and filc_runtime.h:3384–3407,3464–3476. *)
Definition cursor_input K m ro arrays v p k := history v m /\ authorized w K /\ heap_on K m ro arrays v /\
  ptr_addr p = reg64_at v RDI /\ lower_on K m ro v (reg64_at v RSI) (ptr_cap p) /\
  va_cell k = Some (reg64_at v RDX,Z.max 8 (reg64_at v RCX)).

(** The helper advances the list and tells the caller where to read
    the argument. For a pointer, the caller follows the address in RDX
    to read its [[lower]]. The helper leaves the thread's stack alone. *)
Definition advance_cursor v t := convention 0 (Some (reg64_at v RDI)) v t /\
  forall K m ro arrays p k, cursor_input K m ro arrays v p k ->
  (forall c, loans "filc_get_next_ptr_bytes_for_va_arg" v c ->
    word_at t (tls (call_machine c) + thread_top_frame) = word_at v (tls (call_machine c) + thread_top_frame)) /\
  let a := align_up (load_bytes m (ptr_addr p) 8) (Z.max 8 (reg64_at v RCX)) in
  exists b, aux_at m (ptr_addr p) = object_cap b (ro b) /\ K b /\
  reg64_at t RAX = a /\ reg64_at t RDX = (if arrays b =? 0 then 0 else arrays b + (a-addr b)) /\
  exists x next, va_arg_res k p m = Some (RVal x,next) /\ history t next /\
    keeps_heap w K (loans "filc_get_next_ptr_bytes_for_va_arg" v) v t m ro arrays K next ro arrays.

(** The failed check can name the list or the pointer it contains.
    The reporter in filc_runtime.c:4377–4407 checks free and special
    flags before bounds. A free report carries no IR diagnosis. A
    function pointer has zero extent, so we classify the special
    report as an out-of-bounds access. *)
Definition cursor_failure v why := exists lw diagnostic, why = FailedCheck lw diagnostic /\
  forall K m ro arrays p k, cursor_input K m ro arrays v p k ->
  exists reason, va_arg_res k p m = Some (RTrap reason,m) /\
    ((exists cap, (cap = ptr_cap p \/ cap = aux_at m (ptr_addr p)) /\
      trap_matches m ro v lw cap reason (match diagnostic with Some r => Classified r | None => PointerToFree end)) \/
     SelectFile.list_fault m v why reason (ptr_cap p) \/ SelectFile.cursor_fault m v why reason (ptr_cap p)).

(** The caller handles empty returns itself. Before it calls the helper,
    it checks the pointer against both bounds of a live, ordinary object.
    The free flag and the four special bits occupy bits 2 and 7 to 10. *)
Definition return_input v :=
  let a := reg64_at v RSI in let b := reg64_at v RDX in
  b <> 0 /\ b <= a < word_at v (b-16) /\ a mod 8 = 0 /\
  Z.land (read_at S16 (bytes v) (b-2)) 1924 = 0.

Definition checked_input name v :=
  if String.eqb name "filc_prepare_to_return_with_data"
  then valid_call w name v /\ return_input v else valid_call w name v.

Lemma checked_valid name v : checked_input name v -> valid_call w name v.
Proof. unfold checked_input. destruct (String.eqb name _); intuition. Qed.

(** The helper copies the remaining words and their parallel lowers.
    It leaves each source lower intact. The copy has no collector
    safepoint, as filc_runtime.c:6449–6526 explains.

    The helper must keep both slots clear of the top link because
    the epilogue writes that word when it unlinks the frame. The
    inline buffers start at offsets 128 and 384 in the thread record
    (filc_runtime.h:737–756). The runtime allocates each outline buffer
    separately with bmalloc in filc_runtime.c:2367–2378. *)
Definition return_data v t := thread_call 0 None v t /\ unchanged "filc_prepare_to_return_with_data" v t /\
  let a := reg64_at v RSI in let b := reg64_at v RDX in let count := reg64_at t RAX in
  count = word_at v (b-16) - a /\
  forall i, 0 <= i < count -> i mod 8 = 0 ->
    let slot := packet t (reg64_at v RDI) i in let array := aux_address (bytes v) b in
    word_at t (slot false) = word_at v (a+i) /\
    word_at t (slot true) = (if array =? 0 then 0 else resolved v (word_at v (array + (a-b) + i))) /\
    (array <> 0 -> word_at t (array + (a-b) + i) = word_at v (array + (a-b) + i)) /\
    forall shadow, slot shadow + 8 <= reg64_at v RDI + 16 \/ reg64_at v RDI + 24 <= slot shadow.

(** ## The runtime boundary

    A function that reports a failed check must stop the program.
    Other runtime calls may return, so we use the register rules from
    the store and allocation proofs. A constructor or destructor can
    call user code and needs a separate account of that call. *)

Definition reporter name := In name ["filc_optimized_stack_access_check_fail"; "filc_error";
  "filc_optimized_access_check_fail"; "filc_cc_args_check_failure"; "filc_cc_rets_check_failure";
  "filc_stack_overflow_failure"; "filc_check_function_call_fail"].

(** For these calls we know how to pass arguments and receive results.
    We still need to describe what the calls do to memory.

    A world for this contract must not accept [filc_jmp_buf_recreate],
    [_setjmp] or [zlongjmp]. The contract would require every such call to
    return, as [buffer_call_returns] shows. The first can fail an assertion
    of the runtime on a later visit to a setjmp, and the third never
    returns. The machine shows the second the word that it pushes
    ([Amd64File.capture_input]), so a contract about the state before the
    push would describe a call that never happens. The setjmp contract,
    which is not in this directory yet, describes all three. *)
Definition partial_helpers := ["filc_allocate_thread_local"; "filc_allocate_thread_local_with_ptrs";
  "filc_load_ptr_atomic_with_manual_tracking_outline";
  "filc_store_ptr_atomic_outline"; "filc_strong_cas_ptr_with_manual_tracking";
  "filc_defer_or_run_global_ctor"; "filc_run_global_dtor"].
Definition partial name := In name partial_helpers.
Definition site_helpers := [begin_name; end_name; poll_helper;
  "filc_promote_args_to_heap"; "filc_execute_constant_relocations";
  "filc_get_next_ptr_bytes_for_va_arg"; "filc_prepare_to_return_with_data";
  "filc_thread_ensure_cc_outline_buffer_slow"; "filc_object_ensure_aux_ptr_outline";
  "filc_store_barrier_for_lower_slow"; "filc_allocate"; "filc_allocate_with_alignment"].

(** The emitter calls these names for its own purposes. *)
Definition compiler_call name := reporter name \/ partial name \/ In name site_helpers.

(** A helper may install an origin or advance a cursor. The atomic
    helpers and callbacks can also write through user pointers, so
    selection must show that the bytes it needs lie outside the IR
    objects in those cases. *)
Definition writes_origin name :=
  (String.eqb name poll_helper || String.eqb name begin_name ||
   String.eqb name "filc_execute_constant_relocations" || data_getter w name)%bool.

Definition hole_at name v :=
  if writes_origin name then Some (top v + 8) else match name with
  | "filc_get_next_ptr_bytes_for_va_arg" => Some (reg64_at v RDI)
  | _ => None
  end.

Definition private_byte name v x :=
  stack v + (if String.eqb name "filc_strong_cas_ptr_with_manual_tracking" then 16 else 0) <= x /\
  (match hole_at name v with Some a => x < a \/ a + 8 <= x | None => True end) /\
  match name with
  (** This helper writes the thread's inline call buffers. The stack
      convention still protects every word of the returning frame. *)
  | "filc_prepare_to_return_with_data" => ~ cc_at (reg64_at v RDI) x
  | "filc_store_ptr_atomic_outline" | "filc_strong_cas_ptr_with_manual_tracking"
  | "filc_defer_or_run_global_ctor" | "filc_run_global_dtor" =>
      exists m, history v m /\ SelectHeap.outside m (arrays_of v) x
  | _ => True
  end.

(** The collector neither moves objects nor rewrites the suspended
    frames of an isolated mutator. We follow the caller's thread even
    when RDI holds a cursor. The top origin alone can change at an
    origin-writing helper. Its contract specifies the new value. *)
Definition same_word v t a := word_at t a = word_at v a /\ accessible S64 a t = accessible S64 a v.

(** Each frame suspended at entry keeps the same array words while
    this function and its callees run. Neither the pinned Fil-C pass
    nor Nanofil lets the address of a local with a stack array leave
    its function. See FilPizlonator.cpp:16451–16746 and the proof
    classes in Validate.v. *)
Definition frame_storage c name v t :=
  let head := word_at v (tls (call_machine c) + thread_top_frame) in
  (forall origin p o, frame_chain v head origin p o -> stack v <= p ->
    same_word v t p /\
    (p <> head \/ hole_at name v <> Some (head+8) -> same_word v t (p+8)) /\
    (listed w o (word_at v o) -> forall i, ordinary v (word_at v o) i -> same_word v t (p+16+8*i))) /\
  (forall p o, frame_chain v head (word_at v (head+8)) p o -> stack v <= p ->
    listed w o (word_at v o) -> forall q, aux_storage v (stack v) p o q ->
    aux_apart (tls (call_machine c)) q -> same_word v t q).

Definition metadata_kept v t := forall x, metadata w x -> bytes t x = bytes v x /\ mapped t x = mapped v x.

(** A native callee owns scratch space below its arguments, never
    the private words that restore its callers. A single mutator
    runs here, so only initialization and nested getters can change
    the lock. A signal handler that ran a getter would break this rule.

    The compiler reads the stack limit from the first word of the
    thread record (filc_runtime.h:738). The runtime calls [set_stack_limit]
    when it initializes the process and when it starts a new thread.
    See filc_runtime.c:482, 489, 847 and 15427.

    A helper that runs user code may switch fibers. A normal return
    takes the caller back to the same stack, and the switch back
    restores its limit in [finish_switch_to_fiber_context] at
    filc_runtime.c:8494. *)
Definition borrowed_storage c name v t :=
  let s := call_machine c in let g := view (bytes v) (tls s) in let g' := view (bytes t) (tls s) in
  (forall x, lent c x -> mapped t x = mapped v x) /\
  (forall x, lent c x -> ~ (tls s <= x < tls s + 24) -> private_byte name v x -> bytes t x = bytes v x) /\
  (coherent v g -> caches_apart s g -> coherent t g' /\ caches_apart s g') /\
  (~ In name [begin_name; end_name; "filc_execute_constant_relocations"] -> g' = g) /\
  metadata_kept v t /\ frame_storage c name v t /\
  word_at t (tls s) = word_at v (tls s) /\
  cache_effect w c name v t.

(** A program can run out of memory even when it only asks for the
    address of a global. To fill in a pointer, the runtime may call
    another [[getter]] that allocates storage. We allow each call to
    stop only for reasons its implementation admits.

    The validator limits allocation alignment to 4096 bytes. A checked
    allocation therefore cannot trigger the runtime error for alignments
    above 262144 bytes. See Validate.v at lines 358–359, 412 and 700.

    We checked how the runtime handles allocation failures, failed checks
    and callbacks in filc_runtime.c. The relevant lines are 2275–2380,
    2650–2859, 3106–3177, 3351–3364, 6406–6525, 6716–7157 and 8141–8215. *)
Definition allowed_stop name v (why : stop_reason) :=
  match name with
  | "filc_allocate" | "filc_promote_args_to_heap" =>
      why = Exhausted \/ (why = SizePanic /\ max_allocation_size < reg64_at v RSI)
  | "filc_allocate_with_alignment" | "filc_allocate_thread_local" | "filc_allocate_thread_local_with_ptrs" =>
      why = Exhausted \/ (why = SizePanic /\ max_allocation_size < reg64_at v RSI) \/
      (why = AlignmentPanic /\ 262144 < reg64_at v RDX)
  | "filc_global_initialization_start" | "filc_execute_constant_relocations" =>
      why = BeginOverflow \/ why = Exhausted
  | "filc_object_ensure_aux_ptr_outline" | "filc_thread_ensure_cc_outline_buffer_slow"
  | "filc_prepare_to_return_with_data" => why = Exhausted
  | "filc_load_ptr_atomic_with_manual_tracking_outline" => exists lw diagnostic, why = FailedCheck lw diagnostic
  | "filc_get_next_ptr_bytes_for_va_arg" => cursor_failure v why
  | "filc_store_ptr_atomic_outline" | "filc_strong_cas_ptr_with_manual_tracking" =>
      why = Exhausted \/ exists lw diagnostic, why = FailedCheck lw diagnostic
  | "filc_defer_or_run_global_ctor" | "filc_run_global_dtor" => why = CallbackExit \/ why = Exhausted
  | _ => if data_getter w name then why = BeginOverflow \/ why = Exhausted else False
  end.

(** An imported call may stop because the runtime fails one of its own
    assertions, and [preserves_outcomes] in Gimso.v excuses that stop.
    This contract never gives that reason to a helper, so the excuse
    cannot hide a stop at a call that the compiler inserts. *)
Local Ltac exclude_stop name v reason :=
  set (others := if data_getter w name then reason = BeginOverflow \/ reason = Exhausted else False);
  assert (Other : others -> False) by (subst others; destruct (data_getter w name); intuition discriminate);
  assert (Cursor : cursor_failure v reason -> False) by (intros (? & ? & Bad & _); discriminate Bad);
  unfold allowed_stop; fold others; clearbody others;
  repeat match goal with
    | |- others -> False => exact Other
    | |- match ?x with _ => _ end -> False => destruct x end;
  first [exact Cursor|let bad := fresh "Bad" in intro bad; decompose [or and ex] bad; discriminate].

Lemma helpers_never_assert name v : allowed_stop name v FailedAssertion -> False.
Proof. exclude_stop name v FailedAssertion. Qed.

(** A helper that the compiler inserts cannot report a library abort. *)
Lemma helpers_never_abort name v : allowed_stop name v LibraryAbort -> False.
Proof. exclude_stop name v LibraryAbort. Qed.

(** An atomic read takes both words from the box when the tag is odd.
    Otherwise it pairs the primary address with the direct [[lower]]. *)
Definition atomic_pair v a array base :=
  let tag := if array =? 0 then 0 else word_at v (array + (a-base)) in
  (if tag mod 2 =? 0 then word_at v a else word_at v (tag-1), resolved v tag).

(** The runtime may allocate an array for shadow pointers before it
    compares the two values. The caller must expose its roots at that
    [[poll|safepoint]] even if the comparison later fails. *)
Definition atomic_update (rt : Amd64Flow.linkage) (cas : bool) :=
  let name := if cas then "filc_strong_cas_ptr_with_manual_tracking" else "filc_store_ptr_atomic_outline" in
  forall c v K m ro arrays b p, checked_input name v -> borrows w c name v ->
  reg64_at v RDI = tls (call_machine c) -> protected_apart w (call_machine c) K m arrays v ->
  shadow_rules w (call_machine c) K m arrays v ->
  history v m -> rooted w K v (word_at v (top v + 8)) m ->
  heap_on K m ro arrays v -> K b -> addr b = reg64_at v RDX ->
  let a := reg64_at v RSI in access_res m a (object_cap b (ro b)) 8 Write 8 = Some ok ->
  (if cas then reg64_at v RCX = 0 /\ accessible S64 (stack v) v = true /\
    accessible S64 (stack v+8) v = true else True) ->
  ptr_addr p = (if cas then word_at v (stack v) else reg64_at v RCX) ->
  home_lower w K m ro v (if cas then word_at v (stack v+8) else reg64_at v R8) (ptr_cap p) ->
  let old := atomic_pair v a (arrays b) (addr b) in
  let put := if cas then fst old =? reg64_at v R8 else true in
  let next := if put then store_atomic m a p else m in
  let J := Track (fun i => K i \/ (cas = true /\ snd old = addr i /\ aux_at m a = object_cap i (ro i))) (handles K) in
  match call_helper rt name v with
  | None => helper_stop rt name v = Some Exhausted
  | Some t => thread_call (if cas then 16 else 0) None v t /\ history t next /\
      (** The helper writes the retained slot, its shadow word and a
          heap box that it can allocate on demand. [protected_apart]
          keeps these locations outside the reserved stack. The helper
          uses its own frame below its entry stack pointer. *)
      (forall x, limit (call_machine c) - stack_slack <= x ->
        stack v + (if cas then 16 else 0) <= x < stack (call_machine c) + 8 ->
        ~ (tls (call_machine c) <= x < tls (call_machine c) + 24) -> bytes t x = bytes v x) /\
      (cas = true -> reg64_at t RAX = fst old /\ reg64_at t RDX = snd old /\
        home_lower w J next ro t (snd old) (aux_at m a)) /\
      exists array, array <> 0 /\ (arrays b <> 0 -> array = arrays b) /\
        keeps_heap w K (loans name v) v t m ro arrays J next ro
          (fun d => if oid_eqb d b then array else arrays_of t d)
  end.

(** Can the program resume after it calls the runtime? We assume that
    the runtime completes the handshake, runs the barrier and releases
    the lock. We do not prove
    that the C code returns. The relevant code is in filc_runtime.c at
    lines 1867, 2398–2445 and 6850–6857.

    The arena example shows what memory an allocator may borrow. Its
    function returns a constant, so it does not show that a running
    program reaches the allocator. *)
Record honest (rt : Amd64Flow.linkage) : Prop := {
  linked_data : data_links w rt;
  linked_origins : origin_links w rt;
  linked_singleton : symbol_address rt "filc_free_singleton" = Some (singleton w - 16);
  linked_outside : forall b, outside_function w b -> forall n, function_lower w n <> Some b;
  (** The link map uses the caller's name for the object that the
      getter returns. For example, the memset getter in glibc returns
      the object for __GI_memset. *)
  linked_functions : forall n b, function_lower w n = Some b ->
    symbol_address rt (function_object_symbol (name_text n)) = Some (b-16) /\
    forall v m, represents_memory w v m -> function_header v b;
  linked_fast : forall n sig entry, fast_object w n = Some (sig,entry) -> exists b generic,
    function_lower w n = Some b /\ symbol_address rt (impl_symbol sig (name_text n)) = Some entry /\
    b+24 <= size_modulus S64 /\ forall v m, represents_memory w v m ->
      accessible S64 b v = true /\ word_at v b = entry /\
      accessible S64 (b+16) v = true /\ word_at v (b+16) = sig /\
      accessible S64 (b+8) v = true /\ word_at v (b+8) = generic;
  (** The linker must bind the function [[getter]] before the call.
      A lazy resolver could write a table entry outside the unused stack.
      The getter returns the same address in both halves of the pointer. *)
  external_get : forall n b v m, imported w n = true -> function_lower w n = Some b ->
    represents_memory w v m -> stack v mod 16 = 0 -> 8 <= stack v ->
    accessible S64 (stack v-8) v = true -> exists t,
      call_helper rt (getter_symbol (name_text n)) v = Some t /\ mapped t = mapped v /\
      (forall x, ~ (limit v - stack_slack <= x < stack v) -> bytes t x = bytes v x) /\
      kept_regs v t caller_saved /\ reg64_at t RAX = b /\ reg64_at t RDX = b;
  (** An isolated mutator can read a warm pair or run initialization.
      Only the outermost initializer must publish before it returns.
      We exclude races, thread-local data, indirect function resolvers,
      callbacks and changes made by the dynamic loader. *)
  external_data_get : forall n g flag, imported_data w n = Some (g,flag) ->
    let name := getter_symbol (name_text n) in contract rt (valid_call w) name (fun v t =>
      let o := if reg64_at v RSI =? 0 then word_at v (top v + 8) else reg64_at v RSI in
      thread_call 0 (Some (top v + 8)) v t /\
      (top v <> 0 -> word_at t (top v + 8) = word_at v (top v + 8) \/ word_at t (top v + 8) = o) /\
      (forall K, survives w K history (loans name v) o v t) /\
      (view (bytes v) (tls v) = released -> published t g) /\
      reg64_at t RAX = payload_base g /\ reg64_at t RDX = payload_base g);
  (** The barrier reads four bytes. The collector can change the
      flag between reads, so we require only that the read succeeds. *)
  linked_marking : forall v m, represents_memory w v m -> exists p,
    symbol_address rt "filc_current_marking_state" = Some p /\
    0 <= p < size_modulus S64 /\ accessible S32 p v = true;
  (** Begin installs the passed origin only when it is nonzero
      (filc_runtime.c, lines 6726–6727). A nested getter therefore
      keeps the origin that its caller installed. *)
  start_ok : contract rt (valid_call w) begin_name (fun v t =>
    thread_call 0 (Some (top v + 8)) v t /\ transition view started v t /\
    let origin := if reg64_at v RSI =? 0 then word_at v (top v + 8) else reg64_at v RSI in
    (top v <> 0 -> word_at t (top v + 8) = origin) /\
    forall K, survives w K history (loans begin_name v) origin v t);
  end_ok : contract rt (valid_call w) end_name (fun v t =>
    thread_call 0 None v t /\ transition view ended v t /\ unchanged end_name v t);
  (** The collector does not scan the argument packet. Counting a
      [carried] lower assumes that no [[poll|safepoint]] intervenes
      between its store and promotion. Both [Regs.rindirect_call] and
      [EmitThunk.thunk_lines] grow the buffers before writing any cell.
      They then call the generic entry directly. On the accepting path,
      [EmitObject.variadic_adapter] checks the size and calls promotion
      before any other helper. The runtime copies the packet without
      exiting, as filc_runtime.c:6416–6444 explains. *)
  promote_ok : contract rt (valid_call w) "filc_promote_args_to_heap" promote;
  relocations_ok : contract rt (valid_call w) "filc_execute_constant_relocations" relocation_effect;
  cursor_ok : contract rt (valid_call w) "filc_get_next_ptr_bytes_for_va_arg" advance_cursor;
  return_ok : contract rt checked_input "filc_prepare_to_return_with_data" return_data;
  growth_ok : contract rt (valid_call w) "filc_thread_ensure_cc_outline_buffer_slow" growth;
  poll_ok : forall K, contract rt (valid_call w) poll_helper
    (fun v => poll_effect w K history (loans poll_helper v) v);
  ensure_ok : forall K, contract rt (valid_call w) "filc_object_ensure_aux_ptr_outline"
    (fun v => ensure_effect w K history (loans "filc_object_ensure_aux_ptr_outline" v) v);
  barrier_ok : contract rt (valid_call w) "filc_store_barrier_for_lower_slow"
    (fun v t => thread_call 0 None v t /\ forall K,
      survives w K history (loans "filc_store_barrier_for_lower_slow" v) (word_at v (top v + 8)) v t);
  (** Both allocators may reuse a base after collection. Each grant must
      spare the retained objects and restore the caller's shadow rules. *)
  allocate_ok : forall K, contract rt (valid_call w) "filc_allocate"
    (fun v => allocation_effect w K history (loans "filc_allocate" v) false v);
  aligned_ok : forall K, contract rt (valid_call w) "filc_allocate_with_alignment"
    (fun v => allocation_effect w K history (loans "filc_allocate_with_alignment" v) true v);
  stops : forall name, reporter name -> contract rt (valid_call w) name (fun _ _ => False);
  partial_ok : forall name, partial name -> contract rt (valid_call w) name
    (fun v t => kept_regs v t caller_saved);
  borrowed_ok : forall c name v t, checked_input name v -> borrows w c name v ->
    call_helper rt name v = Some t -> borrowed_storage c name v t;
  (** The pinned collector reads suspended slots without rewriting them.
      A helper may update the current origin or a cursor.
      The caller lends these words instead of registering them. *)
  registered_ok : forall c name v t, checked_input name v -> borrows w c name v ->
    call_helper rt name v = Some t ->
    (forall x, private (registered_frame w) x -> ~ lent c x) ->
    frame_unchanged (registered_frame w) v t;
  (** The file machine treats missing evidence as a stuck call. Reporters
      already have their own terminal rules. *)
  total : forall name v, checked_input name v -> ~ reporter name -> call_helper rt name v = None ->
    exists why, helper_stop rt name v = Some why;
  stop_ok : forall name v why, checked_input name v -> call_helper rt name v = None ->
    helper_stop rt name v = Some why -> allowed_stop name v why;
  (** We assume that a helper which the compiler calls for its own purposes
      never leaves through a [longjmp]. The real runtime does not promise
      this, because three kinds of helper run the program's code: the poll
      runs signal handlers that were deferred, and two others run the
      constructors and the destructors of global objects. A program whose
      handler, constructor or destructor jumps out of the helper that runs
      it does not meet this contract. *)
  helpers_stay : forall name v, compiler_call name -> helper_resume rt name v = None;
  atomic_store_ok : atomic_update rt false;
  atomic_cas_ok : atomic_update rt true;
  atomic_read_ok : let name := "filc_load_ptr_atomic_with_manual_tracking_outline" in
    forall c v K m ro arrays, valid_call w name v -> borrows w c name v ->
    represents_memory w v m -> heap_on K m ro arrays v ->
    let a := reg64_at v RDI in forall b, addr b = reg64_at v RSI ->
    K b -> access_res m a (object_cap b (ro b)) 8 Read 8 = Some ok ->
    exists t, call_helper rt name v = Some t /\ mapped t = mapped v /\
      (forall x, ~ (limit (call_machine c) - stack_slack <= x < stack v) -> bytes t x = bytes v x) /\
      (reg64_at t RAX, reg64_at t RDX) = atomic_pair v a (arrays b) (addr b)
}.

Lemma must_return rt (H : honest rt) name v : valid_call w name v -> ~ reporter name ->
  (forall why, ~ allowed_stop name v why) -> exists t, call_helper rt name v = Some t.
Proof.
  intros Input Ordinary Never. destruct (call_helper rt name v) eqn:E; [eauto|].
  assert (Valid : checked_input name v).
  { unfold checked_input. destruct (String.eqb name _) eqn:Data; [|exact Input].
    apply String.eqb_eq in Data. subst name. exact (False_rect _ (Never Exhausted eq_refl)). }
  destruct (total _ H name v Valid Ordinary E) as [why Stop].
  contradiction (Never why (stop_ok _ H name v why Valid E Stop)).
Qed.

Lemma poll_returns rt (H : honest rt) v : valid_call w poll_helper v -> exists t, call_helper rt poll_helper v = Some t.
Proof. intro Valid. apply (must_return rt H _ _ Valid); [unfold reporter; simpl; intuition discriminate|easy]. Qed.

Lemma barrier_returns rt (H : honest rt) v : valid_call w "filc_store_barrier_for_lower_slow" v ->
  exists t, call_helper rt "filc_store_barrier_for_lower_slow" v = Some t.
Proof. intro Valid. apply (must_return rt H _ _ Valid); [unfold reporter; simpl; intuition discriminate|easy]. Qed.

Lemma end_returns rt (H : honest rt) v : valid_call w end_name v -> exists t, call_helper rt end_name v = Some t.
Proof. intro Valid. apply (must_return rt H _ _ Valid); [unfold reporter; simpl; intuition discriminate|easy]. Qed.

(** The real runtime does not meet this for the calls that manage jump
    buffers, so a world must keep them out of [valid_call]. *)
Lemma buffer_call_returns rt (H : honest rt) name v : In name ["filc_jmp_buf_recreate"; "_setjmp"; "zlongjmp"] ->
  valid_call w name v -> exists t, call_helper rt name v = Some t.
Proof.
  intros [<-|[<-|[<-|[]]]] Valid; (apply (must_return rt H _ _ Valid); [unfold reporter; simpl; intuition discriminate|easy]).
Qed.
End Calls.

(** ## Entry from an external caller

    When a function starts, the collector must still find the caller's
    pointers. Until the function adds its own [[frame]], the collector
    uses the location saved in the caller's frame. It stops at a null
    link without reading another location. *)

(** The compiled code writes both the first three thread words and
    the argument buffer. Neither may overlap a caller's frame link,
    saved origin or ordinary root slots. *)
Definition frame_apart_at thread s p info :=
  ((p+16 <= thread \/ thread+24 <= p) /\ (forall x, p <= x < p+16 -> ~ cc_at thread x)) /\
  forall i, ordinary s info i -> (p+24+8*i <= thread \/ thread+24 <= p+16+8*i) /\
    forall x, p+16+8*i <= x < p+24+8*i -> ~ cc_at thread x.
Definition frame_apart s := frame_apart_at (tls s) s.

(** At entry we check every array element, including padding, by the
    same rule as an ordinary slot. Each nonzero word must name an
    ordinary object, a function, the free singleton or a [[handle]]
    that the caller keeps alive. *)
Definition aux_rows w (K : tracked) m v thread floor head origin :=
  forall p o, frame_chain v head origin p o ->
    let info := word_at v o in let count d := read_at S32 (bytes v) (info+d) in
    (count 40 <> 0 -> count 16 < 2^32-1) /\
    forall i, aux_index v info i -> let slot := p+16+8*i in
      valid_aux v floor p info slot /\ (forall q, aux_locations v slot q -> aux_apart thread q) /\
      let a := word_at v slot in a <> 0 -> forall j, 0 <= j < word_at v a ->
        let b := word_at v (a+8+8*j) in
        b = 0 \/ (exists id obj, addr id = b /\ K id /\ object_region id (m_regions m) = Some obj) \/
          (exists n, function_lower w n = Some b) \/ (b = singleton w /\ singleton_at v b) \/
          (outside_function w b /\ function_header v b) \/ exists k i, handles K k i /\ addr i = b.

(** A suspended caller leaves a chain of frames. The collector must
    be able to classify each nonzero word in their root slots even
    when the callee receives no arguments. *)
Definition caller_roots w K s m :=
  (exists links, linked_prefix s 0 (top s) links) /\
  (forall p o, linked_frame s (saved_origin s) p o ->
    accessible S64 p s = true /\ accessible S64 (p+8) s = true /\ o <> 0 /\
    accessible S64 o s = true /\ listed w o (word_at s o) /\ stack s + 8 <= p /\
    let info := word_at s o in let count off := read_at S32 (bytes s) (info+off) in
    frame_apart s p info /\
    accessible S32 (info+16) s = true /\ accessible S32 (info+36) s = true /\
    accessible S32 (info+40) s = true /\ count 36 + count 40 <= count 16 /\
    forall i, 0 <= i < count 16 - count 36 - count 40 -> accessible S64 (p+16+8*i) s = true) /\
  rooted w K s (saved_origin s) m /\
  aux_rows w K m s (tls s) (stack s+8) (top s) (saved_origin s) /\
    forall b, traced_slot w s (saved_origin s) b -> b <> 0 ->
      (exists id obj, addr id = b /\ K id /\ object_region id (m_regions m) = Some obj) \/
      (exists n, function_lower w n = Some b) \/ (b = singleton w /\ singleton_at s b) \/
      (outside_function w b /\ function_header s b) \/ exists k i, handles K k i /\ addr i = b.

(** Without a linked frame, the collector finds no stack roots. *)
Lemma no_frames w K s m : top s = 0 -> rooted w K s (saved_origin s) m -> caller_roots w K s m.
Proof.
  intros Zero Roots. split; [now exists []|].
  assert (Empty : forall p o, linked_frame s (saved_origin s) p o -> False).
  { intros p o Link. induction Link; [contradiction|assumption]. }
  split; [intros p o Link; contradiction (Empty p o Link)|].
  split; [exact Roots|].
  split; [intros p o Link; contradiction (Empty p o Link)|].
  intros b (p & o & Link & _). contradiction (Empty p o Link).
Qed.

(** How much stack space can a function use after its last limit check?
    A [[getter]] needs two words to save the return address and RBX.
    If the name is an alias, the extra call and the saved RAX cost
    another sixteen bytes. The caller also leaves room for the runtime
    helper's return address.

    A function that takes a variable number of arguments can need more
    space because it copies its arguments. For a pointer, a long and a
    pointer, the caller uses 16 bytes and the copy takes 48 bytes.
    Saved registers and return addresses take another 64 bytes.

    Even the largest call with 32 pointers needs only 480 + 528 + 64 =
    1072 bytes of the 32768 bytes the runtime reserves. An atomic pointer
    comparison and swap uses 16 bytes of that reserve for an argument.
    See filc_runtime.c at lines 419 and 439. *)
Definition site s name v :=
  (if (String.eqb name begin_name || String.eqb name end_name || String.eqb name "filc_execute_constant_relocations")%bool
   then limit s - 32 else if String.eqb name "filc_strong_cas_ptr_with_manual_tracking"
   then limit s - 16 else if String.eqb name "filc_promote_args_to_heap"
   then limit s - 1072 else limit s) <= stack v <= stack s /\ stack v mod 16 = 0 /\
  (reg64_at v RDI = tls s \/ reporter name \/
   In name ["filc_get_next_ptr_bytes_for_va_arg"; "filc_load_ptr_atomic_with_manual_tracking_outline"]) /\
  compiler_call name.


(** The caller may pass the free singleton in a register or on the
    stack. We read the actual word at the location the ABI assigns.
    A nonzero native [[lower]] still names a retained object. *)
Definition public_packet w c K ro :=
  let s := call_machine c in let m := call_memory c in let f := call_function c in
  let u := Amd64AuditWorld.World s m ro (fun _ => CNone) in
  paired u (fun low cap => exists lw, incoming u low = Some lw /\ home_lower w K m ro s lw cap)
    (args_of f) (bindings f (call_arguments c)).

Definition typed F w K m ro v := forall p cap, roots F p cap ->
  home_lower w K m ro v (word_at v p) cap.

(** A stack map can name a [[root]] directly or point to a counted
    array. In the second case the collector reads the element itself,
    so the caller must identify its index within the array. *)
Definition numbered_roots D w s := forall p cap, roots D p cap ->
  (forall x, p <= x < p+8 -> private D x) /\ accessible S64 p s = true /\
  (word_at s p <> 0 ->
    (exists a o i, linked_frame s (saved_origin s) a o /\
      listed w o (word_at s o) /\ ordinary s (word_at s o) i /\ p = a+16+8*i) \/
    (exists a o i j, linked_frame s (saved_origin s) a o /\
      listed w o (word_at s o) /\ aux_index s (word_at s o) i /\
      let arr := word_at s (a+16+8*i) in
      arr <> 0 /\ 0 <= j < word_at s arr /\ p = arr+8+8*j)).

(** The caller may lend an ordinary slot to the callee. We keep only
    the ordinary words whose eight bytes stay private. The callee must
    preserve every element of a suspended auxiliary array. *)
Definition frozen (keep : Z -> Prop) s b := exists p o,
  linked_frame s (saved_origin s) p o /\ exists i, let q := p+16+8*i in
  (ordinary s (word_at s o) i /\ (forall x, q <= x < q+8 -> keep x) /\ word_at s q = b) \/
  (aux_index s (word_at s o) i /\ let a := word_at s q in a <> 0 /\
    exists j, 0 <= j < word_at s a /\ word_at s (a+8+8*j) = b).

Definition present (K : tracked) m i := K i /\ exists r, object_region i (m_regions m) = Some r.
(** A callee may free an object. As long as a suspended word still
    names it, the return map must retain that same generation. *)
Definition pinned (K : tracked) m b J t := forall i r, addr i = b -> K i ->
  object_region i (m_regions m) = Some r -> present J t i.

Definition capture keep slots rows c K := RegisteredFrame keep slots
  (fun i => frozen keep (call_machine c) (addr i) /\ present K (call_memory c) i)
  (fun k i => frozen keep (call_machine c) (addr i) /\ handles K k i) rows.

Lemma capture_plain keep slots rows c K k i :
  ~ handle_pins (capture keep slots rows c (plain K)) k i.
Proof. intros [_ Bad]. contradiction. Qed.

Definition registration D w c K ro := let s := call_machine c in let m := call_memory c in
  (forall x, private D x -> ~ lent c x /\
    forall n g flag, data_cache w n = Some (g,flag) -> x < address g \/ address g+16 <= x) /\
  numbered_roots D w s /\ separated D K m (arrays_of s) s /\ typed D w K m ro s /\
  (forall i, pins D i -> frozen (private D) s (addr i) /\ present K m i) /\
  (forall k i, handle_pins D k i -> frozen (private D) s (addr i) /\ handles K k i) /\
  (forall b, hidden D b -> ~ K b) /\
  forall b, hidden D b -> exists e,
    object_region b (m_regions m) = Some (mkRegion b e Stack Live).

Lemma empty_registration w c K ro : registration empty_frame w c K ro.
Proof.
  split; [intros x Bad|split; [intros p cap Bad|split; [intros x Bad|split; [intros p cap Bad|
    split; [intros i Bad|split; [intros k i Bad|split; intros b Bad]]]]]]; contradiction.
Qed.

(** Suspended callers keep their private bytes above this call on
    the same thread's stack. The outermost call has no such bytes. *)
Definition confined base c D := forall x, private D x ->
  stack (call_machine c)+8 <= x < stack base+8 /\ ~ lent c x.

Lemma empty_confined c : exists thread, stack (call_machine c) <= stack thread /\ confined thread c empty_frame.
Proof. exists (call_machine c). split; [apply Z.le_refl|intros x Bad; contradiction]. Qed.

Definition local_fast md n g sig := local_value md n /\ find_direct n md = Some (Semantics.Defined g) /\
  exists need ws res, public_object g = Some (FastAndGeneric sig need ws res).

(** A direct call identifies an imported function even when the file
    never copies its address. A copy alone could name imported data. *)
Definition outside_name (md : Syntax.module) n :=
  (exists f b d args, In (IFunc f) md /\ In b (fn_blocks f) /\ In (Call d (Global n) args) (b_insts b)) /\
  find_direct n md = None /\ find_alias n md = None /\ getter_target (module_symbols md) n = GetExternal n /\
  (forall lk align items, In (IData n lk align items) md -> lk = LExternVariadic) /\ is_free_name n = false.

From Backend Require Import SelectLocalSpace.

(** We check the whole file. An entry that cannot reach a function
    with locals still pays for nesting elsewhere in the file. A direct
    call must name the definition itself. An indirect call may reach
    any definition in the file. *)
Definition nested md := exists f b g d args,
  In (IFunc f) md /\ In b (fn_blocks f) /\ In (IFunc g) md /\ local_objects g <> [] /\
  ((exists n, In (Call d (Global n) args) (b_insts b) /\ find_direct n md = Some (Semantics.Defined g)) \/
   (exists p, In (Call d (Tmp p) args) (b_insts b)) \/
   (exists p, In (RawCall d p args) (b_insts b))).

Definition local_target g rc := match local_objects g with
  | [] => true
  | ls => budget ls <=? depth rc
  end.

(** The outer call reserves its own locals separately. Each younger
    frame can use at most the bytes it takes from the machine stack. *)
Definition local_credit c := budget (local_objects (call_function c)) +
  Z.max 0 (stack (call_machine c) - (limit (call_machine c) - stack_slack)).

Definition stable w := forall v m t, represents_memory w v m ->
  local_change (local_space w) m t -> represents_memory w v t.

Definition preserves w m t := 2^47 <= fst (local_space w) -> stable w ->
  forall n, 0 <= n -> room (local_space w) m n -> room (local_space w) t n.

Record local_requirements w md c : Prop := {
  local_room : local_objects (call_function c) <> [] ->
    room (local_space w) (call_memory c) (budget (local_objects (call_function c)));
  nested_room : nested md -> room (local_space w) (call_memory c) (local_credit c);
  local_high : nested md -> 2^47 <= fst (local_space w);
  local_stable : local_objects (call_function c) <> [] \/ nested md -> stable w
}.

Lemma flat_locals w md c : local_objects (call_function c) = [] ->
  (forall g, In (IFunc g) md -> local_objects g = []) -> local_requirements w md c.
Proof.
  intros Empty All. assert (~ nested md) by (intros (f & b & g & d & args & _ & _ & I & N & _); exact (N (All g I))).
  constructor; tauto.
Qed.

(** A file can copy an imported address without calling it. Data needs
    a live global region. A function needs the [[lower]] that the linker
    assigned, even when no direct call mentions its name. *)
Definition value_imports w md c := forall n, value_only_import md n ->
  (exists g flag obj, imported_data w n = Some (g,flag) /\
    object_region (global_id (payload_base g)) (m_regions (call_memory c)) = Some obj /\
    r_kind obj = GlobalData /\ r_life obj = Live) \/
  (imported w n = true /\ exists b, function_lower w n = Some b).

(** The caller retains its arguments and published globals. An
    untouched global can already have a region in the IR without
    occupying any of the retained machine storage. For a function
    pointer the caller supplies the [[lower]] that the linker assigned. *)
Record ready (w : world) md c : Prop := {
  initial_call : FileCall.admitted_for (function_lower w) (fun K ro =>
    caller_roots w K (call_machine c) (call_memory c) /\ public_packet w c K ro /\
    cache_state w K (call_memory c) ro (call_machine c) /\
    origin_tables w md (call_machine c) /\
    shadow_rules w (call_machine c) K (call_memory c) (arrays_of (call_machine c)) (call_machine c) /\
    protected_apart w (call_machine c) K (call_memory c) (arrays_of (call_machine c)) (call_machine c) /\
    registration (registered_frame w) w c K ro) md c;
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
  initial_imported_value : value_imports w md c;
  private_stable : forall v t m, represents_memory w v m -> private_change (call_machine c) v t ->
    represents_memory w t m /\
    lock_state w (bytes t) (tls (call_machine c)) = lock_state w (bytes v) (tls (call_machine c));
  (** A scalar store changes the payload on both machines. *)
  payload_stable : forall v t m (K : tracked) ro arrays b obj a z value,
    represents_memory w v m -> heap_on K m ro arrays v -> K b -> object_region b (m_regions m) = Some obj ->
    r_life obj = Live -> addr b <= a -> a + Z.of_nat (size_bytes z) <= r_end obj -> mapped t = mapped v ->
    (forall x, bytes t x = write_at z (bytes v) a value x) ->
    represents_memory w t (store_bytes m a (Z.of_nat (size_bytes z)) value) /\
    lock_state w (bytes t) (tls (call_machine c)) = lock_state w (bytes v) (tls (call_machine c));
  (** GIMSO requires the world's memory relation to survive a pointer
      store as well. The processor writes the [[lower]] first and then
      the address. The relation must hold again after both writes. *)
  pointer_stable : forall v t m (K : tracked) ro arrays b obj a p lw,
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

(** An imported [[getter]] receives the caller's thread and starts on an aligned stack above the limit. *)
Definition data_getter_site w c name v :=
  data_getter w name = true /\ limit (call_machine c) <= stack v <= stack (call_machine c) /\
  stack v mod 16 = 0 /\ reg64_at v RDI = tls (call_machine c).

(** A released lock is coherent, but the runtime cannot finish an
    initialization that nobody started. The getter must show that the
    thread it passes to the helper still owns an active initializer.
    Publishing pending caches must also leave the caller's stack intact.
    Only the end helper has these additional input conditions. *)
Definition helper_input w s name v := name = end_name ->
  let g := lock_state w (bytes v) (reg64_at v RDI) in
  active g <> [] /\ caches_apart s g /\ reg64_at v RBP + 8 <= stack s.

(** The runtime chooses which calls it accepts. Each helper call that
    the processor reaches under this link must meet that contract and
    borrow only storage that the caller holds. *)
Definition sites_for_by (reach : nat -> machine -> Prop) (outside : Z -> Prop)
    w md c {rt code} (addrs : line_addresses rt code) := forall pc l name v m,
    honest w rt -> compiles_to_amd64 md code -> returns_outside addrs c ->
    reach pc v -> nth_error code pc = Some l ->
    ((local_call code l = None /\ helper_form l = ins0 "call" [plt name]) \/
     (exists a, file_decode code l = Some (Extra (Indirect a)) /\
        let p := effective_address a v in accessible S64 p v = true /\
        outside (word_at v p) /\ external_at addrs (word_at v p) = Some name)) ->
    represents_memory w v m -> (site (call_machine c) name v \/ data_getter_site w c name v) ->
    coherent v (lock_state w (bytes v) (tls (call_machine c))) ->
    helper_input w (call_machine c) name v -> valid_call w name v /\ borrows w c name v.

Definition sites_for w md c {rt code} (addrs : line_addresses rt code) :=
  sites_for_by (amd64_reaches addrs c) (fun x => line_at addrs x = None) w md c addrs.

Definition ready_at_link w md c {rt code} (a : line_addresses rt code) := ready w md c /\ sites_for w md c a.
Definition ready_all w md c := ready w md c /\ forall rt code (a : line_addresses rt code), sites_for w md c a.

Lemma initial_packet w md c : ready w md c -> exists K ro, public_packet w c K ro.
Proof.
  intro Ready. destruct (initial_call _ _ _ Ready) as
    [[_ (spec & u & _ & _ & _ & _ & (_ & (K & _ & _ & _ & _ & Packet & _) & _) & _)] _]. now exists K,(Amd64AuditWorld.read_only u).
Qed.

Lemma initial_origins w md c : ready w md c -> origin_tables w md (call_machine c).
Proof.
  intro Ready. destruct (initial_call _ _ _ Ready) as
    [[_ (spec & u & _ & _ & _ & _ & (_ & (K & _ & _ & _ & _ & _ & _ & Tables & _) & _) & _)] _]. exact Tables.
Qed.

(** A caller cannot lend the machine a function header as scratch space.
    The same bytes also lie outside the stack and thread record. *)
Lemma function_apart w md c n b x : ready w md c -> function_lower w n = Some b ->
  b-16 <= x < b -> ~ lent c x /\ ~ reserved (call_machine c) x.
Proof.
  intros Ready Entry Range. split; [exact (function_space _ _ _ Ready n b x Entry (or_introl Range))|].
  apply (proj2 (proj2 (initial_origins _ _ _ Ready)) x). right. right. left. exists n,b. split; [exact Entry|now left].
Qed.

Lemma linked_not_data w rt n b v m obj ro : honest w rt -> function_lower w n = Some b ->
  represents_memory w v m -> ~ header_at (set_reg S64 RCX b v) b obj ro.
Proof.
  intros Honest Entry Hist. apply function_not_data.
  exact (proj2 (linked_functions _ _ Honest n b Entry) v m Hist).
Qed.

Theorem linked_origin w md c rt f which : ready w md c -> honest w rt ->
  In (IFunc f) md -> In which ["c";"n"] ->
  let n := name_text (fn_name f) in exists o info, listed w o info /\
    symbol_address rt (origin_label n which) = Some o /\
    symbol_address rt (".L" ++ n ++ "..forigin_" ++ which)%string = Some info.
Proof.
  intros Ready H Member Kind n. destruct (proj1 (initial_origins _ _ _ Ready) f Member which Kind) as (o & info & Entry & _).
  exists o,info. split; [now exists (Some (n,which))|exact (linked_origins _ _ H _ _ _ _ Entry)].
Qed.

Lemma ready_at w md c : ready w md c -> FileCall.admitted_for (function_lower w) (fun _ _ => True) md c.
Proof.
  intro Ready. destruct (initial_call _ _ _ Ready) as
    [(Member & spec & u & Spec & Label & Mem & State & (Place & (K & Heap & Space & Stack & _) & Rest) & Args) Typed].
  split; [|exact Typed]. split; [exact Member|]. exists spec,u.
  refine (conj Spec (conj Label (conj Mem (conj State (conj _ Args))))).
  split; [exact Place|]. split; [exists K; auto|exact Rest].
Qed.

Lemma ready_file w md c : ready w md c -> FileCall.admitted md c.
Proof. intro Ready. exists (function_lower w). now apply ready_at. Qed.

(** ## A runtime that never collects

    We can test the allocation contracts without assuming a collector.
    Two preinitialized slots hold sixteen bytes each. The byte at address
    eight names the next payload, and 128 marks exhaustion. *)

Section Arena.
Local Open Scope bool_scope.

Definition arena_byte x := if x =? 48 then 80 else if x =? 80 then 112 else 0.
Definition slot_base b := b = 64 \/ b = 96.
Definition slot_object b := mkRegion (Oid b O) (b+16) Heap Live.
Definition cursor v := bytes v 8.

(** Every heap object sits behind the cursor. The machine adds the two
    fixed header bytes to the IR image. The IR can put a stack object
    at 16, but the machine keeps its contents in the frame. A zero word
    at address zero prevents the collector from seeing a header for it. *)
Record arena_history v m : Prop := {
  arena_storage : forall x, 32 <= x < 112 -> bytes v x = arena_byte x + m_bytes m x /\ mapped v x = true;
  arena_bytes : forall x, 32 <= x -> 0 <= m_bytes m x < 256 /\ m_aux m x = CNone /\
    (m_bytes m x = 0 \/ exists b, slot_base b /\ b < cursor v /\ b <= x < b+16);
  arena_used : forall b obj, object_region b (m_regions m) = Some obj ->
    (addr b = 16 /\ 16 <= r_end obj <= 32) \/ (slot_base (addr b) /\ addr b < cursor v /\ obj = slot_object (addr b));
  arena_zero : word_at v 0 = 0;
  arena_unboxed : forall x, 32 <= x -> atomic_address m x = None
}.

Lemma arena_retained v m K ro arrays (Hist : arena_history v m) (Heap : heap_on K m ro arrays v) b obj :
  K b -> object_region b (m_regions m) = Some obj -> slot_base (addr b) /\ addr b < cursor v /\ obj = slot_object (addr b).
Proof.
  intros Keep Found. destruct (arena_used _ _ Hist _ _ Found) as [[Eq Range]|Slot]; [|exact Slot].
  pose proof (end_word _ _ _ _ (headers_on _ _ _ _ _ Heap _ _ Keep Found)) as End.
  rewrite Eq in End. change (word_at v 0 = r_end obj) in End. rewrite (arena_zero _ _ Hist) in End. lia.
Qed.

Lemma arena_store v t m b obj a z value : arena_history v m -> slot_base (addr b) -> object_region b (m_regions m) = Some obj ->
  addr b <= a -> a + Z.of_nat (size_bytes z) <= r_end obj -> mapped t = mapped v ->
  (forall x, bytes t x = write_at z (bytes v) a value x) ->
  arena_history t (store_bytes m a (Z.of_nat (size_bytes z)) value).
Proof.
  intros [Store Data Used ZeroWord Plain] Slot Found Lo Hi Map Write.
  destruct (Used _ _ Found) as [[Eq _]|(_ & Lt & ->)]; [destruct Slot; lia|].
  cbn [slot_object r_end] in Hi.
  assert (Cursor : cursor t = cursor v).
  { unfold cursor. rewrite Write. apply write_bytes_outside. destruct Slot; lia. }
  constructor.
  - intros x Range. destruct (Store x Range) as [Byte M]. split; [|now rewrite Map].
    rewrite Write, <- write_at_store_bytes. unfold write_at, write_bytes.
    destruct (_ && _)%bool eqn:Test; [|exact Byte].
    rewrite Bool.andb_true_iff, Z.leb_le, Z.ltb_lt in Test. unfold arena_byte.
    destruct (Z.eqb_spec x 48), (Z.eqb_spec x 80); destruct Slot; try lia; reflexivity.
  - intros x High. destruct (Data x High) as (Bound & Aux & Zero). rewrite Cursor.
    cbn [store_bytes m_bytes m_aux]. destruct (_ && _)%bool eqn:Test; [|auto].
    rewrite Bool.andb_true_iff, Z.leb_le, Z.ltb_lt in Test. split.
    + unfold byte_of. apply Z.mod_pos_bound. lia.
    + split; [exact Aux|]. right. exists (addr b). auto with zarith.
  - intros d r F. rewrite Cursor. now apply Used.
  - transitivity (word_at v 0); [|exact ZeroWord]. apply read_at_agree. intros i Range. rewrite Write. apply write_bytes_outside.
    change (0 <= i < 8) in Range. destruct Slot; lia.
  - exact Plain.
Qed.

Definition arena_valid name (_ : machine) :=
  name = poll_helper \/ name = "filc_allocate" \/ name = "filc_allocate_with_alignment" \/ reporter name.
Definition above_arena s := 112 + stack_slack <= limit s /\ 128 <= tls s /\ 128 <= stack s.
(** The examples place successive lines 256 bytes apart so that
    the data under adjacent labels cannot overlap. The anonymous
    origin at 1536 belongs to a caller with one ordinary slot. *)
Definition sample_address pc := 4096 + 256 * Z.of_nat pc.
Lemma sample_inverse pc : Z.to_nat ((sample_address pc-4096)/256) = pc.
Proof.
  unfold sample_address. replace (4096 + 256 * Z.of_nat pc - 4096) with (Z.of_nat pc * 256) by lia.
  now rewrite Z.div_mul, Nat2Z.id by lia.
Qed.
Definition sample_origins (n : string) pc :=
  [(Some (n,"c"),sample_address pc,sample_address (pc-11));
   (Some (n,"n"),sample_address (pc+15),sample_address (pc+4))].
Definition arena_origins := [(None,1536,1792); (Some ("f","c"),896,1024); (Some ("f","n"),960,1280)] ++
  sample_origins "spin" 95.
Definition sample_byte x := match x with
  | 2048 => 16 | 2049 => 8 | 2062 => 7
  | 897 => 4 | 961 => 5 | 1537 => 7 | 1808 => 1
  | 32272 | 36112 | 40720 | 44560 => 1
  | 28417 => 100 | 32257 => 115 | 35073 => 126 | 38913 => 141
  | 43521 => 159 | 47361 => 174 | _ => arena_byte x end.
Definition sample_symbol (table : list (option (string * string) * Z * Z)) s :=
  if String.eqb s "filc_free_singleton" then Some 2048 else
  if String.eqb s "filc_current_marking_state" then Some 32 else
  fold_right (fun (row : option (string * string) * Z * Z) next =>
  let '(key,o,info) := row in match key with
  | Some (n,which) => if String.eqb s (origin_label n which) then Some o else
    if String.eqb s (".L" ++ n ++ "..forigin_" ++ which)%string then Some info else next
  | None => next end) (@None Z) table.

Definition arena_world := World arena_valid (fun c _ _ => above_arena (call_machine c))
  arena_history (fun _ _ => released) (fun _ => (0,0)) (fun _ => None) arena_origins 2064 (fun _ => None)
  (fun _ => False) (fun _ _ => False) (fun _ => None) (fun _ => false) [] empty_frame (16,32).

Lemma arena_meta x : metadata arena_world x -> 896 <= x < 98304.
Proof.
  intros [Free|[(o & info & (key & Entry) & Range)|[(n & b & Bad & _)|(b & Bad & _)]]];
    [change (2048 <= x < 2064) in Free; lia| |discriminate|contradiction].
  change (In (key,o,info) arena_origins) in Entry.
  destruct Entry as [E|[E|[E|[E|[E|[]]]]]]; injection E as A B C; subst; unfold sample_address in *; lia.
Qed.

Lemma arena_private s v t m : above_arena s -> arena_history v m -> private_change s v t -> arena_history t m.
Proof.
  intros [Lim [Th _]] [Store Data Used Zero Plain] Change. unfold private_change,cc,cc_at in Change. constructor.
  - intros x Inside. destruct (Change x ltac:(lia)) as [B M]. rewrite B, M. now apply Store.
  - intro x. unfold cursor. rewrite (proj1 (Change 8 ltac:(lia))). apply Data.
  - unfold cursor in *. rewrite (proj1 (Change 8 ltac:(lia))). exact Used.
  - transitivity (word_at v 0); [|exact Zero]. apply read_at_agree. intros i Range. change (0 <= i < 8) in Range. apply Change. lia.
  - exact Plain.
Qed.
Definition bump v b := set_reg S64 RAX (b-16)
  (set_bytes (fun x => if x =? 8 then b+32 else bytes v x) v).
Definition reserve v :=
  if ((cursor v =? 64) || (cursor v =? 96)) && (reg64_at v RSI =? 16) &&
     (128 <=? reg64_at v RSP) && (128 <=? reg64_at v RDI)
  then Some (bump v (cursor v)) else None.

(** The arena has only two slots of one size and alignment. A request
    that cannot use one exhausts this allocator. Unsupported names
    supply neither a return nor a stop. *)
Definition arena_runtime symbols := mkLinkage symbols (fun name v =>
  if String.eqb name poll_helper then Some v else
  if String.eqb name "filc_allocate" then reserve v else
  if String.eqb name "filc_allocate_with_alignment" then
    if reg64_at v RDX =? 16 then reserve v else None
  else None) (fun name _ =>
    if String.eqb name "filc_allocate" || String.eqb name "filc_allocate_with_alignment"
    then Some Exhausted else None).
Definition arena_link := arena_runtime (sample_symbol arena_origins).

Lemma arena_slot v m b : arena_history v m -> slot_base b ->
  header_at (set_reg S64 RCX b v) b (slot_object b) false /\
  accessible S64 (b-8) v = true /\ aux_address (bytes v) b = 0.
Proof.
  intros [Store Data _ _] Slot.
  assert (Read : forall z a, b-16 <= a -> a + Z.of_nat (size_bytes z) <= b ->
    read_at z (bytes v) a = read_at z arena_byte a).
  { intros z a Lo Hi. apply read_at_agree. intros i Bound.
    rewrite (proj1 (Store (a+i) ltac:(destruct Slot; lia))).
    destruct (proj2 (proj2 (Data (a+i) ltac:(destruct Slot; lia)))) as [->|(d & Other & _ & Range)]; [lia|destruct Slot,Other; lia]. }
  assert (Map : forall z a, 48 <= a -> a + Z.of_nat (size_bytes z) <= 112 -> accessible z a v = true).
  { intros z a Lo Hi. apply all_mapped_spec. intros i Bound. apply Store. lia. }
  destruct Slot as [E|E]; subst b; unfold aux_address; split; [constructor|split|constructor|split];
    cbn [bytes mapped set_reg r_life slot_object]; try reflexivity; try discriminate;
    try (apply Map; vm_compute; easy); try (rewrite Read; vm_compute; easy); vm_compute; easy.
Qed.

Lemma arena_no_array v m K ro arrays b obj : arena_history v m -> heap_on K m ro arrays v ->
  K b -> object_region b (m_regions m) = Some obj -> arrays b = 0.
Proof.
  intros Hist Heap Keep Found. rewrite <- (proj2 (array_on _ _ _ _ _ Heap b obj Keep Found)).
  exact (proj2 (proj2 (arena_slot v m (addr b) Hist (proj1 (arena_retained _ _ _ _ _ Hist Heap b obj Keep Found))))).
Qed.

(** An old retained header fixes the caller's read-only bit and its
    auxiliary address. New slots start writable with no auxiliary array. *)
Lemma arena_heap v m (K : tracked) ro arrays : arena_history v m ->
  authorized arena_world K ->
  (forall b obj, K b -> object_region b (m_regions m) = Some obj -> slot_base (addr b) /\ ro b = false /\ arrays b = 0) ->
  heap_on K m ro arrays v.
Proof.
  intros Hist Auth Maps.
  assert (Used : forall b obj, K b -> object_region b (m_regions m) = Some obj -> slot_base (addr b) /\ obj = slot_object (addr b)).
  { intros b obj Keep Found. destruct (Maps b obj Keep Found) as [Slot _]. split; [exact Slot|].
    destruct (arena_used _ _ Hist _ _ Found) as [[Eq _]|(_ & _ & Eq)]; [destruct Slot; lia|exact Eq]. }
  constructor.
  2: { intros b obj d other B D F G Ne. destruct (Used b obj B F) as [Slot E].
       destruct (Used d other D G) as [Other Eq]. subst.
       assert (addr b <> addr d).
       { intro Same. apply Ne. pose proof (proj1 (lookup_id _ _ _ F)) as Id.
         rewrite Same in Id. exact (eq_trans (eq_sym Id) (proj1 (lookup_id _ _ _ G))). }
       destruct Slot, Other; cbn [slot_object r_end]; lia. }
  8: { intros b a q Keep (obj & Found & _ & NZ & _). exact (False_rect _ (NZ (proj2 (proj2 (Maps b obj Keep Found))))). }
  8: { intros k i H. exact (False_rect _ (Auth k i H)). }
  8: { intros k i h j H. exact (False_rect _ (Auth k i H)). }
  8: { intros x (k & i & H & _). exact (False_rect _ (Auth k i H)). }
  all: intros b obj Keep Found; destruct (Used b obj Keep Found) as [Slot E];
    destruct (Maps b obj Keep Found) as (_ & RO & Arr).
  - rewrite RO, E. exact (proj1 (arena_slot v m (addr b) Hist Slot)).
  - subst obj. intros x Range. cbn [slot_object r_end] in Range.
    assert (Inside : 32 <= x < 112) by (destruct Slot; lia).
    split; [|exact (proj1 (arena_bytes _ _ Hist x (proj1 Inside)))]. rewrite (proj1 (arena_storage _ _ Hist x Inside)).
    unfold arena_byte. destruct (Z.eqb_spec x 48), (Z.eqb_spec x 80); destruct Slot; lia.
  - subst obj. intros x Range. cbn [slot_object r_end] in Range. apply (arena_storage _ _ Hist). destruct Slot; lia.
  - rewrite Arr. exact (proj2 (arena_slot v m (addr b) Hist Slot)).
  - intros x [Nonzero _]. contradiction.
  - intros a [Low _]. rewrite Arr. split.
    + exact (proj1 (proj2 (arena_bytes _ _ Hist a ltac:(destruct Slot; lia)))).
    + apply (arena_unboxed _ _ Hist). destruct Slot; lia.
  - subst obj. destruct Slot as [->| ->]; reflexivity.
Qed.

Lemma arena_shadows s v m K ro arrays : arena_history v m -> heap_on K m ro arrays v ->
  authorized arena_world K -> shadow_rules arena_world s K m arrays v.
Proof.
  intros Hist Heap Auth. split; [|split; [|split]].
  4: { split; [exact Auth|]. intros x (k & i & H & _). exact (False_rect _ (Auth k i H)). }
  3: intros lw b.
  1: intros lw b flag.
  2: intros lw n.
  all: intros (d & r & a & D & F & _ & NZ & _); exfalso; apply NZ;
    exact (arena_no_array _ _ _ _ _ _ _ Hist Heap D F).
Qed.

Lemma arena_apart s v m K ro arrays : above_arena s -> arena_history v m -> heap_on K m ro arrays v ->
  protected_apart arena_world s K m arrays v.
Proof.
  intros [Low [Thread Stack]] Hist Heap x Word b obj Keep Found.
  assert (Zero : forall d r, K d -> object_region d (m_regions m) = Some r -> arrays d = 0).
  { intros d r D F. exact (arena_no_array _ _ _ _ _ _ _ Hist Heap D F). }
  split; [|split; [intros [NZ _]|intros a q (r & _ & _ & NZ & _)]; exfalso; exact (NZ (Zero _ _ Keep Found))].
  destruct (arena_retained _ _ _ _ _ Hist Heap _ _ Keep Found) as (Slot & _ & ->). cbn [slot_object r_end]. right.
  destruct Word as [R|Meta|Frame|n g flag Bad|g Bad|u d r a lw Change D F P NZ];
    [unfold reserved,cc,cc_at in R; destruct Slot; lia|pose proof (arena_meta _ Meta); destruct Slot; lia|
     destruct Frame as (p & o & _ & High & [[Range|(i & [Lo _] & Range)]|(q & Aux & Range)]);
       try pose proof (storage_floor s (stack s+8) p o q (stack s+8) ltac:(lia) ltac:(lia) Aux); destruct Slot; lia|
     discriminate|contradiction|contradiction (NZ (Zero _ _ D F))].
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
  reserve v = Some t -> allocation_effect arena_world K arena_history (fun c => above_arena (call_machine c)) aligned v t.
Proof.
  intros Align. unfold reserve. destruct (_ && _) eqn:Test; [|discriminate].
  rewrite !Bool.andb_true_iff, Bool.orb_true_iff, !Z.eqb_eq, !Z.leb_le in Test.
  destruct Test as (((Slot & Size) & Stack) & Thread). intro E. injection E as E. subst t.
  split; [now apply bump_call|]. intros m ro arrays Hist [Auth _] Old.
  assert (Base : reg64_at (bump v (cursor v)) RAX + 16 = cursor v).
  { destruct Slot as [E|E]; rewrite E; reflexivity. }
  rewrite Base, Size. assert (Req : heap_req (if aligned then reg64_at v RDX else 8) 16 = mkReq 16 16 Heap).
  { destruct aligned; [rewrite Align by reflexivity|]; reflexivity. }
  rewrite Req. pose proof (arena_used _ _ Hist) as Used.
  assert (Unused : forall r, In r (m_regions m) -> r_base r <> cursor v).
  { intros r Member Same. destruct (registered_id _ _ Member) as [s F]. unfold r_base in Same.
    destruct (Used _ _ F) as [[Eq _]|(_ & Lt & _)]; destruct Slot; lia. }
  assert (First : new_id m (cursor v) = Oid (cursor v) O).
  { unfold new_id. f_equal. generalize (m_regions m) Unused. clear. intros rs.
    induction rs as [|r rs IH]; [reflexivity|]. intros U. cbn [next_at].
    destruct (Z.eqb_spec (cursor v) (r_base r)); [exfalso; apply (U r (or_introl eq_refl)); auto|].
    apply IH. intros x I. apply U. now right. }
  assert (Apart : forall i r, object_region i (m_regions m) = Some r ->
    collision (mkReq 16 16 Heap) (cursor v) r = false).
  { intros i r F. unfold collision. rewrite (proj2 (Z.eqb_neq _ _) (not_eq_sym (Unused r (proj2 (lookup_id _ _ _ F))))).
    rewrite (proj2 (Z.ltb_ge _ _)); [reflexivity|].
    destruct (Used _ _ F) as [[_ Range]|(Other & Lt & Eq)]; [destruct Slot; lia|]. subst r.
    cbn [slot_object r_end]. destruct Slot, Other; lia. }
  assert (Safe : forall i r, object_region i (m_regions m) = Some r ->
    victim (mkReq 16 16 Heap) (cursor v) r = false).
  { intros i r F. unfold victim. rewrite (Apart _ _ F). destruct (r_kind r), (r_life r); reflexivity. }
  assert (OldRows : forall i, object_region i (map (retire (mkReq 16 16 Heap) (cursor v)) (m_regions m)) = object_region i (m_regions m)).
  { intro i. rewrite lookup_retire. destruct (object_region _ _) as [r|] eqn:F; [|reflexivity].
    cbn [option_map]. unfold retire. now rewrite (Safe _ _ F). }
  split; [vm_compute; easy|]. split.
  - unfold fresh. cbn [req_align req_extent]. repeat split; try (destruct Slot as [E|E]; rewrite E; vm_compute; easy).
    intros i r F _ Hit. rewrite (Apart _ _ F) in Hit. discriminate.
  - split; [cbn [req_extent]; destruct Slot; lia|].
    split; [intros i r F Hit; rewrite (Safe _ _ F) in Hit; discriminate|].
    assert (Same : forall x, m_bytes (allocated m (mkReq 16 16 Heap) (cursor v)) x = m_bytes m x).
    { intro x. cbn [allocated m_bytes req_extent]. destruct (_ && _) eqn:Inside; [|reflexivity].
      rewrite Bool.andb_true_iff,Z.leb_le,Z.ltb_lt in Inside.
      destruct (proj2 (proj2 (arena_bytes _ _ Hist x ltac:(destruct Slot; lia)))) as [Zero|(d & Other & Lt & Range)]; [auto|].
      destruct Slot, Other; lia. }
    assert (Next : arena_history (bump v (cursor v)) (allocated m (mkReq 16 16 Heap) (cursor v))).
    { constructor.
      - intros x Range. rewrite Same. cbn [bump bytes mapped set_reg set_bytes].
        destruct (Z.eqb_spec x 8); [lia|now apply (arena_storage _ _ Hist)].
      - intros x High. destruct (arena_bytes _ _ Hist x High) as (Bound & Aux & Data).
        rewrite Same. split; [exact Bound|]. split; [cbn [allocated m_aux]; rewrite Aux; destruct (_ && _); reflexivity|]. destruct Data as [Zero|(b & Other & Lt & Range)]; [now left|].
        right. exists b. change (cursor (bump v (cursor v))) with (cursor v + 32). auto with zarith.
      - intros b obj. cbn [allocated m_regions object_region r_id].
        change (cursor (bump v (cursor v))) with (cursor v + 32).
        destruct (oid_eqb (new_id m (cursor v)) b) eqn:B.
        + apply oid_eqb_eq in B. subst b. rewrite First. intro F. injection F as F. subst obj. cbn [addr]. right. split; [exact Slot|]. split; [lia|reflexivity].
        + rewrite OldRows. intro F. destruct (Used _ _ F) as [Local|(Other & Lt & Eq)]; [now left|right; split; [exact Other|split; [eapply Z.lt_trans; [exact Lt|lia]|exact Eq]]].
      - transitivity (word_at v 0); [|exact (arena_zero _ _ Hist)]. apply read_at_agree. intros i Range. change (0 <= i < 8) in Range.
        cbn [bump set_reg set_bytes bytes]. destruct (Z.eqb_spec (0+i) 8); [lia|reflexivity].
      - intros x High. cbn [allocated atomic_address]. rewrite (arena_unboxed _ _ Hist x High).
        now destruct (_ && _)%bool. }
    split; [exact Next|]. unfold keeps_heap. enough (All : forall u,
      arena_history u (allocated m (mkReq 16 16 Heap) (cursor v)) ->
      heap_on (grow K (new_id m (cursor v))) (allocated m (mkReq 16 16 Heap) (cursor v))
        (fun x => if oid_eqb x (new_id m (cursor v)) then false else ro x) (fun x => if oid_eqb x (new_id m (cursor v)) then 0 else arrays x) u).
    { split; [now apply All|]. split; [exact Auth|]. split; [intros k i H; exact (False_rect _ (Auth k i H))|].
      split; [intros; exact (arena_shadows _ _ _ _ _ _ Next (All _ Next) Auth)|]. split.
      - intros c Above _. exact (arena_apart _ _ _ _ _ _ Above Next (All _ Next)).
      - split; [intros c Above _ x Bad; contradiction|].
        intros c Above _ u _ Change. apply All. eapply arena_private; eassumption. }
    intros u Store. apply arena_heap; [exact Store|exact Auth|].
    intros b obj Keep. cbn [allocated m_regions object_region r_id].
    destruct (oid_eqb (new_id m (cursor v)) b) eqn:B.
    { apply oid_eqb_eq in B. subst b. rewrite oid_eqb_refl, First. cbn [addr]. auto. }
    rewrite OldRows.
    apply oid_eqb_neq in B. rewrite (proj2 (oid_eqb_neq _ _) (not_eq_sym B)).
    intro F. destruct Keep as [Keep|Eq]; [|congruence].
    destruct (arena_retained _ _ _ _ _ Hist Old _ _ Keep F) as (Other & _ & Eq). subst obj. split; [exact Other|].
    destruct (arena_slot _ _ _ Hist Other) as [Header [_ Array]].
    pose proof (headers_on _ _ _ _ _ Old _ _ Keep F) as OldHeader.
    destruct (array_on _ _ _ _ _ Old _ _ Keep F) as [_ A].
    split; [rewrite <- (readonly_flag _ _ _ _ OldHeader); exact (readonly_flag _ _ _ _ Header)|congruence].
Qed.

Theorem arena_honest_with symbols : origin_links arena_world (arena_runtime symbols) ->
  symbols "filc_free_singleton" = Some 2048 -> symbols "filc_current_marking_state" = Some 32 ->
  honest arena_world (arena_runtime symbols).
Proof.
  intros Links Free Mark. constructor; try (unfold contract; intros; discriminate); try exact Links; try exact Free; try (intros ? ? _; reflexivity).
  - intros v m Hist. exists 32. split; [exact Mark|]. split; [vm_compute; easy|].
    apply all_mapped_spec. intros i I. change (0 <= i < 4) in I. apply (arena_storage _ _ Hist). lia.
  - intros K v t _ E. change (Some v = Some t) in E. injection E as E. subst t.
    split.
    + split; [constructor; unfold kept_regs; auto|reflexivity].
    + intros m ro arrays Hist [Auth _] Heap. split; [exact Hist|]. split; [exact Heap|]. split; [exact Auth|]. split; auto.
  - intros K v t _ Call. apply arena_reserve; [discriminate|exact Call].
  - intros K v t _ Call. change ((if reg64_at v RDX =? 16 then reserve v else None) = Some t) in Call.
    destruct (Z.eqb_spec (reg64_at v RDX) 16); [now apply arena_reserve|discriminate].
  - intros name Report v t _ Call. unfold reporter in Report.
    repeat destruct Report as [E|Report]; try contradiction; subst name; discriminate.
  - intros name Partial v t _ Call. unfold partial in Partial.
    repeat destruct Partial as [E|Partial]; try contradiction; subst name; discriminate.
  - intros c name v t _ [Lim [Th Stack]] Call.
    assert (Effect : t = v \/ (t = bump v (cursor v) /\ 128 <= stack v)).
    { cbn [arena_runtime call_helper] in Call. unfold reserve in Call.
      repeat match type of Call with context [if ?test then _ else _] => destruct test eqn:? end;
        try discriminate; injection Call as Eq; try (left; congruence).
      all: right; split; [congruence|]; change (128 <= reg64_at v RSP);
        match goal with Test : (_ && _)%bool = true |- _ => rewrite !Bool.andb_true_iff, !Z.leb_le in Test; tauto end. }
    split; [destruct Effect as [->|[-> _]]; reflexivity|]. split.
    + intros x Range _ _. destruct Effect as [->|[-> _]]; [reflexivity|].
      cbn [bump bytes set_reg set_bytes]. unfold lent,cc,cc_at in Range.
      destruct (Z.eqb_spec x 8); [lia|reflexivity].
    + split; [intros _ Apart; split; [|exact Apart]|].
      * split; [constructor|]. split; [intros x Bad; contradiction|]. split; [auto|constructor].
      * split; [reflexivity|]. split.
        { intros x Meta. pose proof (arena_meta _ Meta). destruct Effect as [->|[-> _]]; [auto|].
          cbn [bump bytes mapped set_reg set_bytes]. destruct (Z.eqb_spec x 8); [lia|auto]. }
        split.
        { assert (Same : forall a, stack v <= a -> same_word v t a).
          { intros a Lo. destruct Effect as [->|[-> High]]; [split; reflexivity|].
            split; [|reflexivity]. apply read_at_agree. intros i R. cbn in R.
            cbn [bump bytes set_reg set_bytes]. destruct (Z.eqb_spec (a+i) 8); [lia|reflexivity]. }
          split.
          2: { intros p o Link Bound _ q Aux _. apply Same.
               exact (storage_floor v (stack v) p o q (stack v) ltac:(lia) ltac:(lia) Aux). }
          intros origin p o Link Bound. split; [apply Same; lia|]. split; [intro; apply Same; lia|].
          intros _ i [Lo _]. apply Same. lia. }
        split.
        { destruct Effect as [->|[-> _]]; [reflexivity|]. apply read_at_agree. intros i R.
          cbn [bump bytes set_reg set_bytes]. destruct (Z.eqb_spec (tls (call_machine c)+i) 8); [lia|reflexivity]. }
        unfold cache_effect. destruct (may_publish _ _); [|intros; discriminate].
        intros K m ro arrays Hist Next _ Old Meta (_ & _ & _ & Auth & _). exists K,ro,arrays. split; [auto|]. split; [auto|]. split; [intros; discriminate|].
        split; [auto|]. split; [exact (arena_shadows _ _ _ _ _ _ Next (Old t eq_refl ltac:(intros x _; split; reflexivity)) Auth)|].
        split; [exact Old|]. split; [|split; [intros _ x Bad; contradiction|auto]].
        exact (arena_apart _ _ _ _ _ _ (conj Lim (conj Th Stack)) Next (Old t eq_refl ltac:(intros x _; split; reflexivity))).
  - intros c name v t _ _ _ _ x Bad. contradiction.
  - intros name v Input Ordinary Failed. destruct (checked_valid _ _ _ Input) as [E|[E|[E|Report]]]; try contradiction;
      subst name; [discriminate|exists Exhausted; reflexivity|exists Exhausted; reflexivity].
  - intros name v why Input Failed Stop. destruct (checked_valid _ _ _ Input) as [E|[E|[E|Report]]].
    + subst name. discriminate.
    + subst name. injection Stop as Eq. now left.
    + subst name. injection Stop as Eq. now left.
    + unfold reporter in Report. repeat destruct Report as [E|Report]; try contradiction; subst name; discriminate.
  - unfold atomic_update. intros c v K m ro arrays b p Input. destruct (checked_valid _ _ _ Input) as [Bad|[Bad|[Bad|Report]]]; try discriminate.
    repeat destruct Report as [Bad|Report]; try discriminate. contradiction.
  - unfold atomic_update. intros c v K m ro arrays b p Input. destruct (checked_valid _ _ _ Input) as [Bad|[Bad|[Bad|Report]]]; try discriminate.
    repeat destruct Report as [Bad|Report]; try discriminate. contradiction.
  - intros name c v K m ro arrays [Bad|[Bad|[Bad|Report]]]; try discriminate.
    repeat destruct Report as [Bad|Report]; try discriminate. contradiction.
Qed.

Theorem arena_honest : honest arena_world arena_link.
Proof.
  apply arena_honest_with; [|reflexivity|reflexivity]. intros n which o info [E|[E|[E|[E|[E|[]]]]]];
    [discriminate| | | |]; inversion E; subst; split; reflexivity.
Qed.

(** A second allocation must leave the first object intact. We save
    the first pointer sixteen bytes into the caller's frame and check
    that both calls succeed and both objects remain accessible. *)
Definition arena_start := mkMachine
  (fun r => match r with RSP => 320 | RDI => 128 | RSI | RDX => 16 | _ => 0 end)
  (fun _ => false)
  (fun x => if x =? 8 then 64 else if x <? 128 then arena_byte x else
    match x with 144 => 160 | 169 => 6 | 176 => 64 | _ => sample_byte x end) (fun _ => true).

Example arena_run :
  let first := bump arena_start 64 in let last := bump first 96 in
  let empty := mkMem (fun _ => 0) [] (fun _ => CNone) (fun _ => None) in
  let one := allocated empty (heap_req 8 16) 64 in let two := allocated one (heap_req 16 16) 96 in
  arena_history arena_start empty /\
  call_helper arena_link "filc_allocate" arena_start = Some first /\ reg64_at first RAX + 16 = 64 /\
  call_helper arena_link poll_helper first = Some first /\
  traced_slot arena_world first (word_at first (top first + 8)) 64 /\
  call_helper arena_link "filc_allocate_with_alignment" first = Some last /\ reg64_at last RAX + 16 = 96 /\
  call_helper arena_link "filc_allocate" last = None /\ arena_history last two /\
  heap_on (plain (fun i => slot_base (addr i))) two (fun _ => false) (fun _ => 0) last.
Proof.
  intros first last empty one two.
  assert (Start : arena_history arena_start empty).
  { constructor; [|intros x _; split; [change (0 <= 0 < 256); lia|split; [reflexivity|now left]]|discriminate|reflexivity|reflexivity].
    intros x Range. split; [|reflexivity]. change (bytes arena_start x = arena_byte x + 0).
    rewrite Z.add_0_r. cbn [arena_start mkMachine bytes].
    destruct (Z.eqb_spec x 8), (Z.ltb_spec x 128); try lia; reflexivity. }
  assert (Root : traced_slot arena_world first (word_at first (top first + 8)) 64).
  { exists (top first), (word_at first (top first + 8)).
    split; [apply current; vm_compute; easy|]. split; [vm_compute; easy|].
    split; [exists None; now left|]. exists 0. vm_compute. easy. }
  destruct (allocate_ok _ _ arena_honest (plain (fun _ => False)) arena_start first (or_intror (or_introl eq_refl)) eq_refl) as [_ A].
  assert (Init : heap_on (plain (fun _ => False)) empty (fun _ => false) (fun _ => 0) arena_start).
  { apply arena_heap; [exact Start|intros k i H; contradiction|intros; contradiction]. }
  assert (NoRoots : rooted arena_world (plain (fun _ => False)) arena_start (word_at arena_start (top arena_start + 8)) empty).
  { split; [intros k i H; contradiction|]. split; intros; contradiction. }
  destruct (A _ _ _ Start NoRoots Init) as (_ & _ & _ & _ & First & H & _).
  destruct (aligned_ok _ _ arena_honest (plain (fun b => False \/ b = new_id empty 64)) first last
    (or_intror (or_intror (or_introl eq_refl))) eq_refl) as [_ B].
  assert (Roots : rooted arena_world (plain (fun b => False \/ b = new_id empty 64)) first (word_at first (top first + 8)) one).
  { split; [intros k i Bad; contradiction|]. split; [intros; contradiction|].
    intros b obj [F|E] _; [contradiction|]. subst b. now apply direct. }
  assert (Last : arena_history last two).
  { exact (proj1 (proj2 (proj2 (proj2 (proj2 (B _ _ _ First Roots H)))))). }
  split; [exact Start|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [exact Root|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [exact Last|]. apply arena_heap; [exact Last|intros k i Bad; contradiction|auto].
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
Definition s := mkMachine (fun r => match r with RSP => 131400 | RDI => 128 | _ => 0 end)
  (fun _ => false) (fun x => if x =? 130 then 2 else if x =? 8 then 64 else
    if x <? 128 then arena_byte x else sample_byte x)
  (fun _ => true).
Definition m := mkMem (fun _ => 0) [] (fun _ => CNone) (fun _ => None).
Definition spec : interface.
Proof.
  let value := eval vm_compute in (function_interface (module_symbols md) f) in
  lazymatch value with Some ?x => exact x end.
Defined.
Definition c := mkFunctionCall (symbol spec) f [] m s.
Definition listing := Eval vm_compute in
  match Amd64Compiled.force_pieces (Regs.module_code_allocated md) with
  | Some out => Amd64AuditCompiler.output_lines out | None => [] end.

(** The generic adapter contains an indirect call. The fast entry
    returns before that adapter, whatever flags the processor chooses.
    We check the bound along the actual instructions up to the return. *)
Section Prefix.
Context {rt} (a : addresses rt listing).
Fixpoint prefix (fuel pc : nat) (v : machine) : Prop :=
  match fuel with
  | O => False
  | S n => (pc <= 15)%nat /\ if Nat.eqb pc 15 then word_at v (stack v) = 0 else
    match nth_error listing pc with
    | Some (Label _) => prefix n (S pc) v
    | Some l => forall h, match file_step a h pc l v with
      | Some (Go j,t) => prefix n j t
      | Some (Halt (Escaped _),_) => False
      | _ => True end
    | None => False end
  end.
End Prefix.
End ArenaEntry.

Section Entry.
Import ArenaEntry.

Lemma fast_only {rt} (a : addresses rt listing) pc v :
  returns_outside a c -> amd64_reaches a c pc v -> (pc <= 15)%nat.
Proof.
  intros Outside (hs & tick & Reach).
  assert (Path : exists fuel, prefix a fuel pc v).
  { induction Reach as [pc Start|n pc u name _ [fuel IH] Here|n pc u op suf args t j _ [fuel IH] Here Go|
      n pc u op suf args why t j _ [fuel IH] Here Go Back].
    - change (Some 5%nat = Some pc) in Start. injection Start as E. subst pc.
      exists 11%nat. vm_compute. repeat constructor.
    - destruct fuel; [contradiction|]. cbn [prefix] in IH.
      destruct (Nat.eqb_spec pc 15); [subst pc; discriminate|].
      rewrite Here in IH. exists fuel. exact (proj2 IH).
    - destruct fuel; [contradiction|]. cbn [prefix] in IH.
      destruct (Nat.eqb_spec pc 15).
      + subst pc. injection Here as E F G. subst op suf args. destruct IH as [_ Return].
        change (line_at a 0 = None) in Outside.
        cbn [file_step local_call helper_form extra_decode is_ret Amd64Procedure.procedure_step] in Go.
        destruct (accessible S64 (get_reg S64 RSP u) u); [|discriminate].
        unfold word_at, stack in Return. rewrite Return, Outside in Go. discriminate.
      + rewrite Here in IH. specialize (proj2 IH (hs n pc)) as Step. rewrite Go in Step. now exists fuel.
    - destruct why; try discriminate. destruct fuel; [contradiction|]. cbn [prefix] in IH.
      destruct (Nat.eqb_spec pc 15).
      + subst pc. injection Here as E F G. subst op suf args.
        cbn [file_step local_call helper_form extra_decode is_ret Amd64Procedure.procedure_step] in Go.
        destruct (accessible S64 (get_reg S64 RSP u) u); [|discriminate].
        destruct (line_at _ _); discriminate.
      + rewrite Here in IH. specialize (proj2 IH (hs n pc)) as Step. rewrite Go in Step. contradiction. }
  destruct Path as [[|fuel] Bound]; [contradiction|exact (proj1 Bound)].
Qed.

Lemma sample_frame v p info : tls v = 128 -> 131400 <= p -> frame_apart v p info.
Proof.
  intros Th High. unfold frame_apart,frame_apart_at,cc,cc_at. rewrite Th. split.
  - split; [lia|intros; lia].
  - intros i [Lo _]. split; [lia|intros; lia].
Qed.

Lemma sample_inline request : tls (call_machine request) = 128 -> limit (call_machine request) = 131072 ->
  (forall x, mapped (call_machine request) x = true) -> inline_space request.
Proof.
  intros Th Lim Map. unfold inline_space,cc,cc_at,stack_slack. rewrite Th,Lim.
  split; [vm_compute; easy|]. intros x X. split; [apply Map|lia].
Qed.

Example arena_ready : ready arena_world md c.
Proof.
  assert (Range : limit s = 131072 /\ stack s = 131400 /\ tls s = 128) by (vm_compute; easy).
  destruct Range as (Lim & SP & Th).
  assert (Hist : arena_history s m).
  { constructor; [|intros x _; split; [change (0 <= 0 < 256); lia|split; [reflexivity|now left]]|discriminate|reflexivity|reflexivity].
    intros x Range. split; [|reflexivity]. change (bytes s x = arena_byte x + 0).
    rewrite Z.add_0_r. cbn [s mkMachine bytes].
    destruct (Z.eqb_spec x 130), (Z.eqb_spec x 8), (Z.ltb_spec x 128); try lia; reflexivity. }
  constructor; try solve [intro Bad; exfalso; now apply Bad].
  - apply ready_admitted. split; [|split; [constructor|]].
    2: { intros g i [E|[]] Found. injection E as <-.
         change (Some spec = Some i) in Found. injection Found as <-. vm_compute. easy. }
    split; [now left|].
    exists spec, (Amd64AuditWorld.World s m (fun _ => false) (fun _ => CNone)).
    split; [vm_compute; reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [|split; [reflexivity|split; [intros i Member; contradiction|exact I]]].
    split.
    + constructor.
      * vm_compute. easy.
      * reflexivity.
      * vm_compute. easy.
      * vm_compute. easy.
      * left. vm_compute. easy.
      * intros r Bad. contradiction.
    + split; [|split; [vm_compute; easy|split; [vm_compute; easy|split; [left; vm_compute; easy|reflexivity]]]].
      exists (plain (fun _ => False)). split.
      { intros t _ _. constructor; intros; contradiction. }
      split; [intros; contradiction|]. split; [apply no_frames; [reflexivity|split; [intros k i Bad; contradiction|split; intros; contradiction]]|].
      split; [intros n; exact I|].
      split; [intros n g flag; discriminate|]. split.
      2: { split; [|split; [intros x Meta b obj Bad; contradiction|apply empty_registration]].
           split; [|split; [|split]].
           4: { split; [intros k i Bad|intros x (k & i & Bad & _)]; contradiction. }
           3: intros lw b.
           1: intros lw b flag.
           2: intros lw n.
           all: intros (d & r & a & Bad & _); contradiction. }
      split.
      { intros fn [E|[]] which Kind. injection E as Eq. subst fn.
        destruct Kind as [<-|[<-|[]]]; eexists; eexists; split;
          [right; left; reflexivity| |right; right; left; reflexivity|];
          intros pl Lower; vm_compute in Lower; injection Lower as Eq; subst pl; repeat split. }
      split.
      * intros o info (key & [E|[E|[E|[E|[E|[]]]]]]); injection E as A B C; subst; vm_compute; easy.
      * intros x Meta. split; [reflexivity|]. pose proof (arena_meta _ Meta).
        change (~ (98304 <= x < 131400+8 \/ 128 <= x < 128+24 \/ 128+128 <= x < 128+640)). lia.
  - exact Hist.
  - intros n b x Bad. discriminate.
  - intro x. change (0 <= 0 < 256). lia.
  - split; intros b obj Bad; discriminate.
  - reflexivity.
  - split; [intros n lk a items link flags [Bad|[]]; discriminate|intros; discriminate].
  - intros n ((g & b & d & [E|[]] & B & I) & _). injection E as <-. destruct B as [<-|[]]. contradiction.
  - intros n g sig (((h & b & d & [E|[]] & B & I) & _) & _). injection E as <-. destruct B as [<-|[]]. contradiction.
  - intros n ((h & b & d & args & [E|[]] & B & I) & _). injection E as <-. destruct B as [<-|[]]. contradiction.
  - intros n ((h & b & d & [E|[]] & B & I) & _). injection E as <-. destruct B as [<-|[]]. contradiction.
  - intros v t mem Old Change. split; [|reflexivity]. eapply arena_private; [|exact Old|exact Change].
    change (above_arena s). unfold above_arena,stack_slack. lia.
  - intros v t mem K ro arrays b obj a z value Old Heap Keep Found _ Lo Hi Map Write.
    pose proof (arena_retained _ _ _ _ _ Old Heap _ _ Keep Found) as [Slot _].
    split; [exact (arena_store _ _ _ _ _ _ _ _ Old Slot Found Lo Hi Map Write)|reflexivity].
  - intros v t mem K ro arrays b obj a p lw Old Heap Auth Keep Found _ _ NZ.
    contradiction (NZ (arena_no_array _ _ _ _ _ _ _ Old Heap Keep Found)).
  - apply flat_locals; [reflexivity|]. intros g [E|[]]. injection E as <-. reflexivity.
  - apply sample_inline; reflexivity.
  - apply empty_confined.
Qed.

Lemma arena_all : ready_all arena_world md c.
Proof.
  split; [exact arena_ready|].
  - intros rt code addrs pc l name v mem _ (outputs & Build & Eq & _) Outside Reach Here Actual _ _ _.
    assert (Code : code = listing).
    { rewrite Eq. change (Amd64AuditCompiler.output_lines outputs =
        match Amd64Compiled.force_pieces (Regs.module_code_allocated md) with
        | Some out => Amd64AuditCompiler.output_lines out | None => [] end). now rewrite Build. }
    clear Eq. subst code. pose proof (fast_only addrs pc v Outside Reach) as Bound.
    do 16 (destruct pc as [|pc]; [injection Here as E; subst l;
      destruct Actual as [[_ Form]|[a [Decode _]]]; discriminate|]). lia.
Qed.
(** A caller keeps its cursor at address 288 between RSP and RBP.
    Advancing it by eight changes the old stack word but satisfies
    both frame clauses. This example tests the footprint alone. *)
Example stack_cursor :
  let v := mkMachine (fun r => match r with RSP => 256 | RBP => 320 | RDI => 288 | _ => 0 end)
    (fun _ => false) (fun x => if x =? 288 then 80 else 0) (fun _ => true) in
  let t := set_bytes (fun x => if x =? 288 then 88 else bytes v x) v in
  stack_word v 0 None 288 /\ word_at t 288 = word_at v 288 + 8 /\
  convention 0 (Some (reg64_at v RDI)) v t /\ borrowed_storage arena_world c "filc_get_next_ptr_bytes_for_va_arg" v t.
Proof.
  intros v t. split; [vm_compute; easy|]. split; [reflexivity|]. split.
  - constructor; [intros r _; reflexivity|]. intros a (_ & _ & Apart). split; [|reflexivity].
    change (a + 8 <= 288 \/ 296 <= a) in Apart. apply read_at_agree. intros i Range.
    change (0 <= i < 8) in Range. unfold t. cbn [bytes set_bytes].
    destruct (Z.eqb_spec (a+i) 288); [lia|reflexivity].
  - split; [reflexivity|]. split.
    + intros x _ _ (_ & Apart & _). change (x < 288 \/ 296 <= x) in Apart.
      unfold t. cbn [bytes set_bytes]. destruct (Z.eqb_spec x 288); [lia|reflexivity].
    + split; [intros _ Apart; split; [|exact Apart]|].
      * split; [constructor|]. split; [intros x Bad; contradiction|]. split; [auto|constructor].
      * split; [reflexivity|]. split.
        { intros x Meta. pose proof (arena_meta _ Meta). unfold t. cbn [bytes mapped set_bytes].
          destruct (Z.eqb_spec x 288); [lia|auto]. }
        split; [|split; [reflexivity|intros; discriminate]].
        split; [intros origin p o Link|intros p o Link]; exfalso.
        all: induction Link; [apply H; reflexivity|assumption].
Qed.

Example arena_loan : borrows arena_world c "filc_allocate" arena_start /\
  valid_call arena_world "filc_allocate" arena_start /\
  call_helper arena_link "filc_allocate" arena_start = Some (bump arena_start 64).
Proof. split; [vm_compute; easy|]. split; [right; now left|reflexivity]. Qed.
End Entry.

(** ## A published global

    Once the runtime publishes a global, a caller can read its address
    straight from the cache. In this example both cache words point to
    address 64. The object occupies bytes 64 through 79, clear of the
    stack and the thread record that the runtime may use. *)
Module PublishedData.
Local Open Scope bool_scope.
Definition key := TAtom "g".
Definition program := [IData key LLocal 16 [Zero 16]; IFunc ArenaEntry.f].
Definition obj := mkRegion (global_id 64) 80 GlobalData Live.
Definition memory := mkMem (fun _ => 0) [obj] (fun _ => CNone) (fun _ => None).
Definition state := set_bytes (fun x => if (x =? 16) || (x =? 24) then 64 else bytes ArenaEntry.s x) ArenaEntry.s.
Definition caller := mkFunctionCall (call_label ArenaEntry.c) ArenaEntry.f [] memory state.
Definition table n := if name_eqb n key then Some (Cache 16 64,false) else None.
Definition model := {| valid_call := fun name _ => name = poll_helper; borrows := fun _ _ _ => True;
  represents_memory := fun v m => accessible S32 32 v = true /\
    m_regions m = [obj] /\ m_aux m = m_aux memory /\ arrays_of v (global_id 64) = 0 /\
    forall x, 64 <= x < 80 -> bytes v x = m_bytes m x;
  lock_state := fun _ _ => released;
  getter_pair := fun _ => (64,64); data_cache := table; origin_table := sample_origins "f" 121;
  singleton := 2064; function_lower := fun _ => None; outside_function := fun _ => False; issued := fun _ _ => False;
  fast_object := fun _ => None; imported := fun _ => false;
  imported_data_names := []; registered_frame := empty_frame; local_space := (0,0) |}.
Definition runtime := mkLinkage (fun name =>
  if String.eqb name ".LpizlonatedGP_g" then Some 16 else
  if String.eqb name "pizlonatedDO_g" then Some 48 else sample_symbol (origin_table model) name)
  (fun name v => if String.eqb name poll_helper then Some v else None) (fun _ _ => None).
End PublishedData.

Section PublishedProof.
Import PublishedData.
Local Open Scope bool_scope.

Lemma published_entry n g flag : data_cache model n = Some (g,flag) -> n = key /\ g = Cache 16 64 /\ flag = false.
Proof.
  unfold model, data_cache, table. destruct (name_eqb n key) eqn:E; [|discriminate].
  intro Eq. injection Eq as A B. apply term_eqb_eq in E. auto.
Qed.

Example published_hit : data_tables model program caller /\ data_links model runtime /\
    cache_state model (plain (fun _ => True)) memory (fun _ => false) state /\
    published state (Cache 16 64) /\ heap_on (plain (fun _ => True)) memory (fun _ => false) (fun _ => 0) state.
Proof.
  split.
  - split.
    + intros n lk a items link flags [Eq|[Bad|[]]] Flags; [|discriminate].
      inversion Eq. subst. injection Flags as X Y. subst. exists (Cache 16 64). split; reflexivity.
    + intros n g flag Found x. destruct (published_entry _ _ _ Found) as (-> & -> & ->).
      change (16 <= x < 16 + 16 -> ~ (98304 <= x < 131400 + 8 + 8*0 \/ 128 <= x < 128 + 24 \/ 128+128 <= x < 128+640) /\
        ~ (98304 <= x < 131400 + 8 \/ 128 <= x < 128 + 24 \/ 128+128 <= x < 128+640)). lia.
  - split.
    + intros n g flag Found. destruct (published_entry _ _ _ Found) as (-> & -> & ->). vm_compute. easy.
    + split.
      * intros n g flag Found. destruct (published_entry _ _ _ Found) as (-> & -> & ->).
        split; [reflexivity|]. split; [reflexivity|]. intros _ _. repeat split. exists obj. easy.
      * split; [repeat split|]. constructor.
        2: { intros b r d other _ _ F G Ne. cbn [memory m_regions object_region obj r_id] in F,G.
             destruct (oid_eqb (global_id 64) b) eqn:B, (oid_eqb (global_id 64) d) eqn:D; try discriminate. apply oid_eqb_eq in B,D. congruence. }
        8: { intros b a q _ (r & _ & _ & NZ & _). exfalso. apply NZ. reflexivity. }
        8: { intros k i Bad. contradiction. }
        8: { intros k i h j Bad. contradiction. }
        8: { intros x (k & i & Bad & _). contradiction. }
        all: intros b r _ Found; cbn [memory m_regions object_region obj r_id] in Found;
          destruct (oid_eqb (global_id 64) b) eqn:B; [|discriminate]; apply oid_eqb_eq in B; subst b; injection Found as E; subst r.
        -- constructor; vm_compute; easy.
        -- intros x Range. change (64 <= x < 80) in Range. split; [|change (0 <= 0 < 256); lia].
           change ((if (x =? 16) || (x =? 24) then 64 else if x =? 130 then 2 else if x =? 8 then 64 else
             if x <? 128 then arena_byte x else sample_byte x) = 0).
           destruct (Z.ltb_spec x 128); [|lia].
           unfold arena_byte. repeat match goal with |- context [x =? ?z] => destruct (Z.eqb_spec x z); [lia|] end. reflexivity.
        -- reflexivity.
        -- split; reflexivity.
        -- intros x [Bad _]. contradiction.
        -- intros; split; reflexivity.
        -- reflexivity.
Qed.

(** A returning poll leaves the two published words intact. This
    runtime serves the warm getter only. It cannot initialize data. *)
Example warm_runtime : honest model runtime.
Proof.
  constructor; try (unfold contract; intros; discriminate); try (intros; discriminate); try (intros ? ? _; reflexivity).
  - exact (proj1 (proj2 published_hit)).
  - intros n which o info [E|[E|[]]]; inversion E; subst; split; reflexivity.
  - reflexivity.
  - intros v m [Map _]. exists 32. split; [reflexivity|]. split; [vm_compute; easy|exact Map].
  - intros K v t _ Call. injection Call as E. subst t. split.
    + split; [constructor; unfold kept_regs; auto|reflexivity].
    + intros m ro arrays Hist [Auth _] Heap. split; [exact Hist|]. split; [exact Heap|]. split; [exact Auth|]. split; auto.
  - intros name Report v t Eq. change (name = poll_helper) in Eq. subst name.
    repeat destruct Report as [Bad|Report]; try discriminate. contradiction.
  - intros name Partial v t Eq. change (name = poll_helper) in Eq. subst name.
    repeat destruct Partial as [Bad|Partial]; try discriminate. contradiction.
  - intros c name v t Eq _ Call. apply checked_valid in Eq. change (name = poll_helper) in Eq. subst name.
    injection Call as E. subst t. split; [auto|]. split; [auto|]. split; [auto|].
    split; [auto|]. split; [intros x Meta; auto|]. split; [unfold frame_storage; repeat split|].
    split; [reflexivity|].
    intros n g flag Entry x Range. split; reflexivity.
  - intros c name v t _ _ _ _ x Bad. contradiction.
  - intros name v Eq. apply checked_valid in Eq. change (name = poll_helper) in Eq. subst name. discriminate.
Qed.
End PublishedProof.
