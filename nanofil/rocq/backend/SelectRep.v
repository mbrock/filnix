(** The compiler assigns each temporary to a register or stack slot.
    We check that the processor can find each value there when the
    next instruction needs it. A call must also preserve the words
    that let the caller recover its stack frame. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Asm Amd64Procedure Amd64AllocatedHome Amd64StaticUsesLines Amd64NativeHeap
  Amd64AuditWorld Amd64AuditInterface Amd64Aux SelectHeap SelectFootprint SelectFunctionRoot.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Located LocatedAllocation Gimso.
Import ListNotations.
Local Open Scope Z_scope.

(** ## Entry and exit

    We use the fast entry and the compiler's assignment of incoming
    words to registers and stack slots. A pointer takes two words.
    The second names the object through its [[lower]] bound. *)

Definition stack s := get_reg S64 RSP s.
Definition tls s := get_reg S64 RDI s.
Definition limit s := read_at S64 (bytes s) (tls s).
Definition arrays_of s i := aux_address (bytes s) (addr i).

(** A cold getter needs three words below the stack limit. The call
    saves its return address, the getter saves RBX, and the initializer
    call saves another return address. A direct call can also reserve
    space for arguments before the callee checks its stack. We use the
    same reserve as [stack_slack] in filc_runtime.c. *)
Definition stack_slack : Z := 32768.

(** The thread holds two adjacent arrays of 32 words. The second
    array holds the [[lower]] for each pointer in the first. *)
Definition cc_at thread x := thread + 128 <= x < thread + 640.
Definition cc s := cc_at (tls s).

Definition inline_space c := let s := call_machine c in
  tls s + 640 <= size_modulus S64 /\ forall x, cc s x -> mapped s x = true /\
    ~ (limit s - stack_slack <= x < stack s + 8).

Definition reserved s x := limit s - stack_slack <= x < stack s + 8 \/ tls s <= x < tls s + 24 \/ cc s x.

(** The caller maps the stack down through the scratch space. Its
    lowest address must not wrap around to the top of memory. *)
Definition backing low w :=
  0 <= low /\ (thread w + 24 <= limit (initial w) - stack_slack \/ sp w + 8 <= thread w) /\
  forall x, (low <= x < sp w + 8 \/ thread w <= x < thread w + 24) ->
    mapped (initial w) x = true.

(** A spill must preserve even the singleton that the collector
    substitutes for a freed object. We include unchanged memory as
    the special case in which the callee writes nothing. *)
Definition private_change s v t := forall a,
  ~ (limit s - stack_slack <= a < stack s \/ tls s + 16 <= a < tls s + 24 \/ cc s a) ->
  bytes t a = bytes v a /\ mapped t a = mapped v a.

Definition private_heap s K m ro arrays v := forall t, mapped t = mapped v ->
  private_change s v t -> heap_on K m ro arrays t.

(** A previous activation can leave a dead stack region in the IR
    table. We check the stack bounds and incoming registers here.
    Only retained objects need headers and space away from the stack. *)
Record placed_call T a w : Prop := {
  call_extent : 8 <= stack_depth a <= sp w;
  call_aligned : sp w mod 16 = 8;
  call_top : sp w + 8 <= size_modulus S64;
  call_thread_top : thread w + 24 <= size_modulus S64;
  call_apart : thread w + 24 <= sp w - stack_depth a \/ sp w + 8 <= thread w;
  call_roots : forall r, In r (root_registers a) ->
    selection_root T (objects w) (read_only w) (root_word w r) (authority w r)
}.
Arguments call_extent {T} a w _.
Arguments call_aligned {T} a w _.
Arguments call_top {T} a w _.
Arguments call_thread_top {T} a w _.
Arguments call_apart {T} a w _.
Arguments call_roots {T} a w _ r _.

(** The caller chooses one footprint. The runtime checks its roots
    and published caches against that same choice through [accept]. *)
Definition caller_for T (accept : tracked -> (oid -> bool) -> Prop) bounds w := placed_call T bounds w /\
  (exists K, private_heap (initial w) K (objects w) (read_only w) (arrays_of (initial w)) (initial w) /\
    (forall x, reserved (initial w) x -> forall b obj, K b -> object_region b (m_regions (objects w)) = Some obj ->
      (x < addr b - 16 \/ Z.max (addr b) (r_end obj) <= x) /\ ~ in_array (arrays_of (initial w)) b obj x) /\
    accept K (read_only w)) /\
  limit (initial w) < sp w - stack_depth bounds + 16 /\
  backing (limit (initial w) - stack_slack) w.

Definition caller := caller_for (fun _ => None) (fun _ _ => True).

Definition incoming w loc :=
  match loc with
  | LocReg short => option_map (root_word w) (sized_register S64 (reg (reg64 short)))
  | LocStack i => Some (read_at S64 (bytes (initial w)) (sp w + 8 + 8*i))
  | LocXmm _ => None
  end.

Definition incoming_cap T w loc c :=
  match loc with
  | LocReg short => match sized_register S64 (reg (reg64 short)) with
                    | Some r => c = authority w r
                    | None => False
                    end
  | LocStack i => selection_root T (objects w) (read_only w)
      (read_at S64 (bytes (initial w)) (sp w + 8 + 8*i)) c
  | LocXmm _ => False
  end.

(** The fast calling convention passes a floating argument in an XMM
    register or a stack word. The private entry shim can copy either
    of the first two stack words into RSI or RAX. We describe those
    bits even for unused arguments. The entry check still rejects a
    live floating-point home supplied by either integer register. *)
Definition incoming_float w z loc := option_map (wrap z) (match loc with
  | LocXmm x => option_map (xmm_bits (initial w)) (Amd64Xmm.xmm_register x)
  | LocStack _ | LocReg _ => incoming w loc end).

Fixpoint arguments T w (ps : list (class * name)) (xs : list word) (ls : list location) : Prop :=
  match ps, xs, ls with
  | [], [], [] => True
  | (P,_)::rest, WPtr p::ys, addr::lower::tail =>
      incoming w addr = Some (ptr_addr p) /\ incoming_cap T w lower (ptr_cap p) /\
      arguments T w rest ys tail
  | (L,_)::rest, WInt x::ys, loc::tail => incoming w loc = Some x /\ arguments T w rest ys tail
  | (W,_)::rest, WInt x::ys, loc::tail =>
      option_map (wrap S32) (incoming w loc) = Some x /\ arguments T w rest ys tail
  | (Single,_)::rest, WInt x::ys, loc::tail =>
      incoming_float w S32 loc = Some x /\ arguments T w rest ys tail
  | (Double,_)::rest, WInt x::ys, loc::tail =>
      incoming_float w S64 loc = Some x /\ arguments T w rest ys tail
  | _,_,_ => False
  end.

Definition inputs f := fst (fst (typed_locations (Abi.fast_params (fn_params f)) Registers)).

(** The IR binds a name to each argument. We bind the same names to
    their locations, so that even a repeated name selects the same
    argument on both sides. *)
Inductive argument := Integer (k : class) (loc : location) | Pointer (addr lower : location).
Fixpoint sources (ps : list (class * name)) ls (acc : list (name * argument)) :=
  match ps, ls with
  | (P,n)::rest, addr::lower::tail => sources rest tail (put n (Pointer addr lower) acc)
  | (k,n)::rest, loc::tail => sources rest tail (put n (Integer k loc) acc)
  | _,_ => acc end.

Definition describes w (root : location -> cap -> Prop) arg x := match arg,x with
  | Integer L loc, WInt v => incoming w loc = Some v
  | Integer W loc, WInt v => option_map (wrap S32) (incoming w loc) = Some v
  | Integer Single loc, WInt v => incoming_float w S32 loc = Some v
  | Integer Double loc, WInt v => incoming_float w S64 loc = Some v
  | Pointer addr lower, WPtr p => incoming w addr = Some (ptr_addr p) /\ root lower (ptr_cap p)
  | _,_ => False end.

Definition paired w root src e := forall n, match lookup n src,lookup n e with
  | None,None => True | Some arg,Some x => describes w root arg x | _,_ => False end.

Lemma paired_one w root n arg x : describes w root arg x -> paired w root [(n,arg)] [(n,x)].
Proof. intros H y. cbn [lookup]. now destruct (name_eqb y n). Qed.

Definition args_of f := sources (fn_params f) (inputs f) [].
Definition bindings f xs := fold_left (fun e px => put (snd (fst px)) (snd px) e)
  (combine (fn_params f) xs) ([] : env).

(** The caller lends the callee the stack words of this signature.
    Those words lie above the return address, outside the callee's
    frame. Variadic calls need the snapshot packet as an extra root. *)
Definition stack_inputs f w := forall i, In (LocStack i) (inputs f) ->
  let a := sp w + 8 + 8*i in
  0 <= i /\ a + 8 <= size_modulus S64 /\
  forall x, a <= x < a + 8 -> mapped (initial w) x = true /\
    ~ reserved (initial w) x /\ forall K ro arrays, heap_on K (objects w) ro arrays (initial w) ->
      forall b obj, K b -> object_region b (m_regions (objects w)) = Some obj ->
        ~ in_array (arrays_of (initial w)) b obj x.

Definition entry_for T (convention : call_bounds -> world -> Prop) md label f xs m s := In (IFunc f) md /\
  exists spec w, function_interface (Abi.module_symbols md) f = Some spec /\
    label = symbol spec /\ m = objects w /\ s = initial w /\ convention (bounds spec) w /\
    variadic_func f = false /\ stack_inputs f w /\ arguments T w (fn_params f) xs (inputs f).

(** The callee may read its return address but must not overwrite it.
    The stack limit at entry and three scratch words bound the space
    below it. To read arguments above it, the callee needs a separate
    bound on the argument area. A barrier can replace an array pointer
    that the callee received at entry. *)
Definition owned (s : machine) (m : mem) (p n : Z) (r : rights) :=
  (limit s - stack_slack <= p /\ p + n <= stack s + 8 /\ (r = Write -> p + n <= stack s)) \/
  (tls s <= p /\ p + n <= tls s + 24 /\ (r = Write -> p = tls s + 16 /\ n = 8)) \/
  exists b obj, object_region b (m_regions m) = Some obj /\
    ((r = Read /\ addr b - 16 <= p /\ p + n <= addr b) \/
     (arrays_of s b <> 0 /\ arrays_of s b <= p /\ p+n <= arrays_of s b + (r_end obj-addr b))).

(** When a memory check fails, the machine must report the same reason
    as the IR. The reporter receives the address in RDI and the [[lower]]
    in RSI. The machine stops without showing us the descriptor, so we
    ask which width, permissions and alignment could explain the failure. *)
Definition exit_registers K ro m (why : procedure_exit) (v : machine) (o : outcome) :=
  match why, o with
  | Returned _, Ret (WInt x) => get_reg S64 RAX v = 0 /\ get_reg S64 RDX v = x
  | Returned _, Ret (WPtr p) => get_reg S64 RAX v = 0 /\ get_reg S64 RDX v = ptr_addr p /\
      lower_on K m ro v (get_reg S64 RCX v) (ptr_cap p)
  | Returned _, RetVoid => get_reg S64 RAX v = 0
  | AccessFailure, Semantics.Trap reason =>
      exists c n r al, lower_on K m ro v (get_reg S64 RSI v) c /\
        Amd64Checks.supported_check n al /\
        access_res m (get_reg S64 RDI v) c n r al = Some (RTrap reason)
  | _, _ => False
  end.

Definition result (why : procedure_exit) (v : machine) (o : outcome) (m : mem) :=
  exists K ro arrays, heap_on K m ro arrays v /\ exit_registers K ro m why v o.

(** ## Whole-file calls

    The caller sets the stack limit and supplies the thread record.
    The function signature tells us how many arguments the callee can
    read from the stack. A write barrier can replace an [[aux]] array
    during the call, so we look up its address in the object header. *)
Module FileCall.

(** The callee subtracts its frame size from RSP before it checks
    the stack limit. The call and the saved frame pointer have already
    taken sixteen bytes. The interface counts the frame plus 24 bytes,
    so even a call at the limit cannot wrap that subtraction. *)
Definition ready_for T accept md c := entry_for T (caller_for T accept) md (call_label c) (call_function c) (call_arguments c)
  (call_memory c) (call_machine c) /\
  Forall2 (fun p x => word_at_class (fst p) x = Some x)
    (fn_params (call_function c)) (call_arguments c) /\
  forall f spec, In (IFunc f) md -> function_interface (Abi.module_symbols md) f = Some spec ->
    stack_depth (bounds spec) <= limit (call_machine c).

Definition ready md c := exists T, ready_for T (fun _ _ => True) md c.

(** The public entry can read its arguments before it checks for
    overflow. It needs the full frame only if that check succeeds.
    The subtraction itself must not wrap, even on the failing path. *)
Record entry_check T a w : Prop := {
  entry_extent : stack_depth a <= sp w + 16;
  entry_aligned : sp w mod 16 = 8;
  entry_top : sp w + 8 <= size_modulus S64;
  entry_thread_top : thread w + 24 <= size_modulus S64;
  (** The packet accounts for every pointer argument. The stack test
      establishes only the placement of the frame. *)
  entry_placed : limit (initial w) < sp w - stack_depth a + 16 ->
    placed_call T (CallBounds (stack_depth a) []) w
}.
Arguments entry_extent {T a w} _.
Arguments entry_aligned {T a w} _.
Arguments entry_top {T a w} _.
Arguments entry_thread_top {T a w} _.
Arguments entry_placed {T a w} _ _.

(** The caller separates the packet from the arrays in the heap it
    actually lends. A different choice of retained objects need not
    describe this call. *)
Definition stack_inputs_for f w (K : oid -> Prop) := forall i, In (LocStack i) (inputs f) ->
  let a := sp w + 8 + 8*i in
  0 <= i /\ a + 8 <= size_modulus S64 /\
  forall x, a <= x < a + 8 -> mapped (initial w) x = true /\
    ~ reserved (initial w) x /\ forall b obj, K b -> object_region b (m_regions (objects w)) = Some obj ->
      ~ in_array (arrays_of (initial w)) b obj x.

Definition admission T (accept : tracked -> (oid -> bool) -> Prop) f bounds w :=
  entry_check T bounds w /\
  (exists K, private_heap (initial w) K (objects w) (read_only w) (arrays_of (initial w)) (initial w) /\
    (forall x, reserved (initial w) x -> forall b obj, K b -> object_region b (m_regions (objects w)) = Some obj ->
      (x < addr b - 16 \/ Z.max (addr b) (r_end obj) <= x) /\ ~ in_array (arrays_of (initial w)) b obj x) /\
    stack_inputs_for f w K /\ accept K (read_only w)) /\
  limit (initial w) - stack_slack + 8 <= sp w /\ backing (limit (initial w) - stack_slack) w.

Definition admitted_for T accept md c := let f := call_function c in
  (In (IFunc f) md /\ exists spec w, function_interface (Abi.module_symbols md) f = Some spec /\
    call_label c = symbol spec /\ call_memory c = objects w /\ call_machine c = initial w /\
    admission T accept f (bounds spec) w /\ variadic_func f = false) /\
  Forall2 (fun p x => word_at_class (fst p) x = Some x) (fn_params f) (call_arguments c) /\
  forall g spec, In (IFunc g) md -> function_interface (Abi.module_symbols md) g = Some spec ->
    stack_depth (bounds spec) <= limit (call_machine c).

Definition admitted md c := exists T, admitted_for T (fun _ _ => True) md c.

(** A check can still read an object's header after free if the header
    survives. If the collector redirects the [[lower]], the check reads
    the runtime's free singleton instead. [singleton_read] covers that case.
    The thread uses its own scratch buffer to pass arguments and results.
    Callers never trust its contents across a call. Each pointer carries
    its [[lower]] in the paired cell. *)
Definition owned c m v p n (r : rights) :=
  let s := call_machine c in
  (limit s - stack_slack <= p /\ p + n <= stack s + 8 /\ (r = Write -> p + n <= stack s)) \/
  (tls s <= p /\ p + n <= tls s + 24 /\ (r = Write -> p = tls s + 16 /\ n = 8)) \/
  (r = Read /\ exists i, In (LocStack i) (inputs (call_function c)) /\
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

Definition table := name -> option Z.
Definition exit_contract := function_call -> procedure_exit -> machine -> Semantics.outcome -> mem -> Prop.

(** The IR represents both integers and floating-point values as bit
    patterns. Only the function's signature tells the caller whether
    to read RDX or XMM0. The two register banks advance independently,
    so a long uses RDX even when it follows a floating-point value. *)
Definition numeric_word k v g lane x :=
  match k with
  | L => get_reg S64 g v = x
  | Single => wrap S32 (xmm_bits v lane) = x
  | Double => wrap S64 (xmm_bits v lane) = x
  | _ => False
  end.

Definition pointer_lane K ro m v p k x :=
  get_reg S64 RAX v = 0 /\ get_reg S64 RDX v = ptr_addr p /\
  lower_on K m ro v (get_reg S64 RCX v) (ptr_cap p) /\
  match k with
  | Single => wrap S32 (xmm_bits v XMM0) = x
  | Double => wrap S64 (xmm_bits v XMM0) = x
  | _ => False end.

Definition returned_pointer o := match o with
  | Ret (WPtr p) | Rets [WPtr p;WInt _] | Rets [WInt _;WPtr p] => Some p
  | _ => None end.

(** The first 32 words use the thread's inline buffers. Further words
    use the two outline buffers, starting at offset zero in each.
    The caller supplies the thread address before the call. *)
Definition packet v thread off (shadow : bool) :=
  if off <? 256 then thread + (if shadow then thread_cc_inline_aux_buffer else thread_cc_inline_buffer) + off
  else read_at S64 (bytes v) (thread + (if shadow then thread_cc_outline_aux_buffer else thread_cc_outline_buffer)) + off - 256.

Definition packet_word K m ro v thread i x :=
  let slot := packet v thread (8 * Z.of_nat i) in
  let raw := read_at S64 (bytes v) (slot false) in let lower := read_at S64 (bytes v) (slot true) in
  match x with
  | WInt z => raw = z /\ lower = 0
  | WPtr p => raw = ptr_addr p /\ lower_on K m ro v lower (ptr_cap p)
  | _ => False
  end.

(** The byte count cannot exceed the address limit for an IR object.
    An empty result imposes no condition on either buffer. This exit
    describes the contents. A caller that reads the packet must also
    require both slots of each word to be mapped. The collector does
    not scan these buffers, so the caller must record the returned
    words before its next poll or runtime call. *)
Definition data_result K ro m thread v xs :=
  let count := 8 * Z.of_nat (List.length xs) in
  get_reg S64 RAX v = 0 /\ get_reg S64 RDX v = count /\ count <= 2^48 /\
  forall i x, nth_error xs i = Some x -> packet_word K m ro v thread i x.

(** A data return tests alignment before the lower bound. The failed
    check reporter receives the original address and its [[lower]]. *)
Definition data_failure v o m := exists K ro arrays cap reason,
  heap_on K m ro arrays v /\ lower_on K m ro v (get_reg S64 RSI v) cap /\
  returned_data m (WPtr (mkPtr (get_reg S64 RDI v) cap)) = Some (inr reason) /\
  o = Semantics.Trap reason.

Definition accepts_failure (result : exit_contract) := forall c v o m,
  SelectRep.result AccessFailure v o m \/ data_failure v o m -> result c AccessFailure v o m.

Definition registers K ro m signature target v o :=
  match signature with
  | RData => False
  | RClass Single | RClass Double =>
      match o with
      | Ret (WInt x) => get_reg S64 RAX v = 0 /\
          wrap (match signature with RClass Single => S32 | _ => S64 end) (xmm_bits v XMM0) = x
      | _ => False end
  | RTuple [k;h] =>
      match o with
      | Rets [WInt x; WInt y] => get_reg S64 RAX v = 0 /\
          numeric_word k v RDX XMM0 x /\
          match k with L => numeric_word h v RCX XMM0 y | _ => numeric_word h v RDX XMM1 y end
      | Rets [WPtr p; WInt y] => k = P /\ pointer_lane K ro m v p h y
      | Rets [WInt x; WPtr p] => h = P /\ pointer_lane K ro m v p k x
      | _ => False end
  | _ => exit_registers K ro m (Returned target) v o
  end.

Definition returned_words K ro m c target v o :=
  match fn_ret (call_function c) with
  | RData => match o with
    | RetData xs => data_result K ro m (tls (call_machine c)) v xs
    | _ => False end
  | sig => registers K ro m sig target v o end.

(** A normal return restores the caller's registers and frame link.
    When the callee returns a function pointer, RCX must name the
    function that the IR returned. Another valid header will not do.
    An access reporter never returns. The IR has no stack overflow
    outcome, so the machine may stop at the entry check. *)
Definition result (T : table) c why v o m :=
  let s := call_machine c in
  match why with
  | StackOverflow => True
  | AccessFailure => result why v o m \/ data_failure v o m
  | Returned target => (exists K ro arrays, heap_on K m ro arrays v /\
      returned_words K ro m c target v o) /\
      target = read_at S64 (bytes s) (stack s) /\ stack v = wrap S64 (stack s + 8) /\
      get_reg S64 RBP v = get_reg S64 RBP s /\
      (forall r, In r callee_saved_hregs -> get_reg S64 (home_register r) v = get_reg S64 (home_register r) s) /\
      read_at S64 (bytes v) (tls s + 16) = read_at S64 (bytes s) (tls s + 16) /\
      match returned_pointer o with
      | Some p => match ptr_cap p with
        | Fn n => T n = Some (get_reg S64 RCX v)
        | OpaqueFn b => get_reg S64 RCX v = b
        | Special _ i => get_reg S64 RCX v = addr i
        | _ => True end
      | _ => True end
  end.

End FileCall.

Lemma register_words K ro m c target v o :
  FileCall.registers K ro m (fn_ret (call_function c)) target v o -> FileCall.returned_words K ro m c target v o.
Proof. unfold FileCall.returned_words. destruct (fn_ret (call_function c)); easy. Qed.

Lemma ready_admitted T accept md c : FileCall.ready_for T accept md c -> FileCall.admitted_for T accept md c.
Proof.
  intros [(Member & spec & w & Spec & Label & Mem & State &
    (Place & (K & Heap & Space & Accept) & Room & Back) & Var & Inputs & Args) Typed].
  split; [|exact Typed]. split; [exact Member|]. exists spec,w.
  refine (conj Spec (conj Label (conj Mem (conj State (conj _ Var))))).
  pose proof (call_extent _ _ Place) as Size.
  split.
  - constructor; [lia|exact (call_aligned _ _ Place)|exact (call_top _ _ Place)|
      exact (call_thread_top _ _ Place)|].
    intro Fits. destruct Place. constructor; try assumption. intros r Bad. contradiction.
  - split; [|split; [unfold stack_slack; lia|exact Back]].
    exists K. split; [exact Heap|]. split; [exact Space|]. split; [|exact Accept].
    intros i At. destruct (Inputs i At) as (Pos & High & Read).
    split; [exact Pos|]. split; [exact High|]. intros x Range.
    destruct (Read x Range) as (Map & Apart & Clear). split; [exact Map|]. split; [exact Apart|].
    apply (Clear K (read_only w) (arrays_of (initial w))). apply Heap; [reflexivity|intros; now split].
Qed.

(** The stack reserve covers the helper's return address even after
    the thunk and the variadic adapter have saved their arguments. *)
Lemma return_slot T accept md c m v : FileCall.admitted_for T accept md c ->
  limit (call_machine c) - 1072 <= stack v <= stack (call_machine c) ->
  FileCall.owned c m v (wrap S64 (stack v - 8)) 8 Write.
Proof.
  intros [(_ & spec & w & _ & _ & _ & Init & (_ & _ & _ & Low & _) & _) _] Range.
  rewrite <- Init in Low. left. unfold stack_slack in *.
  pose proof (get_reg_range S64 RSP v) as Bound. fold (stack v) in Bound.
  rewrite wrap_small by lia. lia.
Qed.

(** The entry conditions separate the borrowed word from every
    writable area. The read remains valid after a register move. *)
Lemma borrowed_word md c i : FileCall.ready md c -> In (LocStack i) (inputs (call_function c)) ->
  let s := call_machine c in let a := stack s + 8 + 8*i in
  (forall v, FileCall.owned c (call_memory c) v a 8 Read) /\ ~ FileCall.owned c (call_memory c) s a 8 Write.
Proof.
  intros [T [(_ & spec & w & _ & _ & Mem & Initial & _ & _ & Inputs & _) _]] Here s a.
  split.
  - intro v. right. right. left. split; [reflexivity|]. exists i. split; [exact Here|].
    unfold a, s. lia.
  - destruct (Inputs i Here) as (Index & _ & Word).
    assert (At : a = sp w + 8 + 8*i) by (unfold a, s; now rewrite Initial).
    destruct (Word a ltac:(lia)) as (_ & Apart & Clear).
    unfold FileCall.owned. rewrite Mem, Initial. unfold s in *. rewrite Initial in *.
    unfold reserved in Apart. unfold sp in At. unfold stack in *.
    intros [(_ & Hi & _)|[(Lo & Hi & _)|[[Bad _]|[[Bad _]|[(b & obj & Found & (K & ro & arrays & Heap & Kept) & Live & Lo & Hi)|[[Bad _]|(_ & j & Range & Cell)]]]]]].
    + lia.
    + apply Apart. right. lia.
    + discriminate.
    + discriminate.
    + apply (Clear _ _ _ Heap b obj Kept Found). split; [exact Live|lia].
    + discriminate.
    + apply Apart. right. right. unfold cc,cc_at,thread_cc_inline_buffer,thread_cc_inline_aux_buffer in *. lia.
Qed.

(** ## The body invariant

    When two temporaries share a stack slot, a write must replace the
    bits that the next instruction will read. The compiler stores a
    full word for both Single and Double results. It clears the high
    half of a Single result before storing it. *)

Definition encodes (c : cell) x :=
  match c with
  | CWord (WInt i) => x = i
  | CNarrow i => wrap S32 x = i
  | CCap _ => True
  | _ => False
  end.

(** When a function starts, it saves the base address of each pointer
    argument. If the program frees the object, the collector can
    replace that address with a marker for freed objects. *)
Definition entry_encoding (T : FileCall.table) c x := match c with
  | CCap cap => match cap with CNone => x = 0 | Obj b | Ro b | Special _ b => x = addr b
    | Fn n => T n = Some x | OpaqueFn b => x = b | _ => False end
  | _ => encodes c x end.

Example wide_spill : encodes (CNarrow 1) 4294967297.
Proof. reflexivity. Qed.

Example narrow_not_long pm st n i : st (pm_home pm n) = CNarrow i ->
  read_temp pm st n L = None.
Proof. intro H. unfold read_temp. now rewrite H. Qed.

(** The last writer determines which bits a home represents. A dead
    alias of a different class cannot change that choice. *)
Definition integer_cell k i := match k with W => CNarrow i | _ => CWord (WInt i) end.
Definition integer_bits k x := match k with W => wrap S32 x | _ => x end.

Lemma integer_operand ge e n (half : bool) x :
  let k := if half then W else L in
  lookup n e = Some (WInt (integer_bits k x)) ->
  value_x ge e k (Tmp n) = Some (WInt (wrap (if half then S32 else S64) x)).
Proof.
  intros k Input. unfold value_x. rewrite Input. unfold k. destruct half; [|reflexivity].
  exact (f_equal (fun z => Some (WInt z)) (wrap_wrap S32 x)).
Qed.

Lemma integer_read pm st n k v x : (k = W \/ k = L) ->
  read_temp pm st n k = Some v -> encodes (st (pm_home pm n)) x ->
  v = WInt (integer_bits k x).
Proof.
  intros [->| ->]; unfold read_temp; destruct (st _) as [[i| |]|i|];
    try discriminate; cbn [encodes integer_bits]; intros [= <-] E; try contradiction; now rewrite E.
Qed.

Lemma integer_write k x : wrap (match k with W => S32 | _ => S64 end) x = x ->
  encodes (integer_cell k x) (wrap S64 x).
Proof.
  destruct k; cbn [encodes integer_cell]; try trivial.
  now rewrite wrap_narrower by (cbn; lia).
Qed.

Definition at_slot s off := stack s - 8 - off.
Definition contents s v off := read_at S64 (bytes v) (at_slot s off).
Definition depth rc := cx_size (rc_cx rc).

Definition entry_bits T pm s (st : store) v := forall n d, In (n,P) (pm_temps pm) ->
  pm_lower pm n = HSlot d -> entry_encoding T (st (HSlot d)) (contents s v d).

Definition homes pm rc s (st : store) v :=
  forall n k h, In (n,k) (pm_temps pm) -> occupies pm n k h ->
    match h with
    | HGhost _ _ => True
    | HReg r => (k = P \/ k = W \/ k = L) /\ encodes (st h) (get_reg S64 (home_register r) v)
    | HSlot d => (k = P \/ k = W \/ k = L \/ k = Single \/ k = Double) /\ 8 <= d <= depth rc /\ d mod 8 = 0 /\
        encodes (st h) (contents s v d)
    end.

(** The prologue saves the thread pointer in its own slot. The body
    can then use RDI as scratch. A linked frame saves its predecessor
    before publishing the new link in the thread record. A buffered
    entry moves the destination to RAX before the prologue saves it.
    Register returns allocate no slot for that address. *)
Definition saved rc s a x :=
  (a = stack s /\ x = read_at S64 (bytes s) (stack s)) \/
  (a = stack s - 8 /\ x = get_reg S64 RBP s) \/
  (exists d, slot (rc_cx rc) KThread = Some d /\ a = at_slot s d /\ x = tls s) \/
  (exists r d, In (r,d) (rc_saves rc) /\ a = at_slot s d /\ x = get_reg S64 (home_register r) s) \/
  (exists d, slot (rc_cx rc) KRetbuf = Some d /\ 8 <= d <= depth rc /\
    a = at_slot s d /\ x = get_reg S64 RAX s) \/
  (let link := at_slot s (cx_base (rc_cx rc)) in
   let prev := read_at S64 (bytes s) (tls s + 16) in
   if rc_framed rc then (a = link /\ x = prev) \/ (a = tls s + 16 /\ x = link)
   else a = tls s + 16 /\ x = prev).

Definition frame rc s v := get_reg S64 RBP v = stack s - 8 /\
  stack v = at_slot s (depth rc) /\
  (exists d, slot (rc_cx rc) KThread = Some d) /\
  (forall r, In r Regs.callee_saved_hregs -> (forall d, ~ In (r,d) (rc_saves rc)) ->
    get_reg S64 (home_register r) v = get_reg S64 (home_register r) s) /\
  forall a x, saved rc s a x -> read_at S64 (bytes v) a = x.

(** Each function measures slot offsets from its own entry stack.
    Polls must preserve the live roots in each frame, even when the
    helper destroys scratch registers. *)
Record body pm rc s st v : Prop := {
  body_homes : homes pm rc s st v;
  body_frame : frame rc s v
}.

(** A call pushes the linker's address of the instruction that
    follows it. The suspended frame remembers the machine before
    argument setup as well as the machine that executes the call. *)
Definition push_address u addr :=
  let p := wrap S64 (stack u - 8) in
  set_reg S64 RSP p (set_bytes (write_at S64 (bytes u) p addr) u).

Definition frame_link rc s := at_slot s (cx_base (rc_cx rc)).
Definition top_link s v := read_at S64 (bytes v) (tls s + 16).

(** A callee may write a caller's local object through a pointer.
    Only the allocator's slots and the words that restore the frame
    are private. The thread's top link changes during a nested call. *)
Definition private_word rc s a :=
  (exists key off, slot (rc_cx rc) key = Some off /\ a = at_slot s off) \/
  (exists x, saved rc s a x /\ a <> tls s + 16) \/
  (rc_framed rc = true /\ a = frame_link rc s + 8).

Definition intact rc s before v := forall a, private_word rc s a ->
  forall i, 0 <= i < 8 -> bytes v (a+i) = bytes before (a+i).

(** A named variadic call reaches the body through two frames. The
    thunk saves the caller's frame pointer, RBX and R12. The adapter
    saves R13 just above the private body's stack arguments. *)
Definition thunk_registers parent before u := exists outgoing alloc pop,
  let sp := stack before - outgoing - 8 in
  0 <= outgoing /\ 0 <= alloc /\ outgoing + alloc + 64 <= 1072 /\
  (0 <= pop <= 496 /\ pop mod 16 = 0) /\ stack u + pop + 56 + alloc = sp /\
  get_reg S64 RBP u = sp - 8 /\ get_reg S64 RBX u = tls parent /\
  read_at S64 (bytes u) (sp-8) = get_reg S64 RBP before /\
  read_at S64 (bytes u) (sp-16) = get_reg S64 RBX before /\
  read_at S64 (bytes u) (sp-24) = get_reg S64 R12 before /\
  read_at S64 (bytes u) (stack u+pop) = get_reg S64 R13 before /\
  (forall r, In r [R14;R15] -> get_reg S64 r u = get_reg S64 r before).

(** A variadic call through a function pointer skips the thunk. The
    adapter keeps the frame pointer and saves three registers below
    the caller's return address before it promotes the arguments. *)
Definition promoted_registers parent before u := exists pop,
  (0 <= pop <= 496 /\ pop mod 16 = 0) /\ stack u + pop + 32 = stack before /\
  get_reg S64 RBP u = get_reg S64 RBP before /\ get_reg S64 RBX u = tls parent /\
  read_at S64 (bytes u) (stack before - 16) = get_reg S64 RBX before /\
  read_at S64 (bytes u) (stack before - 24) = get_reg S64 R12 before /\
  read_at S64 (bytes u) (stack before - 32) = get_reg S64 R13 before /\
  (forall r, In r [R14;R15] -> get_reg S64 r u = get_reg S64 r before).

(** The youngest caller comes first. Only functions with a linked
    frame contribute a node to the collector's list. We compare the
    suspended stack with the bytes at the callee's entry so that a
    return can recover the same caller that made the call. The generic
    adapter saves RBX below its return address before it uses RBX for
    the thread pointer. A variadic adapter saves two more registers
    for the promoted packet and its [[aux]] array. *)
Inductive chain md outer : list (lframe * pending) -> machine -> machine -> list Z -> Prop :=
| chain_nil v : chain md outer [] outer v []
| chain_cons lf pd cs parent before u addr v links pl rc :
    let sy := Abi.module_symbols md in let f := lf_fn lf in
    chain md outer cs parent v links ->
    Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
    body (function_placement sy f) rc parent (lf_store lf) before ->
    8 <= stack u <= stack before -> stack before <= stack parent -> tls u = tls parent ->
    limit (push_address u addr) = limit parent ->
    top_link parent (push_address u addr) = top_link parent before ->
    ((get_reg S64 RBP u = get_reg S64 RBP before /\
     (forall r, In r callee_saved_hregs ->
      get_reg S64 (home_register r) u = get_reg S64 (home_register r) before \/
      (r = HRbx /\ get_reg S64 RBX u = tls parent /\ stack u <= stack before - 16 /\
       read_at S64 (bytes u) (stack before - 16) = get_reg S64 RBX before))) \/
     thunk_registers parent before u \/ promoted_registers parent before u) ->
    intact rc parent before v ->
    (forall x, stack u <= x < stack outer + 8 -> bytes v x = bytes (push_address u addr) x) ->
    (forall a, private_word rc parent a -> stack before <= a /\ a <= stack parent) ->
    (rc_framed rc = true -> frame_link rc parent <> 0 /\ frame_link rc parent <> tls parent + 16) ->
    chain md outer ((lf,pd)::cs) (push_address u addr) v
      (if rc_framed rc then frame_link rc parent :: links else links).

Lemma chain_bytes md outer cs entry u links v : chain md outer cs entry u links ->
  bytes v = bytes u -> chain md outer cs entry v links.
Proof.
  intros Chain. induction Chain; intro Eq; [constructor|].
  eapply chain_cons; try eassumption; [auto|unfold intact; rewrite Eq; assumption|rewrite Eq; assumption].
Qed.

Definition active md s l v :=
  let sy := Abi.module_symbols md in
  let f := lf_fn (lc_frame l) in
  exists pl rc,
    Abi.lower_function sy f = Some pl /\ allocated_context sy f pl = Some rc /\
    body (function_placement sy f) rc s (lf_store (lc_frame l)) v.

(** A helper can map new heap pages. It must preserve the mapping
    of the outer stack, its borrowed arguments and the thread record.
    The caller lends the buffer because any callee may overwrite it.
    Nothing in the buffer needs to survive a call. *)
Definition lent c x :=
  let s := call_machine c in
  let words := snd (fst (typed_locations (Abi.fast_params (fn_params (call_function c))) Registers)) in
  limit s - stack_slack <= x < stack s + 8 + 8*words \/ tls s <= x < tls s + 24 \/ cc s x.

Definition backed c v := forall x, lent c x -> mapped v x = mapped (call_machine c) x.

Definition represents md s l v :=
  match lc_callers l with
  | [] => lc_callers l = [] /\ active md s l v
  | cs => exists entry links, chain md s cs entry v links /\ active md entry l v
  end.

(** ## Updating one location

    When two names share a register, a write to either changes both.
    When the compiler spills a value to the stack, it must leave the
    caller's saved registers alone. For a store into an object, the
    bounds check keeps the write away from those saved registers. *)

Definition changes (st st' : store) target := forall h, h <> target -> st' h = st h.

Lemma register_write pm rc s st v st' r x :
  body pm rc s st v -> changes st st' (HReg r) ->
  encodes (st' (HReg r)) (wrap S64 x) ->
  (In r callee_saved_hregs -> exists d, In (r,d) (rc_saves rc)) ->
  body pm rc s st' (set_reg S64 (home_register r) x v).
Proof.
  intros [Homes (BP & SP & TP & Rest & Words)] Other Value Used. constructor.
  - intros n k h Member Here. specialize (Homes _ _ _ Member Here).
    destruct h as [q|d|]; [|rewrite Other by discriminate; exact Homes|exact I].
    destruct Homes as [Class Old]. split; [exact Class|].
    assert (Dec : {q = r} + {q <> r}) by decide equality. destruct Dec as [Eq|Ne].
    + subst q. rewrite get_set_reg_same by easy. exact Value.
    + rewrite Other by congruence. rewrite get_set_reg_other; [exact Old|].
      intro E. apply home_register_injective in E. congruence.
  - unfold frame, stack in *. split; [rewrite get_set_reg_other; [exact BP|destruct r; discriminate]|].
    split; [rewrite get_set_reg_other; [exact SP|destruct r; discriminate]|].
    split; [exact TP|]. split; [|exact Words]. intros q CS NotSaved.
    rewrite get_set_reg_other; [now apply Rest|]. intro E. apply home_register_injective in E.
    subst q. destruct (Used CS) as [d Save]. exact (NotSaved d Save).
Qed.

Lemma frame_store rc s v z a x : frame rc s v ->
  (forall p y, saved rc s p y -> p + 8 <= a \/ a + Z.of_nat (size_bytes z) <= p) ->
  frame rc s (set_bytes (write_at z (bytes v) a x) v).
Proof.
  intros (BP & SP & TP & Rest & Words) Away.
  split; [exact BP|]. split; [exact SP|]. split; [exact TP|]. split; [exact Rest|].
  intros p y At. cbn [bytes set_bytes]. rewrite read_write_at_apart; [now apply Words|exact (Away p y At)].
Qed.

(** Two different aligned slots cannot overlap. A spill therefore
    leaves the entire word in every other slot unchanged. *)
Lemma spill_other s v d x e : e <> d -> e mod 8 = 0 -> d mod 8 = 0 ->
  contents s (set_bytes (write_at S64 (bytes v) (at_slot s d) x) v) e = contents s v e.
Proof.
  intros Ne Align Aligned. unfold contents. cbn [bytes set_bytes]. apply read_write_at_apart.
  cbn. unfold at_slot. pose proof (Z.div_mod d 8 ltac:(lia)). pose proof (Z.div_mod e 8 ltac:(lia)). lia.
Qed.

Lemma spill pm rc s st v st' d x :
  body pm rc s st v -> changes st st' (HSlot d) ->
  encodes (st' (HSlot d)) (wrap S64 x) -> 8 <= d <= depth rc -> d mod 8 = 0 ->
  (forall p y, saved rc s p y -> p+8 <= at_slot s d \/ at_slot s d + 8 <= p) ->
  body pm rc s st' (set_bytes (write_at S64 (bytes v) (at_slot s d) x) v).
Proof.
  intros [Homes Frame] Other Value Range Aligned Away. constructor.
  - intros n k h Member Here. specialize (Homes _ _ _ Member Here).
    destruct h as [r|e|]; [rewrite Other by discriminate; exact Homes| |exact I].
    destruct Homes as (Class & Extent & Align & Old). split; [exact Class|].
    split; [exact Extent|]. split; [exact Align|].
    destruct (Z.eq_dec e d) as [->|Ne].
    + unfold contents. cbn [bytes set_bytes]. now rewrite read_write_at_same.
    + rewrite Other by congruence. now rewrite spill_other by assumption.
  - apply frame_store; assumption.
Qed.


Lemma payload_store pm rc s m ro arrays st v lw c a z al x :
  (forall p, at_slot s (depth rc) <= p < stack s + 8 -> outside m arrays p) ->
  (forall p y, saved rc s p y -> forall i, 0 <= i < 8 -> outside m arrays (p+i)) ->
  body pm rc s st v -> native_root m ro lw c ->
  access_res m a c (Z.of_nat (size_bytes z)) Write al = Some ok ->
  body pm rc s st
    (set_bytes (write_at z (bytes v) a x) v).
Proof.
  intros Space Saved [Homes Frame] Root Pass.
  destruct (checked_range _ _ _ _ _ _ _ _ Root Pass) as (i0 & obj & Eq & Found & Lo & Hi).
  assert (Away : forall p, (forall i, 0 <= i < 8 -> outside m arrays (p+i)) ->
    p + 8 <= a \/ a + Z.of_nat (size_bytes z) <= p).
  { intros p Clear. pose proof (Clear 0 ltac:(lia) _ _ Found) as [First _].
    pose proof (Clear 7 ltac:(lia) _ _ Found) as [Last _]. lia. }
  constructor.
  - intros n k h Member Here. specialize (Homes _ _ _ Member Here).
    destruct h as [r|d|]; [split; [exact (proj1 Homes)|exact (proj2 Homes)]| |exact I].
    destruct Homes as (Class & Extent & Align & Old). split; [exact Class|].
    split; [exact Extent|]. split; [exact Align|]. unfold contents.
    cbn [bytes set_bytes]. rewrite read_write_at_apart; [exact Old|].
    apply Away. intros i R. apply Space. unfold at_slot. lia.
  - apply frame_store; [exact Frame|]. intros p y At. apply Away. exact (Saved p y At).
Qed.
