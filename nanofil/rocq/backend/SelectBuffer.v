(** A fast call that returns a large tuple borrows memory from its
    caller. The address arrives in RDI, where an ordinary call would
    pass the thread. We describe this internal call separately so that
    an outside caller cannot enter without lending the result area. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics Validate.
From Backend Require Import Plan Abi Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64AllocatedHome Amd64AuditWorld Amd64AuditInterface SelectTerms SelectRep
  SelectFootprint Amd64StaticUsesLines ResultArea ResultExit.
From Backend Require ResultRow SetjmpExit SetjmpResult SelectRuntime.
Import ListNotations.
Local Open Scope Z_scope.

(** ## The caller's loan *)

(** The stack arguments follow the return address. The result area
    begins after the aligned argument packet. The caller grants write
    access to the area, while the arguments need only be readable. *)
Definition base c := get_reg S64 RDI (call_machine c).
Definition entry c := taken (call_machine c).
Definition area c n := SetjmpResult.space (base c) n.
Definition incoming_words c := fast_params (fn_params (call_function c)).

Record loan (lend : Z -> Prop) c n : Prop := {
  placement : base c = stack (entry c) + 8 + packet n (incoming_words c);
  ceiling : base c + 8 + 8*n <= size_modulus S64;
  readable : forall x, stack (entry c) + 8 <= x < base c + 8 + 8*n ->
    mapped (entry c) x = true /\ ~ reserved (entry c) x;
  granted : forall x, area c n x -> lend x
}.

(** The caller grants the bytes below its old stack pointer. The
    emitted argument moves and call fix where the result starts. *)
Theorem from_call lend c n rc ws u v : 0 <= n ->
  buffer_bytes n + packet n ws + 8 <= stack u ->
  area_passed rc n ws u v -> enters v (call_machine c) ->
  packet n ws = packet n (incoming_words c) ->
  (forall x, stack (entry c) + 8 <= x < stack u ->
    mapped (entry c) x = true /\ ~ reserved (entry c) x) ->
  (forall x, stack u - buffer_bytes n <= x < stack u -> lend x) -> loan lend c n.
Proof.
  intros Count Room Passed Entered Packet Read Grant.
  destruct (area_place _ _ _ _ _ _ Count Room Passed Entered) as (Place & _ & Top).
  fold (base c) in Place, Top. fold (entry c) in Place.
  constructor.
  - now rewrite <- Packet.
  - pose proof (get_reg_range S64 RSP u). unfold stack in Top. lia.
  - intros x X. apply Read. lia.
  - intros x X. apply Grant. unfold area, SetjmpResult.space in X.
    unfold base in *. rewrite (entered_regs _ _ Entered RDI ltac:(discriminate)),
      (passed_area _ _ _ _ _ Passed) in X. pose proof (buffer_holds n Count). unfold stack. lia.
Qed.

Lemma below_result lend c n i : loan lend c n ->
  In (LocStack i) (fst (fst (typed_locations (incoming_words c) (Buffer n)))) ->
  0 <= i /\ stack (entry c) + 8 + 8*i + 8 <= base c.
Proof.
  intros [Place _ _ _] I. destruct (proj2 (packet_range n (incoming_words c)) i I). lia.
Qed.

(** The same retained heap must survive writes to the frame and the
    result area together. In particular a caller cannot lend a live
    object's header or its shadow array as scratch space. *)
Definition stable c n K ro := forall t, mapped t = mapped (entry c) ->
  (forall x, ~ area c n x -> bytes t x = bytes (entry c) x) ->
  private_heap (entry c) K (call_memory c) ro (arrays_of (entry c)) t.

(** A pointer argument keeps its object in the retained heap. For
    a function pointer the linker supplies a header instead. Neither
    the callee's scratch space nor its result may overwrite it. *)
Definition root (T : FileCall.table) c n K x := match x with
  | WPtr p => match ptr_cap p with
    | Fn f => exists b, T f = Some b /\ function_header (entry c) b /\
        forall y, b-16 <= y < b -> ~ reserved (entry c) y /\ ~ area c n y
    | cap => SelectRuntime.consumed K (call_memory c) cap end
  | _ => True end.

Definition admit T lend md c n K ro :=
  let f := call_function c in let sy := module_symbols md in
  valid md = Some true /\ In (IFunc f) md /\ variadic_func f = false /\
  loan lend c n /\ stable c n K ro /\ Forall (root T c n K) (call_arguments c) /\
  Forall2 (fun p x => word_at_class (fst p) x = Some x) (fn_params f) (call_arguments c) /\
  exists pl rc auth, lower_function sy f = Some pl /\ allocated_context sy f pl = Some rc /\
    pl_return pl = Buffer n /\
    let spec := from_plan pl (rc_cx rc) in
    let w := World (entry c) (call_memory c) ro auth in
    call_label c = symbol spec /\ placed_call T (bounds spec) w /\
    limit (entry c) < stack (entry c) - stack_depth (bounds spec) + 16 /\
    backing (limit (entry c) - stack_slack) w /\
    arguments T w (fn_params f) (call_arguments c)
      (fst (fst (typed_locations (incoming_words c) (Buffer n)))).

Theorem shape T lend md c n K ro : admit T lend md c n K ro ->
  exists ks, fn_ret (call_function c) = RTuple ks /\ In (ks,n) ResultRow.large.
Proof.
  intros (V & M & _ & _ & _ & _ & _ & pl & rc & auth & Low & _ & R & _).
  apply (proj1 (ResultRow.large_result _ _ n V M)). now rewrite (ResultRow.plan_return _ _ _ Low), R.
Qed.

(** The prologue saves the original RDI before reusing it for the
    thread. The body must preserve that particular slot until exit. *)
Theorem saved rc c u v : area_kept rc (call_machine c) u ->
  (forall d, slot (rc_cx rc) KRetbuf = Some d ->
    read_at S64 (bytes v) (at_slot (entry c) d) = read_at S64 (bytes u) (at_slot (entry c) d)) ->
  SetjmpExit.returns_at rc (entry c) v (base c).
Proof.
  intros Kept Same. destruct (area_kept_returns _ _ _ Kept) as (d & S & R & Cell).
  exists d. split; [exact S|]. split; [exact R|]. now rewrite (Same d S).
Qed.

(** ## Reading a successful reply *)

(** Each pointer occupies two consecutive words. A valid function
    header alone cannot identify a function, so we compare each such
    [[lower]] with the address of its own symbol. *)
Definition pointer (T : FileCall.table) K ro m v a p :=
  let lw := read_at S64 (bytes v) (a+8) in
  read_at S64 (bytes v) a = ptr_addr p /\ lower_on K m ro v lw (ptr_cap p) /\
  match ptr_cap p with Fn f => T f = Some lw | _ => True end.

Definition payload T K ro m c n v o :=
  let b := base c in
  match fn_ret (call_function c), o with
  | RTuple [P;P], Rets [WPtr p; WPtr q] => n = 4 /\
      pointer T K ro m v (b+8) p /\ pointer T K ro m v (b+24) q
  | RTuple [P;L], Rets [WPtr p; WInt z] => n = 3 /\
      pointer T K ro m v (b+8) p /\ read_at S64 (bytes v) (b+24) = z
  | RTuple [L;P], Rets [WInt z; WPtr p] => n = 3 /\
      read_at S64 (bytes v) (b+8) = z /\ pointer T K ro m v (b+16) p
  | _,_ => False end.

Definition reply T K ro m c n target v o :=
  let s := entry c in
  heap_on K m ro (arrays_of v) v /\
  (forall x, area c n x -> mapped v x = true) /\
  read_at S8 (bytes v) (base c) = 0 /\ payload T K ro m c n v o /\
  target = read_at S64 (bytes s) (stack s) /\ stack v = wrap S64 (stack s + 8) /\
  get_reg S64 RBP v = get_reg S64 RBP s /\
  (forall r, In r callee_saved_hregs -> get_reg S64 (home_register r) v = get_reg S64 (home_register r) s) /\
  read_at S64 (bytes v) (tls s + 16) = read_at S64 (bytes s) (tls s + 16).
