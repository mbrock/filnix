(** What memory may a machine instruction in a function
    touch? The caller lends it stack space and a thread
    record. It also supplies the lower bounds of any objects
    it wants the function to use. The corresponding pointer
    addresses can have arbitrary bit patterns.

    We keep those permissions fixed for a call. A load can
    fetch arbitrary data without gaining permission to use
    a different [[capability]]. *)

From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Checks Amd64Flow Amd64Procedure Amd64Access
  Amd64Guarded Amd64NativePolicy Amd64NativeHeader Amd64NativeObject Amd64NativeHeap.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The caller's memory

    The stack pointer on entry points to the return address.
    A frame grows downwards from there. The thread register
    points to the stack limit, poll flags and current frame link. *)

Record call_bounds := CallBounds {
  stack_depth : Z;
  root_registers : list gpr
}.

Record world := World {
  initial : machine;
  objects : Memory.mem;
  read_only : oid -> bool;
  authority : gpr -> cap
}.

Definition sp w := get_reg S64 RSP (initial w).
Definition thread w := get_reg S64 RDI (initial w).
Definition root_word w r := get_reg S64 r (initial w).

Record well_placed (a : call_bounds) (w : world) : Prop := {
  stack_extent : 8 <= stack_depth a <= sp w;
  stack_top : sp w + 8 <= size_modulus S64;
  thread_top : thread w + 24 <= size_modulus S64;
  distinct_areas : thread w + 24 <= sp w - stack_depth a \/ sp w + 8 <= thread w;
  frames_apart : forall b obj, object_region b (m_regions (objects w)) = Some obj ->
    Z.max (addr b) (r_end obj) <= sp w - stack_depth a \/ sp w + 8 <= addr b - 16;
  threads_apart : forall b obj, object_region b (m_regions (objects w)) = Some obj ->
    Z.max (addr b) (r_end obj) <= thread w \/ thread w + 24 <= addr b - 16;
  objects_apart : separate_objects (objects w);
  small_objects : forall b obj, object_region b (m_regions (objects w)) = Some obj ->
    r_end obj <= 2 ^ 48;
  entry_headers : represents_headers (objects w) (read_only w) (initial w);
  entry_roots : forall r, In r (root_registers a) ->
    native_root (objects w) (read_only w) (root_word w r) (authority w r)
}.
(** A root takes its identity from its capability. The null root has no
    header: [header_bounds] excludes every region at address zero. *)
Definition root_id w r := match authority w r with
  | Obj i | Ro i => i | _ => global_id 0 end.

Lemma root_address a w r : well_placed a w -> In r (root_registers a) ->
  addr (root_id w r) = root_word w r.
Proof.
  intros Layout Root. unfold root_id. destruct (entry_roots _ _ Layout _ Root) as [|i reg Found]; [reflexivity|].
  unfold object_cap. now destruct (read_only w i).
Qed.


(** ## Permitted accesses

    The function can read the return address but cannot rewrite
    it. Only the link field in the thread record is writable.
    The runtime handles a poll in a separate step. *)

Inductive allowed a w (p n : Z) (r : rights) : Prop :=
| InStack :
    sp w - stack_depth a <= p -> p + n <= sp w + 8 ->
    (r = Write -> p + n <= sp w) ->
    allowed a w p n r
| InThread :
    thread w <= p -> p + n <= thread w + 24 ->
    (r = Write -> p = thread w + 16 /\ n = 8) ->
    allowed a w p n r
| InHeader root reg :
    r = Read -> In root (root_registers a) ->
    object_region (root_id w root) (m_regions (objects w)) = Some reg ->
    root_word w root - 16 <= p -> p + n <= root_word w root ->
    allowed a w p n r
| InPayload root reg al :
    In root (root_registers a) ->
    object_region (root_id w root) (m_regions (objects w)) = Some reg ->
    root_word w root <= p -> p + n <= r_end reg ->
    access_res (objects w) p (authority w root) n r al = Some ok ->
    allowed a w p n r.

Lemma header_bounds a w b reg :
  well_placed a w ->
  object_region b (m_regions (objects w)) = Some reg ->
  16 <= addr b < 2 ^ 48.
Proof.
  intros Layout Found. exact (lower_range _ _ _ _ (entry_headers _ _ Layout _ _ Found)).
Qed.

Lemma in_address_space a w p n r :
  well_placed a w -> 0 < n -> allowed a w p n r ->
  0 <= p /\ p + n <= size_modulus S64.
Proof.
  intros Layout Positive Permission.
  pose proof (stack_extent _ _ Layout). pose proof (stack_top _ _ Layout).
  destruct Permission as [Lo Hi _|Lo Hi _|root reg _ Root Found Lo Hi|root reg al _ Found Lo Hi _].
  - lia.
  - pose proof (thread_top _ _ Layout). assert (0 <= thread w) by apply get_reg_range. lia.
  - pose proof (header_bounds _ _ _ _ Layout Found). rewrite (root_address _ _ _ Layout Root) in *. change (size_modulus S64) with (2 ^ 64). lia.
  - pose proof (get_reg_range S64 root (initial w)).
    pose proof (small_objects _ _ Layout _ _ Found). unfold root_word in Lo.
    change (size_modulus S64) with (2 ^ 64). lia.
Qed.

(** ## The effect of a write

    Payloads of different objects have disjoint footprints.
    An address allowed for a write must therefore miss every
    object header. It must also miss the caller's return word. *)

Lemma allowed_write_headers a w p n :
  well_placed a w -> allowed a w p n Write -> outside_headers (objects w) p n.
Proof.
  intros Layout Permission.
  destruct Permission as [Lo Hi _|Lo Hi _|root reg Never|root reg al Root Found Lo Hi _].
  - intros b reg Obj. specialize (frames_apart _ _ Layout _ _ Obj). lia.
  - intros b reg Obj. specialize (threads_apart _ _ Layout _ _ Obj). lia.
  - discriminate.
  - rewrite <- (root_address _ _ _ Layout Root) in Lo. exact (payload_misses_headers _ _ _ _ _ (objects_apart _ _ Layout) Found Lo Hi).
Qed.

Lemma allowed_write_return a w p n :
  well_placed a w -> allowed a w p n Write -> p + n <= sp w \/ sp w + 8 <= p.
Proof.
  intros Layout Permission.
  destruct Permission as [Lo Hi Limit|Lo Hi _|root reg Never|root reg al Root Found Lo Hi _].
  - left. exact (Limit eq_refl).
  - pose proof (stack_extent _ _ Layout). pose proof (distinct_areas _ _ Layout). lia.
  - discriminate.
  - rewrite <- (root_address _ _ _ Layout Root) in Lo. pose proof (stack_extent _ _ Layout). pose proof (frames_apart _ _ Layout _ _ Found). lia.
Qed.

Definition write_protected a w b :=
  forall r, In r (root_registers a) -> authority w r <> Obj b.

Lemma payload_grant a w root p n al :
  well_placed a w -> In root (root_registers a) ->
  access_res (objects w) p (authority w root) n Write al = Some ok ->
  authority w root = Obj (root_id w root).
Proof.
  intros Layout Root.
  pose proof (entry_roots _ _ Layout _ Root) as Grant.
  unfold root_id. generalize Grant. generalize (root_word w root) (authority w root).
  intros base c H. destruct H as [|b reg Found]; [discriminate|].
  unfold object_cap. destruct (read_only w b); [|intros; reflexivity].
  unfold access_res, cap_access_res. rewrite Found.
  destruct ((_ <=? _) && (_ <=? _)); discriminate.
Qed.

Lemma allowed_write_apart a w p n b obj :
  well_placed a w -> allowed a w p n Write ->
  object_region b (m_regions (objects w)) = Some obj -> write_protected a w b ->
  p + n <= addr b - 16 \/ r_end obj <= p.
Proof.
  intros Layout Permission Region Outside.
  destruct Permission as [Lo Hi _|Lo Hi _|root reg Never|root reg al Root Found Lo Hi Pass].
  - pose proof (frames_apart _ _ Layout _ _ Region). lia.
  - pose proof (threads_apart _ _ Layout _ _ Region). lia.
  - discriminate.
  - assert (Different : root_id w root <> b).
    { intro Same. apply (Outside _ Root). rewrite <- Same.
      exact (payload_grant _ _ _ _ _ _ Layout Root Pass). }
    rewrite <- (root_address _ _ _ Layout Root) in Lo. pose proof (objects_apart _ _ Layout _ _ _ _ Found Region Different). lia.
Qed.

(** ## Preserving the caller's memory

    The result applies to intermediate states as well as a
    successful return. A function that loops or faults still
    has to preserve these bytes at each earlier instruction. *)

Record preserves a w (v t : machine) : Prop := {
  keep_headers : same_headers (objects w) v t;
  keep_return : forall x, sp w <= x < sp w + 8 -> bytes t x = bytes v x;
  keep_unwritable : forall b obj, object_region b (m_regions (objects w)) = Some obj ->
    write_protected a w b ->
    forall x, addr b <= x < r_end obj -> bytes t x = bytes v x
}.

Definition intact a w t := preserves a w (initial w) t.

Lemma preserves_same a w v t :
  mapped t = mapped v -> bytes t = bytes v -> preserves a w v t.
Proof.
  intros Map Bytes. constructor; [split; [exact Map|]| |]; intros; now rewrite Bytes.
Qed.

Lemma preserves_write a w v t p n :
  well_placed a w -> allowed a w p n Write -> mapped t = mapped v ->
  (forall x, x < p \/ p + n <= x -> bytes t x = bytes v x) ->
  preserves a w v t.
Proof.
  intros Layout Permission Map Outside. constructor.
  - exact (write_misses_headers _ _ _ _ _
      (allowed_write_headers _ _ _ _ Layout Permission) Map Outside).
  - intros x Span. apply Outside. pose proof (allowed_write_return _ _ _ _ Layout Permission).
    lia.
  - intros b reg Obj Safe x Span. apply Outside.
    pose proof (allowed_write_apart _ _ _ _ _ _ Layout Permission Obj Safe). lia.
Qed.

Lemma preserves_trans a w v t u :
  preserves a w v t -> preserves a w t u -> preserves a w v u.
Proof.
  intros [M R U] [M' R' U']. constructor.
  - exact (same_headers_trans _ _ _ _ M M').
  - intros x Span. now rewrite (R' x Span), (R x Span).
  - intros b reg Obj Safe x Span. now rewrite (U' _ _ Obj Safe x Span), (U _ _ Obj Safe x Span).
Qed.

Lemma intact_headers a w t :
  well_placed a w -> intact a w t -> represents_headers (objects w) (read_only w) t.
Proof.
  intros Layout Safe.
  exact (headers_unchanged _ _ _ _ (entry_headers _ _ Layout) (keep_headers _ _ _ _ Safe)).
Qed.

Theorem intact_return a w t :
  intact a w t ->
  read_at S64 (bytes t) (sp w) = read_at S64 (bytes (initial w)) (sp w).
Proof.
  intro Safe. apply read_at_agree. intros i Range.
  change (Z.of_nat (size_bytes S64)) with 8 in Range.
  apply (keep_return _ _ _ _ Safe). lia.
Qed.
