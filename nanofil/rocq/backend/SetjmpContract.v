(** A C program saves a place with [setjmp] and goes back to it with
    [longjmp]. Three functions of the runtime do the work: one creates the
    buffer, one fills it with the registers and one jumps. Proofs about the
    compiled code need to know what the three functions promise. This file
    states the promises.

    The promises come in addition to [SelectRuntime.honest], which covers
    every other function of the runtime. We use that record as it is and add
    five clauses about buffers. Nobody has proved that the real runtime keeps
    any of these promises. They are assumptions, and no covered program uses
    the new ones yet.

    Each clause names what the program must supply before the call and what
    the runtime gives back. We keep the two apart, because a promise that
    hides a demand on the program would look stronger than it is. The section
    on what the contract leaves open names the facts that neither side
    gives. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Values Memory Jumps.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine.
From Backend Require Amd64Step Amd64Flow SelectRuntime EmitInst Layout Amd64Procedure SelectFootprint SelectHeap SelectRep SelectTerms.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Module R := SelectRuntime.
Module F := Amd64Flow.
Module H := SelectFootprint.
Import (coercions) SelectFootprint.

(** ## A buffer

    We call the three functions by the names that the compiled code uses. A
    call returns, stops the program or resumes somewhere else. Only a jump
    may do the last. *)
Definition remake := "filc_jmp_buf_recreate".
Definition native := "_setjmp".
Definition jump := "zlongjmp".
Definition back := F.call_helper.
Definition stopped := F.helper_stop.
Definition resumes h f v k t := back h f v = None /\ stopped h f v = None /\ F.helper_resume h f v = Some (k,t).
Definition rd := R.word_at.
Definition reg := R.reg64_at.

(** A [destination] describes one buffer. The program knows the site: the
    thread, the frame [owner], the hidden cell [slot], the address to return
    to, the registers, the roots [lowers] of the frame and the snapshot with
    its words. The runtime chooses the identity and records the last four
    fields about its own thread, except for the kind of the site. *)
Record destination := Dest { ident : oid; th : Z; owner : Z; slot : Z; pc : Z;
  saved_regs : gpr -> Z; lowers : list Z; site_count : Z; snap : Z; payload : list Z;
  native_top : Z; roots_size : Z; deferred : Z; site_kind : Z }.
Definition cells z := map (fun n => owner z + 16 + 8*Z.of_nat n) (seq 0 (List.length (lowers z))).
(** The program's own roots come first in a frame. One hidden cell for
    each setjmp of the function follows them. The function clears these
    cells when it starts. At a setjmp, the runtime stores the address of the
    buffer in the cell and returns it, and the compiled code then stores the
    returned address there again. *)
Definition ordinary_cells z := firstn (List.length (lowers z) - Z.to_nat (site_count z)) (cells z).
Definition ordinary_lowers z := firstn (List.length (ordinary_cells z)) (lowers z).
Definition jmp_header v b := 16 <= b < 2^48 /\ b mod 16 = 0 /\
  Amd64Step.accessible S64 (b-16) v = true /\ rd v (b-16) = b /\
  Amd64Step.accessible S64 (b-8) v = true /\ rd v (b-8) mod 2^48 = b /\
  Z.land (rd v (b-8)) EmitInst.special_type_mask = 7 * 2^55.

Definition series v a xs := forall i x, nth_error (xs : list Z) i = Some x ->
  Amd64Step.accessible S64 (a+8*Z.of_nat i) v = true /\ rd v (a+8*Z.of_nat i) = x.
Definition count v z off := read_at S32 (bytes v) (rd v (rd v (owner z+8))+off).
Definition layout_ok v z := let n := Z.of_nat (List.length (lowers z)) in
  rd v (owner z+8) <> 0 /\ count v z 16 = n /\ count v z 36 = site_count z /\
  count v z 40 = 0 /\ n < 2^32-1 /\ 0 < site_count z <= n /\
  In (slot z) (skipn (List.length (ordinary_cells z)) (cells z)).
Definition intact v z := layout_ok v z /\ rd v (slot z) = addr (ident z) /\
  jmp_header v (addr (ident z)) /\ series v (snap z) (payload z).

(** ## A world

    The runtime keeps three words of its own in the thread record, and a
    copy of the frame's roots in the buffer. Compiled code never names
    them, so Layout.v has no offsets for them. Each world says where its
    runtime keeps them.

    The field [lending] names the compiled calls that are running or
    suspended when the program calls the runtime. It plays the part that
    [borrows] plays for the other functions. The runtime promises to spare
    the frames of these calls and no others, so a proof about a program must
    list every call whose frame it needs. *)
Record private_words := PrivateWords { native_at : Z; roots_at : Z; depth_at : Z; record_size : Z; copies_at : Z }.
Record world := World {
  base : SelectRuntime.world;
  lending : machine -> SelectTerms.function_call -> Prop;
  registered : machine -> destination -> Prop;
  building : machine -> destination -> Prop;
  protected : machine -> Z -> Prop;
  creating : machine -> (oid -> Prop) -> store -> destination -> Prop;
  capturing : machine -> destination -> Prop;
  transferring : machine -> Prop;
  thread_field : Z -> Z -> Prop;
  private_at : private_words;
  private_buffer : destination -> Z -> Prop
}.
Definition depth w v z := read_at S32 (bytes v) (th z + depth_at (private_at w)).
(** The number of allocation roots is a 32-bit field. The capacity of the
    same array follows it, and it grows while the thread runs. *)
Definition same_context w v a z := rd v (a + native_at (private_at w)) = native_top z /\
  read_at S32 (bytes v) (a + roots_at (private_at w)) = roots_size z.
Definition copies w v z := map (fun n => rd v (addr (ident z) + copies_at (private_at w) + 8*Z.of_nat n))
  (seq 0 (List.length (lowers z))).
Definition context_at w v z := same_context w v (th z) z /\ depth w v z = deferred z /\ copies w v z = lowers z.
Definition resolve w v b z := registered w v z /\ addr (ident z) = b.
Definition pinned w v z := registered w v z /\ intact v z.
Definition preserved w v t := forall z, registered w t z <-> registered w v z.
(** The compiled code writes the new snapshot before it calls the runtime.
    A world sees only the machine, so afterwards it may describe the buffer
    in the slot by the new values. It must still find the same buffer
    there, and no other slot may change. *)
Definition same_buffer y z := ident y = ident z /\ th y = th z /\ owner y = owner z /\ slot y = slot z /\
  pc y = pc z /\ saved_regs y = saved_regs z /\ lowers y = lowers z /\ site_count y = site_count z /\
  snap y = snap z /\ List.length (payload y) = List.length (payload z) /\ native_top y = native_top z /\
  roots_size y = roots_size z /\ deferred y = deferred z /\ site_kind y = site_kind z.
Definition resaved w a v t := (forall y, slot y <> a -> (registered w t y <-> registered w v y)) /\
  (forall y, registered w t y -> slot y = a -> exists o, registered w v o /\ same_buffer o y) /\
  (forall o, registered w v o -> slot o = a -> exists y, registered w t y /\ same_buffer o y).
Lemma preserved_resaved w a v t : preserved w v t -> resaved w a v t.
Proof.
  intro P. split; [intros y _; exact (P y)|]. split; intros y Y _; exists y; (split; [now apply P|repeat split]).
Qed.
Definition draft w v z := building w v z /\ intact v z.
Definition stable w v t := preserved w v t /\
  (forall z, pinned w v z -> intact t z) /\ (forall z, draft w v z -> draft w t z).
Definition normal_delivery w u v (packet : Prop) := packet /\ stable w u v.
Definition nonvolatile r := match r with RSP | RBP | RBX | R12 | R13 | R14 | R15 => true | _ => false end.
Definition convention v t := forall r, nonvolatile r = true -> regs t r = regs v r.
Definition inside a x := a <= x < a+8.
Definition frame_law w v t (writes : Z -> Prop) :=
  forall x, protected w v x -> mapped t x = mapped v x /\ (~ writes x -> bytes t x = bytes v x).
(** ## Storage for a new buffer

    The runtime chooses where a new buffer goes. It writes a header of two
    words there, and behind it the registers and the copies of the roots. It
    is not enough that the buffer's address is unused. The address could lie
    just below an object of the program, and then the copies would overwrite
    that object.

    We therefore ask about every byte of the new storage. It must lie apart
    from each object that the program can still reach, from the object's
    header and from its shadow memory. It must lie apart from every handle
    that the program holds and from every registered buffer. It must also lie
    apart from the frames of the calls in [lending]. Those frames hold the
    temporaries that the compiled code spilled, among them the pointer that
    the program passed to [setjmp]. The allocator of the base contract makes
    the same promises about an object.

    Two definitions say that the heap, as the base contract sees it, survives
    a call. [heap_kept] is for the functions that the program calls with its
    thread as the first argument. It finds the roots of the collector through
    that thread. [_setjmp] gets the buffer as its first argument, so this way
    of finding the roots would read a word of the buffer. But [_setjmp] is a
    native function that never collects, and it needs no roots.
    [heap_unchanged] therefore asks only that the base world has issued the
    tracked handles. *)
Definition origin_now v := rd v (R.top v + 8).
Definition heap_kept w v t := forall K, R.survives (base w) K (R.represents_memory (base w)) (lending w v) (origin_now v) v t.
Definition heap_unchanged w v t := forall K m ro arrays, R.represents_memory (base w) v m -> R.authorized (base w) K ->
  H.heap_on K m ro arrays v -> R.represents_memory (base w) t m /\
  R.keeps_heap (base w) K (lending w v) v t m ro arrays K m ro arrays.
Lemma unchanged_kept w v t : heap_unchanged w v t -> heap_kept w v t.
Proof. intros H K m ro arrays Hist [Auth _] Heap. exact (H K m ro arrays Hist Auth Heap). Qed.
Definition objects_apart w (K : H.tracked) m arrays t z := forall x, private_buffer w z x -> ~ H.handle_word K x /\
  forall b obj, K b -> object_region b (m_regions m) = Some obj ->
    (x < addr b-16 \/ Z.max (addr b) (r_end obj) <= x) /\ ~ SelectHeap.in_array arrays b obj x /\
    forall a q, H.box_at m arrays t b a q -> x < q \/ q+16 <= x.
Definition frames_apart w v (K : H.tracked) m arrays t z := forall c, lending w v c -> forall x, private_buffer w z x ->
  ~ R.protected_word (base w) (SelectTerms.call_machine c) K m arrays t x /\ ~ R.private (R.registered_frame (base w)) x.
Definition new_storage w v t m z := (forall x, private_buffer w z x -> 0 <= x < 2^48) /\
  (forall y x, registered w v y -> private_buffer w z x -> ~ private_buffer w y x) /\
  forall K ro arrays, R.represents_memory (base w) v m -> R.rooted (base w) K v (origin_now v) m -> H.heap_on K m ro arrays v ->
    objects_apart w K m arrays t z /\ frames_apart w v K m arrays t z.
Definition grant_at w v (loan : oid -> Prop) m z :=
  (rd v (slot z) = 0 /\ generation (ident z) = epoch m /\ vacant loan (heap m) (addr (ident z)) /\
   forall y, registered w v y -> addr (ident y) <> addr (ident z)) \/
  (exists y, registered w v y /\ slot y = slot z /\ ident y = ident z /\ owner y = owner z).
(** The fourth argument of [filc_jmp_buf_recreate] is the signal mask flag of
    [sigsetjmp]. The contract covers only calls that pass zero there. The
    model of C has no call with another value, and for such a call this file
    promises nothing. *)
Definition save_input v z := layout_ok v z /\ reg v RDI = th z /\ reg v RSI = slot z /\
  get_reg S32 RCX v = 0 /\ get_reg S32 RDX v = site_kind z /\ rd v (th z+16) = owner z /\
  map (rd v) (ordinary_cells z) = ordinary_lowers z /\ 0 <= site_kind z <= 2.
(** A slot names one buffer at a time. After the call, a buffer that is
    registered in this slot is the new one. A world may also leave the
    slot unregistered until the first return, because the runtime has not
    yet saved the registers that a jump would restore. *)
Definition fresh w t z := forall y, registered w t y -> slot y = slot z -> y = z.
(** The runtime writes the buffer's address into the slot and copies the
    cells of the frame afterwards. The slot is one of those cells, so the
    copy holds what the cells hold after the call. *)
Definition recreated w v t loan m z := save_input v z /\ grant_at w v loan m z /\
  reg t RAX = addr (ident z) /\ convention v t /\ (draft w t z /\ context_at w t z) /\
  frame_law w v t (fun x => inside (slot z) x \/ private_buffer w z x \/ thread_field w (th z) x) /\
  (forall y, slot y <> slot z -> (registered w t y <-> registered w v y)) /\
  (forall y, pinned w v y -> slot y <> slot z -> intact t y) /\ fresh w t z /\ rd t (th z+16) = owner z /\
  map (rd t) (cells z) = lowers z.
Definition captured w v t z := reg v RDI = addr (ident z) /\ rd v (reg v RSP-8) = pc z /\
  get_reg S32 RAX t = 0 /\ convention v t /\
  (forall r, nonvolatile r = true -> saved_regs z r = regs v r) /\
  draft w v z /\ frame_law w v t (private_buffer w z) /\ pinned w t z /\
  (forall y, registered w t y <-> y = z \/ (registered w v y /\ slot y <> slot z)) /\
  (forall y, pinned w v y -> slot y <> slot z -> intact t y).
Definition restored w v t z n := pinned w v z /\ pinned w t z /\ context_at w t z /\
  get_reg S32 RAX t = returned n /\ (forall r, nonvolatile r = true -> regs t r = saved_regs z r) /\
  rd t (th z+16) = owner z /\ rd t (owner z+8) = rd v (owner z+8) /\ rd t (th z) = rd v (th z) /\
  map (rd t) (ordinary_cells z) = firstn (List.length (ordinary_cells z)) (lowers z) /\
  frame_law w v t (fun x => thread_field w (th z) x \/ exists a, In a (ordinary_cells z) /\ inside a x) /\
  (forall y, registered w t y <-> registered w v y /\ saved_regs z RSP <= saved_regs y RSP) /\
  (forall y, registered w t y -> intact t y).

(** ## Words that a call must leave alone

    A buffer is intact while some words of its frame and its snapshot keep
    their values. The runtime can promise that only if those words lie
    outside the memory that the call has to write. The program lays out
    the frame, so the program must supply this. *)
Definition reads v y x := inside (owner y+8) x \/ inside (rd v (owner y+8)) x \/
  (rd v (rd v (owner y+8)) + 16 <= x < rd v (rd v (owner y+8)) + 44) \/
  exists i, (i < List.length (payload y))%nat /\ inside (snap y + 8*Z.of_nat i) x.
Definition depends w v y x := reads v y x \/ inside (slot y) x \/ private_buffer w y x.
Definition untouched (kept writes : Z -> Prop) := forall x, kept x -> ~ writes x.

Lemma reads_bounds v y x o i : rd v (owner y+8) = o -> rd v o = i -> reads v y x ->
  owner y+8 <= x < owner y+16 \/ o <= x < o+8 \/ i+16 <= x < i+44 \/
  exists n, (n < List.length (payload y))%nat /\ snap y + 8*Z.of_nat n <= x < snap y + 8*Z.of_nat n + 8.
Proof.
  intros <- <- [H|[H|[H|(n & L & H)]]]; unfold inside in *; [left; lia|right;left; exact H|right;right;left; exact H|
    right;right;right; exists n; split; [exact L|lia]].
Qed.

(** If a buffer is intact at one machine, and a second machine agrees with
    the first on the bytes listed there, then the buffer is intact at the
    second as well. The buffer's header must lie in its private area. The
    frame names its origin record, and that record names the function's
    record, which holds the counts, so the list follows both pointers. *)
Lemma depends_enough w v t y : (forall x, addr (ident y)-16 <= x < addr (ident y) -> private_buffer w y x) ->
  (forall x, depends w v y x -> mapped t x = mapped v x /\ bytes t x = bytes v x) -> intact v y -> intact t y.
Proof.
  intros Head Same (Lay & Slot & Hdr & Snap).
  assert (Word : forall a, (forall x, inside a x -> depends w v y x) -> rd t a = rd v a).
  { intros a D. apply read_at_agree. intros k K. change (0 <= k < 8) in K. apply Same, D. unfold inside. lia. }
  assert (Open : forall a, (forall x, inside a x -> depends w v y x) ->
    Amd64Step.accessible S64 a v = true -> Amd64Step.accessible S64 a t = true).
  { intros a D. unfold Amd64Step.accessible. rewrite !Amd64Memory.all_mapped_spec. intros H k K. rewrite <- (H k K).
    change (0 <= k < 8) in K. apply Same, D. unfold inside. lia. }
  assert (O : rd t (owner y+8) = rd v (owner y+8)) by (apply Word; intros x X; left; left; exact X).
  assert (I : rd t (rd v (owner y+8)) = rd v (rd v (owner y+8))) by (apply Word; intros x X; left; right; left; exact X).
  assert (Cnt : forall off, 16 <= off <= 40 -> count t y off = count v y off).
  { intros off Off. unfold count. rewrite O,I. apply read_at_agree. intros k K. change (0 <= k < 4) in K.
    apply Same. left. right. right. left. lia. }
  assert (B : forall a, addr (ident y)-16 <= a -> a+8 <= addr (ident y) -> forall x, inside a x -> depends w v y x).
  { intros a A1 A2 x X. right. right. apply Head. unfold inside in X. lia. }
  split; [|split; [rewrite Word by (intros x X; right; left; exact X); exact Slot|split]].
  - unfold layout_ok in *. rewrite O,!Cnt by lia. exact Lay.
  - destruct Hdr as (R & M & A1 & W1 & A2 & W2 & W3). unfold jmp_header.
    rewrite !Word by (apply B; lia). repeat (split; [first [assumption|apply Open; [apply B; lia|assumption]]|]). exact W3.
  - intros i x E. destruct (Snap i x E) as [A V].
    assert (D : forall b, inside (snap y+8*Z.of_nat i) b -> depends w v y b).
    { intros b X. left. right. right. right. exists i. split; [apply nth_error_Some; congruence|exact X]. }
    split; [exact (Open _ D A)|rewrite (Word _ D); exact V].
Qed.

(** ## Creating a buffer

    The runtime chooses the buffer's identity and records the state of its
    own thread. It also copies the hidden cells, whose values the program
    does not know. Everything else in a destination comes from the program. *)
Definition cell_bytes z x := exists a, In a (ordinary_cells z) /\ inside a x.
Definition same_site y z := th y = th z /\ owner y = owner z /\ slot y = slot z /\ pc y = pc z /\
  saved_regs y = saved_regs z /\ List.length (lowers y) = List.length (lowers z) /\
  ordinary_lowers y = ordinary_lowers z /\ site_count y = site_count z /\
  snap y = snap z /\ payload y = payload z /\ site_kind y = site_kind z.
(** The slot is empty on the first visit. On a later visit it still holds
    the buffer that this frame registered there. That buffer need not be
    intact. The compiled code has just written the new values over its old
    snapshot, and only the frame and the header are as they were.

    The program answers for what the runtime checks about the site: the
    buffer has the same kind, frame and number of roots. The runtime also
    compares two private words of its thread record with the ones it
    saved. The program never sees those words, so it promises nothing
    about them.

    The program also places its frame outside the memory that the runtime
    writes. Otherwise the runtime could change a root before it copies the
    root, and the buffer would not hold the value that the program saved. *)
Definition reusable v y := layout_ok v y /\ rd v (slot y) = addr (ident y) /\ jmp_header v (addr (ident y)).
Definition slot_ready w v z := rd v (slot z) = 0 \/
  exists y, registered w v y /\ slot y = slot z /\ owner y = owner z /\
    site_kind y = site_kind z /\ reusable v y /\ List.length (lowers y) = List.length (lowers z).
Definition create_writes w v z x := inside (slot z) x \/ thread_field w (th z) x \/
  exists y, registered w v y /\ slot y = slot z /\ private_buffer w y x.
Definition create_input w v z := save_input v z /\ series v (snap z) (payload z) /\ slot_ready w v z /\
  untouched (fun x => reads v z x \/ cell_bytes z x) (create_writes w v z) /\
  (forall y, registered w v y -> slot y <> slot z -> untouched (depends w v y) (create_writes w v z)).
Definition create_core w v t loan m z := grant_at w v loan m z /\
  reg t RAX = addr (ident z) /\ convention v t /\ (draft w t z /\ context_at w t z) /\
  frame_law w v t (fun x => inside (slot z) x \/ private_buffer w z x \/ thread_field w (th z) x) /\
  (forall y, slot y <> slot z -> (registered w t y <-> registered w v y)) /\
  (forall y, pinned w v y -> slot y <> slot z -> intact t y) /\ fresh w t z /\ rd t (th z+16) = owner z /\
  map (rd t) (cells z) = lowers z.
(** The core says what happens to the buffer and to the words that a world
    protects. The other two parts speak about the heap. An empty slot means
    that the runtime has just chosen the storage. Otherwise the buffer keeps
    the storage that it got on the first visit.

    The base world has a fixed set of handles that the runtime may issue, and
    a new buffer must be one of them. The handle is the whole identity, so
    the address alone does not count. This says nothing about time. Whether a
    buffer is registered now is the question of [registered], and a proof
    about a whole run must show when a handle dies. *)
Definition create_reply w v t loan m z := create_core w v t loan m z /\ heap_kept w v t /\
  (rd v (slot z) = 0 -> new_storage w v t (heap m) z /\ R.issued (base w) JumpBuffer (ident z)).

(** The runtime may stop instead. It can run out of memory, or an
    assertion about its two private words can fail on a later visit. The
    IR has no trap for a failed assertion of the runtime. *)
Definition outdated w v := exists y, registered w v y /\ slot y = reg v RSI /\
  ~ same_context w v (reg v RDI) y.
Definition mismatch := F.FailedAssertion.

(** ## The first return *)
Definition capture_input w v z := reg v RDI = addr (ident z) /\ rd v (reg v RSP-8) = pc z /\
  (forall r, nonvolatile r = true -> saved_regs z r = regs v r) /\ draft w v z /\
  untouched (fun x => reads v z x \/ inside (slot z) x) (private_buffer w z) /\
  (forall y, registered w v y -> slot y <> slot z -> untouched (depends w v y) (private_buffer w z)).
Definition capture_reply w v t z := get_reg S32 RAX t = 0 /\ convention v t /\
  frame_law w v t (private_buffer w z) /\ pinned w t z /\
  (forall y, registered w t y <-> y = z \/ (registered w v y /\ slot y <> slot z)) /\
  (forall y, pinned w v y -> slot y <> slot z -> intact t y) /\ heap_unchanged w v t.

(** ## The jump

    A bad token needs no input: the runtime must stop. A good one asks that
    the buffer it names is intact and belongs to the calling thread.

    The runtime also asserts something about the hidden cells of the frame
    that it jumps to. Each one must still hold the value that the buffer
    copied, unless the copy is zero. A copy is zero when its site had no
    buffer yet, and the site may have run since.

    Compiled code writes these cells too, but it never changes one that a
    buffer has copied as an address. It clears them at entry, before the
    activation makes a buffer. After [filc_jmp_buf_recreate] it stores only
    the address that the runtime has just returned, which the cell already
    holds. A later visit finds that address and keeps the same buffer.
    [hidden_kept] is one step of this argument. No theorem derives
    [hidden_ready] for every compiled function yet. *)
Definition hidden_ready v z := forall i, (List.length (ordinary_cells z) <= i < List.length (lowers z))%nat ->
  nth i (lowers z) 0 = 0 \/ rd v (owner z+16+8*Z.of_nat i) = nth i (lowers z) 0.
Definition target_word v := reg v RDX.
Definition jump_value v := get_reg S32 RCX v.
Definition correct_tag v := (reg v RSI =? target_word v) && (0 <? target_word v) &&
  (rd v (target_word v-16) =? target_word v) && (rd v (target_word v-8) mod 2^48 =? target_word v) &&
  (Z.land (rd v (target_word v-8)) EmitInst.special_type_mask =? 7*2^55).
Definition jump_writes w z x := thread_field w (th z) x \/ cell_bytes z x.
Definition jump_input w v := correct_tag v = true -> forall z, resolve w v (target_word v) z ->
  intact v z /\ hidden_ready v z /\ reg v RDI = th z /\ untouched (cell_bytes z) (thread_field w (th z)) /\
  (forall y, registered w v y -> untouched (depends w v y) (jump_writes w z)).
Definition jump_reply w v t z n := pinned w t z /\ context_at w t z /\
  get_reg S32 RAX t = returned n /\ (forall r, nonvolatile r = true -> regs t r = saved_regs z r) /\
  rd t (th z+16) = owner z /\ rd t (owner z+8) = rd v (owner z+8) /\ rd t (th z) = rd v (th z) /\
  map (rd t) (ordinary_cells z) = firstn (List.length (ordinary_cells z)) (lowers z) /\
  frame_law w v t (jump_writes w z) /\
  (forall y, registered w t y <-> registered w v y /\ saved_regs z RSP <= saved_regs y RSP) /\
  (forall y, registered w t y -> intact v y -> intact t y) /\ heap_kept w v t.

(** The runtime stops at a bad token. A word that is not a token fails the
    check of its type, and a token whose buffer is gone fails the check
    that the buffer is active. The IR traps for the same two reasons. *)
Definition token_fault v := if correct_tag v then Inactive else WrongSpecial.
Definition bad v := F.FailedCheck (target_word v) (Some (token_fault v)).
Definition diagnosis w v r := (correct_tag v = false /\ r = WrongSpecial) \/
  (correct_tag v = true /\ (forall z, ~ resolve w v (target_word v) z) /\ r = Inactive).

(** The runtime has a third reason to stop. The thread counts how deeply
    it defers signals, and a buffer saves the count. When the count has
    dropped below the saved one, [zlongjmp] fails an assertion. A program
    cannot rule this out, because any callee may lower the count and
    compiled code never sees it. *)
Definition shallow w v z := depth w v z < deferred z.
Definition too_shallow w v := correct_tag v = true /\ exists z, resolve w v (target_word v) z /\ shallow w v z.
Definition permitted w f v r := R.allowed_stop (base w) f v r \/
  (f = remake /\ (r = F.Exhausted \/ (r = mismatch /\ outdated w v))) \/
  (f = jump /\ r = bad v /\ exists why, diagnosis w v why) \/
  (f = jump /\ r = mismatch /\ too_shallow w v).
Definition transfer_reply w h v := back h jump v = None /\
  ((stopped h jump v = Some (bad v) /\ exists why, diagnosis w v why) \/
   (stopped h jump v = Some mismatch /\ too_shallow w v) \/
   (correct_tag v = true /\ exists z t, resolve w v (target_word v) z /\ ~ shallow w v z /\
      resumes h jump v (pc z) t /\ jump_reply w v t z (jump_value v))).

(** ## The contract

    The three calls change which buffers exist, so the promises that the
    other functions make about buffers leave them out. The field [base_ok]
    is the contract that the covered programs use already. The five clauses
    after it are new. *)
Definition buffer_call f := f = remake \/ f = native \/ f = jump.
Record honest w h : Prop := {
  base_ok : R.honest (base w) h;
  keeps : forall f v t, ~ buffer_call f -> R.checked_input (base w) f v -> back h f v = Some t -> stable w v t;
  buffers : forall f v t, ~ buffer_call f -> R.checked_input (base w) f v -> back h f v = Some t ->
    forall z, registered w v z \/ draft w v z -> forall x, private_buffer w z x -> bytes t x = bytes v x;
  recreate : forall v L m z, creating w v L m z -> create_input w v z ->
    (back h remake v = None /\ (stopped h remake v = Some F.Exhausted \/
      (stopped h remake v = Some mismatch /\ outdated w v))) \/
    exists t y, back h remake v = Some t /\ same_site y z /\ create_reply w v t L m y;
  initial : forall v z, capturing w v z -> capture_input w v z ->
    exists t, back h native v = Some t /\ capture_reply w v t z;
  nonlocal : forall v, transferring w v -> jump_input w v -> transfer_reply w h v
}.

(** ## The laws of a world

    The contract compares a machine with a world, and a careless world can
    make it say less than it seems to. We state what a sensible world
    satisfies in three parts, because three different parties owe them.

    Whoever models the runtime owes the first part. A slot holds one
    buffer, and the runtime finds a buffer by comparing its address with
    the slot. The runtime also copied the frame's cells into the buffer.
    When a jump arrives, it restores them from these copies and compares
    the hidden cells with them. A world must therefore describe a buffer
    by the values that its memory holds. *)
Record registry_law w : Prop := {
  one_registered : forall v y z, registered w v y -> registered w v z -> slot y = slot z -> y = z;
  occupied : forall v z, registered w v z -> rd v (slot z) = addr (ident z);
  copied : forall v z, registered w v z -> copies w v z = lowers z
}.
(** Whoever decides which calls the program may make owes the second part.
    The base contract must not accept the three buffer calls, because it
    allows none of the stops that the runtime's assertions cause. The
    arguments of a call must determine its destination. *)
Record grant_law w : Prop := {
  apart : forall f v, SelectRuntime.valid_call (base w) f v -> ~ buffer_call f;
  one_create : forall v L m y L' m' z, creating w v L m y -> creating w v L' m' z -> y = z;
  one_capture : forall v y z, capturing w v y -> capturing w v z -> y = z
}.
(** Whoever models the runtime's memory owes the third part. The runtime
    writes only its own part of the thread record, which starts after the
    stack limit, and the buffer with its header. The three private words lie
    inside the thread's part. Otherwise a jump would have to restore a word
    that it may not write.

    The buffer's part must be the whole interval from the header to the last
    copied root. The registers that [_setjmp] saves lie between the header
    and the copies. If a world left a hole there, then the clause about new
    storage would not see an object of the program in the hole. *)
Definition thread_word l x := native_at l <= x < native_at l + 8 \/ roots_at l <= x < roots_at l + 4 \/
  depth_at l <= x < depth_at l + 4.
Definition buffer_span l z x := addr (ident z)-16 <= x < addr (ident z) + copies_at l + 8*Z.of_nat (List.length (lowers z)).
Record footprint_law w : Prop := {
  thread_bounds : forall a x, thread_field w a x -> a+8 <= x < a + record_size (private_at w);
  words_placed : forall a x, thread_word (private_at w) x -> thread_field w a (a+x);
  registers_first : 0 < copies_at (private_at w);
  buffer_whole : forall z x, private_buffer w z x <-> buffer_span (private_at w) z x
}.
Lemma header_placed w z x : footprint_law w -> addr (ident z)-16 <= x < addr (ident z) -> private_buffer w z x.
Proof. intros L X. apply (buffer_whole _ L). pose proof (registers_first _ L). unfold buffer_span. lia. Qed.
Lemma registers_placed w z x : footprint_law w -> 0 <= x < copies_at (private_at w) -> private_buffer w z (addr (ident z) + x).
Proof. intros L X. apply (buffer_whole _ L). unfold buffer_span. lia. Qed.
Lemma copies_placed w z x : footprint_law w -> 0 <= x < 8*Z.of_nat (List.length (lowers z)) ->
  private_buffer w z (addr (ident z) + copies_at (private_at w) + x).
Proof. intros L X. apply (buffer_whole _ L). pose proof (registers_first _ L). unfold buffer_span. lia. Qed.
(** The fields [building] and [protected] need no law. If [building] leaves
    out a buffer that the runtime returns, or [protected] includes a byte
    that the runtime writes, then the contract itself fails for that
    runtime. Besides the areas above, [protected] must leave out the mark
    bits that the store barrier sets and the native frames that a jump
    destroys. If [protected] leaves out too much, the program cannot show
    that its own words are protected. *)
Lemma must_build w h v L m z t : honest w h -> creating w v L m z -> create_input w v z ->
  back h remake v = Some t -> exists y, same_site y z /\ building w t y.
Proof.
  intros H C I B. destruct (recreate _ _ H v L m z C I) as [[No _]|(u & y & B' & Same & R)]; [congruence|].
  assert (u = t) by congruence. subst u. destruct R as ((_ & _ & _ & [[Bu _] _] & _) & _). now exists y.
Qed.
Lemma must_spare w h v k t x : honest w h -> transferring w v -> jump_input w v -> resumes h jump v k t ->
  protected w v x -> (forall z, resolve w v (target_word v) z -> ~ jump_writes w z x) -> bytes t x = bytes v x.
Proof.
  intros H T I (_ & No & E) G Out.
  destruct (nonlocal _ _ H v T I) as [_ [[S _]|[[S _]|(_ & z & u & Res & _ & (_ & _ & E') & R)]]]; [congruence..|].
  assert (u = t) by congruence. subst u. destruct R as (_ & _ & _ & _ & _ & _ & _ & _ & Law & _).
  exact (proj2 (Law x G) (Out z Res)).
Qed.

(** ## How an accepted call ends

    The contract does not say twice how a call may end. We collect the
    answer here. Every accepted call returns, stops for a reason on the list
    [permitted], or is a jump to a registered buffer. *)
Definition input w f v := (~ buffer_call f /\ R.checked_input (base w) f v) \/
  (f = remake /\ exists L m z, creating w v L m z /\ create_input w v z) \/
  (f = native /\ exists z, capturing w v z /\ capture_input w v z) \/
  (f = jump /\ transferring w v /\ jump_input w v).
Theorem accepted_ends w h f v : honest w h -> input w f v -> ~ R.reporter f ->
  (exists t, back h f v = Some t) \/ (exists r, back h f v = None /\ stopped h f v = Some r /\ permitted w f v r) \/
  (f = jump /\ exists z t, registered w v z /\ resumes h f v (pc z) t).
Proof.
  intros H I Rep. destruct (back h f v) as [t|] eqn:Ret; [left; now exists t|right].
  destruct I as [[_ V]|[(-> & L & m & z & C & I)|[(-> & z & C & I)|(-> & T & I)]]].
  - left. destruct (R.total _ _ (base_ok _ _ H) f v V Rep Ret) as [r S]. exists r.
    split; [reflexivity|]. split; [exact S|]. left. exact (R.stop_ok _ _ (base_ok _ _ H) f v r V Ret S).
  - left. destruct (recreate _ _ H v L m z C I) as [[_ [S|[S Out]]]|(t & y & E & _)]; [| |congruence];
      eexists; (split; [reflexivity|]); (split; [exact S|]); right; left; auto.
  - destruct (initial _ _ H v z C I) as (t & E & _). congruence.
  - destruct (nonlocal _ _ H v T I) as [_ [[S Why]|[[S Low]|(_ & z & t & [Reg _] & _ & Go & _)]]].
    + left. eexists. split; [reflexivity|]. split; [exact S|]. right. right. left. auto.
    + left. eexists. split; [reflexivity|]. split; [exact S|]. right. right. right. auto.
    + right. split; [reflexivity|]. eauto.
Qed.
Lemma reporter_dec f : {R.reporter f} + {~ R.reporter f}.
Proof. exact (in_dec string_dec f _). Qed.
Theorem only_jumps_resume w h f v k t : honest w h -> input w f v -> resumes h f v k t -> f = jump.
Proof.
  intros H [[_ V]|[(-> & L & m & z & C & I)|[(-> & z & C & I)|(-> & _)]]] (Ret & Quiet & Go); [| | |reflexivity]; exfalso.
  - destruct (reporter_dec f) as [Yes|No].
    + rewrite (R.helpers_stay _ _ (base_ok _ _ H) f v (or_introl Yes)) in Go. discriminate.
    + destruct (R.total _ _ (base_ok _ _ H) f v V No Ret) as [r S]. unfold stopped in Quiet. congruence.
  - destruct (recreate _ _ H v L m z C I) as [[_ [S|[S _]]]|(t' & y & E & _)]; congruence.
  - destruct (initial _ _ H v z C I) as (t' & E & _). congruence.
Qed.

(** The base contract and the five clauses are about different functions. A
    runtime that meets the base contract still meets it after we exchange
    its three buffer functions for others, as long as the base contract does
    not accept calls of them and its own helpers never jump. *)
Theorem base_extends w h h' : (forall f v, R.valid_call w f v -> ~ buffer_call f) ->
  F.symbol_address h' = F.symbol_address h ->
  (forall f v, ~ buffer_call f -> back h' f v = back h f v /\ stopped h' f v = stopped h f v) ->
  (forall f v, R.compiler_call f -> F.helper_resume h' f v = None) -> R.honest w h -> R.honest w h'.
Proof.
  intros Apart Sym Same Stay H.
  assert (Calls : forall f v, R.valid_call w f v -> back h' f v = back h f v) by (intros f v V; exact (proj1 (Same f v (Apart f v V)))).
  assert (Calls' : forall f v, R.checked_input w f v -> back h' f v = back h f v)
    by (intros f v V; exact (Calls f v (R.checked_valid _ _ _ V))).
  assert (Stops : forall f v, R.checked_input w f v -> stopped h' f v = stopped h f v)
    by (intros f v V; exact (proj2 (Same f v (Apart f v (R.checked_valid _ _ _ V))))).
  assert (Gets : forall n v, back h' (Layout.getter_symbol n) v = back h (Layout.getter_symbol n) v)
    by (intros n v; apply Same; intros [E|[E|E]]; discriminate E).
  assert (Move : forall f P, R.contract h (R.valid_call w) f P -> R.contract h' (R.valid_call w) f P).
  { intros f P Old v t V C. exact (Old v t V (eq_trans (eq_sym (Calls f v V)) C)). }
  assert (Data : R.data_links w h').
  { intros n g ro Row. pose proof (R.linked_data _ _ H n g ro Row) as Old. cbv zeta in Old |- *.
    unfold Amd64Procedure.linked_word in Old |- *. rewrite Sym. destruct (existsb _ _); [|exact Old].
    destruct Old as (A & B & C & (u & t & obj & Call & Rest)). split; [exact A|]. split; [exact B|]. split; [exact C|].
    exists u, t, obj. split; [exact (eq_trans (Gets _ u) Call)|exact Rest]. }
  assert (Atomic : forall cas, R.atomic_update w h cas -> R.atomic_update w h' cas).
  { intros cas Old. unfold R.atomic_update in *. cbv zeta in *. intros c v K m ro arrays b p V.
    pose proof (Calls' _ v V) as E. pose proof (Stops _ v V) as E'. unfold back,stopped in E,E'. rewrite E,E'. now apply Old. }
  destruct H. unfold back,stopped in *. constructor; try exact Data; try exact Stay; try (now apply Atomic);
    try (unfold R.origin_links in *; rewrite ?Sym; assumption); try (intros; apply Move; eauto; fail).
  - intros n b v m Imp Low Hist Al Hi Ok. rewrite Gets. eauto.
  - intros v t V C. rewrite Calls' in C by exact V. eauto.
  - intros c name v t V Bo C. rewrite Calls' in C by exact V. eauto.
  - intros c name v t V Bo C. rewrite Calls' in C by exact V. eauto.
  - intros name v V Rep C. rewrite Calls' in C by exact V. rewrite Stops by exact V. eauto.
  - intros name v why V C S. rewrite Calls' in C by exact V. rewrite Stops in S by exact V. eauto.
  - cbv zeta in *. intros c v K m ro arrays V. rewrite (Calls _ v V). now apply atomic_read_ok.
Qed.


(** ## Where the base contract finds the thread

    The base contract reads the top frame through the first argument of a
    call. For creation and for a jump to a registered buffer that argument is
    the thread, so the base contract finds the running frame. *)
Lemma create_thread v z : save_input v z -> R.top v = owner z.
Proof. intros (_ & Th & _ & _ & _ & Top & _). unfold R.top. change (R.reg64_at v RDI) with (reg v RDI). rewrite Th. exact Top. Qed.
Lemma jump_thread w v z : correct_tag v = true -> jump_input w v -> resolve w v (target_word v) z -> R.top v = rd v (th z+16).
Proof. intros Tag In Res. destruct (In Tag z Res) as (_ & _ & Th & _). unfold R.top. change (R.reg64_at v RDI) with (reg v RDI). now rewrite Th. Qed.

(** ## The new buffer as a handle

    A program stores the address of its buffer in its own memory. The base
    contract follows such a pointer as a handle, and a proof must add the
    new handle to the set that it tracks. [held] shows that the promises
    about a new buffer are enough for this step. The conclusion has the same
    form as the one that the allocator gives for an object. *)
Definition hold (K : H.tracked) i := H.Track (H.members K) (fun k j => H.handles K k j \/ (k = JumpBuffer /\ j = i)).
Lemma header_handle v b : jmp_header v b -> H.handle_header v JumpBuffer b.
Proof.
  intros (Range & Align & O1 & W1 & O2 & W2 & Tag). split; [split; [exact Range|split; [exact O1|split; [exact W1|exact O2]]]|].
  split; [exact Align|]. split; [intros _; exact W2|exact Tag].
Qed.
Lemma lower_held K m ro v lw c i : H.lower_on K m ro v lw c -> H.lower_on (hold K i) m ro v lw c.
Proof.
  unfold H.lower_on. intro L. repeat match type of L with _ \/ _ => destruct L as [L|L]; [left; exact L|right] end.
  destruct L as (k & j & E & A & In). exists k,j. cbn. auto.
Qed.
Lemma handle_held K i x : H.handle_word (hold K i) x -> H.handle_word K x \/ addr i-16 <= x < addr i.
Proof. intros (k & j & [In|[-> ->]] & R); [left; now exists k,j|now right]. Qed.
Lemma heap_held K m ro arrays v i : H.heap_on K m ro arrays v -> jmp_header v (addr i) ->
  (forall x, addr i-16 <= x < addr i -> ~ H.handle_word K x /\ forall b obj, K b -> object_region b (m_regions m) = Some obj ->
    (x < addr b-16 \/ Z.max (addr b) (r_end obj) <= x) /\ ~ SelectHeap.in_array arrays b obj x /\
    forall a q, H.box_at m arrays v b a q -> x < q \/ q+16 <= x) ->
  H.heap_on (hold K i) m ro arrays v.
Proof.
  intros [A1 A2 A3 A4 A5 A6 A7 A8 A9 B1 B2 B3] Hd Away. constructor; try assumption.
  - intros b obj In F a P. specialize (A7 b obj In F a P). unfold H.shadow_on in *. destruct (arrays b =? 0); [exact A7|].
    cbv zeta in *. destruct A7 as (C1 & C2 & C3 & C4 & C5 & C6). repeat (split; [assumption|]). now apply lower_held.
  - intros k j [In|[-> ->]]; [now apply B1|now apply header_handle].
  - assert (No : forall k j, H.handles K k j -> addr j = addr i -> False).
    { intros k j In E. apply (proj1 (Away (addr i-16) ltac:(lia))). exists k,j. split; [exact In|lia]. }
    intros k j h l [In|[-> ->]] [In'|[-> ->]] E; [now apply B2|..].
    + contradiction (No _ _ In E).
    + contradiction (No _ _ In' (eq_sym E)).
    + split; reflexivity.
  - intros x W b obj In F. destruct (handle_held _ _ _ W) as [Old|New]; [now apply B3|now apply (proj2 (Away x New))].
Qed.
Lemma protected_held w s K i m arrays v x : R.protected_word w s (hold K i) m arrays v x <-> R.protected_word w s K m arrays v x.
Proof.
  split; (intros [W|W|W|n g flag E W|g E W|u b obj a lw C In F P NZ Rd Out W];
    [now apply R.protect_reserved|now apply R.protect_metadata|now apply R.protect_frame|
     eapply R.protect_data; eassumption|eapply R.protect_pending; eassumption|
     eapply (R.protect_shadow _ _ _ _ _ _ _ u b obj a lw); eassumption]).
Qed.
Lemma protected_plain w s (K : H.tracked) m arrays v x : R.protected_word w s (H.plain (fun _ => False)) m arrays v x ->
  R.protected_word w s K m arrays v x.
Proof.
  intros [W|W|W|n g flag E W|g E W|u b obj a lw C [] F P NZ Rd Out W];
    [now apply R.protect_reserved|now apply R.protect_metadata|now apply R.protect_frame|
     eapply R.protect_data; eassumption|eapply R.protect_pending; eassumption].
Qed.
Theorem held w v t L m z (K : H.tracked) ro arrays :
  footprint_law w -> create_reply w v t L m z -> rd v (slot z) = 0 ->
  R.represents_memory (base w) v (heap m) -> R.rooted (base w) K v (origin_now v) (heap m) -> H.heap_on K (heap m) ro arrays v ->
  (forall c, lending w v c -> R.protected_apart (base w) (SelectTerms.call_machine c) K (heap m) arrays v) ->
  R.represents_memory (base w) t (heap m) /\
  R.keeps_heap (base w) K (lending w v) v t (heap m) ro arrays (hold K (ident z)) (heap m) ro arrays.
Proof.
  intros Law (Core & Kept & New) Empty Hist Roots Heap Apart.
  pose proof (fun x => header_placed w z x Law) as Place.
  destruct Core as (_ & _ & _ & [[_ (_ & _ & Hd & _)] _] & _).
  destruct (New Empty) as [(_ & _ & Sep) Iss]. destruct (Sep K ro arrays Hist Roots Heap) as [Obj Fr].
  destruct (Kept K (heap m) ro arrays Hist Roots Heap) as (Hist' & Heap' & Auth & Old & Sh & Pr & Se & Pv).
  split; [exact Hist'|]. split; [exact (heap_held _ _ _ _ _ _ Heap' Hd (fun x X => Obj x (Place x X)))|].
  split; [intros k j [In|[-> ->]]; [now apply Auth|exact Iss]|].
  split; [intros k j In; split; [now left|exact (proj2 (Old k j In))]|].
  split; [|split; [|split]].
  - intros c Lent Rules. destruct (Sh c Lent Rules) as (Refs & Rest). split.
    2: { repeat match type of Rest with _ /\ _ /\ _ => destruct Rest as [One Rest]; split; [exact One|]; clear One end.
         destruct Rest as [_ Words]. split.
         - intros k j [In|[-> ->]]; [now apply Auth|exact Iss].
         - intros x W P. destruct (handle_held _ _ _ W) as [O|N]; [exact (Words x O P)|].
           apply (proj1 (Fr c Lent x (Place x N))). now apply protected_plain. }
    intros lw b flag Ref. destruct (Refs lw b flag Ref) as [Name Full]. split; [exact Name|]. intro E.
    destruct (Full E) as (X1 & X2 & X3 & X4 & X5 & X6).
    split; [exact X1|]. split; [exact X2|]. split; [|split; [exact X4|split; [exact X5|exact X6]]].
    intros x X W. destruct (handle_held _ _ _ W) as [O|N]; [exact (X3 x X O)|].
    destruct Ref as (d & obj & a & In & F & P & NZ & Rd & Cap).
    apply (proj1 (Fr c Lent x (Place x N))).
    apply (R.protect_shadow _ _ _ _ _ _ _ t d obj a lw); try assumption.
    + intros y _. split; reflexivity.
    + symmetry. exact Rd.
    + intros (i & r & Lo & Ki & Fi). destruct (proj1 (proj2 (Obj x (Place x N)) i r Ki Fi)); lia.
    + lia.
  - intros c Lent Ap x W. apply (Pr c Lent Ap x). now apply (protected_held _ _ _ (ident z)).
  - intros c Lent Ap x P. destruct (Se c Lent Ap x P) as [No Rest]. split; [|exact Rest].
    intro W. destruct (handle_held _ _ _ W) as [O|N]; [exact (No O)|exact (proj2 (Fr c Lent x (Place x N)) P)].
  - intros c Lent Ph u Map Ch. pose proof (Pv c Lent Ph u Map Ch) as Heap2.
    assert (Free : forall x, addr (ident z)-16 <= x < addr (ident z) -> bytes u x = bytes t x).
    { intros x X. apply Ch. intro Bad. apply (proj1 (Fr c Lent x (Place x X))). apply R.protect_reserved.
      unfold SelectRep.reserved,SelectRep.cc,SelectRep.cc_at in *. lia. }
    apply heap_held; [exact Heap2| |].
    + destruct Hd as (Rg & Al & O1 & W1 & O2 & W2 & Tag).
      assert (Same : forall a, addr (ident z)-16 <= a -> a+8 <= addr (ident z) -> rd u a = rd t a).
      { intros a A B. apply read_at_agree. intros i I. change (0 <= i < 8) in I. apply Free. lia. }
      unfold jmp_header,Amd64Step.accessible in *. rewrite Map,!Same by lia. auto 10.
    + intros x X. destruct (Obj x (Place x X)) as [No Away]. split; [exact No|]. intros b obj In F.
      destruct (Away b obj In F) as (A1 & A2 & A3). split; [exact A1|]. split; [exact A2|].
      intros a q Box. apply (A3 a q). eapply H.same_box; [reflexivity| |exact Box].
      intros r G y Y.
      refine (R.private_shadow (base w) (SelectTerms.call_machine c) K (heap m) arrays t u (Pr c Lent (Apart c Lent)) Ch b r In G y _).
      now left.
Qed.

(** ## What the contract leaves open

    A jump returns to a frame that other functions ran on top of. The
    compiled code goes on only if the frame is still mapped. The contract
    does not promise that. It says that a jump keeps the mapping of the bytes
    that the world protects, so a proof about a whole run owes two facts:
    the frame is mapped when the jump starts, and the world protects it.
    SetjmpLoop.v has a runtime that meets the contract and unmaps the frame.

    The proof about a whole run also owes [jump_input], and with it
    [hidden_ready], at the moment of the jump.

    A third obligation links the buffers of the two machines. The model of C
    gives each active function a table with one buffer for each [setjmp] that
    has run. The runtime has its registered buffers. A whole-run proof must
    show that each entry of a table has exactly one registered buffer, with
    the same identity, frame and site, and that no other buffer is
    registered. Four facts about a run belong to this:

    - Two active entries never have the same address.
    - The buffers of a caller lie above those of its callees in the order of
      saved stack pointers, because a jump drops a buffer by comparing these.
    - A return removes the buffers of the frame that ends.
    - The runtime does not reuse the address of a buffer while a frame, live
      memory or a suspended caller still holds its handle.

    The clauses above speak about one call at a time. [new_storage] keeps a
    new buffer away from what the proof tracks at that call, and the proof
    must track every handle that the program can still reach. *)
Definition frame_open w v lo hi := forall a, lo <= a < hi -> protected w v a /\ mapped v a = true.
Lemma frame_stays w v t z n lo hi : jump_reply w v t z n -> frame_open w v lo hi ->
  forall a, lo <= a < hi -> mapped t a = true.
Proof.
  intros (_ & _ & _ & _ & _ & _ & _ & _ & Law & _) Open a A. destruct (Open a A) as [P M].
  rewrite (proj1 (Law a P)). exact M.
Qed.

(** ## What a run carries

    A proof about a whole run uses the input and the reply of a call
    together. [recreated], [captured] and [restored] are those bundles. The
    contract gives the replies, and the program gives the inputs.

    Every registered buffer is intact between buffer calls, except while a
    site runs again: the compiled code overwrites the old snapshot before it
    calls the runtime. The replies of the contract restore the statement. *)
Definition all_intact w v := forall y, registered w v y -> intact v y.
Definition others_intact w v z := forall y, registered w v y -> slot y <> slot z -> intact v y.
Lemma same_cells y z : same_site y z -> cells y = cells z /\ ordinary_cells y = ordinary_cells z.
Proof.
  intros (_ & Ow & _ & _ & _ & Len & _ & Sites & _). unfold ordinary_cells,cells. now rewrite Ow,Len,Sites.
Qed.
Lemma same_input v y z : same_site y z -> save_input v z -> save_input v y.
Proof.
  intros Same. destruct (same_cells _ _ Same) as [All Own].
  destruct Same as (Th & Ow & Sl & _ & _ & Len & Roots & Sites & _ & _ & Kind).
  unfold save_input,layout_ok,count. now rewrite Th,Ow,Sl,Len,Roots,Sites,Kind,All,Own.
Qed.
Lemma created w v t L m y z : same_site y z -> create_input w v z -> create_reply w v t L m y ->
  recreated w v t L m y.
Proof. intros S (In & _) [R _]. split; [exact (same_input _ _ _ S In)|unfold create_core in R; tauto]. Qed.
Lemma captured_by w v t z : capture_input w v z -> capture_reply w v t z -> captured w v t z.
Proof. unfold capture_input,capture_reply,captured. tauto. Qed.
Lemma restored_by w v t z n : all_intact w v -> registered w v z -> jump_reply w v t z n -> restored w v t z n.
Proof.
  intros Whole Reg (P & C & A & Rs & O & Org & Lim & Cells & Law & Trim & Keep & _).
  unfold restored. repeat (split; [first [assumption|split; [exact Reg|exact (Whole _ Reg)]]|]).
  intros y Y. apply (Keep y Y). apply Whole. exact (proj1 (proj1 (Trim y) Y)).
Qed.
Lemma create_part w v t L m z : recreated w v t L m z -> create_core w v t L m z.
Proof. unfold recreated,create_core. tauto. Qed.
Lemma capture_part w v t z : captured w v t z -> heap_unchanged w v t -> capture_reply w v t z.
Proof. unfold captured,capture_reply. tauto. Qed.
Lemma jump_part w v t z n : restored w v t z n -> heap_kept w v t -> jump_reply w v t z n.
Proof. unfold restored,jump_reply,jump_writes,cell_bytes. intuition. Qed.
(** The program's promise about the hidden cells holds when the runtime has
    just copied them. It survives any step that leaves them alone, and any
    step that fills a cell that was zero. *)
Lemma hidden_copied w v t L m z : recreated w v t L m z -> hidden_ready t z.
Proof.
  intros R i [_ Lt]. right. assert (Copy : map (rd t) (cells z) = lowers z) by (unfold recreated in R; tauto).
  assert (E : nth_error (cells z) i = Some (owner z+16+8*Z.of_nat i)).
  { unfold cells. rewrite nth_error_map,nth_error_seq. destruct (Nat.ltb_spec i (List.length (lowers z))); [reflexivity|lia]. }
  symmetry. apply nth_error_nth. rewrite <- Copy. now rewrite nth_error_map,E.
Qed.
Lemma hidden_kept v t z : (forall i, (List.length (ordinary_cells z) <= i < List.length (lowers z))%nat ->
    let a := owner z+16+8*Z.of_nat i in rd v a = 0 \/ rd t a = rd v a) -> hidden_ready v z -> hidden_ready t z.
Proof.
  intros Step Old i I. destruct (Old i I) as [Zero|Copy]; [now left|].
  destruct (Step i I) as [Empty|Same]; [left; congruence|right; congruence].
Qed.
Lemma same_refl z : same_site z z.
Proof. repeat split. Qed.
Lemma whole_after_create w v t loan m z : others_intact w v z -> recreated w v t loan m z -> all_intact w t.
Proof.
  intros Others (_ & _ & _ & _ & [[_ Good] _] & _ & Same & Keep & Fresh & _) y Y.
  destruct (Z.eq_dec (slot y) (slot z)) as [E|D]; [rewrite (Fresh y Y E); exact Good|].
  pose proof (proj1 (Same y D) Y) as Was. exact (Keep y (conj Was (Others y Was D)) D).
Qed.
Lemma whole_after_capture w v t z : others_intact w v z -> captured w v t z -> all_intact w t.
Proof.
  intros Others (_ & _ & _ & _ & _ & _ & _ & [_ Good] & Reg & Keep) y Y.
  apply Reg in Y. destruct Y as [->|[Was D]]; [exact Good|exact (Keep y (conj Was (Others y Was D)) D)].
Qed.
Lemma whole_after_helper w v t : all_intact w v -> stable w v t -> all_intact w t.
Proof. intros Whole (P & Keep & _) y Y. pose proof (proj1 (P y) Y) as Was. exact (Keep y (conj Was (Whole y Was))). Qed.
Lemma others_after_helper w v t z : others_intact w v z -> stable w v t -> others_intact w t z.
Proof. intros Others (P & Keep & _) y Y D. pose proof (proj1 (P y) Y) as Was. exact (Keep y (conj Was (Others y Was D))). Qed.
Lemma whole_after_jump w v t z n : all_intact w v -> jump_reply w v t z n -> all_intact w t.
Proof.
  intros Whole (_ & _ & _ & _ & _ & _ & _ & _ & _ & Trim & Keep & _) y Y.
  exact (Keep y Y (Whole y (proj1 (proj1 (Trim y) Y)))).
Qed.
(** A registered buffer leaves its slot nonzero. *)
Lemma occupied_nonzero w v z : registry_law w -> registered w v z -> 0 < addr (ident z) -> rd v (slot z) <> 0.
Proof. intros L Reg Pos. rewrite (occupied _ L _ _ Reg). lia. Qed.
(** The program describes the site, and the memory after the reply fixes
    the rest. The runtime therefore has one destination to answer with. *)
Lemma one_reply w v t L m y z : registry_law w -> same_site y z -> recreated w v t L m y -> recreated w v t L m z -> y = z.
Proof.
  intros Laws Same Y Z.
  assert (Id : ident y = ident z).
  { pose proof Same as (_ & _ & Slot & _).
    destruct Y as (_ & Gy & _ & _ & [[_ (_ & Ay & _)] _] & _), Z as (_ & Gz & _ & _ & [[_ (_ & Az & _)] _] & _).
    rewrite Slot,Az in Ay.
    destruct Gy as [(_ & Ey & _ & Fy)|(a & Ra & Sa & Ia & _)], Gz as [(_ & Ez & _ & Fz)|(b & Rb & Sb & Ib & _)].
    - destruct (ident y), (ident z). cbn in *. congruence.
    - contradiction (Fy b Rb). now rewrite Ib.
    - contradiction (Fz a Ra). now rewrite Ia.
    - rewrite <- Ia,<- Ib. f_equal. apply (one_registered _ Laws v a b Ra Rb). congruence. }
  assert (Low : lowers y = lowers z).
  { assert (Cy : map (rd t) (cells y) = lowers y) by (unfold recreated in Y; tauto).
    assert (Cz : map (rd t) (cells z) = lowers z) by (unfold recreated in Z; tauto).
    now rewrite <- Cy,<- Cz,(proj1 (same_cells _ _ Same)). }
  destruct Y as (_ & _ & _ & _ & [_ ((Ny & Ry) & Dy & _)] & _), Z as (_ & _ & _ & _ & [_ ((Nz & Rz) & Dz & _)] & _).
  unfold depth in Dy,Dz. destruct Same as (Th & A1 & A2 & A3 & A4 & _ & _ & A5 & A6 & A7 & A8).
  destruct y, z. cbn in *. subst. reflexivity.
Qed.
(** A token without a buffer asks nothing of the program. *)
Lemma missing_input w v : (forall z, ~ resolve w v (target_word v) z) -> jump_input w v.
Proof. intros No _ z R. contradiction (No z R). Qed.
