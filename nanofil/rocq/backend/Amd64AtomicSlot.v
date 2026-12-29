(** An atomic pointer helper may read both words from a box.
    An ordinary load always reads the address from the object.
    To give both loads the same IR value, the primary address and
    the boxed address must agree whenever a box is present.

    We describe a single slot while the object is stable. The
    statements here do not cover interference from another thread
    or prove that the runtime implements an atomic instruction. *)

From Stdlib Require Import ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory.
From Nanofil Require Ops Validate.
From Backend Require Import Layout Plan Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Frame Amd64Layout Amd64Access Amd64Aux Amd64Shadow
  Amd64Flight Amd64Origin.
Local Open Scope Z_scope.

(** ## The two words of the pointer

    Every word the helper reads must be mapped and separate from
    the caller's frame. This keeps the call's [[origin]] and the
    slots that receive the result apart from the pointer in memory. *)

Definition outside_word cx s a :=
  0 <= a < size_modulus S64 /\ accessible S64 a s = true /\
  (a + 8 <= regs s RBP - cx_size cx \/ regs s RBP <= a).

(** The object's [[aux]] array can be absent, hold a plain [[lower]]
    bound, or point to a box. A tagged entry points one byte past
    the start of its box. *)
Definition atomic_shadow cx s base a addr lower :=
  let aux := aux_address (bytes s) base in
  outside_word cx s (base - 8) /\
  if aux =? 0 then lower = 0
  else let slot := aux + (a - base) in
       let entry := read_at S64 (bytes s) slot in
       outside_word cx s slot /\
       if entry mod 2 =? 0 then lower = entry
       else let box := entry - 1 in
            outside_word cx s box /\ read_at S64 (bytes s) box = addr /\
            outside_word cx s (box + 8) /\ read_at S64 (bytes s) (box + 8) = lower.

Definition atomic_pair cx s base a addr lower :=
  outside_word cx s a /\ read_at S64 (bytes s) a = addr /\
  atomic_shadow cx s base a addr lower.

(** A plain load can read the same address and lower bound. It
    only consults the second word of a box. *)
Lemma atomic_pair_plain cx s base a addr lower :
  atomic_pair cx s base a addr lower ->
  read_at S64 (bytes s) a = addr /\ shadow_at s base a lower.
Proof.
  intros [_ [Address [[_ [Mapped _]] Entry]]].
  split; [exact Address|]. split; [exact Mapped|].
  destruct (aux_address (bytes s) base =? 0); [exact Entry|].
  destruct Entry as [[Range [Map _]] Value].
  split; [exact Range|]. split; [exact Map|].
  unfold entry_lower. destruct (read_at S64 (bytes s) _ mod 2 =? 0); [exact Value|].
  destruct Value as [_ [_ [[R [M _]] V]]]. auto.
Qed.

(** ## Writes to the caller's frame

    The origin store runs before the helper call. The destination
    stores run after it. Neither can change a word of the pointer,
    its shadow entry or the two words of its box. *)

Definition keeps_outside_words cx s t :=
  forall a, outside_word cx s a ->
    outside_word cx t a /\ read_at S64 (bytes t) a = read_at S64 (bytes s) a.

(** The origin occupies one word inside the record, even when the
    frame has no roots. *)
Lemma origin_keeps_words cx s origin t :
  origin_layout cx -> origin_saved cx s origin t -> keeps_outside_words cx s t.
Proof.
  intros [Layout _] [R [M [B _]]] a Word. split.
  - unfold outside_word, accessible. now rewrite R, M.
  - destruct Word as [_ [_ Apart]]. rewrite B. apply read_write_at_apart.
    cbn. unfold origin_address, eight. lia.
Qed.

(** The compiler assigns both slots of a pointer result inside
    the frame. Either slot can share space with an old temporary. *)
Lemma flight_keeps_words cx s t d off root addr lower :
  slots_laid_out cx ->
  slot cx (KTmp d) = Some off -> slot cx (KLower (KTmp d)) = Some root ->
  regs t RBP = regs s RBP -> mapped t = mapped s ->
  bytes t = flight_bytes s off root addr lower -> keeps_outside_words cx s t.
Proof.
  intros Layout P Q R M B a Word. split.
  - unfold outside_word, accessible. now rewrite R, M.
  - destruct Word as [_ [_ Apart]].
    pose proof (Layout _ _ P). pose proof (Layout _ _ Q).
    rewrite B. unfold flight_bytes.
    rewrite !read_write_at_apart by (cbn; unfold slot_address; lia).
    reflexivity.
Qed.

(** The header selects the same shadow cell after a frame write.
    If that cell points to a box, the same tag still selects the
    same two words. *)
Lemma atomic_pair_kept cx s t base a addr lower :
  keeps_outside_words cx s t -> atomic_pair cx s base a addr lower ->
  atomic_pair cx t base a addr lower.
Proof.
  intros Keep [Data [Value [Header Shadow]]].
  destruct (Keep _ Data) as [Dt Read].
  destruct (Keep _ Header) as [Ht Aux].
  split; [exact Dt|]. split; [now rewrite Read|]. split; [exact Ht|].
  unfold aux_address in Shadow |- *. rewrite Aux.
  destruct (read_at S64 (bytes s) (base - 8) mod 2 ^ 48 =? 0); [exact Shadow|].
  destruct Shadow as [Cell Entry]. destruct (Keep _ Cell) as [Ct Tag].
  split; [exact Ct|]. rewrite Tag.
  destruct (read_at S64 (bytes s) _ mod 2 =? 0); [exact Entry|].
  destruct Entry as [Box [Addr [Next Base]]].
  destruct (Keep _ Box) as [Bt B]. destruct (Keep _ Next) as [Nt N].
  split; [exact Bt|]. split; [now rewrite B|]. split; [exact Nt|]. now rewrite N.
Qed.

(** ## Reading a value back after a store

    The IR store updates primary bytes and the shadow map. We
    relate the single machine slot to those two updates, so the
    next pointer load can start from the same representation. *)

(** The stable-slot proofs apply when the IR's primary bytes still
    agree with its atomic address. A scalar overwrite can break this
    agreement even without a second thread. *)
Definition stable_shadow cx s m base a addr lower :=
  atomic_addr m a = load_bytes m a 8 /\ atomic_shadow cx s base a addr lower.

Definition atomic_slot cx s m base a symbols :=
  atomic_addr m a = load_bytes m a 8 /\
  atomic_pair cx s base a (load_bytes m a 8) (native_lower symbols (aux_at m a)).

Lemma stable_read m a : atomic_addr m a = load_bytes m a 8 ->
  Ops.pointer_load_effects m a Validate.atomic_load_effects =
    Some (mkPtr (load_bytes m a 8) (aux_at m a)).
Proof. intro Same. rewrite <- Same. reflexivity. Qed.

(** The address fits a machine word. The eight bytes written by
    [store_bytes] therefore reconstruct it without truncation. *)
Local Lemma stored_address m a addr :
  0 <= addr < size_modulus S64 ->
  load_bytes (store_bytes m a 8 addr) a 8 = addr.
Proof.
  intro Range.
  change 8 with (Z.of_nat (size_bytes S64)).
  rewrite <- read_at_load_bytes.
  - change (read_at S64 (write_at S64 (m_bytes m) a addr) a = addr).
    now rewrite read_write_at_same, wrap_small.
  - intros i I. rewrite <- write_at_store_bytes. unfold write_at.
    rewrite write_bytes_inside by exact I. apply Z.mod_pos_bound. lia.
Qed.

(** Both stores write the same bytes and [[lower]]. Only the atomic
    store leaves a boxed address for later atomic reads. *)
Theorem atomic_write_readback cx t m base a c x symbols :
  access_res m a c 8 Write 8 = Some ok ->
  0 <= ptr_addr x < size_modulus S64 ->
  atomic_pair cx t base a (ptr_addr x) (native_lower symbols (ptr_cap x)) ->
  exists m',
    (exists plain, Ops.store_res Wp m a c (WPtr x) = Some (ok,plain) /\
      m_bytes plain = m_bytes m' /\ m_aux plain = m_aux m') /\
    Ops.pointer_store_effects a x m Validate.atomic_store_effects = Some m' /\
    Ops.pointer_load_effects m' a Validate.atomic_load_effects = Some x /\
    atomic_slot cx t m' base a symbols.
Proof.
  intros Success Range Pair.
  set (m' := store_atomic m a x).
  assert (Addr : load_bytes m' a 8 = ptr_addr x) by (exact (stored_address m a _ Range)).
  assert (Box : atomic_addr m' a = ptr_addr x).
  { unfold m', atomic_addr. cbn [store_atomic atomic_address]. rewrite Z.eqb_refl.
    change (0 <= ptr_addr x < 2^64) in Range. rewrite Z.mod_mod by lia. now apply Z.mod_small. }
  assert (Cap : aux_at m' a = ptr_cap x).
  { unfold m', aux_at. cbn [store_atomic m_aux]. now rewrite Z.eqb_refl. }
  exists m'. split.
  - unfold Ops.store_res. cbn [width_bytes]. rewrite Success. eexists. repeat split; reflexivity.
  - split; [reflexivity|]. split.
    + change (Some (mkPtr (atomic_addr m' a) (aux_at m' a)) = Some x).
      rewrite Box, Cap. now destruct x.
    + unfold atomic_slot. rewrite Box, Addr, Cap. now split.
Qed.
