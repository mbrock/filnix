(** A full [[check]] reads the upper bound and flags from a native
    object header. The IR reads them from a [[region]]. We show that
    both representations grant exactly the same permission, even
    when no byte of the payload is mapped. This also applies when
    several guards together establish the full bounds. *)

From Stdlib Require Import ZArith Bool Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Checks Amd64Flow Amd64Guarded Amd64NativePolicy
  Amd64NativeHeader.
Local Open Scope Z_scope.

(** ## Reading the object header

    The IR gives a freed object an empty extent. A positive width
    therefore rules out a freed object even when the code does
    not consult the free bit. *)

Lemma header_policy s base reg ro n r al :
  header_at s base reg ro -> 0 < n ->
  (native_policy s None n r al <->
   get_reg S64 RAX s mod al = 0 /\
   base <= get_reg S64 RAX s /\
   get_reg S64 RAX s + n <= r_end reg /\
   (r = Write -> ro = false)).
Proof.
  intros H N. pose proof (lower_range _ _ _ _ H) as Range.
  assert (Field : forall d, -16 <= d < 0 ->
    effective_address (mkAddress RCX d) s = base + d).
  { intros d Off. unfold effective_address. cbn [address_base address_displacement].
    rewrite (lower_reg _ _ _ _ H). apply wrap_small. change (0 <= base + d < 2 ^ 64). lia. }
  unfold native_policy, native_base, native_upper, native_flags.
  cbn zeta. rewrite (lower_reg _ _ _ _ H), !Field by lia.
  change (base + -16) with (base - 16). change (base + -2) with (base - 2).
  rewrite (end_mapped _ _ _ _ H), (end_word _ _ _ _ H), (flags_mapped _ _ _ _ H).
  rewrite <- (Z.eqb_eq (Z.land _ 6) 0), (write_mask _ _ _ _ H).
  split.
  - intros (A & [_ L] & _ & U & W). repeat split; try assumption.
    intros ->. destruct (W eq_refl) as [_ Mask].
    apply andb_true_iff in Mask. exact (proj1 (negb_true_iff _) (proj2 Mask)).
  - intros (A & L & U & W). repeat split; try assumption; try lia.
    destruct r; try discriminate. rewrite (W eq_refl).
    unfold live_bit. destruct (r_life reg) eqn:Life; [reflexivity|].
    rewrite (freed_end _ _ _ _ H Life) in U. lia.
Qed.

(** ## The permission at an operand

    The [[capability]] can be null or refer to a read-only or
    writable object. Its lower word must be the one in [%rcx].
    We need no assumption on the source of the address in [%rax]. *)

Theorem native_permission s m base c n r al :
  0 < n -> get_reg S64 RCX s = base -> guard_input s m base c ->
  (native_policy s None n r al <->
   access_res m (get_reg S64 RAX s) c n r al = Some ok).
Proof.
  intros N Base Input. destruct Input as [|base reg ro Header Region].
  - split; [intros [_ [[Nonzero _] _]]; contradiction|discriminate].
  - rewrite (header_policy _ _ _ _ _ _ _ Header N).
    remember ((addr base <=? get_reg S64 RAX s) && (get_reg S64 RAX s + n <=? r_end reg))
      as inside eqn:Bounds.
    remember (get_reg S64 RAX s mod al =? 0) as aligned eqn:Align.
    assert (B : inside = true <-> addr base <= get_reg S64 RAX s /\
      get_reg S64 RAX s + n <= r_end reg).
    { rewrite Bounds, andb_true_iff, !Z.leb_le. reflexivity. }
    assert (A : aligned = true <-> get_reg S64 RAX s mod al = 0).
    { rewrite Align. apply Z.eqb_eq. }
    rewrite <- A, <- (and_assoc (_ <= _) (_ <= _) _), <- B.
    destruct ro, r; unfold access_res, cap_access_res, object_cap;
      rewrite Region; unfold readonly_access_res, aligned_res;
      rewrite <- Bounds; try rewrite <- Align;
      destruct inside, aligned; intuition congruence.
Qed.

(** ## Retaining the representation

    A store can change payload bytes while leaving a [[lower|header]]
    in place. Comparing just those sixteen bytes and the mapping
    suffices to use the same region at the next operand. *)

Lemma preserved_input s t m base c :
  get_reg S64 RCX t = get_reg S64 RCX s ->
  header_preserved s t -> guard_input s m base c -> guard_input t m base c.
Proof.
  intros Lower Keep Input. destruct Input as [|base reg ro Header Region].
  - constructor.
  - apply GuardObject with reg; [|exact Region].
    pose proof (lower_range _ _ _ _ Header) as Range.
    pose proof (lower_reg _ _ _ _ Header) as Base.
    assert (Large : 16 <= get_reg S64 RCX s) by lia.
    pose proof (header_read _ _ S64 (-16) Large Keep ltac:(lia) ltac:(cbn; lia)) as Upper.
    pose proof (header_read _ _ S8 (-2) Large Keep ltac:(lia) ltac:(cbn; lia)) as Flags.
    pose proof (header_read _ _ S64 (-8) Large Keep ltac:(lia) ltac:(cbn; lia)) as Aux.
    unfold effective_address in Upper, Flags, Aux.
    cbn [address_base address_displacement] in Upper, Flags, Aux.
    pose proof (get_reg_range S64 RCX s).
    rewrite Base, wrap_small in Upper, Flags, Aux by lia.
    change (addr base + -8) with (addr base - 8) in Aux.
    change (addr base + -16) with (addr base - 16) in Upper.
    change (addr base + -2) with (addr base - 2) in Flags.
    destruct Keep as [Map _]. destruct Header. constructor; try assumption.
    + congruence.
    + unfold accessible in *. now rewrite Map.
    + now rewrite Upper.
    + unfold accessible in *. now rewrite Map.
    + now rewrite Flags.
    + now rewrite Flags.
    + unfold accessible in *. now rewrite Map.
    + now rewrite Aux.
Qed.

Lemma preserved_reverse s t :
  get_reg S64 RCX s = get_reg S64 RCX t ->
  header_preserved s t -> header_preserved t s.
Proof.
  intros Same [Map Bytes]. split; [symmetry; exact Map|].
  intros d Off. specialize (Bytes d Off). unfold effective_address in *.
  cbn [address_base address_displacement] in *. rewrite Same in Bytes. symmetry. exact Bytes.
Qed.

(** A nonempty span belongs to a live region. In particular,
    no choice of address can pass with a null capability or a
    header representing a freed object. *)

Theorem native_live s m base c n r al :
  0 < n -> get_reg S64 RCX s = base -> guard_input s m base c ->
  native_policy s None n r al ->
  exists i reg ro, addr i = base /\ c = object_cap i ro /\ object_region i (m_regions m) = Some reg /\
    r_life reg = Live /\ (r = Write -> ro = false) /\
    base <= get_reg S64 RAX s /\ get_reg S64 RAX s + n <= r_end reg.
Proof.
  intros N Base Input Pass. destruct Input as [|base reg ro Header Region].
  - destruct Pass as [_ [[Nonzero _] _]]. contradiction.
  - destruct (proj1 (header_policy _ _ _ _ _ _ _ Header N) Pass) as (_ & L & U & W).
    exists base,reg,ro. repeat split; try assumption.
    destruct (r_life reg) eqn:Life; [reflexivity|].
    rewrite (freed_end _ _ _ _ Header Life) in U. lia.
Qed.
