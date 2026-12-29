(** A [[raw-access|raw access]] may lie between two ranges
    that earlier checks established. The [[validator]] can use
    the lower endpoint of one range and the upper endpoint of
    another. A third check can supply write permission.

    The machine adds offsets modulo the word size. Two small
    offsets can straddle address zero, so we need a bound on
    the size of the common object to infer the order of the
    resulting addresses. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Syntax Values Memory Validate Coverage Chain Runtime.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Checks Amd64ReusedEvidence Amd64NativePolicy
  Amd64NativeHeader Amd64NativeOperand Amd64NativeRenew Amd64NativeReusePolicy.
Local Open Scope Z_scope.

(** ## Arithmetic between two checked ranges

    The validator limits the distance between the outside
    endpoints to half the address space. A wrap between them
    would put the start of the first range at least that far
    above the end of the second. Both ranges have positive
    width, so this cannot happen in an object of at most that
    size. *)

Lemma hull_word_bounds a base bound l1 h1 l2 h2 off size :
  0 <= base -> bound < 2 ^ 64 -> bound - base <= 2 ^ 63 ->
  -2 ^ 62 <= l1 -> h2 <= 2 ^ 62 ->
  l1 < h1 -> l2 < h2 ->
  base <= raw_address a l1 -> raw_address a l1 + (h1-l1) <= bound ->
  base <= raw_address a l2 -> raw_address a l2 + (h2-l2) <= bound ->
  l1 <= off -> off + size <= h2 -> 0 < size ->
  base <= raw_address a off /\ raw_address a off + size <= bound.
Proof.
  intros Nonnegative Word Object Near1 Near2 Width1 Width2
    Low1 High1 Low2 High2 Left Right Positive.
  assert (Divide : forall k, a+k = 2^64 * ((a+k) / 2^64) + raw_address a k).
  { intro k. apply Z.div_mod. lia. }
  pose proof (Divide l1). pose proof (Divide l2).
  assert (Same : (a+l1) / 2^64 = (a+l2) / 2^64) by lia.
  rewrite (raw_address_within a l1 off Left) by lia. lia.
Qed.

(** Without the size bound, an interval from byte sixteen to
    near the top of memory can contain both checked bytes while
    the byte between them wraps to zero. *)
Example wrapped_between_endpoints :
  let a := 2 ^ 64 - 16 in
  let bound := 2 ^ 64 - 1 in
  near_offset 0 = true /\ near_offset 33 = true /\
  16 <= raw_address a 0 /\ raw_address a 0 + 1 <= bound /\
  16 <= raw_address a 32 /\ raw_address a 32 + 1 <= bound /\
  raw_address a 16 = 0.
Proof. vm_compute. intuition discriminate. Qed.

Lemma hull_word_alignment a lo off al aa :
  0 < aa -> (aa | 2 ^ 64) ->
  raw_address a lo mod al = 0 ->
  al mod aa = 0 -> (off - lo) mod aa = 0 ->
  raw_address a off mod aa = 0.
Proof.
  intros Positive Div Aligned Multiple Delta. unfold raw_address in *.
  rewrite (Z.mod_mod_divide _ _ _ Div).
  replace (a + off) with ((a + lo) + (off - lo)) by lia.
  apply aligned_add; [exact Positive| |exact Delta].
  rewrite <- (Z.mod_mod_divide _ _ _ Div).
  exact (aligned_divisor _ _ _ Positive Aligned Multiple).
Qed.

Lemma translated_near p live once l h r :
  In (l,h,r) (translated_spans p live once) ->
  -2 ^ 62 <= l /\ h <= 2 ^ 62.
Proof.
  intros Member. apply in_flat_map in Member as (fa & _ & Found).
  destruct (pointer_distance once (f_p fa) p) as [d|]; [|contradiction].
  cbv zeta in Found.
  destruct (near_offset d && near_offset (f_lo fa + d) && near_offset (f_hi fa + d))
    eqn:Near; [|contradiction].
  destruct Found as [Same|[]]. injection Same as <- <- <-.
  unfold near_offset in Near. rewrite !andb_true_iff, !Z.leb_le in Near. tauto.
Qed.

(** ## The common object

    Each earlier guard can have seen a different register
    state. We express its bounds using the lower word and
    header at the time of the new access. The earlier guard
    can also supply the write test. *)

(** The object invariant of the IR yields the size bound
    whenever the native header represents that object. *)
Lemma header_fits_hull s base reg ro rs :
  header_at s (addr base) reg ro -> object_region base rs = Some reg ->
  objects_fit rs -> upper_word s - get_reg S64 RCX s <= 2 ^ 63.
Proof.
  intros Header Region Fit. specialize (Fit _ _ Region).
  destruct Header as [Lower Range _ Upper _ _ _ _].
  assert (Addr : effective_address (mkAddress RCX (-16)) s = addr base - 16).
  { rewrite <- Lower. apply (header_displacement s 16). lia. }
  unfold upper_word. rewrite Addr, Lower, Upper. lia.
Qed.

Definition checked_interval s a lo hi r :=
  lo < hi /\
  get_reg S64 RCX s <> 0 /\
  get_reg S64 RCX s <= raw_address a lo /\
  accessible S64 (effective_address (mkAddress RCX (-16)) s) s = true /\
  raw_address a lo + (hi-lo) <= upper_word s /\
  (r = Write -> native_flags s 6).

Lemma interval_from_guard old s a lo hi r al :
  native_policy old None (hi-lo) r al ->
  16 <= get_reg S64 RCX old -> header_preserved old s ->
  get_reg S64 RCX s = get_reg S64 RCX old ->
  get_reg S64 RAX old = raw_address a lo -> lo < hi ->
  checked_interval s a lo hi r.
Proof.
  intros [_ [[Nonzero Low] [Mapped [High Flags]]]] Base Keep Lower Address Wide.
  pose proof (header_read _ _ S64 (-16) Base Keep ltac:(lia) ltac:(cbn; lia)) as Upper.
  pose proof (header_read _ _ S8 (-2) Base Keep ltac:(lia) ltac:(cbn; lia)) as Byte.
  unfold checked_interval, upper_word, native_flags, accessible in *.
  cbn zeta in *. unfold effective_address in *.
  cbn [address_base address_displacement] in *.
  rewrite Lower, <- Address, (proj1 Keep), Upper, Byte.
  split; [exact Wide|]. split; [exact Nonzero|]. split; [exact Low|].
  split; [exact Mapped|]. split; [exact High|]. intros ->. now apply Flags.
Qed.

(** ## The access between the endpoints

    We use the same test as the validator to select the
    endpoints. Alignment comes from the proof named in the
    instruction. Only a store needs a witness for the write
    test. *)

Theorem hull_policy s raw q x off need a p lo al live once :
  Validate.raw_access raw = Some (q,x,off,need) ->
  hull_covered raw q p lo al live once = true ->
  get_reg S64 RAX s = raw_address a off ->
  upper_word s - get_reg S64 RCX s <= 2 ^ 63 ->
  raw_address a lo mod al = 0 ->
  (forall l h r, In (l,h,r) (translated_spans p live once) ->
     checked_interval s a l h r) ->
  operand_tests s None x need.
Proof.
  intros Raw Cover Address Object Aligned Spans.
  unfold hull_covered in Cover. rewrite Raw in Cover.
  pose proof (access_size_align_pos x) as [Width Positive].
  pose proof (access_align_divides x) as Div. unfold operand_tests.
  destruct (access_size_align x) as [n aa]. cbn in Width, Positive, Div |- *.
  cbv zeta in Cover. fold (translated_spans p live once) in Cover.
  rewrite !andb_true_iff in Cover.
  destruct Cover as [[[[[[[_ Al] Delta] _] _] Below] Above] Writeable].
  apply Z.eqb_eq in Al, Delta.
  apply existsb_exists in Below as [[[l1 h1] r1] [In1 Left]].
  apply existsb_exists in Above as [[[l2 h2] r2] [In2 Right]].
  apply Z.leb_le in Left, Right.
  destruct (translated_near _ _ _ _ _ _ In1) as [Near1 _].
  destruct (translated_near _ _ _ _ _ _ In2) as [_ Near2].
  destruct (Spans _ _ _ In1) as (Wide1 & Nonzero & Low1 & Mapped & High1 & _).
  destruct (Spans _ _ _ In2) as (Wide2 & _ & Low2 & _ & High2 & _).
  pose proof (proj1 (get_reg_range S64 RCX s)) as Base.
  pose proof (proj2 (read_at_range S64 (bytes s)
    (effective_address (mkAddress RCX (-16)) s))) as Bound.
  destruct (hull_word_bounds _ _ _ _ _ _ _ _ _ Base Bound Object Near1 Near2
    Wide1 Wide2 Low1 High1 Low2 High2 Left Right Width) as [Low High].
  split.
  - rewrite Address. exact (hull_word_alignment _ _ _ _ _ Positive Div Aligned Al Delta).
  - split; [split; [exact Nonzero|now rewrite Address]|]. split; [exact Mapped|].
    split; [now rewrite Address|]. destruct need; [discriminate|]. intros _.
    apply existsb_exists in Writeable as [[[l3 h3] r3] [In3 Write3]].
    destruct r3; [discriminate|].
    destruct (Spans _ _ _ In3) as (_ & _ & _ & _ & _ & Flags). now apply Flags.
Qed.
