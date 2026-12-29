(** A checked store must leave the headers of other objects
    alone. Otherwise one permitted write could enlarge the next
    object's bounds. We relate all native headers to the IR at
    once and prove that the relationship survives a payload
    transfer. Neither the payload bytes nor the other registers
    need to stay the same. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Checks Amd64Access Amd64Flow Amd64Guarded Amd64Procedure
  Amd64NativeHeader Amd64NativePolicy Amd64NativeTransfer Amd64NativeObject.
Local Open Scope Z_scope.

(** ## The objects of a native heap

    The region table gives the upper bound and lifetime. Native
    objects also carry a read-only bit. All visible capabilities
    for the same object must agree on this bit. Different objects
    occupy disjoint intervals, each including its own header. *)

Definition separate_objects m :=
  forall base reg other obj,
    object_region base (m_regions m) = Some reg ->
    object_region other (m_regions m) = Some obj ->
    base <> other ->
    Z.max (addr base) (r_end reg) <= addr other - 16 \/ Z.max (addr other) (r_end obj) <= addr base - 16.

Definition represents_headers m (ro : oid -> bool) s :=
  forall base reg,
    object_region base (m_regions m) = Some reg ->
    header_at (set_reg S64 RCX (addr base) s) (addr base) reg (ro base).

Inductive native_root m (ro : oid -> bool) : Z -> cap -> Prop :=
| EmptyRoot : native_root m ro 0 CNone
| RegionRoot base reg : object_region base (m_regions m) = Some reg ->
    native_root m ro (addr base) (object_cap base (ro base)).

Lemma headers_at_operand m ro s v base c :
  represents_headers m ro s -> native_root m ro base c ->
  bytes v = bytes s -> mapped v = mapped s ->
  get_reg S64 RCX v = base ->
  guard_input v m base c.
Proof.
  intros Headers Root B M L. destruct Root as [|base reg Region].
  - constructor.
  - apply GuardObject with reg; [|exact Region].
    exact (header_reloaded s v _ _ _ B M L (Headers _ _ Region)).
Qed.

Definition outside_headers m p n :=
  forall b obj, object_region b (m_regions m) = Some obj ->
    p + n <= addr b - 16 \/ addr b <= p.

Lemma payload_misses_headers m base reg p n :
  separate_objects m ->
  object_region base (m_regions m) = Some reg ->
  addr base <= p -> p + n <= r_end reg ->
  outside_headers m p n.
Proof.
  intros Apart Here Lo Hi b obj Found.
  destruct (oid_eqb base b) eqn:E; [apply oid_eqb_eq in E; subst b; now right|apply oid_eqb_neq in E; rename E into Different].
  destruct (Apart _ _ _ _ Here Found Different); [left|right]; lia.
Qed.

(** ## Changing memory outside the headers

    A stack spill can use this rule as well as a store. For a
    spill the frame layout supplies the disjointness. For a
    payload store the bound follows from the guard. *)

Definition same_headers m s t :=
  mapped t = mapped s /\
  forall b obj, object_region b (m_regions m) = Some obj ->
    forall a, addr b - 16 <= a < addr b -> bytes t a = bytes s a.

Lemma header_unchanged s t base reg flag :
  mapped t = mapped s -> (forall a, base - 16 <= a < base -> bytes t a = bytes s a) ->
  header_at (set_reg S64 RCX base s) base reg flag -> header_at (set_reg S64 RCX base t) base reg flag.
Proof.
  intros Map Unchanged Header.
  assert (Upper : read_at S64 (bytes t) (base-16) = read_at S64 (bytes s) (base-16)).
  { apply read_at_agree. intros i Range. apply Unchanged. cbn in Range. lia. }
  assert (Flags : read_at S8 (bytes t) (base-2) = read_at S8 (bytes s) (base-2)).
  { apply read_at_agree. intros i Range. apply Unchanged. cbn in Range. lia. }
  assert (Aux : read_at S64 (bytes t) (base-8) = read_at S64 (bytes s) (base-8)).
  { apply read_at_agree. intros i Range. apply Unchanged. cbn in Range. lia. }
  destruct Header. constructor; try assumption.
  - unfold accessible in *. cbn [mapped set_reg]. now rewrite Map.
  - cbn [bytes set_reg]. now rewrite Upper.
  - unfold accessible in *. cbn [mapped set_reg]. now rewrite Map.
  - cbn [bytes set_reg]. now rewrite Flags.
  - cbn [bytes set_reg]. now rewrite Flags.
  - unfold accessible in *. cbn [mapped set_reg]. now rewrite Map.
  - cbn [bytes set_reg]. now rewrite Aux.
Qed.

Lemma headers_unchanged m ro s t :
  represents_headers m ro s -> same_headers m s t -> represents_headers m ro t.
Proof.
  intros Headers [Map Unchanged] base reg Region.
  exact (header_unchanged s t (addr base) reg _ Map (Unchanged base reg Region) (Headers _ _ Region)).
Qed.

Lemma same_headers_trans m s u t :
  same_headers m s u -> same_headers m u t -> same_headers m s t.
Proof.
  intros [M B] [Map Bytes]. split; [congruence|].
  intros b reg Region a Off. rewrite (Bytes _ _ Region _ Off). now apply (B _ _ Region).
Qed.

Lemma write_misses_headers m s t p n :
  outside_headers m p n -> mapped t = mapped s ->
  (forall a, a < p \/ p + n <= a -> bytes t a = bytes s a) ->
  same_headers m s t.
Proof.
  intros Apart Map Bytes. split; [exact Map|].
  intros b reg Region a Span. apply Bytes. specialize (Apart _ _ Region). lia.
Qed.

(** ## The frame of a payload transfer

    The decoder supplies the width and effective address of
    the instruction. A failed operation has no successor state.
    At a successful operation we recover the same headers for
    all the objects, and even the payloads of other objects
    keep their original contents. *)

Definition permitted_transfer rt h l v m ro base c z operand r al :=
  let p := effective_address operand v in
  let width := Z.of_nat (size_bytes z) in
  access_res m p c width r al = Some ok /\
  outside_headers m p width /\
  (accessible z p v = false -> procedure_step rt h l v = None) /\
  forall action t, procedure_step rt h l v = Some (action,t) ->
    accessible z p v = true /\ action = Continue None /\
    transfer_effect v t z p r /\
    same_headers m v t /\ represents_headers m ro t /\
    forall other obj, object_region other (m_regions m) = Some obj ->
      base <> addr other -> forall a, addr other - 16 <= a < r_end obj ->
        bytes t a = bytes v a.

Theorem transfer_preserves_objects rt h l w v m ro base c z operand r al :
  separate_objects m -> represents_headers m ro v ->
  native_root m ro base c -> get_reg S64 RCX w = base ->
  full_transfer rt h l w v z operand r al ->
  permitted_transfer rt h l v m ro base c z operand r al.
Proof.
  intros Apart Headers Root Base (_ & Address & B & M & Policy & _ & Fault & Step).
  assert (Width : 0 < Z.of_nat (size_bytes z)) by (destruct z; reflexivity).
  pose proof (headers_at_operand _ _ _ _ _ _ Headers Root (eq_sym B) (eq_sym M) Base) as Input.
  pose proof (proj1 (native_permission _ _ _ _ _ _ _ Width Base Input) Policy) as Pass.
  destruct (native_live _ _ _ _ _ _ _ Width Base Input Policy)
    as (i & reg & flag & <- & _ & Region & _ & _ & Lo & Hi).
  rewrite <- Address in Pass, Lo, Hi.
  pose proof (payload_misses_headers _ _ _ _ _ Apart Region Lo Hi) as Clear.
  unfold permitted_transfer. split; [exact Pass|]. split; [exact Clear|].
  split; [exact Fault|]. intros action t Run.
  destruct (Step _ _ Run) as (Mapped & ContinueAt & Effect & Bytes & _).
  split; [exact Mapped|]. split; [exact ContinueAt|].
  assert (Same : transfer_effect v t z (effective_address operand v) r).
  { unfold transfer_effect in *. now rewrite B, M. }
  split; [exact Same|].
  assert (Keep : same_headers m v t).
  { eapply write_misses_headers; [exact Clear|exact (proj1 Same)|].
    exact (transfer_outside _ _ _ _ _ Same). }
  split; [exact Keep|]. split; [exact (headers_unchanged _ _ _ _ Headers Keep)|].
  intros other obj Found Different a Range. rewrite B. apply Bytes.
  specialize (Apart _ _ _ _ Region Found ltac:(congruence)). lia.
Qed.

(** A store changes the IR payload too. We can replace the
    memory in this relation whenever its region table is the
    same, regardless of how the payload and shadow maps change. *)

Lemma same_region_headers m m' ro s :
  m_regions m' = m_regions m ->
  represents_headers m ro s -> represents_headers m' ro s.
Proof.
  intros Regions Headers base reg Found. rewrite Regions in Found. now apply Headers.
Qed.

Lemma same_region_root m m' ro base c :
  m_regions m' = m_regions m -> native_root m ro base c -> native_root m' ro base c.
Proof.
  intros Regions Root. destruct Root as [|base reg Region].
  - constructor.
  - apply RegionRoot with reg. now rewrite Regions.
Qed.
