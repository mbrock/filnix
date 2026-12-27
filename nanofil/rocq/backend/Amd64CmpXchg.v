(** Integer [[cas|compare-and-exchange]] compares only the bytes
    at the width of the object. For example, a byte comparison
    ignores every bit of the expected value above bit seven.
    The emitted code extends the old value to the result class
    after the comparison, whether or not the store took place.

    We start with the checked address in [%rdx], the expected value
    in [%rax] and the replacement in [%rcx]. The locked instruction
    is one step of the sequential machine. This proof does not model
    interleavings with other threads. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Nanofil Require Import Term Syntax Values Memory.
From Nanofil Require Ops.
From Backend Require Import Asm Plan Layout EmitOps EmitInst Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Total Amd64Frame Amd64Checks Amd64Flow Amd64RawLoad.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The comparison

    A comparison reads the same bytes as a load of the same type.
    The accumulator gives the left operand of the subtraction that
    sets the flags. The zero flag therefore tells the caller whether
    the old value matched the low bits of the expected one. *)

Definition integer_cas t k :=
  match t with
  | CasL => integer_load LdL k
  | CasNarrow nt => integer_load (LdNarrow nt) k
  | CasP => None
  end.

Definition cas_value t k old :=
  match t with
  | CasNarrow nt => loaded_integer (LdNarrow nt) k old
  | _ => old
  end.

Definition cas_extension t k :=
  match t with
  | CasNarrow nt => match ext_op nt k with Some _ => ext_insn nt k | None => [] end
  | _ => []
  end.

Local Lemma difference_zero z x y :
  0 <= x < size_modulus z -> 0 <= y < size_modulus z ->
  (wrap z (x - y) =? 0) = (y =? x).
Proof.
  intros X Y. apply Bool.eq_true_iff_eq. rewrite !Z.eqb_eq. split.
  - intro E. apply (f_equal (fun v => wrap z (v + y))) in E.
    rewrite wrap_add_l, Z.sub_simpl_r, Z.add_0_l, !wrap_small in E by assumption.
    symmetry. exact E.
  - intros ->. rewrite Z.sub_diag. apply wrap_small. pose proof (size_modulus_pos z). lia.
Qed.

(** The suffix, source register and memory operand must all decode.
    If any byte is unmapped, the machine cannot execute the line. *)
Lemma locked_step rt h t k z suffix src s :
  integer_cas t k = Some z -> cas_operand t = Some (suffix, src) ->
  let a := get_reg S64 RDX s in
  flow_step rt h (ins "lock cmpxchg" suffix [reg src; mem 0 "rdx"]) s =
    if accessible z a s then Some (None, cmpxchg_state h z a RCX s, []) else None.
Proof.
  intros Width Oper a.
  assert (Addr : effective_address (mkAddress RDX 0) s = a).
  { unfold effective_address, a. rewrite Z.add_0_r. apply wrap_wrap. }
  rewrite <- Addr. destruct t as [| |[]], k; cbn [integer_cas integer_load] in Width;
    try discriminate; injection Width as <-; injection Oper as <- <-; reflexivity.
Qed.

(** On success the accumulator already contains the old low bits.
    In particular a successful 32-bit comparison need not clear
    the high half of [%rax]. When there is no extension instruction,
    the preceding operand load must have cleared it. *)
Lemma cmpxchg_result h z a s :
  let old := read_at z (bytes s) a in
  let hit := old =? get_reg z RAX s in
  let u := cmpxchg_state h z a RCX s in
  get_reg z RAX u = old /\
  ((z = S64 \/ z = S32) -> get_reg S64 RAX s = get_reg z RAX s ->
    get_reg S64 RAX u = old) /\
  flags u ZF = hit /\
  bytes u = (if hit then write_at z (bytes s) a (get_reg z RCX s) else bytes s) /\
  mapped u = mapped s /\ (forall g, g <> RAX -> regs u g = regs s g).
Proof.
  intros old hit u.
  assert (Range : 0 <= old < size_modulus z) by apply read_at_range.
  assert (Flag : flags u ZF = hit).
  { change ((wrap z (get_reg z RAX s - old) =? 0) = hit).
    exact (difference_zero _ _ _ (get_reg_range _ _ _) Range). }
  unfold u, cmpxchg_state. fold old hit.
  destruct hit eqn:Match.
  - apply Z.eqb_eq in Match. repeat split; try reflexivity.
    + now rewrite get_reg_set_flags, get_reg_set_bytes.
    + intros _ W. now rewrite get_reg_set_flags, get_reg_set_bytes, W.
    + exact Flag.
  - repeat split; try reflexivity.
    + rewrite get_reg_set_flags, get_set_reg_same by lia. now apply wrap_small.
    + intros [-> | ->] _; rewrite get_reg_set_flags.
      * rewrite get_set_reg_same by lia. now apply wrap_small.
      * rewrite get_64_set_32. now apply wrap_small.
    + exact Flag.
    + intros. rewrite regs_set_flags. now apply regs_set_reg_other.
Qed.

(** ## Extending the result

    The same signed and unsigned moves implement ordinary loads
    and the final extension of a narrow exchange. When the register
    already has the desired width, the emitter can omit the move. *)

Lemma cas_extension_correct t k z s hs old :
  integer_cas t k = Some z -> 0 <= old < size_modulus z ->
  get_reg z RAX s = old ->
  (class_size k = Some z -> get_reg S64 RAX s = old) ->
  exists u, run_check hs (cas_extension t k) s = Some (None,u) /\
    get_reg S64 RAX u = cas_value t k old /\ flags u = flags s /\
    bytes u = bytes s /\ mapped u = mapped s /\
    (forall g, g <> RAX -> regs u g = regs s g).
Proof.
  intros Width Range Low Full. destruct t as [| |nt]; [|discriminate|].
  - exists s. repeat split; try reflexivity.
    destruct k; try discriminate Width. injection Width as <-. exact Low.
  - pose proof (load_result (LdNarrow nt) k z old Width Range) as Value.
    cbn [cas_value]. rewrite <- Value.
    destruct (ext_op nt k) eqn:Ext.
    + set (dst := load_target (LdNarrow nt) k).
      set (v := load_source (LdNarrow nt) k z old).
      exists (set_reg dst RAX v s). split.
      * unfold v, dst. rewrite <- Low.
        destruct nt, k; cbn [integer_cas integer_load] in Width;
          try discriminate; injection Width as <-; reflexivity.
      * repeat split; try reflexivity.
        -- assert (D : dst = S32 \/ dst = S64)
             by (unfold dst; destruct nt, k; cbn [load_target]; auto).
           destruct D as [-> | ->]; [apply get_64_set_32|apply get_set_reg_same; lia].
        -- intros. now apply regs_set_reg_other.
    + exists s. destruct nt, k; cbn [integer_cas integer_load] in Width;
        try discriminate; injection Width as <-; repeat split; try reflexivity;
        rewrite Full by reflexivity; symmetry; now apply wrap_small.
Qed.

Definition cas_bytes_after z b a (hit : bool) new :=
  if hit then write_at z b a (wrap z new) else b.

(** The two input moves have already reduced the operands to the
    class width. The locked instruction can use fewer bits than
    that, in which case both the comparison and the replacement
    use the narrower width. The final extension preserves the
    zero flag from the comparison. *)
Theorem locked_cas_correct rt hs t k z suffix src s ev nv :
  integer_cas t k = Some z -> cas_operand t = Some (suffix, src) ->
  get_reg S64 RAX s = ev -> get_reg S64 RCX s = nv ->
  (class_size k = Some z -> wrap z ev = ev) ->
  let a := get_reg S64 RDX s in
  accessible z a s = true ->
  let old := read_at z (bytes s) a in
  let hit := old =? wrap z ev in
  exists u, run_flow rt hs
    (ins "lock cmpxchg" suffix [reg src; mem 0 "rdx"] :: cas_extension t k) s =
    Some (None,u,[]) /\
    get_reg S64 RAX u = cas_value t k old /\ flags u ZF = hit /\
    bytes u = cas_bytes_after z (bytes s) a hit nv /\ mapped u = mapped s /\
    (forall g, g <> RAX -> regs u g = regs s g).
Proof.
  intros Width Oper Expected New Fit a Access old hit.
  pose proof (cmpxchg_result (hs O) z a s) as [Low [Wide [Flag [Data [Map Other]]]]].
  assert (E : get_reg z RAX s = wrap z ev).
  { rewrite <- Expected. unfold get_reg. symmetry. apply wrap_narrower. destruct z; cbn; lia. }
  assert (N : get_reg z RCX s = wrap z nv).
  { rewrite <- New. unfold get_reg. symmetry. apply wrap_narrower. destruct z; cbn; lia. }
  assert (Full : class_size k = Some z -> get_reg S64 RAX (cmpxchg_state (hs O) z a RCX s) = old).
  { intro K. apply Wide.
    - destruct k; try discriminate K; injection K as <-; auto.
    - now rewrite E, Expected, Fit. }
  destruct (cas_extension_correct t k z _ (fun i => hs (S i)) old Width (read_at_range _ _ _) Low Full)
    as [u [Run [Value [Flags [B [M G]]]]]].
  exists u. split.
  - unfold run_flow. cbn [forward]. rewrite (locked_step _ _ _ _ _ _ _ _ Width Oper).
    fold a. rewrite Access, record_empty. exact (checked_flow _ _ _ _ _ Run).
  - rewrite Flags, B, M, Flag, Data, E, N, Map. repeat split; try assumption.
    intros. now rewrite G, Other by assumption.
Qed.

(** ## The integer operation in the IR

    The interpreter checks write permission and alignment even when
    the comparison fails. Once that check succeeds, the IR and the
    machine use the same test on the expected value. *)

Lemma cas_size t k z :
  integer_cas t k = Some z ->
  Z.of_nat (size_bytes z) = cas_bytes t /\
  exists u, class_size k = Some u /\ size_bits z <= size_bits u.
Proof.
  destruct t as [| |[]], k; cbn [integer_cas integer_load]; intro H;
    try discriminate; injection H as <-; split; try reflexivity.
  all: eexists; split; [reflexivity|cbn; lia].
Qed.

Lemma cas_value_range t k z u old :
  integer_cas t k = Some z -> class_size k = Some u ->
  0 <= old < size_modulus z -> 0 <= cas_value t k old < size_modulus u.
Proof.
  destruct t as [| |[]], k; cbn [integer_cas integer_load];
    intros H K Range; try discriminate; injection H as <-; injection K as <-;
    first [exact Range | apply wrap_range].
Qed.

Lemma integer_cas_ok t k z m a c ev nv :
  integer_cas t k = Some z ->
  let size := Z.of_nat (size_bytes z) in
  access_res m a c size Write size = Some ok ->
  let old := load_bytes m a size in
  Ops.cas_res t k m a c (WInt ev) (WInt nv) =
    Some (RVal (WInt (cas_value t k old)),
          if old =? wrap z ev then store_bytes m a size nv else m).
Proof.
  intros Width size Pass old. unfold old, size in *.
  destruct t as [| |[]], k; cbn [integer_cas integer_load] in Width;
    try discriminate; injection Width as <-;
    cbn in Pass |- *; unfold Ops.cas_res; cbn [cas_bytes narrow_type fst];
    rewrite Pass; destruct (_ =? _); reflexivity.
Qed.
