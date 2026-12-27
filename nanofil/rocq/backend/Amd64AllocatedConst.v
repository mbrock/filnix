(** The register allocator can store an integer constant directly
    through the checked address in `%rax`. A quadword store has room
    for a signed 32-bit immediate. When the constant does not fit,
    the code loads it into `%rdx` first. We show that both sequences
    write the bytes of the IR value. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Nanofil Require Import Syntax.
From Nanofil Require Values Semantics.
From Backend Require Import Asm Plan Layout EmitOps EmitInst Emit Regs Amd64Word
  Amd64Memory Amd64Machine Amd64Step Amd64Asm Amd64Frame Amd64Checks Amd64RawStore
  Amd64Flow Amd64Reload.
From Backend Require Encode RegsProof.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Immediate operands

    A move through `%rax` uses the memory form of the instruction.
    We compare the range accepted by the execution model with the
    range accepted by the encoder for this form. *)

Definition encoder_width (z : size) : Encode.width :=
  match z with
  | S8 => Encode.W8 | S16 => Encode.W16
  | S32 => Encode.W32 | S64 => Encode.W64
  end.

Lemma immediate_store_encodable z n :
  immediate_fits z n = true <->
  exists bs, Encode.mov (encoder_width z)
    [Encode.PImm n; Encode.PMem false (Encode.MBase 0 0 None)] =
    Some (Encode.IBytes bs []).
Proof.
  assert (Range : immediate_fits z n = true <->
      exists v, Encode.imm_norm (encoder_width z) n = Some v).
  { destruct z; cbn [immediate_fits fits_signed encoder_width Encode.imm_norm Encode.fits32];
      match goal with
      | |- _ <-> exists _, (if ?cond then _ else _) = _ => destruct cond eqn:E
      end.
    all: try unfold fits_signed.
    all: rewrite andb_true_iff, Z.leb_le, Z.ltb_lt;
      first [apply andb_true_iff in E; rewrite !Z.leb_le in E |
             apply andb_false_iff in E; rewrite !Z.leb_gt in E];
      split; intros H;
      first [eexists; reflexivity | destruct H as [? H]; discriminate | cbn in *; lia].
  }
  rewrite Range. unfold Encode.mov. cbn [Encode.gpr Encode.has_xmm existsb Encode.xmm Encode.rm_of].
  destruct (Encode.imm_norm _ _); split;
    [intros; eexists; reflexivity | intros; eexists; reflexivity |
     intros [? H]; discriminate | intros [? H]; discriminate].
Qed.

(** In particular, the quadword instruction has a four-byte immediate.
    The processor sign-extends it to recover the signed operand. *)
Lemma immediate_quad_bytes n :
  immediate_fits S64 n = true ->
  Encode.mov Encode.W64 [Encode.PImm n; Encode.PMem false (Encode.MBase 0 0 None)] =
    Some (Encode.IBytes ([72; 199; 0] ++ Encode.le4 n) []) /\
  signed_at S32 n = n.
Proof.
  intro Fit. split.
  - apply immediate_store_encodable in Fit. unfold Encode.mov in Fit |- *.
    cbn [encoder_width Encode.gpr Encode.has_xmm existsb Encode.xmm Encode.rm_of] in Fit |- *.
    unfold Encode.imm_norm in Fit |- *. destruct (Encode.fits32 n); [reflexivity|].
    destruct Fit as [? H]. discriminate.
  - rewrite <- signed_at_wrap. now apply signed_at_of_fits.
Qed.

Local Definition store_suffix (z : size) : string :=
  match z with S8 => "b" | S16 => "w" | S32 => "l" | S64 => "q" end.

Local Definition direct_store (z : size) (n : Z) :=
  [ins "mov" (store_suffix z) [imm n; mem 0 "rax"]].

(** A successful immediate store changes only memory. The range
    check ensures that sign extension preserves the intended value. *)
Local Lemma direct_store_flow rt hs z n s :
  immediate_fits z n = true ->
  accessible z (get_reg S64 RAX s) s = true ->
  run_flow rt hs (direct_store z n) s =
    Some (None, set_bytes (write_at z (bytes s) (get_reg S64 RAX s) n) s, []).
Proof.
  intros Fit Map.
  assert (Addr : effective_address (mkAddress RAX 0) s = get_reg S64 RAX s).
  { unfold effective_address. rewrite Z.add_0_r. apply wrap_wrap. }
  assert (Step : flow_step rt (hs O)
      (ins "mov" (store_suffix z) [imm n; mem 0 "rax"]) s =
      immediate_store (store_suffix z) n (LInt 0) "rax" s).
  { destruct z; reflexivity. }
  unfold run_flow, direct_store. cbn [forward]. rewrite Step.
  unfold immediate_store.
  assert (Suffix : suffix_size (store_suffix z) = Some z) by (destruct z; reflexivity).
  rewrite Suffix.
  change (memory_operand (OMem (LInt 0) "rax")) with (Some (mkAddress RAX 0)).
  cbn beta iota. rewrite Addr, Fit, Map. destruct z; try reflexivity.
  now rewrite (proj2 (immediate_quad_bytes _ Fit)).
Qed.

(** ## Selecting the instruction sequence

    Smaller stores keep only the low bits of the word operand.
    A full quadword may need a second instruction to carry all
    its bits, in which case the code uses a scratch register. *)

Local Definition stores_value rt hs code s z val :=
  exists t, run_flow rt hs code s = Some (None,t,[]) /\
    (forall x, bytes t x = write_at z (bytes s) (get_reg S64 RAX s) val x) /\
    mapped t = mapped s /\ (forall g, g <> RDX -> regs t g = regs s g).

Local Lemma direct_store_correct rt hs s z iv val :
  immediate_fits z iv = true -> wrap z iv = wrap z val ->
  accessible z (get_reg S64 RAX s) s = true ->
  stores_value rt hs (direct_store z iv) s z val.
Proof.
  intros Fit Bits Map. unfold stores_value.
  rewrite (direct_store_flow _ _ _ _ _ Fit Map). eexists.
  split; [reflexivity|]. split; [|split; reflexivity].
  intro x. cbn [bytes set_bytes].
  rewrite <- (write_at_wrap _ _ _ iv x), Bits. apply write_at_wrap.
Qed.

(** When a signed immediate cannot represent the value, the register
    allocator selects the same `movabsq` as the stack emitter. *)
Local Lemma wide_constant rc n :
  integer_immediate false n = None ->
  rload rc (Const n) L "d" = load (rc_cx rc) (Const n) L "d".
Proof.
  unfold integer_immediate. cbn [rload load class_half]. unfold load_const_reg.
  set (v := if n mod two64 >=? two63 then n mod two64 - two64 else n mod two64).
  destruct ((- two31 <=? v) && (v <=? two31 - 1)) eqn:Outside; [discriminate|].
  intros _. apply andb_false_iff in Outside. rewrite !Z.leb_gt in Outside.
  destruct ((0 <=? v) && (v <? two31)) eqn:Pos.
  - rewrite andb_true_iff, Z.leb_le, Z.ltb_lt in Pos. lia.
  - destruct ((- two31 <=? v) && (v <? 0)) eqn:Neg; [|reflexivity].
    rewrite andb_true_iff, Z.leb_le, Z.ltb_lt in Neg. lia.
Qed.

Local Lemma wide_store_correct rt hs cx n s :
  accessible S64 (get_reg S64 RAX s) s = true ->
  stores_value rt hs (load cx (Const n) L "d" ++ store_insn Wl "d") s S64 (wrap S64 n).
Proof.
  intro Map. set (mid := set_reg S64 RDX (wrap S64 n) s).
  assert (Addr : get_reg S64 RAX mid = get_reg S64 RAX s).
  { unfold mid. apply get_set_reg_other. discriminate. }
  assert (Acc : accessible S64 (get_reg S64 RAX mid) mid = true).
  { rewrite Addr. exact Map. }
  unfold stores_value. eexists. split.
  - apply checked_flow. rewrite run_check_app, (constant_address _ _ _ _ "d" RDX eq_refl).
    exact (store_insn_correct Wl _ mid _ eq_refl Acc).
  - split.
    + intro x. rewrite bytes_set_bytes, Addr. unfold mid.
      rewrite get_set_reg_same by reflexivity. now rewrite wrap_wrap.
    + split; [reflexivity|]. intros g Hg. apply regs_set_reg_other, Hg.
Qed.

Local Lemma narrow_store_correct rt hs s z n :
  (z = S8 \/ z = S16) ->
  accessible z (get_reg S64 RAX s) s = true ->
  stores_value rt hs (direct_store z (wrap z n)) s z (wrap S32 n).
Proof.
  intros Small Map. apply direct_store_correct; [| |exact Map].
  - pose proof (wrap_range z n) as Range.
    destruct Small as [->| ->]; unfold immediate_fits;
      rewrite andb_true_iff, Z.leb_le, Z.ltb_lt; cbn in *; lia.
  - rewrite wrap_wrap. symmetry. apply wrap_narrower. destruct Small as [->| ->]; cbn; lia.
Qed.

(** The allocator's immediate selection preserves the low bits.
    Its signed test for a quadword excludes values that would change
    when the processor sign-extends the four immediate bytes. *)
Local Lemma selected_store_correct rt hs s (half : bool) n iv :
  let z := if half then S32 else S64 in
  integer_immediate half n = Some iv ->
  accessible z (get_reg S64 RAX s) s = true ->
  stores_value rt hs (direct_store z iv) s z (wrap z n).
Proof.
  intros z Selected Map. apply direct_store_correct; [| |exact Map].
  - unfold z. unfold integer_immediate in Selected. destruct half.
    + injection Selected as <-. unfold immediate_fits, two31, two32.
      rewrite andb_true_iff, Z.leb_le, Z.ltb_lt.
      pose proof (Z.mod_pos_bound (n + 2147483648) 4294967296 ltac:(lia)). cbn. lia.
    + destruct ((_ <=? _) && (_ <=? _)) eqn:Fit; [|discriminate].
      injection Selected as <-. rewrite andb_true_iff, !Z.leb_le in Fit.
      unfold immediate_fits, fits_signed.
      rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. unfold two31 in Fit. cbn in *. lia.
  - rewrite wrap_wrap. pose proof (RegsProof.imm32_congruent _ _ _ Selected) as Bits.
    unfold z. destruct half; exact Bits.
Qed.

(** No slot is needed for a constant. The store can change only
    the target bytes and the scratch register `%rdx`. *)
Theorem allocated_const_store rt hs rc ge e w k z n val s :
  integer_store_size w = Some z ->
  Semantics.width_value_class w = Some k ->
  Semantics.value_x ge e k (Const n) = Some (Values.WInt val) ->
  accessible z (get_reg S64 RAX s) s = true ->
  exists t, run_flow rt hs (rraw_store rc w (Const n)) s = Some (None,t,[]) /\
    (forall x, bytes t x = write_at z (bytes s) (get_reg S64 RAX s) val x) /\
    mapped t = mapped s /\ (forall g, g <> RDX -> regs t g = regs s g).
Proof.
  intros Zs K X Map.
  destruct w; try discriminate Zs; injection Zs as <-; injection K as <-.
  - rewrite (value_x_constant ge e W S32 _ _ eq_refl X).
    exact (narrow_store_correct rt hs s S8 n (or_introl eq_refl) Map).
  - rewrite (value_x_constant ge e W S32 _ _ eq_refl X).
    exact (narrow_store_correct rt hs s S16 n (or_intror eq_refl) Map).
  - rewrite (value_x_constant ge e W S32 _ _ eq_refl X).
    exact (selected_store_correct rt hs s true n _ eq_refl Map).
  - rewrite (value_x_constant ge e L S64 _ _ eq_refl X).
    cbn [rraw_store width_value_class width_suffix].
    destruct (integer_immediate false n) as [iv|] eqn:Selected.
    + exact (selected_store_correct rt hs s false n iv Selected Map).
    + rewrite (wide_constant _ _ Selected). now apply wide_store_correct.
Qed.
