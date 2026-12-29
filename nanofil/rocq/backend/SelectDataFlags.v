(** The data return checks the free flag and all four special type
    bits before it asks the runtime to copy an object. These bits
    occupy the last two bytes of the [[aux]] word. *)

From Stdlib Require Import Bool ZArith Lia.
From Nanofil Require Import Values Memory.
From Backend Require Import EmitInst Amd64Word Amd64Memory Amd64Machine Amd64Checks SelectFootprint.
Local Open Scope Z_scope.

Lemma high_flags bytes b :
  Z.shiftr (read_at S64 bytes (b-8)) 48 = read_at S16 bytes (b-2).
Proof.
  unfold read_at. change (size_bytes S64) with (6+2)%nat. rewrite read_bytes_split.
  replace (b-8 + Z.of_nat 6) with (b-2) by lia.
  rewrite Z.shiftr_div_pow2 by lia. change (8 * Z.of_nat 6) with 48.
  rewrite Z.mul_comm,Z.div_add,Z.div_small by (try apply read_bytes_range; lia). reflexivity.
Qed.

Lemma low_mask bytes b mask : Z.land (Z.ones 8) mask = mask ->
  Z.land (read_at S16 bytes b) mask = Z.land (read_at S8 bytes b) mask.
Proof.
  intros Mask. rewrite <- Mask at 1. rewrite Z.land_assoc,Z.land_ones by lia.
  exact (f_equal (fun z => Z.land z mask) (eq_sym (read_bytes_prefix 1 2 bytes b ltac:(lia)))).
Qed.

Lemma ordinary_flags v b obj ro : header_at (set_reg S64 RCX b v) b obj ro ->
  (Z.land (read_at S16 (bytes v) (b-2)) 1924 =? 0) = live_bit obj.
Proof.
  intro Header. pose proof (data_tag _ _ _ _ Header) as Tag. rewrite bytes_set_reg in Tag.
  apply (f_equal (fun z => Z.shiftr z 48)) in Tag. cbn beta in Tag.
  rewrite Z.shiftr_land,high_flags in Tag. change (Z.shiftr special_type_mask 48) with 1920 in Tag.
  change 1924 with (Z.lor 4 1920). rewrite Z.land_lor_distr_r,Tag.
  change (Z.shiftr 0 48) with 0. rewrite Z.lor_0_r,low_mask by reflexivity.
  exact (free_mask _ _ _ _ Header).
Qed.

(** A function sets bit 55 of the header word. The first test sees
    that bit in the flag byte, so it never reads the next byte. *)
Lemma function_flags v b : function_header v b ->
  (Z.land (read_at S8 (bytes v) (b-2)) 132 =? 0) = false.
Proof.
  intros (Range & _ & _ & _ & _ & Word).
  rewrite <- low_mask by reflexivity. rewrite <- high_flags,Word,Z.shiftr_div_pow2 by lia.
  rewrite Z.div_add,Z.div_small by lia. reflexivity.
Qed.

Lemma split_flags bytes b :
  (Z.land (read_at S16 bytes (b-2)) 1924 =? 0) =
  ((Z.land (read_at S8 bytes (b-2)) 132 =? 0) && (Z.land (read_at S8 bytes (b-1)) 7 =? 0)).
Proof.
  assert (Hi : Z.shiftr (read_at S16 bytes (b-2)) 8 = read_at S8 bytes (b-1)).
  { unfold read_at. change (size_bytes S16) with (1+1)%nat. rewrite read_bytes_split.
    replace (b-2 + Z.of_nat 1) with (b-1) by lia.
    rewrite Z.shiftr_div_pow2 by lia. change (8 * Z.of_nat 1) with 8.
    rewrite Z.mul_comm,Z.div_add,Z.div_small by (try apply read_bytes_range; lia). reflexivity. }
  change 1924 with (Z.lor 132 1792). rewrite Z.land_lor_distr_r,low_mask by reflexivity.
  apply eq_true_iff_eq. rewrite andb_true_iff,!Z.eqb_eq,Z.lor_eq_0_iff. split.
  - intros [Low High]. split; [exact Low|]. apply (f_equal (fun z => Z.shiftr z 8)) in High.
    cbn beta in High. rewrite Z.shiftr_land,Hi in High. exact High.
  - intros [Low High]. split; [exact Low|]. rewrite <- Hi in High.
    change 7 with (Z.shiftr 1792 8) in High. rewrite <- Z.shiftr_land,Z.shiftr_div_pow2 in High by lia.
    set (x := Z.land _ 1792) in High |- *.
    assert (LowBits : x mod 2^8 = 0).
    { rewrite <- Z.land_ones by lia. unfold x. rewrite <- Z.land_assoc.
      change (Z.land 1792 (Z.ones 8)) with 0. apply Z.land_0_r. }
    pose proof (Z.div_mod x (2^8) ltac:(lia)) as Eq. rewrite High,LowBits in Eq. exact Eq.
Qed.
