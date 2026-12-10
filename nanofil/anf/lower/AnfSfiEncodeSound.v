(** Connecting the structured assembly encoder [Backend.Encode] to the raw
    machine-code decoder [AnfSfiDisasm] closes the trust gap between typed
    assembly lines and the x86-64 bytes executed by hardware. This module
    proves two families of theorems with no extra axioms.

    First, it proves structural soundness properties of
    [AnfSfiDisasm.decode_x86_raw]: every accepted byte sequence decodes to a
    non-[IBad] instruction with a positive byte length bounded by the input
    window. Second, it proves byte-level round-trip agreement between
    [Backend.Encode] and [AnfSfiDisasm] across the SFI instruction forms
    (including register, stack, shadow-root, arena, RIP-relative, branch,
    call, and indirect encodings) and all eleven canonical alignment NOP
    patterns, for arbitrary displacements, immediates, and trailing bytes. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Backend Require Import Asm Encode.
From Anf Require Import AnfSfi AnfSfiDisasm.
Import ListNotations.
Local Open Scope Z_scope.

Arguments Encode.le4 _ : simpl never.
Arguments Encode.byte _ : simpl never.

(** ## Byte, Little-Endian, and Sign-Extension Round-Trips *)

Lemma byte_eq_mod : forall n, Encode.byte n = n mod 256.
Proof.
  intro n. unfold Encode.byte.
  replace 255 with (Z.ones 8) by reflexivity.
  rewrite Z.land_ones by lia. reflexivity.
Qed.

Lemma byte_bounds : forall n, 0 <= Encode.byte n <= 255.
Proof.
  intro n. rewrite byte_eq_mod. pose proof (Z.mod_pos_bound n 256 ltac:(lia)). lia.
Qed.

Lemma byte_ok_byte : forall n, byte_ok (Encode.byte n) = true.
Proof.
  intro n. unfold byte_ok. pose proof (byte_bounds n).
  apply andb_true_iff; split; apply Z.leb_le; lia.
Qed.

Lemma sign_ext8_byte : forall n, -128 <= n <= 127 -> sign_ext8 (Encode.byte n) = n.
Proof.
  intros n Hn. unfold sign_ext8. rewrite byte_eq_mod.
  destruct (Z_lt_ge_dec n 0).
  - assert (Hm : n mod 256 = n + 256).
    { replace n with (n + 256 + (-1) * 256) at 1 by lia.
      rewrite Z_mod_plus_full. apply Z.mod_small. lia. }
    rewrite Hm. destruct (n + 256 <? 128) eqn:E; [apply Z.ltb_lt in E; lia | lia].
  - rewrite Z.mod_small by lia.
    destruct (n <? 128) eqn:E; [reflexivity | apply Z.ltb_ge in E; lia].
Qed.

Lemma wrap32_s8_byte : forall n, -128 <= n <= 127 -> wrap32_s8 (Encode.byte n) = n mod 4294967296.
Proof.
  intros n Hn. unfold wrap32_s8. rewrite sign_ext8_byte by exact Hn.
  replace 4294967295 with (Z.ones 32) by reflexivity.
  rewrite Z.land_ones by lia. reflexivity.
Qed.

Lemma length_le4 : forall n, length (Encode.le4 n) = 4%nat.
Proof. reflexivity. Qed.

Lemma le4_app_read_u32 : forall n tail,
    read_u32_list (Encode.le4 n ++ tail) = Some (n mod 4294967296, tail).
Proof.
  intros n tail.
  unfold Encode.le4, Encode.le_bytes.
  cbn [app read_u32_list].
  repeat rewrite byte_ok_byte. cbn [andb]. f_equal. f_equal.
  repeat rewrite byte_eq_mod.
  repeat rewrite Z.shiftr_div_pow2 by lia.
  change (2 ^ 8) with 256.
  set (q1 := n / 256). set (q2 := q1 / 256). set (q3 := q2 / 256).
  pose proof (Z.div_mod n 256 ltac:(lia)) as H1.
  pose proof (Z.div_mod q1 256 ltac:(lia)) as H2.
  pose proof (Z.div_mod q2 256 ltac:(lia)) as H3.
  pose proof (Z.div_mod q3 256 ltac:(lia)) as H4.
  pose proof (Z.mod_pos_bound n 256 ltac:(lia)).
  pose proof (Z.mod_pos_bound q1 256 ltac:(lia)).
  pose proof (Z.mod_pos_bound q2 256 ltac:(lia)).
  pose proof (Z.mod_pos_bound q3 256 ltac:(lia)).
  set (lo := n mod 256 + 256 * (q1 mod 256 + 256 * (q2 mod 256 + 256 * (q3 mod 256)))).
  assert (Hn : n = lo + (q3 / 256) * 4294967296) by (unfold lo; lia).
  replace (n mod 4294967296) with ((lo + (q3 / 256) * 4294967296) mod 4294967296) by (f_equal; lia).
  rewrite Z_mod_plus_full.
  symmetry. apply Z.mod_small. unfold lo. lia.
Qed.

Lemma le4_cons_read_u32 : forall n tail,
    read_u32_list (Encode.byte n :: Encode.byte (Z.shiftr n 8)
                   :: Encode.byte (Z.shiftr (Z.shiftr n 8) 8)
                   :: Encode.byte (Z.shiftr (Z.shiftr (Z.shiftr n 8) 8) 8) :: tail) =
    Some (n mod 4294967296, tail).
Proof. intros n tail. exact (le4_app_read_u32 n tail). Qed.

Lemma sign_ext32_mod : forall n,
    -2147483648 <= n <= 2147483647 ->
    sign_ext32 (n mod 4294967296) = n.
Proof.
  intros n Hn. unfold sign_ext32.
  destruct (Z_lt_ge_dec n 0).
  - assert (Hm : n mod 4294967296 = n + 4294967296).
    { replace n with (n + 4294967296 + (-1) * 4294967296) at 1 by lia.
      rewrite Z_mod_plus_full. apply Z.mod_small. lia. }
    rewrite Hm. destruct (n + 4294967296 <? 2147483648) eqn:E;
      [apply Z.ltb_lt in E; lia | lia].
  - rewrite Z.mod_small by lia.
    destruct (n <? 2147483648) eqn:E; [reflexivity | apply Z.ltb_ge in E; lia].
Qed.

Lemma imm_norm_W32_range : forall n v,
    Encode.imm_norm W32 n = Some v ->
    -2147483648 <= v <= 2147483647 /\ v mod 4294967296 = n mod 4294967296.
Proof.
  intros n v H. unfold Encode.imm_norm in H.
  destruct ((-2147483648 <=? n) && (n <=? 4294967295)) eqn:E; [| discriminate].
  apply andb_prop in E as [Hlo Hhi]. apply Z.leb_le in Hlo, Hhi.
  inversion H; subst v.
  replace 4294967295 with (Z.ones 32) by reflexivity.
  rewrite Z.land_ones by lia. change (2 ^ 32) with 4294967296.
  pose proof (Z.mod_pos_bound (n + 2147483648) 4294967296 ltac:(lia)).
  split; [lia |].
  destruct (Z_lt_ge_dec n 2147483648).
  - rewrite (Z.mod_small (n + 2147483648)) by lia. f_equal. lia.
  - replace (n + 2147483648) with ((n - 2147483648) + 1 * 4294967296) by lia.
    rewrite Z_mod_plus_full, (Z.mod_small (n - 2147483648)) by lia.
    replace (n - 2147483648 - 2147483648) with (n + (-1) * 4294967296) by lia.
    rewrite Z_mod_plus_full. reflexivity.
Qed.

Lemma gpr_num_roundtrip : forall r, gpr_of_num (num_of_gpr r) = Some r.
Proof. destruct r; reflexivity. Qed.

Lemma num_of_gpr_range : forall r, 0 <= num_of_gpr r <= 15.
Proof. destruct r; simpl; lia. Qed.

Lemma cond_cc_roundtrip : forall c, cond_of_cc (cc_of_cond c) = Some c.
Proof. destruct c; reflexivity. Qed.

(** ## Structural Soundness of [decode_modrm] and [decode_x86_raw] *)

Lemma read_disp_len : forall md bs disp dlen rest,
    read_disp md bs = Some (disp, dlen, rest) ->
    (dlen + length rest = length bs)%nat.
Proof.
  intros md bs disp dlen rest Ed.
  unfold read_disp in Ed.
  destruct md as [| p | p]; [inversion Ed; subst; lia | | discriminate].
  destruct p as [p | p |]; try discriminate.
  - destruct p; try discriminate.
    destruct bs as [| b0 [| b1 [| b2 [| b3 r']]]]; try discriminate.
    cbn [read_u32_list] in Ed.
    destruct (byte_ok b0 && byte_ok b1 && byte_ok b2 && byte_ok b3);
      [inversion Ed; subst; simpl; lia | discriminate].
  - destruct bs as [| d0 r']; [discriminate |].
    destruct (byte_ok d0); [inversion Ed; subst; simpl; lia | discriminate].
Qed.

Lemma decode_modrm_len : forall rx_r rx_x rx_b bs reg rm mlen rest,
    decode_modrm rx_r rx_x rx_b bs = Some (reg, rm, mlen, rest) ->
    (1 <= mlen /\ mlen + length rest = length bs)%nat.
Proof.
  intros rx_r rx_x rx_b bs reg rm mlen rest H.
  destruct bs as [| m r1]; [discriminate |].
  unfold decode_modrm in H.
  destruct (negb (byte_ok m)); [discriminate |].
  destruct (m / 64 =? 3) eqn:E3.
  - destruct rx_x; [discriminate |]. inversion H; subst; simpl; lia.
  - destruct ((m / 64 =? 0) && (m mod 8 =? 5)) eqn:Erip.
    + destruct (rx_x || rx_b); [discriminate |].
      destruct r1 as [| b0 [| b1 [| b2 [| b3 r2]]]]; try discriminate.
      cbn [read_u32_list] in H.
      destruct (byte_ok b0 && byte_ok b1 && byte_ok b2 && byte_ok b3); [| discriminate].
      inversion H; subst; simpl; lia.
    + destruct (m mod 8 =? 4) eqn:Esib.
      * destruct r1 as [| sib r2]; [discriminate |].
        destruct (negb (byte_ok sib)); [discriminate |].
        destruct ((m / 64 =? 0) && (sib mod 8 =? 5)); [discriminate |].
        destruct (read_disp (m / 64) r2) as [[[disp dlen] r3] |] eqn:Ed; [| discriminate].
        apply read_disp_len in Ed.
        destruct (((sib / 8) mod 8 =? 4) && negb rx_x).
        -- destruct (sib / 64 =? 0); [inversion H; subst; simpl; lia | discriminate].
        -- inversion H; subst; simpl; lia.
      * destruct rx_x; [discriminate |].
        destruct (read_disp (m / 64) r1) as [[[disp dlen] r2] |] eqn:Ed; [| discriminate].
        apply read_disp_len in Ed.
        inversion H; subst; simpl; lia.
Qed.

Lemma read_u32_list_len : forall bs u rest,
    read_u32_list bs = Some (u, rest) -> (4 <= length bs)%nat.
Proof.
  intros bs u rest H.
  destruct bs as [| b0 [| b1 [| b2 [| b3 r]]]]; try discriminate.
  simpl; lia.
Qed.

Arguments read_u32_list _ : simpl never.

Lemma decode_alu_imm_no_ibad : forall alu_op rw rm imm imms,
    decode_alu_imm alu_op rw rm imm imms <> Some (RIns IBad).
Proof.
  intros alu_op rw rm imm imms H.
  unfold decode_alu_imm in H.
  destruct rw.
  - destruct alu_op; try destruct p; try destruct p; try destruct p; try discriminate;
    destruct rm; try discriminate;
    destruct n; try destruct p; try destruct p; try destruct p; try destruct p; discriminate.
  - destruct (alu_op =? 7).
    + destruct (rm_to_op32 rm); discriminate.
    + destruct (alu_of_op alu_op); [| discriminate].
      destruct rm; try discriminate.
      destruct (gpr_of_num n); discriminate.
Qed.

Ltac split_small_pos p :=
  do 8 (try (destruct p as [p | p |]; try discriminate)).

Ltac discharge_raw_branch :=
  repeat match goal with
  | H : None = Some _ |- _ => discriminate
  | H : Some _ = Some _ |- _ => inversion H; subst; clear H
  | H : option_map _ ?e = Some _ |- _ =>
      let He := fresh "Ho" in
      destruct e eqn:He; cbn [option_map] in H; [| discriminate]
  | H : (if ?c then _ else _) = Some _ |- _ =>
      destruct c eqn:?; [| try discriminate]; try discriminate
  | H : match ?l with [] => None | _ :: _ => _ end = Some _ |- _ =>
      destruct l as [| ? ?]; [discriminate |]
  | H : match read_u32_list ?l with Some _ => _ | None => None end = Some _ |- _ =>
      let Hu := fresh "Hu" in
      destruct (read_u32_list l) as [[? ?] |] eqn:Hu; [apply read_u32_list_len in Hu | discriminate]
  | H : match decode_modrm ?r ?x ?b ?l with Some _ => _ | None => None end = Some _ |- _ =>
      let Hm := fresh "Hm" in
      destruct (decode_modrm r x b l) as [[[[? ?] ?] ?] |] eqn:Hm;
      [apply decode_modrm_len in Hm | discriminate]
  | H : match cond_of_cc ?c with Some _ => _ | None => None end = Some _ |- _ =>
      destruct (cond_of_cc c) eqn:?; [| discriminate]
  | H : match gpr_of_num ?n with Some _ => _ | None => None end = Some _ |- _ =>
      destruct (gpr_of_num n) eqn:?; [| discriminate]
  | H : match rm_to_op32 ?rm with Some _ => _ | None => None end = Some _ |- _ =>
      destruct (rm_to_op32 rm) eqn:?; [| discriminate]
  | H : match rm_to_mem_op32 ?rm with Some _ => _ | None => None end = Some _ |- _ =>
      destruct (rm_to_mem_op32 rm) eqn:?; [| discriminate]
  | H : match alu_of_op ?a with Some _ => _ | None => None end = Some _ |- _ =>
      destruct (alu_of_op a) eqn:?; [| discriminate]
  end;
  try (split; [simpl in *; lia | discriminate]).

Theorem decode_x86_raw_sound : forall pc bs raw len,
    decode_x86_raw pc bs = Some (raw, len) ->
    (1 <= len /\ len <= length bs)%nat /\ raw <> RIns IBad.
Proof.
  intros pc bs raw len H.
  destruct bs as [| b0 rest0]; [discriminate |].
  unfold decode_x86_raw in H.
  destruct (negb (byte_ok b0)); [discriminate |].
  set (is_rex := (64 <=? b0) && (b0 <=? 79)) in *.
  destruct (if is_rex then
              let lo := b0 - 64 in
              (true, negb (Z.land lo 8 =? 0), negb (Z.land lo 4 =? 0),
               negb (Z.land lo 2 =? 0), negb (Z.land lo 1 =? 0), 1%nat, rest0)
            else (false, false, false, false, false, 0%nat, b0 :: rest0))
    as [[[[[[has_rex rex_w] rex_r] rex_x] rex_b] pfx_len] after_rex] eqn:Erex.
  assert (Hbs_len : (length (b0 :: rest0) = pfx_len + length after_rex)%nat /\
                    (has_rex = false -> pfx_len = 0%nat))
    by (destruct is_rex; inversion Erex; subst; simpl; split; lia || discriminate).
  destruct Hbs_len as [Hbs_len Hno_rex]. clear Erex is_rex.
  destruct after_rex as [| op r1]; [discriminate |].
  simpl length in Hbs_len.
  destruct (negb (byte_ok op)); [discriminate |].
  (* 1. ret, jmp, call, jcc rel8 *)
  destruct (op =? 195); [discharge_raw_branch |].
  destruct (op =? 235); [discharge_raw_branch |].
  destruct (op =? 233); [discharge_raw_branch |].
  destruct (op =? 232); [discharge_raw_branch |].
  destruct ((112 <=? op) && (op <=? 127)); [discharge_raw_branch |].
  (* 2. 0x0F two-byte opcodes *)
  destruct (op =? 15).
  { destruct r1 as [| op2 r2]; [discriminate |].
    destruct (negb (byte_ok op2)); [discriminate |].
    destruct (op2 =? 11); [discharge_raw_branch |].
    destruct ((128 <=? op2) && (op2 <=? 143)); [discharge_raw_branch |].
    destruct ((144 <=? op2) && (op2 <=? 159)).
    { destruct has_rex; [discriminate |].
      destruct (cond_of_cc (op2 - 144)); [| discriminate].
      destruct r2 as [| b2 r3]; [discriminate |].
      destruct b2 as [| p | p]; try discriminate; try split_small_pos p; discharge_raw_branch. }
    destruct (op2 =? 182).
    { destruct (rex_w || rex_x || rex_b); [discriminate |].
      destruct (decode_modrm rex_r false false r2) as [[[[rdn rm] mlen] r3] |] eqn:Hm; [| discriminate].
      apply decode_modrm_len in Hm.
      destruct rm as [rn | | |]; try discriminate.
      destruct rn; try discriminate. discharge_raw_branch. }
    destruct (op2 =? 175); [discharge_raw_branch | discriminate]. }
  (* 3. movl $imm32, %rd *)
  destruct ((184 <=? op) && (op <=? 191)); [discharge_raw_branch |].
  (* 4. movl $imm32, mem (0xC7 /0) *)
  destruct (op =? 199).
  { destruct (rex_w || rex_r); [discriminate |].
    destruct (decode_modrm false rex_x rex_b r1) as [[[[ext rm] mlen] r2] |] eqn:Hm; [| discriminate].
    apply decode_modrm_len in Hm.
    destruct ext; [| discriminate | discriminate].
    destruct (read_u32_list r2) as [[u r3] |] eqn:Hu; [apply read_u32_list_len in Hu | discriminate].
    destruct rm as [| off base | disp base idx sc |]; try discriminate.
    - destruct base as [| p | p]; try discriminate; try split_small_pos p; discharge_raw_branch.
    - destruct base as [| p | p]; try discriminate; try split_small_pos p;
      destruct sc as [| p | p]; try discriminate; try split_small_pos p; discharge_raw_branch. }
  (* 5. mov %rs, r/m (0x89 /r) *)
  destruct (op =? 137).
  { destruct (decode_modrm rex_r rex_x rex_b r1) as [[[[rsn rm] mlen] r2] |] eqn:Hm; [| discriminate].
    apply decode_modrm_len in Hm.
    destruct rex_w.
    - destruct rsn as [| p | p]; try discriminate; try split_small_pos p;
      destruct rm as [rn | | |]; try discriminate;
      destruct rn as [| p | p]; try discriminate; try split_small_pos p; discharge_raw_branch.
    - destruct (gpr_of_num rsn); [| discriminate].
      destruct rm as [rn | off base | disp base idx sc |]; try discriminate;
      try (destruct base as [| p | p]; try discriminate; try split_small_pos p);
      try (destruct sc as [| p | p]; try discriminate; try split_small_pos p);
      discharge_raw_branch. }
  (* 6. mov mem, %rd (0x8B /r) *)
  destruct (op =? 139).
  { destruct (decode_modrm rex_r rex_x rex_b r1) as [[[[rdn rm] mlen] r2] |] eqn:Hm; [| discriminate].
    apply decode_modrm_len in Hm.
    destruct rex_w.
    - destruct rdn as [| p | p]; try discriminate; try split_small_pos p;
      destruct rm as [| | disp base idx sc |]; try discriminate;
      destruct disp; try discriminate;
      destruct base as [| p | p]; try discriminate; try split_small_pos p;
      destruct idx; try discriminate;
      destruct sc as [| p | p]; try discriminate; try split_small_pos p;
      discharge_raw_branch.
    - discharge_raw_branch. }
  (* 7. lea (0x8D /r) *)
  destruct (op =? 141).
  { destruct (decode_modrm rex_r rex_x rex_b r1) as [[[[rdn rm] mlen] r2] |] eqn:Hm; [| discriminate].
    apply decode_modrm_len in Hm.
    destruct rex_w.
    - destruct rdn as [| p | p]; try discriminate; try split_small_pos p;
      destruct rm as [| off base | | disp]; try discriminate;
      try (destruct base as [| p | p]; try discriminate; try split_small_pos p);
      discharge_raw_branch.
    - destruct (gpr_of_num rdn); [| discriminate].
      destruct rm as [| | disp base idx sc |]; try discriminate.
      destruct disp; try discriminate.
      destruct base as [| p | p]; try discriminate; try split_small_pos p.
      destruct idx as [| p | p]; try discriminate; try split_small_pos p.
      destruct sc as [| p | p]; try discriminate; try split_small_pos p.
      discharge_raw_branch. }
  (* 8. ALU imm8 (0x83) and imm32 (0x81) *)
  destruct (op =? 131).
  { destruct rex_r; [discriminate |].
    destruct (decode_modrm false rex_x rex_b r1) as [[[[ext rm] mlen] r2] |] eqn:Hm; [| discriminate].
    apply decode_modrm_len in Hm.
    destruct r2 as [| immb r3]; [discriminate |].
    destruct (byte_ok immb); [| discriminate].
    destruct (decode_alu_imm ext rex_w rm (wrap32_s8 immb) (sign_ext8 immb)) as [ri |] eqn:Ha;
      [| discriminate].
    cbn [option_map] in H. inversion H; subst; clear H.
    split; [simpl in *; lia | intro Heq; subst; eapply decode_alu_imm_no_ibad; exact Ha]. }
  destruct (op =? 129).
  { destruct rex_r; [discriminate |].
    destruct (decode_modrm false rex_x rex_b r1) as [[[[ext rm] mlen] r2] |] eqn:Hm; [| discriminate].
    apply decode_modrm_len in Hm.
    destruct (read_u32_list r2) as [[u r3] |] eqn:Hu; [apply read_u32_list_len in Hu | discriminate].
    destruct (decode_alu_imm ext rex_w rm u (sign_ext32 u)) as [ri |] eqn:Ha; [| discriminate].
    cbn [option_map] in H. inversion H; subst; clear H.
    split; [simpl in *; lia | intro Heq; subst; eapply decode_alu_imm_no_ibad; exact Ha]. }
  (* 9. ALU %eax, imm32 *)
  destruct ((op mod 8 =? 5) && (op <? 64)); [discharge_raw_branch |].
  (* 10. ALU %rs, r/m32 *)
  destruct ((op mod 8 =? 1) && (op <? 64)).
  { destruct rex_w; [discriminate |].
    destruct (decode_modrm rex_r rex_x rex_b r1) as [[[[rsn rm] mlen] r2] |] eqn:Hm; [| discriminate].
    apply decode_modrm_len in Hm.
    destruct (gpr_of_num rsn); [| discriminate].
    destruct (op / 8 =? 7); [discharge_raw_branch |].
    destruct (alu_of_op (op / 8)); [| discriminate].
    destruct rm; try discriminate. discharge_raw_branch. }
  (* 11. ALU mem, %rd *)
  destruct ((op mod 8 =? 3) && (op <? 64)).
  { destruct (decode_modrm rex_r rex_x rex_b r1) as [[[[rdn rm] mlen] r2] |] eqn:Hm; [| discriminate].
    apply decode_modrm_len in Hm.
    destruct rex_w.
    - destruct (op / 8 =? 7); [| discriminate].
      destruct rdn as [| p | p]; try discriminate; try split_small_pos p;
      destruct rm; try discriminate; discharge_raw_branch.
    - discharge_raw_branch. }
  (* 12. 32-bit shifts (0xD1, 0xC1) *)
  destruct (op =? 209).
  { destruct (rex_w || rex_r); [discriminate |].
    destruct (decode_modrm false rex_x rex_b r1) as [[[[ext rm] mlen] r2] |] eqn:Hm; [| discriminate].
    apply decode_modrm_len in Hm.
    destruct ext as [| p | p]; try discriminate; try split_small_pos p;
    destruct rm; try discriminate; discharge_raw_branch. }
  destruct (op =? 193).
  { destruct (rex_w || rex_r); [discriminate |].
    destruct (decode_modrm false rex_x rex_b r1) as [[[[ext rm] mlen] r2] |] eqn:Hm; [| discriminate].
    apply decode_modrm_len in Hm.
    destruct ext as [| p | p]; try discriminate; try split_small_pos p;
    destruct rm; try discriminate; discharge_raw_branch. }
  (* 13. 32-bit imull $imm, %rs, %rd (0x6B, 0x69) *)
  destruct (op =? 107).
  { destruct rex_w; [discriminate |].
    destruct (decode_modrm rex_r rex_x rex_b r1) as [[[[rdn rm] mlen] r2] |] eqn:Hm; [| discriminate].
    apply decode_modrm_len in Hm.
    destruct rm; try discriminate. discharge_raw_branch. }
  destruct (op =? 105).
  { destruct rex_w; [discriminate |].
    destruct (decode_modrm rex_r rex_x rex_b r1) as [[[[rdn rm] mlen] r2] |] eqn:Hm; [| discriminate].
    apply decode_modrm_len in Hm.
    destruct rm; try discriminate. discharge_raw_branch. }
  (* 14. testl (0xA9, 0x85, 0xF7 /0) and negl (0xF7 /3) *)
  destruct (op =? 169); [discharge_raw_branch |].
  destruct (op =? 133).
  { destruct rex_w; [discriminate |].
    destruct (decode_modrm rex_r rex_x rex_b r1) as [[[[rsn rm] mlen] r2] |] eqn:Hm; [| discriminate].
    apply decode_modrm_len in Hm.
    destruct rm; try discriminate. discharge_raw_branch. }
  destruct (op =? 247).
  { destruct (rex_w || rex_r); [discriminate |].
    destruct (decode_modrm false rex_x rex_b r1) as [[[[ext rm] mlen] r2] |] eqn:Hm; [| discriminate].
    apply decode_modrm_len in Hm.
    destruct ext as [| p | p]; try discriminate; try split_small_pos p;
    destruct rm; try discriminate; discharge_raw_branch. }
  (* 15. Indirect call/jmp through %rbp (0xFF /2, /4) *)
  destruct (op =? 255).
  { destruct has_rex; [discriminate |].
    destruct r1 as [| b1 r2]; [discriminate |].
    destruct b1 as [| p | p]; try discriminate; try split_small_pos p; discharge_raw_branch. }
  discriminate.
Qed.

Corollary decode_x86_raw_len_bounds : forall pc bs raw len,
    decode_x86_raw pc bs = Some (raw, len) ->
    (1 <= len /\ len <= length bs)%nat.
Proof. intros pc bs raw len H. exact (proj1 (decode_x86_raw_sound pc bs raw len H)). Qed.

Corollary decode_x86_raw_no_ibad : forall pc bs raw len,
    decode_x86_raw pc bs = Some (raw, len) ->
    raw <> RIns IBad.
Proof. intros pc bs raw len H. exact (proj2 (decode_x86_raw_sound pc bs raw len H)). Qed.

(** ## ModRM, SIB, and Displacement Round-Trips for [Backend.Encode] *)

Lemma modrm_encode_reg : forall reg rn tail,
    0 <= reg <= 15 -> 0 <= rn <= 15 ->
    let mo := Encode.modrm reg (RmReg rn) in
    decode_modrm (8 <=? reg) (mo_x mo) (mo_b mo) (mo_bytes mo ++ tail) =
    Some (reg, DRmReg rn, 1%nat, tail).
Proof.
  intros reg rn tail Hreg Hrn.
  assert (Hreg_m : Z.land reg 7 = reg mod 8) by (replace 7 with (Z.ones 3) by reflexivity; rewrite Z.land_ones by lia; reflexivity).
  assert (Hrn_m : Z.land rn 7 = rn mod 8) by (replace 7 with (Z.ones 3) by reflexivity; rewrite Z.land_ones by lia; reflexivity).
  cbn [Encode.modrm mo_x mo_b mo_bytes app]. unfold decode_modrm.
  rewrite Hreg_m, Hrn_m.
  set (b := 192 + (reg mod 8) * 8 + rn mod 8).
  pose proof (Z.mod_pos_bound reg 8 ltac:(lia)).
  pose proof (Z.mod_pos_bound rn 8 ltac:(lia)).
  assert (Hok : byte_ok b = true) by (unfold byte_ok, b; apply andb_true_iff; split; apply Z.leb_le; lia).
  assert (Hd64 : b / 64 = 3) by (unfold b; symmetry; apply Zdiv_unique with (r := (reg mod 8) * 8 + rn mod 8); lia).
  assert (Hd8 : (b / 8) mod 8 = reg mod 8).
  { unfold b. replace (192 + reg mod 8 * 8 + rn mod 8) with ((24 + reg mod 8) * 8 + rn mod 8) by lia.
    rewrite Z_div_plus_full_l by lia. rewrite Z.div_small by lia. rewrite Z.add_0_r.
    replace (24 + reg mod 8) with (reg mod 8 + 3 * 8) by lia.
    rewrite Z_mod_plus_full, Z.mod_small; lia. }
  assert (Hm8 : b mod 8 = rn mod 8).
  { unfold b. replace (192 + reg mod 8 * 8 + rn mod 8) with (rn mod 8 + (24 + reg mod 8) * 8) by lia.
    rewrite Z_mod_plus_full, Z.mod_small; lia. }
  rewrite Hok, Hd64, Hd8, Hm8; simpl.
  f_equal; f_equal; f_equal; f_equal.
  - destruct (8 <=? reg) eqn:E; [apply Z.leb_le in E | apply Z.leb_gt in E];
    [replace reg with ((reg - 8) + 1 * 8) at 1 by lia; rewrite Z_mod_plus_full, Z.mod_small by lia; lia
    | rewrite Z.mod_small by lia; lia].
  - f_equal. destruct (8 <=? rn) eqn:E; [apply Z.leb_le in E | apply Z.leb_gt in E];
    [replace rn with ((rn - 8) + 1 * 8) at 1 by lia; rewrite Z_mod_plus_full, Z.mod_small by lia; lia
    | rewrite Z.mod_small by lia; lia].
Qed.

Lemma read_disp_encode : forall d bb tail,
    -2147483648 <= d <= 2147483647 ->
    0 <= bb < 8 ->
    let '(md, ds) := Encode.disp_mod d bb in
    read_disp md (ds ++ tail) = Some (d, length ds, tail).
Proof.
  intros d bb tail Hd Hbb.
  unfold Encode.disp_mod.
  destruct ((d =? 0) && negb (bb =? 5)) eqn:E0.
  - apply andb_prop in E0 as [Hd0 _]. apply Z.eqb_eq in Hd0. subst. reflexivity.
  - unfold Encode.fits8. destruct ((-128 <=? d) && (d <=? 127)) eqn:E8.
    + apply andb_prop in E8 as [Hlo Hhi]. apply Z.leb_le in Hlo, Hhi.
      simpl. rewrite byte_ok_byte, sign_ext8_byte by lia. reflexivity.
    + cbn [read_disp]. rewrite le4_app_read_u32, sign_ext32_mod by lia. reflexivity.
Qed.

Lemma modrm_encode_base : forall reg d b tail,
    0 <= reg <= 15 -> 0 <= b <= 15 -> -2147483648 <= d <= 2147483647 ->
    let mo := Encode.modrm reg (RmMem (MBase d b None)) in
    decode_modrm (8 <=? reg) (mo_x mo) (mo_b mo) (mo_bytes mo ++ tail) =
    Some (reg, DRmBase d b, length (mo_bytes mo), tail).
Proof.
  intros reg d b tail Hreg Hb Hd.
  assert (Hreg_m : Z.land reg 7 = reg mod 8) by (replace 7 with (Z.ones 3) by reflexivity; rewrite Z.land_ones by lia; reflexivity).
  assert (Hb_m : Z.land b 7 = b mod 8) by (replace 7 with (Z.ones 3) by reflexivity; rewrite Z.land_ones by lia; reflexivity).
  unfold Encode.modrm. rewrite Hreg_m, Hb_m.
  pose proof (read_disp_encode d (b mod 8) tail Hd (Z.mod_pos_bound b 8 ltac:(lia))) as Hrd.
  destruct (Encode.disp_mod d (b mod 8)) as [md ds] eqn:Edm.
  assert (Hmd : md = 0 \/ md = 1 \/ md = 2).
  { unfold Encode.disp_mod in Edm.
    destruct ((d =? 0) && negb (b mod 8 =? 5)); [inversion Edm; auto |].
    destruct (Encode.fits8 d); inversion Edm; auto. }
  assert (Hnot_rip : md = 0 -> b mod 8 <> 5).
  { unfold Encode.disp_mod in Edm.
    destruct ((d =? 0) && negb (b mod 8 =? 5)) eqn:E0.
    - apply andb_prop in E0 as [_ Hne]. apply negb_true_iff, Z.eqb_neq in Hne. auto.
    - destruct (Encode.fits8 d); inversion Edm; lia. }
  pose proof (Z.mod_pos_bound reg 8 ltac:(lia)).
  pose proof (Z.mod_pos_bound b 8 ltac:(lia)).
  assert (Hreg_rec : reg mod 8 + (if 8 <=? reg then 8 else 0) = reg).
  { destruct (8 <=? reg) eqn:E; [apply Z.leb_le in E | apply Z.leb_gt in E];
    [replace reg with ((reg - 8) + 1 * 8) at 1 by lia; rewrite Z_mod_plus_full, Z.mod_small by lia; lia
    | rewrite Z.mod_small by lia; lia]. }
  assert (Hb_rec : b mod 8 + (if 8 <=? b then 8 else 0) = b).
  { destruct (8 <=? b) eqn:E; [apply Z.leb_le in E | apply Z.leb_gt in E];
    [replace b with ((b - 8) + 1 * 8) at 1 by lia; rewrite Z_mod_plus_full, Z.mod_small by lia; lia
    | rewrite Z.mod_small by lia; lia]. }
  destruct (b mod 8 =? 4) eqn:Eb4; cbn [mo_x mo_b mo_bytes app]; unfold decode_modrm.
  - apply Z.eqb_eq in Eb4.
    set (mb := md * 64 + reg mod 8 * 8 + 4).
    assert (Hmb_ok : byte_ok mb = true) by (unfold byte_ok, mb; apply andb_true_iff; split; apply Z.leb_le; lia).
    assert (Hmb_d64 : mb / 64 = md) by (unfold mb; symmetry; apply Zdiv_unique with (r := reg mod 8 * 8 + 4); lia).
    assert (Hmb_d8 : (mb / 8) mod 8 = reg mod 8).
    { unfold mb. replace (md * 64 + reg mod 8 * 8 + 4) with ((md * 8 + reg mod 8) * 8 + 4) by lia.
      rewrite Z_div_plus_full_l by lia. change (4 / 8) with 0. rewrite Z.add_0_r.
      replace (md * 8 + reg mod 8) with (reg mod 8 + md * 8) by lia.
      rewrite Z_mod_plus_full, Z.mod_small; lia. }
    assert (Hmb_m8 : mb mod 8 = 4).
    { unfold mb. replace (md * 64 + reg mod 8 * 8 + 4) with (4 + (md * 8 + reg mod 8) * 8) by lia.
      rewrite Z_mod_plus_full; reflexivity. }
    rewrite Hmb_ok, Hmb_d64, Hmb_d8, Hmb_m8; simpl.
    destruct (md =? 3) eqn:E3; [apply Z.eqb_eq in E3; lia |].
    rewrite andb_false_r; simpl. rewrite Hrd, Hreg_rec.
    destruct (8 <=? b) eqn:E8b; simpl; change (36 mod 8) with 4; repeat f_equal; lia.
  - set (mb := md * 64 + reg mod 8 * 8 + b mod 8).
    assert (Hmb_ok : byte_ok mb = true) by (unfold byte_ok, mb; apply andb_true_iff; split; apply Z.leb_le; lia).
    assert (Hmb_d64 : mb / 64 = md) by (unfold mb; symmetry; apply Zdiv_unique with (r := reg mod 8 * 8 + b mod 8); lia).
    assert (Hmb_d8 : (mb / 8) mod 8 = reg mod 8).
    { unfold mb. replace (md * 64 + reg mod 8 * 8 + b mod 8) with ((md * 8 + reg mod 8) * 8 + b mod 8) by lia.
      rewrite Z_div_plus_full_l by lia. rewrite Z.div_small by lia. rewrite Z.add_0_r.
      replace (md * 8 + reg mod 8) with (reg mod 8 + md * 8) by lia.
      rewrite Z_mod_plus_full, Z.mod_small; lia. }
    assert (Hmb_m8 : mb mod 8 = b mod 8).
    { unfold mb. replace (md * 64 + reg mod 8 * 8 + b mod 8) with (b mod 8 + (md * 8 + reg mod 8) * 8) by lia.
      rewrite Z_mod_plus_full, Z.mod_small; lia. }
    rewrite Hmb_ok, Hmb_d64, Hmb_d8, Hmb_m8; simpl.
    destruct (md =? 3) eqn:E3; [apply Z.eqb_eq in E3; lia |].
    destruct ((md =? 0) && (b mod 8 =? 5)) eqn:Erip.
    { apply andb_prop in Erip as [E0 E5]. apply Z.eqb_eq in E0, E5. exfalso. exact (Hnot_rip E0 E5). }
    rewrite Eb4, Hrd, Hreg_rec, Hb_rec.
    replace (S (length ds)) with (1 + length ds)%nat by lia. reflexivity.
Qed.

Lemma modrm_encode_index : forall reg d b idx ss tail,
    0 <= reg <= 15 -> 0 <= b <= 15 -> 0 <= idx <= 15 -> idx <> 4 ->
    0 <= ss <= 3 -> -2147483648 <= d <= 2147483647 ->
    let mo := Encode.modrm reg (RmMem (MBase d b (Some (idx, ss)))) in
    decode_modrm (8 <=? reg) (mo_x mo) (mo_b mo) (mo_bytes mo ++ tail) =
    Some (reg, DRmIndex d b idx (scale_of_ss ss), length (mo_bytes mo), tail).
Proof.
  intros reg d b idx ss tail Hreg Hb Hidx Hidx4 Hss Hd.
  assert (Hreg_m : Z.land reg 7 = reg mod 8) by (replace 7 with (Z.ones 3) by reflexivity; rewrite Z.land_ones by lia; reflexivity).
  assert (Hb_m : Z.land b 7 = b mod 8) by (replace 7 with (Z.ones 3) by reflexivity; rewrite Z.land_ones by lia; reflexivity).
  assert (Hi_m : Z.land idx 7 = idx mod 8) by (replace 7 with (Z.ones 3) by reflexivity; rewrite Z.land_ones by lia; reflexivity).
  unfold Encode.modrm. rewrite Hreg_m, Hb_m, Hi_m.
  pose proof (read_disp_encode d (b mod 8) tail Hd (Z.mod_pos_bound b 8 ltac:(lia))) as Hrd.
  destruct (Encode.disp_mod d (b mod 8)) as [md ds] eqn:Edm.
  assert (Hmd : md = 0 \/ md = 1 \/ md = 2).
  { unfold Encode.disp_mod in Edm.
    destruct ((d =? 0) && negb (b mod 8 =? 5)); [inversion Edm; auto |].
    destruct (Encode.fits8 d); inversion Edm; auto. }
  assert (Hnot_b5 : md = 0 -> b mod 8 <> 5).
  { unfold Encode.disp_mod in Edm.
    destruct ((d =? 0) && negb (b mod 8 =? 5)) eqn:E0.
    - apply andb_prop in E0 as [_ Hne]. apply negb_true_iff, Z.eqb_neq in Hne. auto.
    - destruct (Encode.fits8 d); inversion Edm; lia. }
  pose proof (Z.mod_pos_bound reg 8 ltac:(lia)).
  pose proof (Z.mod_pos_bound b 8 ltac:(lia)).
  pose proof (Z.mod_pos_bound idx 8 ltac:(lia)).
  assert (Hreg_rec : reg mod 8 + (if 8 <=? reg then 8 else 0) = reg).
  { destruct (8 <=? reg) eqn:E; [apply Z.leb_le in E | apply Z.leb_gt in E];
    [replace reg with ((reg - 8) + 1 * 8) at 1 by lia; rewrite Z_mod_plus_full, Z.mod_small by lia; lia
    | rewrite Z.mod_small by lia; lia]. }
  assert (Hb_rec : b mod 8 + (if 8 <=? b then 8 else 0) = b).
  { destruct (8 <=? b) eqn:E; [apply Z.leb_le in E | apply Z.leb_gt in E];
    [replace b with ((b - 8) + 1 * 8) at 1 by lia; rewrite Z_mod_plus_full, Z.mod_small by lia; lia
    | rewrite Z.mod_small by lia; lia]. }
  assert (Hi_rec : idx mod 8 + (if 8 <=? idx then 8 else 0) = idx).
  { destruct (8 <=? idx) eqn:E; [apply Z.leb_le in E | apply Z.leb_gt in E];
    [replace idx with ((idx - 8) + 1 * 8) at 1 by lia; rewrite Z_mod_plus_full, Z.mod_small by lia; lia
    | rewrite Z.mod_small by lia; lia]. }
  cbn [mo_x mo_b mo_bytes app]; unfold decode_modrm.
  set (mb := md * 64 + reg mod 8 * 8 + 4).
  set (sb := ss * 64 + idx mod 8 * 8 + b mod 8).
  assert (Hmb_ok : byte_ok mb = true) by (unfold byte_ok, mb; apply andb_true_iff; split; apply Z.leb_le; lia).
  assert (Hsb_ok : byte_ok sb = true) by (unfold byte_ok, sb; apply andb_true_iff; split; apply Z.leb_le; lia).
  assert (Hmb_d64 : mb / 64 = md) by (unfold mb; symmetry; apply Zdiv_unique with (r := reg mod 8 * 8 + 4); lia).
  assert (Hmb_d8 : (mb / 8) mod 8 = reg mod 8).
  { unfold mb. replace (md * 64 + reg mod 8 * 8 + 4) with ((md * 8 + reg mod 8) * 8 + 4) by lia.
    rewrite Z_div_plus_full_l by lia. change (4 / 8) with 0. rewrite Z.add_0_r.
    replace (md * 8 + reg mod 8) with (reg mod 8 + md * 8) by lia.
    rewrite Z_mod_plus_full, Z.mod_small; lia. }
  assert (Hmb_m8 : mb mod 8 = 4).
  { unfold mb. replace (md * 64 + reg mod 8 * 8 + 4) with (4 + (md * 8 + reg mod 8) * 8) by lia.
    rewrite Z_mod_plus_full; reflexivity. }
  assert (Hsb_d64 : sb / 64 = ss) by (unfold sb; symmetry; apply Zdiv_unique with (r := idx mod 8 * 8 + b mod 8); lia).
  assert (Hsb_d8 : (sb / 8) mod 8 = idx mod 8).
  { unfold sb. replace (ss * 64 + idx mod 8 * 8 + b mod 8) with ((ss * 8 + idx mod 8) * 8 + b mod 8) by lia.
    rewrite Z_div_plus_full_l by lia. rewrite Z.div_small by lia. rewrite Z.add_0_r.
    replace (ss * 8 + idx mod 8) with (idx mod 8 + ss * 8) by lia.
    rewrite Z_mod_plus_full, Z.mod_small; lia. }
  assert (Hsb_m8 : sb mod 8 = b mod 8).
  { unfold sb. replace (ss * 64 + idx mod 8 * 8 + b mod 8) with (b mod 8 + (ss * 8 + idx mod 8) * 8) by lia.
    rewrite Z_mod_plus_full, Z.mod_small; lia. }
  rewrite Hmb_ok, Hmb_d64, Hmb_d8, Hmb_m8; simpl.
  destruct (md =? 3) eqn:E3; [apply Z.eqb_eq in E3; lia |].
  rewrite andb_false_r; simpl.
  rewrite Hsb_ok, Hsb_d64, Hsb_d8, Hsb_m8; simpl.
  destruct ((md =? 0) && (b mod 8 =? 5)) eqn:Eb5.
  { apply andb_prop in Eb5 as [E0 E5]. apply Z.eqb_eq in E0, E5. exfalso. exact (Hnot_b5 E0 E5). }
  rewrite Hrd.
  destruct ((idx mod 8 =? 4) && negb (8 <=? idx)) eqn:Ei4.
  { apply andb_prop in Ei4 as [E4 Hlt8]. apply Z.eqb_eq in E4. apply negb_true_iff, Z.leb_gt in Hlt8.
    rewrite Z.mod_small in E4 by lia. lia. }
  rewrite Hreg_rec, Hb_rec, Hi_rec.
  replace (S (S (length ds))) with (2 + length ds)%nat by lia. reflexivity.
Qed.

Lemma modrm_encode_rip : forall reg d tail,
    0 <= reg <= 15 -> -2147483648 <= d <= 2147483647 ->
    let mo := Encode.modrm reg (RmMem (MRip RPlain None d)) in
    decode_modrm (8 <=? reg) (mo_x mo) (mo_b mo) (mo_bytes mo ++ tail) =
    Some (reg, DRmRip d, 5%nat, tail).
Proof.
  intros reg d tail Hreg Hd.
  assert (Hreg_m : Z.land reg 7 = reg mod 8) by (replace 7 with (Z.ones 3) by reflexivity; rewrite Z.land_ones by lia; reflexivity).
  cbn [Encode.modrm mo_x mo_b mo_bytes app]. rewrite Hreg_m.
  pose proof (Z.mod_pos_bound reg 8 ltac:(lia)).
  set (mb := reg mod 8 * 8 + 5).
  assert (Hmb_ok : byte_ok mb = true) by (unfold byte_ok, mb; apply andb_true_iff; split; apply Z.leb_le; lia).
  assert (Hmb_d64 : mb / 64 = 0) by (unfold mb; apply Z.div_small; lia).
  assert (Hmb_d8 : (mb / 8) mod 8 = reg mod 8).
  { unfold mb. rewrite Z_div_plus_full_l by lia. change (5 / 8) with 0. rewrite Z.add_0_r.
    apply Z.mod_small; lia. }
  assert (Hmb_m8 : mb mod 8 = 5).
  { unfold mb. replace (reg mod 8 * 8 + 5) with (5 + reg mod 8 * 8) by lia.
    rewrite Z_mod_plus_full; reflexivity. }
  unfold decode_modrm.
  rewrite Hmb_ok, Hmb_d64, Hmb_d8, Hmb_m8; cbn [negb Z.eqb andb orb].
  rewrite le4_app_read_u32, sign_ext32_mod by lia.
  assert (Hreg_rec : reg mod 8 + (if 8 <=? reg then 8 else 0) = reg).
  { destruct (8 <=? reg) eqn:E; [apply Z.leb_le in E | apply Z.leb_gt in E];
    [replace reg with ((reg - 8) + 1 * 8) at 1 by lia; rewrite Z_mod_plus_full, Z.mod_small by lia; lia
    | rewrite Z.mod_small by lia; lia]. }
  rewrite Hreg_rec. reflexivity.
Qed.

(** ## Canonical NOP Pattern Round-Trip *)

Theorem encode_nop_patterns_roundtrip : forall p tail,
    In p Encode.nop_patterns ->
    match_nop_len (p ++ tail) = Some (length p).
Proof.
  intros p tail Hin.
  unfold Encode.nop_patterns in Hin.
  repeat (destruct Hin as [<- | Hin]; [reflexivity |]).
  contradiction.
Qed.

(** ## Symbolic Instruction Round-Trip Theorems ([Backend.Encode] <-> [AnfSfiDisasm]) *)

(** Helper: strip an optional REX prefix generated by [Encode.modrm_ins]
    for any opcode outside `[64, 79]`. *)
Definition rex_of (w r x b : bool) : list Z :=
  if w || r || x || b then
    [64 + (if w then 8 else 0) + (if r then 4 else 0)
        + (if x then 2 else 0) + (if b then 1 else 0)]
  else [].

Lemma rex_not_op : forall op,
    0 <= op <= 255 -> (op < 64 \/ 79 < op) ->
    byte_ok op = true /\ ((64 <=? op) && (op <=? 79)) = false.
Proof.
  intros op H1 H2. split.
  - unfold byte_ok; apply andb_true_iff; split; apply Z.leb_le; lia.
  - apply andb_false_iff. destruct H2; [left; apply Z.leb_gt | right; apply Z.leb_gt]; lia.
Qed.

Theorem encode_decode_ret : forall pc tail,
    decode_x86_raw pc ([195] ++ tail) = Some (RIns IRet, 1%nat).
Proof. reflexivity. Qed.

Theorem encode_decode_ud2 : forall pc tail,
    decode_x86_raw pc ([15; 11] ++ tail) = Some (RIns IUd2, 2%nat).
Proof. reflexivity. Qed.

Theorem encode_decode_call_tail_ind : forall pc tail,
    (Encode.indirect 2 (PReg (mkreg 5 C64)) = Some (IBytes [255; 213] []) /\
     decode_x86_raw pc ([255; 213] ++ tail) = Some (RIns ICallInd, 2%nat)) /\
    (Encode.indirect 4 (PReg (mkreg 5 C64)) = Some (IBytes [255; 229] []) /\
     decode_x86_raw pc ([255; 229] ++ tail) = Some (RIns ITailInd, 2%nat)).
Proof. repeat split; reflexivity. Qed.

Theorem encode_decode_mov_r14_r15_rt : forall pc tail,
    (Encode.mov W64 [PReg (mkreg 14 C64); PReg (mkreg 7 C64)] = Some (IBytes [76; 137; 247] []) /\
     decode_x86_raw pc ([76; 137; 247] ++ tail) = Some (RIns IMovR14Rdi, 3%nat)) /\
    (Encode.mov W64 [PReg (mkreg 15 C64); PReg (mkreg 6 C64)] = Some (IBytes [76; 137; 254] []) /\
     decode_x86_raw pc ([76; 137; 254] ++ tail) = Some (RIns IMovR15Rsi, 3%nat)).
Proof. repeat split; reflexivity. Qed.

Theorem encode_decode_load_table_ind : forall pc tail,
    Encode.mov W64 [PMem false (MBase 0 5 (Some (0, 2))); PReg (mkreg 5 C64)]
    = Some (IBytes [72; 139; 108; 133; 0] []) /\
    decode_x86_raw pc ([72; 139; 108; 133; 0] ++ tail) = Some (RIns ILoadTableInd, 5%nat).
Proof. split; reflexivity. Qed.

Theorem encode_decode_setcc : forall pc c tail,
    Encode.setcc (cc_of_cond c) [PReg (mkreg 0 C8)] = Some (IBytes [15; 144 + cc_of_cond c; 192] []) /\
    decode_x86_raw pc ([15; 144 + cc_of_cond c; 192] ++ tail) = Some (RIns (ISetccAl c), 3%nat).
Proof. destruct c; split; reflexivity. Qed.

Theorem encode_decode_movzbl : forall pc d tail,
    match Encode.movx [15; 182] W8 W32 [PReg (mkreg 0 C8); PReg (mkreg (num_of_gpr d) C32)] with
    | Some (IBytes bs []) => decode_x86_raw pc (bs ++ tail) = Some (RIns (IMovzblAl d), length bs)
    | _ => False
    end.
Proof. destruct d; reflexivity. Qed.

Theorem encode_decode_neg32 : forall pc d tail,
    match Encode.unary 3 W32 [PReg (mkreg (num_of_gpr d) C32)] with
    | Some (IBytes bs []) => decode_x86_raw pc (bs ++ tail) = Some (RIns (INeg32 d), length bs)
    | _ => False
    end.
Proof. destruct d; reflexivity. Qed.

Theorem encode_decode_lea32_double_r12 : forall pc d tail,
    match Encode.lea W32 [PMem false (MBase 0 12 (Some (12, 0))); PReg (mkreg (num_of_gpr d) C32)] with
    | Some (IBytes bs []) => decode_x86_raw pc (bs ++ tail) = Some (RIns (ILea32DoubleR12 d), length bs)
    | _ => False
    end.
Proof. destruct d; reflexivity. Qed.

Theorem encode_decode_mov32_imm : forall pc k d tail,
    -2147483648 <= k <= 4294967295 ->
    match Encode.mov W32 [PImm k; PReg (mkreg (num_of_gpr d) C32)] with
    | Some (IBytes bs []) =>
        decode_x86_raw pc (bs ++ tail) = Some (RIns (IMov32 (O32Imm (k mod 4294967296)) d), length bs)
    | _ => False
    end.
Proof.
  intros pc k d tail Hk. unfold Encode.mov.
  cbn [has_xmm existsb xmm Encode.gpr rclass_eqb wcls].
  destruct (Encode.imm_norm W32 k) as [v |] eqn:En.
  - destruct (imm_norm_W32_range k v En) as [_ Hmod].
    destruct d; unfold Encode.reg_ins, Encode.imm_bytes; simpl;
    rewrite <- ?app_assoc; unfold decode_x86_raw; simpl;
    rewrite ?le4_app_read_u32, ?le4_cons_read_u32, Hmod, ?length_le4; reflexivity.
  - unfold Encode.imm_norm in En.
    destruct ((-2147483648 <=? k) && (k <=? 4294967295)) eqn:E; [discriminate |].
    apply andb_false_iff in E as [E | E]; apply Z.leb_gt in E; lia.
Qed.

Theorem encode_decode_lea_root : forall pc off dst tail,
    -2147483648 <= off <= 2147483647 ->
    (dst = RAx \/ dst = RSi) ->
    match Encode.lea W64 [PMem false (MBase off 15 None); PReg (mkreg (num_of_gpr dst) C64)] with
    | Some (IBytes bs []) =>
        decode_x86_raw pc (bs ++ tail) = Some (RIns (ILeaRoot off dst), length bs)
    | _ => False
    end.
Proof.
  intros pc off dst tail Hoff [-> | ->];
  (unfold Encode.lea, Encode.modrm_ins, Encode.modrm, Encode.disp_mod; simpl;
   destruct (off =? 0) eqn:E0;
   [apply Z.eqb_eq in E0; subst; reflexivity |];
   unfold Encode.fits8; destruct ((-128 <=? off) && (off <=? 127)) eqn:E8;
   [apply andb_prop in E8 as [H1 H2]; apply Z.leb_le in H1, H2;
    unfold decode_x86_raw, decode_modrm; simpl; rewrite byte_ok_byte, sign_ext8_byte by lia; reflexivity
   | unfold decode_x86_raw, decode_modrm; simpl; rewrite ?le4_app_read_u32, ?le4_cons_read_u32, sign_ext32_mod, ?length_le4 by lia; reflexivity]).
Qed.

Theorem encode_decode_sub_add_rsp_r15 : forall pc n tail,
    -2147483648 <= n <= 2147483647 ->
    (match Encode.alu 5 W64 [PImm n; PReg (mkreg 4 C64)] with
     | Some (IBytes bs []) => decode_x86_raw pc (bs ++ tail) = Some (RIns (ISubRsp n), length bs)
     | _ => False end) /\
    (match Encode.alu 0 W64 [PImm n; PReg (mkreg 4 C64)] with
     | Some (IBytes bs []) => decode_x86_raw pc (bs ++ tail) = Some (RIns (IAddRsp n), length bs)
     | _ => False end) /\
    (match Encode.alu 0 W64 [PImm n; PReg (mkreg 15 C64)] with
     | Some (IBytes bs []) => decode_x86_raw pc (bs ++ tail) = Some (RIns (IAddR15 n), length bs)
     | _ => False end) /\
    (match Encode.alu 5 W64 [PImm n; PReg (mkreg 15 C64)] with
     | Some (IBytes bs []) => decode_x86_raw pc (bs ++ tail) = Some (RIns (ISubR15 n), length bs)
     | _ => False end).
Proof.
  intros pc n tail Hn.
  assert (Hf32 : Encode.fits32 n = true) by (unfold Encode.fits32; apply andb_true_iff; split; apply Z.leb_le; lia).
  repeat split;
  (unfold Encode.alu, Encode.imm_norm; rewrite Hf32; simpl;
   unfold Encode.fits8; destruct ((-128 <=? n) && (n <=? 127)) eqn:E8;
   [apply andb_prop in E8 as [H1 H2]; apply Z.leb_le in H1, H2;
    unfold decode_x86_raw; simpl; rewrite byte_ok_byte, sign_ext8_byte by lia; reflexivity
   | unfold decode_x86_raw; simpl; rewrite ?le4_app_read_u32, ?le4_cons_read_u32, sign_ext32_mod, ?length_le4 by lia; reflexivity]).
Qed.

Theorem encode_decode_rip_cmps_and_table : forall pc disp tail,
    -2147483648 <= disp <= 2147483647 ->
    (match Encode.alu 7 W64 [PMem false (MRip RPlain None disp); PReg (mkreg 4 C64)] with
     | Some (IBytes bs []) => decode_x86_raw pc (bs ++ tail) = Some (RCmpRip RSp (pc + 7 + disp), 7%nat)
     | _ => False end) /\
    (match Encode.alu 7 W64 [PMem false (MRip RPlain None disp); PReg (mkreg 0 C64)] with
     | Some (IBytes bs []) => decode_x86_raw pc (bs ++ tail) = Some (RCmpRip RAx (pc + 7 + disp), 7%nat)
     | _ => False end) /\
    (match Encode.lea W64 [PMem false (MRip RPlain None disp); PReg (mkreg 5 C64)] with
     | Some (IBytes bs []) => decode_x86_raw pc (bs ++ tail) = Some (RLeaRipRbp (pc + 7 + disp), 7%nat)
     | _ => False end).
Proof.
  intros pc disp tail Hd.
  repeat split; unfold Encode.alu, Encode.lea, Encode.modrm_ins, Encode.modrm; simpl;
  unfold decode_x86_raw, decode_modrm; simpl;
  rewrite ?le4_app_read_u32, ?le4_cons_read_u32, sign_ext32_mod by lia; reflexivity.
Qed.

Theorem encode_decode_branches_and_call : forall pc rel8 rel32 c tail,
    -128 <= rel8 <= 127 ->
    -2147483648 <= rel32 <= 2147483647 ->
    decode_x86_raw pc ([235; Encode.byte rel8] ++ tail) = Some (RJmp (pc + 2 + rel8), 2%nat) /\
    decode_x86_raw pc ((233 :: Encode.le4 rel32) ++ tail) = Some (RJmp (pc + 5 + rel32), 5%nat) /\
    decode_x86_raw pc ((232 :: Encode.le4 rel32) ++ tail) = Some (RCall (pc + 5 + rel32), 5%nat) /\
    decode_x86_raw pc ([112 + cc_of_cond c; Encode.byte rel8] ++ tail) = Some (RJcc c (pc + 2 + rel8), 2%nat) /\
    decode_x86_raw pc ((15 :: 128 + cc_of_cond c :: Encode.le4 rel32) ++ tail) = Some (RJcc c (pc + 6 + rel32), 6%nat).
Proof.
  intros pc rel8 rel32 c tail Hr8 Hr32.
  repeat split.
  - unfold decode_x86_raw; simpl. rewrite byte_ok_byte, sign_ext8_byte by lia. reflexivity.
  - unfold decode_x86_raw; simpl. rewrite ?le4_app_read_u32, ?le4_cons_read_u32, sign_ext32_mod by lia. reflexivity.
  - unfold decode_x86_raw; simpl. rewrite ?le4_app_read_u32, ?le4_cons_read_u32, sign_ext32_mod by lia. reflexivity.
  - destruct c; unfold decode_x86_raw; simpl; rewrite byte_ok_byte, sign_ext8_byte by lia; reflexivity.
  - destruct c; unfold decode_x86_raw; simpl; rewrite ?le4_app_read_u32, ?le4_cons_read_u32, sign_ext32_mod by lia; reflexivity.
Qed.

Theorem encode_decode_shift32 : forall pc k d tail,
    0 <= k <= 255 ->
    (match Encode.shift 4 W32 [PImm k; PReg (mkreg (num_of_gpr d) C32)] with
     | Some (IBytes bs []) => decode_x86_raw pc (bs ++ tail) = Some (RIns (IAlu32 AluShl (O32Imm k) d), length bs)
     | _ => False end) /\
    (match Encode.shift 5 W32 [PImm k; PReg (mkreg (num_of_gpr d) C32)] with
     | Some (IBytes bs []) => decode_x86_raw pc (bs ++ tail) = Some (RIns (IAlu32 AluShr (O32Imm k) d), length bs)
     | _ => False end).
Proof.
  intros pc k d tail Hk.
  assert (Hrg : (0 <=? k) && (k <=? 255) = true) by (apply andb_true_iff; split; apply Z.leb_le; lia).
  assert (Hk_ok : byte_ok k = true) by exact Hrg.
  split; unfold Encode.shift; destruct k; try (destruct p; try lia);
  try (destruct d; reflexivity);
  rewrite Hrg; destruct d; unfold decode_x86_raw; simpl; rewrite Hk_ok; reflexivity.
Qed.

(** Symbolic round-trip for 32-bit `movl`, `addl/orl/andl/subl/xorl/cmpl`,
    `imull`, and `testl` on any pair of GPRs, proved directly via
    [modrm_encode_reg] with no quadratic case split. *)
Lemma modrm_reg_fields : forall r rn,
    let mo := Encode.modrm r (RmReg rn) in
    mo_x mo = false /\ mo_b mo = (8 <=? rn) /\ mo_fix mo = None /\ length (mo_bytes mo) = 1%nat.
Proof. intros r rn. repeat split; reflexivity. Qed.

Lemma modrm_base_fields : forall r d b,
    let mo := Encode.modrm r (RmMem (MBase d b None)) in
    mo_x mo = false /\ mo_b mo = (8 <=? b) /\ mo_fix mo = None.
Proof.
  intros r d b. unfold Encode.modrm. destruct (Encode.disp_mod d (Z.land b 7)).
  destruct (Z.land b 7 =? 4); repeat split; reflexivity.
Qed.

Lemma modrm_index_fields : forall r d b idx ss,
    let mo := Encode.modrm r (RmMem (MBase d b (Some (idx, ss)))) in
    mo_x mo = (8 <=? idx) /\ mo_b mo = (8 <=? b) /\ mo_fix mo = None.
Proof.
  intros r d b idx ss. unfold Encode.modrm. destruct (Encode.disp_mod d (Z.land b 7)).
  repeat split; reflexivity.
Qed.

Opaque Encode.modrm decode_modrm Encode.le4.

Theorem encode_decode_mov32_reg : forall pc s d tail,
    match Encode.mov W32 [PReg (mkreg (num_of_gpr s) C32); PReg (mkreg (num_of_gpr d) C32)] with
    | Some (IBytes bs []) => decode_x86_raw pc (bs ++ tail) = Some (RIns (IMov32 (O32Reg s) d), length bs)
    | _ => False
    end.
Proof.
  intros pc s d tail.
  pose proof (modrm_encode_reg (num_of_gpr s) (num_of_gpr d) tail (num_of_gpr_range s) (num_of_gpr_range d)) as Hm.
  cbv zeta in Hm.
  destruct (modrm_reg_fields (num_of_gpr s) (num_of_gpr d)) as [Hmx [Hmb [Hmf Hml]]].
  unfold Encode.mov; simpl; unfold Encode.modrm_ins; simpl.
  set (mo := Encode.modrm (num_of_gpr s) (RmReg (num_of_gpr d))) in *.
  rewrite Hmx, Hmb, Hmf in *. simpl.
  destruct (8 <=? num_of_gpr s) eqn:Es, (8 <=? num_of_gpr d) eqn:Ed; simpl;
  rewrite ?app_nil_r; unfold decode_x86_raw; simpl; rewrite Hm, !gpr_num_roundtrip, Hml; reflexivity.
Qed.

Theorem encode_decode_alu32_reg : forall pc op s d tail,
    (op = 0 \/ op = 1 \/ op = 4 \/ op = 5 \/ op = 6 \/ op = 7) ->
    match Encode.alu op W32 [PReg (mkreg (num_of_gpr s) C32); PReg (mkreg (num_of_gpr d) C32)] with
    | Some (IBytes bs []) =>
        let expected :=
          if op =? 7 then RIns (ICmp32 (O32Reg s) (O32Reg d))
          else match alu_of_op op with
               | Some a => RIns (IAlu32 a (O32Reg s) d)
               | None => RIns IBad
               end in
        decode_x86_raw pc (bs ++ tail) = Some (expected, length bs)
    | _ => False
    end.
Proof.
  intros pc op s d tail Hop.
  pose proof (modrm_encode_reg (num_of_gpr s) (num_of_gpr d) tail (num_of_gpr_range s) (num_of_gpr_range d)) as Hm.
  cbv zeta in Hm.
  destruct (modrm_reg_fields (num_of_gpr s) (num_of_gpr d)) as [Hmx [Hmb [Hmf Hml]]].
  unfold Encode.alu; simpl; unfold Encode.modrm_ins; simpl.
  set (mo := Encode.modrm (num_of_gpr s) (RmReg (num_of_gpr d))) in *.
  rewrite Hmx, Hmb, Hmf in *. simpl.
  destruct Hop as [-> | [-> | [-> | [-> | [-> | ->]]]]];
  destruct (8 <=? num_of_gpr s) eqn:Es, (8 <=? num_of_gpr d) eqn:Ed; simpl;
  rewrite ?app_nil_r; unfold decode_x86_raw; simpl; rewrite Hm; simpl; rewrite !gpr_num_roundtrip, Hml; reflexivity.
Qed.

Theorem encode_decode_imul32_reg : forall pc s d tail,
    match Encode.imul W32 [PReg (mkreg (num_of_gpr s) C32); PReg (mkreg (num_of_gpr d) C32)] with
    | Some (IBytes bs []) =>
        decode_x86_raw pc (bs ++ tail) = Some (RIns (IAlu32 AluMul (O32Reg s) d), length bs)
    | _ => False
    end.
Proof.
  intros pc s d tail.
  pose proof (modrm_encode_reg (num_of_gpr d) (num_of_gpr s) tail (num_of_gpr_range d) (num_of_gpr_range s)) as Hm.
  cbv zeta in Hm.
  destruct (modrm_reg_fields (num_of_gpr d) (num_of_gpr s)) as [Hmx [Hmb [Hmf Hml]]].
  unfold Encode.imul; simpl; unfold Encode.modrm_ins; simpl.
  set (mo := Encode.modrm (num_of_gpr d) (RmReg (num_of_gpr s))) in *.
  rewrite Hmx, Hmb, Hmf in *. simpl.
  destruct (8 <=? num_of_gpr d) eqn:Ed, (8 <=? num_of_gpr s) eqn:Es; simpl;
  rewrite ?app_nil_r; unfold decode_x86_raw; simpl; rewrite Hm; simpl; rewrite !gpr_num_roundtrip, Hml; reflexivity.
Qed.

Theorem encode_decode_imul32_imm : forall pc k s d tail,
    -2147483648 <= k <= 4294967295 ->
    match Encode.imul W32 [PImm k; PReg (mkreg (num_of_gpr s) C32); PReg (mkreg (num_of_gpr d) C32)] with
    | Some (IBytes bs []) =>
        decode_x86_raw pc (bs ++ tail) = Some (RIns (IImul32Imm (k mod 4294967296) s d), length bs)
    | _ => False
    end.
Proof.
  intros pc k s d tail Hk. unfold Encode.imul.
  cbn [Encode.gpr rm_of rclass_eqb wcls force8].
  destruct (Encode.imm_norm W32 k) as [v |] eqn:En.
  - destruct (imm_norm_W32_range k v En) as [_ Hmod].
    destruct (modrm_reg_fields (num_of_gpr d) (num_of_gpr s)) as [Hmx [Hmb [Hmf Hml]]].
    unfold Encode.fits8. destruct ((-128 <=? v) && (v <=? 127)) eqn:E8.
    + apply andb_prop in E8 as [H1 H2]. apply Z.leb_le in H1, H2.
      unfold Encode.modrm_ins; simpl.
      set (mo := Encode.modrm (num_of_gpr d) (RmReg (num_of_gpr s))) in *.
      pose proof (modrm_encode_reg (num_of_gpr d) (num_of_gpr s) (Encode.byte v :: tail)
                    (num_of_gpr_range d) (num_of_gpr_range s)) as Hm.
      cbv zeta in Hm. fold mo in Hm. rewrite Hmx, Hmb, Hmf in *. simpl.
      destruct (8 <=? num_of_gpr d) eqn:Ed, (8 <=? num_of_gpr s) eqn:Es; simpl;
      rewrite <- !app_assoc; simpl; unfold decode_x86_raw; simpl;
      rewrite Hm, byte_ok_byte, wrap32_s8_byte, Hmod, !gpr_num_roundtrip, length_app, Hml by lia;
      simpl; reflexivity.
    + unfold Encode.modrm_ins, Encode.imm_bytes; simpl.
      set (mo := Encode.modrm (num_of_gpr d) (RmReg (num_of_gpr s))) in *.
      pose proof (modrm_encode_reg (num_of_gpr d) (num_of_gpr s) (Encode.le4 v ++ tail)
                    (num_of_gpr_range d) (num_of_gpr_range s)) as Hm.
      cbv zeta in Hm. fold mo in Hm. rewrite Hmx, Hmb, Hmf in *. simpl.
      destruct (8 <=? num_of_gpr d) eqn:Ed, (8 <=? num_of_gpr s) eqn:Es; simpl;
      rewrite <- !app_assoc; simpl; unfold decode_x86_raw; simpl;
      rewrite Hm, ?le4_app_read_u32, ?le4_cons_read_u32, Hmod, !gpr_num_roundtrip, length_app, Hml, ?length_le4;
      simpl; reflexivity.
  - unfold Encode.imm_norm in En.
    destruct ((-2147483648 <=? k) && (k <=? 4294967295)) eqn:E; [discriminate |].
    apply andb_false_iff in E as [E | E]; apply Z.leb_gt in E; lia.
Qed.

Theorem encode_decode_test32 : forall pc k s d tail,
    -2147483648 <= k <= 4294967295 ->
    (match Encode.test W32 [PImm k; PReg (mkreg (num_of_gpr d) C32)] with
     | Some (IBytes bs []) =>
         decode_x86_raw pc (bs ++ tail) = Some (RIns (ITest32 (IRImm (k mod 4294967296)) (IRReg d)), length bs)
     | _ => False end) /\
    (match Encode.test W32 [PReg (mkreg (num_of_gpr s) C32); PReg (mkreg (num_of_gpr d) C32)] with
     | Some (IBytes bs []) =>
         decode_x86_raw pc (bs ++ tail) = Some (RIns (ITest32 (IRReg s) (IRReg d)), length bs)
     | _ => False end).
Proof.
  intros pc k s d tail Hk. split.
  - unfold Encode.test. cbn [rm_of rclass_eqb wcls force8].
    destruct (Encode.imm_norm W32 k) as [v |] eqn:En.
    + destruct (imm_norm_W32_range k v En) as [_ Hmod].
      destruct (num_of_gpr d =? 0) eqn:Ed0.
      * destruct d; try discriminate.
        unfold Encode.is_acc, Encode.imm_bytes; simpl.
        unfold decode_x86_raw; simpl.
        rewrite ?le4_app_read_u32, ?le4_cons_read_u32, Hmod, ?length_le4; reflexivity.
      * assert (Hnacc : Encode.is_acc (RmReg (num_of_gpr d)) [] = false) by (destruct d; try discriminate; reflexivity).
        rewrite Hnacc. unfold Encode.modrm_ins, Encode.imm_bytes; simpl.
        destruct (modrm_reg_fields 0 (num_of_gpr d)) as [Hmx [Hmb [Hmf Hml]]].
        set (mo := Encode.modrm 0 (RmReg (num_of_gpr d))) in *.
        pose proof (modrm_encode_reg 0 (num_of_gpr d) (Encode.le4 v ++ tail) ltac:(lia) (num_of_gpr_range d)) as Hm.
        cbv zeta in Hm. fold mo in Hm. rewrite Hmx, Hmb, Hmf in *. cbn [Z.leb Z.compare] in Hm. simpl.
        destruct (8 <=? num_of_gpr d) eqn:Ed; simpl;
        rewrite <- !app_assoc; simpl; unfold decode_x86_raw; simpl;
        rewrite Hm, ?le4_app_read_u32, ?le4_cons_read_u32, Hmod, gpr_num_roundtrip, length_app, Hml, ?length_le4;
        simpl; reflexivity.
    + unfold Encode.imm_norm in En.
      destruct ((-2147483648 <=? k) && (k <=? 4294967295)) eqn:E; [discriminate |].
      apply andb_false_iff in E as [E | E]; apply Z.leb_gt in E; lia.
  - pose proof (modrm_encode_reg (num_of_gpr s) (num_of_gpr d) tail (num_of_gpr_range s) (num_of_gpr_range d)) as Hm.
    cbv zeta in Hm.
    destruct (modrm_reg_fields (num_of_gpr s) (num_of_gpr d)) as [Hmx [Hmb [Hmf Hml]]].
    unfold Encode.test; simpl; unfold Encode.modrm_ins; simpl.
    set (mo := Encode.modrm (num_of_gpr s) (RmReg (num_of_gpr d))) in *.
    rewrite Hmx, Hmb, Hmf in *. simpl.
    destruct (8 <=? num_of_gpr s) eqn:Es, (8 <=? num_of_gpr d) eqn:Ed; simpl;
    rewrite ?app_nil_r; unfold decode_x86_raw; simpl; rewrite Hm, !gpr_num_roundtrip, Hml; reflexivity.
Qed.

Theorem encode_decode_alu32_imm : forall pc op k d tail,
    (op = 0 \/ op = 1 \/ op = 4 \/ op = 5 \/ op = 6 \/ op = 7) ->
    -2147483648 <= k <= 4294967295 ->
    match Encode.alu op W32 [PImm k; PReg (mkreg (num_of_gpr d) C32)] with
    | Some (IBytes bs []) =>
        let expected :=
          if op =? 7 then RIns (ICmp32 (O32Imm (k mod 4294967296)) (O32Reg d))
          else match alu_of_op op with
               | Some a => RIns (IAlu32 a (O32Imm (k mod 4294967296)) d)
               | None => RIns IBad
               end in
        decode_x86_raw pc (bs ++ tail) = Some (expected, length bs)
    | _ => False
    end.
Proof.
  intros pc op k d tail Hop Hk. unfold Encode.alu.
  cbn [rm_of rclass_eqb wcls force8].
  destruct (Encode.imm_norm W32 k) as [v |] eqn:En.
  - destruct (imm_norm_W32_range k v En) as [_ Hmod].
    unfold Encode.fits8. destruct ((-128 <=? v) && (v <=? 127)) eqn:E8.
    + apply andb_prop in E8 as [H1 H2]. apply Z.leb_le in H1, H2.
      destruct Hop as [-> | [-> | [-> | [-> | [-> | ->]]]]];
      (unfold Encode.modrm_ins; simpl;
       let t := match goal with |- context [Encode.modrm ?r _] => r end in
       destruct (modrm_reg_fields t (num_of_gpr d)) as [Hmx [Hmb [Hmf Hml]]];
       set (mo := Encode.modrm t (RmReg (num_of_gpr d))) in *;
       pose proof (modrm_encode_reg t (num_of_gpr d) (Encode.byte v :: tail) ltac:(lia) (num_of_gpr_range d)) as Hm;
       cbv zeta in Hm; fold mo in Hm; rewrite Hmx, Hmb, Hmf in *; replace (8 <=? t) with false in Hm by reflexivity; simpl;
       destruct (8 <=? num_of_gpr d) eqn:Ed; simpl;
       rewrite <- !app_assoc; simpl; unfold decode_x86_raw; simpl;
       rewrite Hm, byte_ok_byte, wrap32_s8_byte, Hmod by lia; simpl; rewrite gpr_num_roundtrip, length_app, Hml;
       simpl; reflexivity).
    + destruct (num_of_gpr d =? 0) eqn:Ed0.
      * destruct d; try discriminate.
        destruct Hop as [-> | [-> | [-> | [-> | [-> | ->]]]]];
        unfold Encode.is_acc, Encode.imm_bytes; simpl;
        unfold decode_x86_raw; simpl; rewrite ?le4_app_read_u32, ?le4_cons_read_u32, Hmod, ?length_le4; reflexivity.
      * assert (Hnacc : Encode.is_acc (RmReg (num_of_gpr d)) [] = false) by (destruct d; try discriminate; reflexivity).
        rewrite Hnacc.
        destruct Hop as [-> | [-> | [-> | [-> | [-> | ->]]]]];
        (unfold Encode.modrm_ins, Encode.imm_bytes; simpl;
         let t := match goal with |- context [Encode.modrm ?r _] => r end in
         destruct (modrm_reg_fields t (num_of_gpr d)) as [Hmx [Hmb [Hmf Hml]]];
         set (mo := Encode.modrm t (RmReg (num_of_gpr d))) in *;
         pose proof (modrm_encode_reg t (num_of_gpr d) (Encode.le4 v ++ tail) ltac:(lia) (num_of_gpr_range d)) as Hm;
         cbv zeta in Hm; fold mo in Hm; rewrite Hmx, Hmb, Hmf in *; replace (8 <=? t) with false in Hm by reflexivity; simpl;
         destruct (8 <=? num_of_gpr d) eqn:Ed; simpl;
         rewrite <- !app_assoc; simpl; unfold decode_x86_raw; simpl;
         rewrite Hm, ?le4_app_read_u32, ?le4_cons_read_u32, Hmod; simpl; rewrite gpr_num_roundtrip, length_app, Hml, ?length_le4;
         simpl; reflexivity).
  - unfold Encode.imm_norm in En.
    destruct ((-2147483648 <=? k) && (k <=? 4294967295)) eqn:E; [discriminate |].
    apply andb_false_iff in E as [E | E]; apply Z.leb_gt in E; lia.
Qed.

(** Symbolic round-trips for 32-bit memory loads and stores across all
    three sandbox regions: stack (`off(%rsp)`), shadow roots (`off(%r15)`),
    and arena (`disp(%r14, %idx, 2)` with `idx <> RSp`). *)
Theorem encode_decode_mov32_mem_load : forall pc off d idx tail,
    -2147483648 <= off <= 2147483647 ->
    idx <> RSp ->
    (match Encode.mov W32 [PMem false (MBase off 4 None); PReg (mkreg (num_of_gpr d) C32)] with
     | Some (IBytes bs []) => decode_x86_raw pc (bs ++ tail) = Some (RIns (IMov32 (O32Stack off) d), length bs)
     | _ => False end) /\
    (match Encode.mov W32 [PMem false (MBase off 15 None); PReg (mkreg (num_of_gpr d) C32)] with
     | Some (IBytes bs []) => decode_x86_raw pc (bs ++ tail) = Some (RIns (IMov32 (O32Root off) d), length bs)
     | _ => False end) /\
    (match Encode.mov W32 [PMem false (MBase off 14 (Some (num_of_gpr idx, 1))); PReg (mkreg (num_of_gpr d) C32)] with
     | Some (IBytes bs []) => decode_x86_raw pc (bs ++ tail) = Some (RIns (IMov32 (O32Arena off idx) d), length bs)
     | _ => False end).
Proof.
  intros pc off d idx tail Hoff Hidx.
  assert (Hidx4 : num_of_gpr idx <> 4) by (destruct idx; simpl; try congruence; lia).
  repeat split.
  - pose proof (modrm_encode_base (num_of_gpr d) off 4 tail (num_of_gpr_range d) ltac:(lia) Hoff) as Hm.
    cbv zeta in Hm.
    destruct (modrm_base_fields (num_of_gpr d) off 4) as [Hmx [Hmb Hmf]].
    unfold Encode.mov; simpl; unfold Encode.modrm_ins; simpl.
    set (mo := Encode.modrm (num_of_gpr d) (RmMem (MBase off 4 None))) in *.
    rewrite Hmx, Hmb, Hmf in *. change (8 <=? 4) with false in Hm. simpl.
    destruct (8 <=? num_of_gpr d) eqn:Ed; simpl;
    rewrite ?app_nil_r; unfold decode_x86_raw; simpl; rewrite Hm; simpl; rewrite !gpr_num_roundtrip; simpl;
    repeat f_equal; lia.
  - pose proof (modrm_encode_base (num_of_gpr d) off 15 tail (num_of_gpr_range d) ltac:(lia) Hoff) as Hm.
    cbv zeta in Hm.
    destruct (modrm_base_fields (num_of_gpr d) off 15) as [Hmx [Hmb Hmf]].
    unfold Encode.mov; simpl; unfold Encode.modrm_ins; simpl.
    set (mo := Encode.modrm (num_of_gpr d) (RmMem (MBase off 15 None))) in *.
    rewrite Hmx, Hmb, Hmf in *. change (8 <=? 15) with true in Hm. simpl.
    destruct (8 <=? num_of_gpr d) eqn:Ed; simpl;
    rewrite ?app_nil_r; unfold decode_x86_raw; simpl; rewrite Hm; simpl; rewrite !gpr_num_roundtrip; simpl;
    repeat f_equal; lia.
  - pose proof (modrm_encode_index (num_of_gpr d) off 14 (num_of_gpr idx) 1 tail
                  (num_of_gpr_range d) ltac:(lia) (num_of_gpr_range idx) Hidx4 ltac:(lia) Hoff) as Hm.
    cbv zeta in Hm.
    destruct (modrm_index_fields (num_of_gpr d) off 14 (num_of_gpr idx) 1) as [Hmx [Hmb Hmf]].
    unfold Encode.mov; simpl; unfold Encode.modrm_ins; simpl.
    set (mo := Encode.modrm (num_of_gpr d) (RmMem (MBase off 14 (Some (num_of_gpr idx, 1))))) in *.
    rewrite Hmx, Hmb, Hmf in *. change (8 <=? 14) with true in Hm. change (scale_of_ss 1) with 2 in Hm. simpl.
    destruct (8 <=? num_of_gpr d) eqn:Ed, (8 <=? num_of_gpr idx) eqn:Ex; simpl;
    rewrite ?app_nil_r; unfold decode_x86_raw; simpl; rewrite Hm; simpl; rewrite !gpr_num_roundtrip; simpl;
    repeat f_equal; lia.
Qed.

Theorem encode_decode_store32_reg : forall pc off s idx tail,
    -2147483648 <= off <= 2147483647 ->
    idx <> RSp ->
    (match Encode.mov W32 [PReg (mkreg (num_of_gpr s) C32); PMem false (MBase off 4 None)] with
     | Some (IBytes bs []) => decode_x86_raw pc (bs ++ tail) = Some (RIns (IStoreStack32 (IRReg s) off), length bs)
     | _ => False end) /\
    (match Encode.mov W32 [PReg (mkreg (num_of_gpr s) C32); PMem false (MBase off 15 None)] with
     | Some (IBytes bs []) => decode_x86_raw pc (bs ++ tail) = Some (RIns (IStoreRoot32 (IRReg s) off), length bs)
     | _ => False end) /\
    (match Encode.mov W32 [PReg (mkreg (num_of_gpr s) C32); PMem false (MBase off 14 (Some (num_of_gpr idx, 1)))] with
     | Some (IBytes bs []) => decode_x86_raw pc (bs ++ tail) = Some (RIns (IStoreArena32 (IRReg s) off idx), length bs)
     | _ => False end).
Proof.
  intros pc off s idx tail Hoff Hidx.
  assert (Hidx4 : num_of_gpr idx <> 4) by (destruct idx; simpl; try congruence; lia).
  repeat split.
  - pose proof (modrm_encode_base (num_of_gpr s) off 4 tail (num_of_gpr_range s) ltac:(lia) Hoff) as Hm.
    cbv zeta in Hm.
    destruct (modrm_base_fields (num_of_gpr s) off 4) as [Hmx [Hmb Hmf]].
    unfold Encode.mov; simpl; unfold Encode.modrm_ins; simpl.
    set (mo := Encode.modrm (num_of_gpr s) (RmMem (MBase off 4 None))) in *.
    rewrite Hmx, Hmb, Hmf in *. change (8 <=? 4) with false in Hm. simpl.
    destruct (8 <=? num_of_gpr s) eqn:Es; simpl;
    rewrite ?app_nil_r; unfold decode_x86_raw; simpl; rewrite Hm; simpl; rewrite !gpr_num_roundtrip; simpl;
    repeat f_equal; lia.
  - pose proof (modrm_encode_base (num_of_gpr s) off 15 tail (num_of_gpr_range s) ltac:(lia) Hoff) as Hm.
    cbv zeta in Hm.
    destruct (modrm_base_fields (num_of_gpr s) off 15) as [Hmx [Hmb Hmf]].
    unfold Encode.mov; simpl; unfold Encode.modrm_ins; simpl.
    set (mo := Encode.modrm (num_of_gpr s) (RmMem (MBase off 15 None))) in *.
    rewrite Hmx, Hmb, Hmf in *. change (8 <=? 15) with true in Hm. simpl.
    destruct (8 <=? num_of_gpr s) eqn:Es; simpl;
    rewrite ?app_nil_r; unfold decode_x86_raw; simpl; rewrite Hm; simpl; rewrite !gpr_num_roundtrip; simpl;
    repeat f_equal; lia.
  - pose proof (modrm_encode_index (num_of_gpr s) off 14 (num_of_gpr idx) 1 tail
                  (num_of_gpr_range s) ltac:(lia) (num_of_gpr_range idx) Hidx4 ltac:(lia) Hoff) as Hm.
    cbv zeta in Hm.
    destruct (modrm_index_fields (num_of_gpr s) off 14 (num_of_gpr idx) 1) as [Hmx [Hmb Hmf]].
    unfold Encode.mov; simpl; unfold Encode.modrm_ins; simpl.
    set (mo := Encode.modrm (num_of_gpr s) (RmMem (MBase off 14 (Some (num_of_gpr idx, 1))))) in *.
    rewrite Hmx, Hmb, Hmf in *. change (8 <=? 14) with true in Hm. change (scale_of_ss 1) with 2 in Hm. simpl.
    destruct (8 <=? num_of_gpr s) eqn:Es, (8 <=? num_of_gpr idx) eqn:Ex; simpl;
    rewrite ?app_nil_r; unfold decode_x86_raw; simpl; rewrite Hm; simpl; rewrite !gpr_num_roundtrip; simpl;
    repeat f_equal; lia.
Qed.

Theorem encode_decode_store32_imm : forall pc k off idx tail,
    -2147483648 <= k <= 4294967295 ->
    -2147483648 <= off <= 2147483647 ->
    idx <> RSp ->
    (match Encode.mov W32 [PImm k; PMem false (MBase off 4 None)] with
     | Some (IBytes bs []) =>
         decode_x86_raw pc (bs ++ tail) = Some (RIns (IStoreStack32 (IRImm (k mod 4294967296)) off), length bs)
     | _ => False end) /\
    (match Encode.mov W32 [PImm k; PMem false (MBase off 15 None)] with
     | Some (IBytes bs []) =>
         decode_x86_raw pc (bs ++ tail) = Some (RIns (IStoreRoot32 (IRImm (k mod 4294967296)) off), length bs)
     | _ => False end) /\
    (match Encode.mov W32 [PImm k; PMem false (MBase off 14 (Some (num_of_gpr idx, 1)))] with
     | Some (IBytes bs []) =>
         decode_x86_raw pc (bs ++ tail) = Some (RIns (IStoreArena32 (IRImm (k mod 4294967296)) off idx), length bs)
     | _ => False end).
Proof.
  intros pc k off idx tail Hk Hoff Hidx.
  assert (Hidx4 : num_of_gpr idx <> 4) by (destruct idx; simpl; try congruence; lia).
  assert (Hk_rg : (-2147483648 <=? k) && (k <=? 4294967295) = true)
    by (apply andb_true_iff; split; apply Z.leb_le; lia).
  destruct (Encode.imm_norm W32 k) as [v |] eqn:En;
    [| unfold Encode.imm_norm in En; rewrite Hk_rg in En; discriminate].
  destruct (imm_norm_W32_range k v En) as [_ Hmod].
  repeat split.
  - unfold Encode.mov; cbn [has_xmm existsb xmm Encode.gpr rclass_eqb wcls].
    rewrite En. unfold Encode.modrm_ins, Encode.imm_bytes; simpl.
    destruct (modrm_base_fields 0 off 4) as [Hmx [Hmb Hmf]].
    set (mo := Encode.modrm 0 (RmMem (MBase off 4 None))) in *.
    pose proof (modrm_encode_base 0 off 4 (Encode.le4 v ++ tail) ltac:(lia) ltac:(lia) Hoff) as Hm.
    cbv zeta in Hm. fold mo in Hm. rewrite Hmx, Hmb, Hmf in *. change (8 <=? 0) with false in Hm.
    change (8 <=? 4) with false in Hm. simpl.
    rewrite <- !app_assoc; simpl; unfold decode_x86_raw; simpl.
    rewrite Hm, ?le4_app_read_u32, ?le4_cons_read_u32, Hmod, length_app, ?length_le4; simpl;
    repeat f_equal; lia.
  - unfold Encode.mov; cbn [has_xmm existsb xmm Encode.gpr rclass_eqb wcls].
    rewrite En. unfold Encode.modrm_ins, Encode.imm_bytes; simpl.
    destruct (modrm_base_fields 0 off 15) as [Hmx [Hmb Hmf]].
    set (mo := Encode.modrm 0 (RmMem (MBase off 15 None))) in *.
    pose proof (modrm_encode_base 0 off 15 (Encode.le4 v ++ tail) ltac:(lia) ltac:(lia) Hoff) as Hm.
    cbv zeta in Hm. fold mo in Hm. rewrite Hmx, Hmb, Hmf in *. change (8 <=? 0) with false in Hm.
    change (8 <=? 15) with true in Hm. simpl.
    rewrite <- !app_assoc; simpl; unfold decode_x86_raw; simpl.
    rewrite Hm, ?le4_app_read_u32, ?le4_cons_read_u32, Hmod, length_app, ?length_le4; simpl;
    repeat f_equal; lia.
  - unfold Encode.mov; cbn [has_xmm existsb xmm Encode.gpr rclass_eqb wcls].
    rewrite En. unfold Encode.modrm_ins, Encode.imm_bytes; simpl.
    destruct (modrm_index_fields 0 off 14 (num_of_gpr idx) 1) as [Hmx [Hmb Hmf]].
    set (mo := Encode.modrm 0 (RmMem (MBase off 14 (Some (num_of_gpr idx, 1))))) in *.
    pose proof (modrm_encode_index 0 off 14 (num_of_gpr idx) 1 (Encode.le4 v ++ tail)
                  ltac:(lia) ltac:(lia) (num_of_gpr_range idx) Hidx4 ltac:(lia) Hoff) as Hm.
    cbv zeta in Hm. fold mo in Hm. rewrite Hmx, Hmb, Hmf in *.
    change (8 <=? 0) with false in Hm. change (8 <=? 14) with true in Hm.
    change (scale_of_ss 1) with 2 in Hm. simpl.
    destruct (8 <=? num_of_gpr idx) eqn:Ex; simpl;
    rewrite <- !app_assoc; simpl; unfold decode_x86_raw; simpl;
    rewrite Hm, ?le4_app_read_u32, ?le4_cons_read_u32, Hmod, !gpr_num_roundtrip, length_app, ?length_le4; simpl;
    repeat f_equal; lia.
Qed.

Theorem encode_decode_alu32_mem_load : forall pc op off d idx tail,
    (op = 0 \/ op = 1 \/ op = 4 \/ op = 5 \/ op = 6 \/ op = 7) ->
    -2147483648 <= off <= 2147483647 ->
    idx <> RSp ->
    let exp (m : op32) :=
      if op =? 7 then RIns (ICmp32 m (O32Reg d))
      else match alu_of_op op with Some a => RIns (IAlu32 a m d) | None => RIns IBad end in
    (match Encode.alu op W32 [PMem false (MBase off 4 None); PReg (mkreg (num_of_gpr d) C32)] with
     | Some (IBytes bs []) => decode_x86_raw pc (bs ++ tail) = Some (exp (O32Stack off), length bs)
     | _ => False end) /\
    (match Encode.alu op W32 [PMem false (MBase off 15 None); PReg (mkreg (num_of_gpr d) C32)] with
     | Some (IBytes bs []) => decode_x86_raw pc (bs ++ tail) = Some (exp (O32Root off), length bs)
     | _ => False end) /\
    (match Encode.alu op W32 [PMem false (MBase off 14 (Some (num_of_gpr idx, 1))); PReg (mkreg (num_of_gpr d) C32)] with
     | Some (IBytes bs []) => decode_x86_raw pc (bs ++ tail) = Some (exp (O32Arena off idx), length bs)
     | _ => False end).
Proof.
  intros pc op off d idx tail Hop Hoff Hidx exp.
  assert (Hidx4 : num_of_gpr idx <> 4) by (destruct idx; simpl; try congruence; lia).
  repeat split.
  - pose proof (modrm_encode_base (num_of_gpr d) off 4 tail (num_of_gpr_range d) ltac:(lia) Hoff) as Hm.
    cbv zeta in Hm.
    destruct (modrm_base_fields (num_of_gpr d) off 4) as [Hmx [Hmb Hmf]].
    unfold Encode.alu, exp; simpl; unfold Encode.modrm_ins; simpl.
    set (mo := Encode.modrm (num_of_gpr d) (RmMem (MBase off 4 None))) in *.
    rewrite Hmx, Hmb, Hmf in *. change (8 <=? 4) with false in Hm. simpl.
    destruct Hop as [-> | [-> | [-> | [-> | [-> | ->]]]]];
    destruct (8 <=? num_of_gpr d) eqn:Ed; simpl;
    rewrite ?app_nil_r; unfold decode_x86_raw; simpl; rewrite Hm; simpl; rewrite !gpr_num_roundtrip; simpl;
    repeat f_equal; lia.
  - pose proof (modrm_encode_base (num_of_gpr d) off 15 tail (num_of_gpr_range d) ltac:(lia) Hoff) as Hm.
    cbv zeta in Hm.
    destruct (modrm_base_fields (num_of_gpr d) off 15) as [Hmx [Hmb Hmf]].
    unfold Encode.alu, exp; simpl; unfold Encode.modrm_ins; simpl.
    set (mo := Encode.modrm (num_of_gpr d) (RmMem (MBase off 15 None))) in *.
    rewrite Hmx, Hmb, Hmf in *. change (8 <=? 15) with true in Hm. simpl.
    destruct Hop as [-> | [-> | [-> | [-> | [-> | ->]]]]];
    destruct (8 <=? num_of_gpr d) eqn:Ed; simpl;
    rewrite ?app_nil_r; unfold decode_x86_raw; simpl; rewrite Hm; simpl; rewrite !gpr_num_roundtrip; simpl;
    repeat f_equal; lia.
  - pose proof (modrm_encode_index (num_of_gpr d) off 14 (num_of_gpr idx) 1 tail
                  (num_of_gpr_range d) ltac:(lia) (num_of_gpr_range idx) Hidx4 ltac:(lia) Hoff) as Hm.
    cbv zeta in Hm.
    destruct (modrm_index_fields (num_of_gpr d) off 14 (num_of_gpr idx) 1) as [Hmx [Hmb Hmf]].
    unfold Encode.alu, exp; simpl; unfold Encode.modrm_ins; simpl.
    set (mo := Encode.modrm (num_of_gpr d) (RmMem (MBase off 14 (Some (num_of_gpr idx, 1))))) in *.
    rewrite Hmx, Hmb, Hmf in *. change (8 <=? 14) with true in Hm. change (scale_of_ss 1) with 2 in Hm. simpl.
    destruct Hop as [-> | [-> | [-> | [-> | [-> | ->]]]]];
    destruct (8 <=? num_of_gpr d) eqn:Ed, (8 <=? num_of_gpr idx) eqn:Ex; simpl;
    rewrite ?app_nil_r; unfold decode_x86_raw; simpl; rewrite Hm; simpl; rewrite !gpr_num_roundtrip; simpl;
    repeat f_equal; lia.
Qed.

Theorem encode_decode_imul32_mem_load : forall pc off d idx tail,
    -2147483648 <= off <= 2147483647 ->
    idx <> RSp ->
    (match Encode.imul W32 [PMem false (MBase off 4 None); PReg (mkreg (num_of_gpr d) C32)] with
     | Some (IBytes bs []) => decode_x86_raw pc (bs ++ tail) = Some (RIns (IAlu32 AluMul (O32Stack off) d), length bs)
     | _ => False end) /\
    (match Encode.imul W32 [PMem false (MBase off 15 None); PReg (mkreg (num_of_gpr d) C32)] with
     | Some (IBytes bs []) => decode_x86_raw pc (bs ++ tail) = Some (RIns (IAlu32 AluMul (O32Root off) d), length bs)
     | _ => False end) /\
    (match Encode.imul W32 [PMem false (MBase off 14 (Some (num_of_gpr idx, 1))); PReg (mkreg (num_of_gpr d) C32)] with
     | Some (IBytes bs []) => decode_x86_raw pc (bs ++ tail) = Some (RIns (IAlu32 AluMul (O32Arena off idx) d), length bs)
     | _ => False end).
Proof.
  intros pc off d idx tail Hoff Hidx.
  assert (Hidx4 : num_of_gpr idx <> 4) by (destruct idx; simpl; try congruence; lia).
  repeat split.
  - pose proof (modrm_encode_base (num_of_gpr d) off 4 tail (num_of_gpr_range d) ltac:(lia) Hoff) as Hm.
    cbv zeta in Hm.
    destruct (modrm_base_fields (num_of_gpr d) off 4) as [Hmx [Hmb Hmf]].
    unfold Encode.imul; simpl; unfold Encode.modrm_ins; simpl.
    set (mo := Encode.modrm (num_of_gpr d) (RmMem (MBase off 4 None))) in *.
    rewrite Hmx, Hmb, Hmf in *. change (8 <=? 4) with false in Hm. simpl.
    destruct (8 <=? num_of_gpr d) eqn:Ed; simpl;
    rewrite ?app_nil_r; unfold decode_x86_raw; simpl; rewrite Hm; simpl; rewrite !gpr_num_roundtrip; simpl;
    repeat f_equal; lia.
  - pose proof (modrm_encode_base (num_of_gpr d) off 15 tail (num_of_gpr_range d) ltac:(lia) Hoff) as Hm.
    cbv zeta in Hm.
    destruct (modrm_base_fields (num_of_gpr d) off 15) as [Hmx [Hmb Hmf]].
    unfold Encode.imul; simpl; unfold Encode.modrm_ins; simpl.
    set (mo := Encode.modrm (num_of_gpr d) (RmMem (MBase off 15 None))) in *.
    rewrite Hmx, Hmb, Hmf in *. change (8 <=? 15) with true in Hm. simpl.
    destruct (8 <=? num_of_gpr d) eqn:Ed; simpl;
    rewrite ?app_nil_r; unfold decode_x86_raw; simpl; rewrite Hm; simpl; rewrite !gpr_num_roundtrip; simpl;
    repeat f_equal; lia.
  - pose proof (modrm_encode_index (num_of_gpr d) off 14 (num_of_gpr idx) 1 tail
                  (num_of_gpr_range d) ltac:(lia) (num_of_gpr_range idx) Hidx4 ltac:(lia) Hoff) as Hm.
    cbv zeta in Hm.
    destruct (modrm_index_fields (num_of_gpr d) off 14 (num_of_gpr idx) 1) as [Hmx [Hmb Hmf]].
    unfold Encode.imul; simpl; unfold Encode.modrm_ins; simpl.
    set (mo := Encode.modrm (num_of_gpr d) (RmMem (MBase off 14 (Some (num_of_gpr idx, 1))))) in *.
    rewrite Hmx, Hmb, Hmf in *. change (8 <=? 14) with true in Hm. change (scale_of_ss 1) with 2 in Hm. simpl.
    destruct (8 <=? num_of_gpr d) eqn:Ed, (8 <=? num_of_gpr idx) eqn:Ex; simpl;
    rewrite ?app_nil_r; unfold decode_x86_raw; simpl; rewrite Hm; simpl; rewrite !gpr_num_roundtrip; simpl;
    repeat f_equal; lia.
Qed.

Theorem encode_decode_cmp32_mem_dst : forall pc k s off idx tail,
    -2147483648 <= k <= 4294967295 ->
    -2147483648 <= off <= 2147483647 ->
    idx <> RSp ->
    (match Encode.alu 7 W32 [PReg (mkreg (num_of_gpr s) C32); PMem false (MBase off 4 None)] with
     | Some (IBytes bs []) => decode_x86_raw pc (bs ++ tail) = Some (RIns (ICmp32 (O32Reg s) (O32Stack off)), length bs)
     | _ => False end) /\
    (match Encode.alu 7 W32 [PReg (mkreg (num_of_gpr s) C32); PMem false (MBase off 15 None)] with
     | Some (IBytes bs []) => decode_x86_raw pc (bs ++ tail) = Some (RIns (ICmp32 (O32Reg s) (O32Root off)), length bs)
     | _ => False end) /\
    (match Encode.alu 7 W32 [PReg (mkreg (num_of_gpr s) C32); PMem false (MBase off 14 (Some (num_of_gpr idx, 1)))] with
     | Some (IBytes bs []) => decode_x86_raw pc (bs ++ tail) = Some (RIns (ICmp32 (O32Reg s) (O32Arena off idx)), length bs)
     | _ => False end) /\
    (match Encode.alu 7 W32 [PImm k; PMem false (MBase off 4 None)] with
     | Some (IBytes bs []) => decode_x86_raw pc (bs ++ tail) = Some (RIns (ICmp32 (O32Imm (k mod 4294967296)) (O32Stack off)), length bs)
     | _ => False end) /\
    (match Encode.alu 7 W32 [PImm k; PMem false (MBase off 15 None)] with
     | Some (IBytes bs []) => decode_x86_raw pc (bs ++ tail) = Some (RIns (ICmp32 (O32Imm (k mod 4294967296)) (O32Root off)), length bs)
     | _ => False end) /\
    (match Encode.alu 7 W32 [PImm k; PMem false (MBase off 14 (Some (num_of_gpr idx, 1)))] with
     | Some (IBytes bs []) => decode_x86_raw pc (bs ++ tail) = Some (RIns (ICmp32 (O32Imm (k mod 4294967296)) (O32Arena off idx)), length bs)
     | _ => False end).
Proof.
  intros pc k s off idx tail Hk Hoff Hidx.
  assert (Hidx4 : num_of_gpr idx <> 4) by (destruct idx; simpl; try congruence; lia).
  assert (Hk_rg : (-2147483648 <=? k) && (k <=? 4294967295) = true)
    by (apply andb_true_iff; split; apply Z.leb_le; lia).
  destruct (Encode.imm_norm W32 k) as [v |] eqn:En;
    [| unfold Encode.imm_norm in En; rewrite Hk_rg in En; discriminate].
  destruct (imm_norm_W32_range k v En) as [_ Hmod].
  repeat split.
  - pose proof (modrm_encode_base (num_of_gpr s) off 4 tail (num_of_gpr_range s) ltac:(lia) Hoff) as Hm.
    cbv zeta in Hm. destruct (modrm_base_fields (num_of_gpr s) off 4) as [Hmx [Hmb Hmf]].
    unfold Encode.alu; simpl; unfold Encode.modrm_ins; simpl.
    set (mo := Encode.modrm (num_of_gpr s) (RmMem (MBase off 4 None))) in *.
    rewrite Hmx, Hmb, Hmf in *. change (8 <=? 4) with false in Hm. simpl.
    destruct (8 <=? num_of_gpr s) eqn:Es; simpl;
    rewrite ?app_nil_r; unfold decode_x86_raw; simpl; rewrite Hm; simpl; rewrite !gpr_num_roundtrip; simpl;
    repeat f_equal; lia.
  - pose proof (modrm_encode_base (num_of_gpr s) off 15 tail (num_of_gpr_range s) ltac:(lia) Hoff) as Hm.
    cbv zeta in Hm. destruct (modrm_base_fields (num_of_gpr s) off 15) as [Hmx [Hmb Hmf]].
    unfold Encode.alu; simpl; unfold Encode.modrm_ins; simpl.
    set (mo := Encode.modrm (num_of_gpr s) (RmMem (MBase off 15 None))) in *.
    rewrite Hmx, Hmb, Hmf in *. change (8 <=? 15) with true in Hm. simpl.
    destruct (8 <=? num_of_gpr s) eqn:Es; simpl;
    rewrite ?app_nil_r; unfold decode_x86_raw; simpl; rewrite Hm; simpl; rewrite !gpr_num_roundtrip; simpl;
    repeat f_equal; lia.
  - pose proof (modrm_encode_index (num_of_gpr s) off 14 (num_of_gpr idx) 1 tail
                  (num_of_gpr_range s) ltac:(lia) (num_of_gpr_range idx) Hidx4 ltac:(lia) Hoff) as Hm.
    cbv zeta in Hm. destruct (modrm_index_fields (num_of_gpr s) off 14 (num_of_gpr idx) 1) as [Hmx [Hmb Hmf]].
    unfold Encode.alu; simpl; unfold Encode.modrm_ins; simpl.
    set (mo := Encode.modrm (num_of_gpr s) (RmMem (MBase off 14 (Some (num_of_gpr idx, 1))))) in *.
    rewrite Hmx, Hmb, Hmf in *. change (8 <=? 14) with true in Hm. change (scale_of_ss 1) with 2 in Hm. simpl.
    destruct (8 <=? num_of_gpr s) eqn:Es, (8 <=? num_of_gpr idx) eqn:Ex; simpl;
    rewrite ?app_nil_r; unfold decode_x86_raw; simpl; rewrite Hm; simpl; rewrite !gpr_num_roundtrip; simpl;
    repeat f_equal; lia.
  - unfold Encode.alu; cbn [rm_of rclass_eqb wcls force8]; rewrite En.
    unfold Encode.fits8; destruct ((-128 <=? v) && (v <=? 127)) eqn:E8.
    + apply andb_prop in E8 as [H1 H2]; apply Z.leb_le in H1, H2.
      unfold Encode.modrm_ins; simpl.
      destruct (modrm_base_fields 7 off 4) as [Hmx [Hmb Hmf]].
      set (mo := Encode.modrm 7 (RmMem (MBase off 4 None))) in *.
      pose proof (modrm_encode_base 7 off 4 (Encode.byte v :: tail) ltac:(lia) ltac:(lia) Hoff) as Hm.
      cbv zeta in Hm; fold mo in Hm; rewrite Hmx, Hmb, Hmf in *.
      change (8 <=? 7) with false in Hm; change (8 <=? 4) with false in Hm; simpl.
      rewrite <- !app_assoc; simpl; unfold decode_x86_raw; simpl.
      rewrite Hm, byte_ok_byte, wrap32_s8_byte, Hmod, length_app by lia; simpl; repeat f_equal; lia.
    + unfold Encode.is_acc, Encode.modrm_ins, Encode.imm_bytes; simpl.
      destruct (modrm_base_fields 7 off 4) as [Hmx [Hmb Hmf]].
      set (mo := Encode.modrm 7 (RmMem (MBase off 4 None))) in *.
      pose proof (modrm_encode_base 7 off 4 (Encode.le4 v ++ tail) ltac:(lia) ltac:(lia) Hoff) as Hm.
      cbv zeta in Hm; fold mo in Hm; rewrite Hmx, Hmb, Hmf in *.
      change (8 <=? 7) with false in Hm; change (8 <=? 4) with false in Hm; simpl.
      rewrite <- !app_assoc; simpl; unfold decode_x86_raw; simpl.
      rewrite Hm, ?le4_app_read_u32, ?le4_cons_read_u32, Hmod, length_app, ?length_le4; simpl;
      repeat f_equal; lia.
  - unfold Encode.alu; cbn [rm_of rclass_eqb wcls force8]; rewrite En.
    unfold Encode.fits8; destruct ((-128 <=? v) && (v <=? 127)) eqn:E8.
    + apply andb_prop in E8 as [H1 H2]; apply Z.leb_le in H1, H2.
      unfold Encode.modrm_ins; simpl.
      destruct (modrm_base_fields 7 off 15) as [Hmx [Hmb Hmf]].
      set (mo := Encode.modrm 7 (RmMem (MBase off 15 None))) in *.
      pose proof (modrm_encode_base 7 off 15 (Encode.byte v :: tail) ltac:(lia) ltac:(lia) Hoff) as Hm.
      cbv zeta in Hm; fold mo in Hm; rewrite Hmx, Hmb, Hmf in *.
      change (8 <=? 7) with false in Hm; change (8 <=? 15) with true in Hm; simpl.
      rewrite <- !app_assoc; simpl; unfold decode_x86_raw; simpl.
      rewrite Hm, byte_ok_byte, wrap32_s8_byte, Hmod, length_app by lia; simpl; repeat f_equal; lia.
    + unfold Encode.is_acc, Encode.modrm_ins, Encode.imm_bytes; simpl.
      destruct (modrm_base_fields 7 off 15) as [Hmx [Hmb Hmf]].
      set (mo := Encode.modrm 7 (RmMem (MBase off 15 None))) in *.
      pose proof (modrm_encode_base 7 off 15 (Encode.le4 v ++ tail) ltac:(lia) ltac:(lia) Hoff) as Hm.
      cbv zeta in Hm; fold mo in Hm; rewrite Hmx, Hmb, Hmf in *.
      change (8 <=? 7) with false in Hm; change (8 <=? 15) with true in Hm; simpl.
      rewrite <- !app_assoc; simpl; unfold decode_x86_raw; simpl.
      rewrite Hm, ?le4_app_read_u32, ?le4_cons_read_u32, Hmod, length_app, ?length_le4; simpl;
      repeat f_equal; lia.
  - unfold Encode.alu; cbn [rm_of rclass_eqb wcls force8]; rewrite En.
    unfold Encode.fits8; destruct ((-128 <=? v) && (v <=? 127)) eqn:E8.
    + apply andb_prop in E8 as [H1 H2]; apply Z.leb_le in H1, H2.
      unfold Encode.modrm_ins; simpl.
      destruct (modrm_index_fields 7 off 14 (num_of_gpr idx) 1) as [Hmx [Hmb Hmf]].
      set (mo := Encode.modrm 7 (RmMem (MBase off 14 (Some (num_of_gpr idx, 1))))) in *.
      pose proof (modrm_encode_index 7 off 14 (num_of_gpr idx) 1 (Encode.byte v :: tail)
                    ltac:(lia) ltac:(lia) (num_of_gpr_range idx) Hidx4 ltac:(lia) Hoff) as Hm.
      cbv zeta in Hm; fold mo in Hm; rewrite Hmx, Hmb, Hmf in *.
      change (8 <=? 7) with false in Hm; change (8 <=? 14) with true in Hm;
      change (scale_of_ss 1) with 2 in Hm; simpl.
      destruct (8 <=? num_of_gpr idx) eqn:Ex; simpl;
      rewrite <- !app_assoc; simpl; unfold decode_x86_raw; simpl;
      rewrite Hm, byte_ok_byte, wrap32_s8_byte, Hmod by lia; simpl;
      rewrite !gpr_num_roundtrip, length_app; simpl; repeat f_equal; lia.
    + unfold Encode.is_acc, Encode.modrm_ins, Encode.imm_bytes; simpl.
      destruct (modrm_index_fields 7 off 14 (num_of_gpr idx) 1) as [Hmx [Hmb Hmf]].
      set (mo := Encode.modrm 7 (RmMem (MBase off 14 (Some (num_of_gpr idx, 1))))) in *.
      pose proof (modrm_encode_index 7 off 14 (num_of_gpr idx) 1 (Encode.le4 v ++ tail)
                    ltac:(lia) ltac:(lia) (num_of_gpr_range idx) Hidx4 ltac:(lia) Hoff) as Hm.
      cbv zeta in Hm; fold mo in Hm; rewrite Hmx, Hmb, Hmf in *.
      change (8 <=? 7) with false in Hm; change (8 <=? 14) with true in Hm;
      change (scale_of_ss 1) with 2 in Hm; simpl.
      destruct (8 <=? num_of_gpr idx) eqn:Ex; simpl;
      rewrite <- !app_assoc; simpl; unfold decode_x86_raw; simpl;
      rewrite Hm, ?le4_app_read_u32, ?le4_cons_read_u32, Hmod; simpl;
      rewrite !gpr_num_roundtrip, length_app, ?length_le4; simpl; repeat f_equal; lia.
Qed.
