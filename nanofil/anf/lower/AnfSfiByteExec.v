(** Connecting the typed SFI semantics of [AnfSfi.v] to concrete x86-64
    machine bytes closes the gap between verified assembly models and the
    bytes fetched by the processor. This module defines a byte-level
    fetch-decode-execute semantics over [Backend.Amd64Machine.machine],
    [Backend.Amd64Memory.byte_map], and [AnfSfiDisasm.decode_x86_raw].

    Every instruction executes by fetching a 12-byte window at the concrete
    64-bit virtual instruction pointer `%rip`, decoding it with
    [AnfSfiDisasm.decode_x86_raw], reading `.bss` limit slots and
    `.data.rel.ro` dispatch entries directly from memory, and pushing real
    64-bit code return addresses onto the hardware stack. After proving
    prefix-extension determinism and PIC relocation invariance of
    [decode_x86_raw], this module proves a lockstep simulation theorem
    lifting [AnfSfiSound.anf_sfi_sound] directly to byte-level execution at
    any runtime load bias. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Nanofil Require Import Maps.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine.
From Anf Require Import AnfSfi AnfSfiValid AnfSfiSound AnfSfiDisasm AnfSfiEncodeSound.
Import ListNotations.
Local Open Scope Z_scope.

(** ## Byte Fetching, Prefix Monotonicity, and PIC Relocation Invariance

    Hardware instruction fetch reads a fixed-width byte window from memory
    at `%rip`. Two structural properties of [decode_x86_raw] ensure that
    hardware decoding matches static verification at any runtime load bias:
    appending trailing bytes never changes a decoded instruction, and
    shifting the virtual address by a constant load bias shifts every
    decoded PC-relative target by the same bias. *)

Fixpoint fetch_bytes (mem : byte_map) (addr : Z) (k : nat) : list Z :=
  match k with
  | O => []
  | S k' => Z.land (mem addr) 255 :: fetch_bytes mem (addr + 1) k'
  end.

Lemma fetch_bytes_ext : forall m1 m2 addr k,
    (forall a, addr <= a < addr + Z.of_nat k -> m1 a = m2 a) ->
    fetch_bytes m1 addr k = fetch_bytes m2 addr k.
Proof.
  intros m1 m2 addr k. revert addr.
  induction k as [| k' IH]; intros addr H; [reflexivity |].
  simpl. f_equal.
  - f_equal. apply H. lia.
  - apply IH. intros a Ha. apply H. lia.
Qed.

Lemma fetch_bytes_len : forall mem addr k,
    length (fetch_bytes mem addr k) = k.
Proof.
  intros mem addr k. revert addr.
  induction k as [| k' IH]; intro addr; simpl; [reflexivity | f_equal; apply IH].
Qed.

Lemma fetch_bytes_split : forall mem addr k1 k2,
    fetch_bytes mem addr (k1 + k2)%nat =
    fetch_bytes mem addr k1 ++ fetch_bytes mem (addr + Z.of_nat k1) k2.
Proof.
  intros mem addr k1 k2. revert addr.
  induction k1 as [| k1' IH]; intro addr; simpl.
  - rewrite Z.add_0_r. reflexivity.
  - f_equal. rewrite IH. f_equal. f_equal. lia.
Qed.

Lemma read_u32_list_app : forall bs u rest tail,
    read_u32_list bs = Some (u, rest) ->
    read_u32_list (bs ++ tail) = Some (u, rest ++ tail).
Proof.
  intros bs u rest tail H.
  destruct bs as [| b0 [| b1 [| b2 [| b3 r]]]]; try discriminate.
  cbn [app]. unfold read_u32_list in *.
  destruct (byte_ok b0 && byte_ok b1 && byte_ok b2 && byte_ok b3); [| discriminate].
  inversion H; subst; reflexivity.
Qed.

Lemma read_disp_app : forall md bs disp dlen rest tail,
    read_disp md bs = Some (disp, dlen, rest) ->
    read_disp md (bs ++ tail) = Some (disp, dlen, rest ++ tail).
Proof.
  intros md bs disp dlen rest tail H.
  unfold read_disp in *.
  destruct md as [| p | p]; [inversion H; subst; reflexivity | | discriminate].
  destruct p as [p | p |]; try discriminate.
  - destruct p; try discriminate.
    destruct (read_u32_list bs) as [[u r] |] eqn:Hu; [| discriminate].
    rewrite (read_u32_list_app _ _ _ tail Hu). inversion H; subst; reflexivity.
  - destruct bs as [| d0 r]; [discriminate |].
    cbn [app] in *. destruct (byte_ok d0); [inversion H; subst; reflexivity | discriminate].
Qed.

Lemma decode_modrm_app : forall rx_r rx_x rx_b bs reg rm mlen rest tail,
    decode_modrm rx_r rx_x rx_b bs = Some (reg, rm, mlen, rest) ->
    decode_modrm rx_r rx_x rx_b (bs ++ tail) = Some (reg, rm, mlen, rest ++ tail).
Proof.
  intros rx_r rx_x rx_b bs reg rm mlen rest tail H.
  destruct bs as [| m r1]; [discriminate |].
  cbn [app]. unfold decode_modrm in *.
  destruct (negb (byte_ok m)); [discriminate |].
  destruct (m / 64 =? 3).
  - destruct rx_x; [discriminate |]. inversion H; subst; reflexivity.
  - destruct ((m / 64 =? 0) && (m mod 8 =? 5)).
    + destruct (rx_x || rx_b); [discriminate |].
      destruct (read_u32_list r1) as [[u r2] |] eqn:Hu; [| discriminate].
      rewrite (read_u32_list_app _ _ _ tail Hu). inversion H; subst; reflexivity.
    + destruct (m mod 8 =? 4).
      * destruct r1 as [| sib r2]; [discriminate |]. cbn [app].
        destruct (negb (byte_ok sib)); [discriminate |].
        destruct ((m / 64 =? 0) && (sib mod 8 =? 5)); [discriminate |].
        destruct (read_disp (m / 64) r2) as [[[disp dlen] r3] |] eqn:Ed; [| discriminate].
        rewrite (read_disp_app _ _ _ _ _ tail Ed).
        destruct (((sib / 8) mod 8 =? 4) && negb rx_x);
          [destruct (sib / 64 =? 0); [inversion H; subst; reflexivity | discriminate]
          | inversion H; subst; reflexivity].
      * destruct rx_x; [discriminate |].
        destruct (read_disp (m / 64) r1) as [[[disp dlen] r2] |] eqn:Ed; [| discriminate].
        rewrite (read_disp_app _ _ _ _ _ tail Ed).
        inversion H; subst; reflexivity.
Qed.

Ltac step_app_branch tail :=
  repeat match goal with
  | H : None = Some _ |- _ => discriminate
  | H : (if ?c then _ else _) = Some _ |- _ => destruct c; [| try discriminate]; try discriminate
  | H : match ?l with [] => None | _ :: _ => _ end = Some _ |- _ =>
      destruct l as [| ? ?]; [discriminate |]; cbn [app] in *
  | H : match read_u32_list ?l with Some _ => _ | None => None end = Some _ |- _ =>
      let Hu := fresh "Hu" in
      destruct (read_u32_list l) as [[? ?] |] eqn:Hu;
      [rewrite (read_u32_list_app _ _ _ tail Hu) | discriminate]
  | H : match decode_modrm ?r ?x ?b ?l with Some _ => _ | None => None end = Some _ |- _ =>
      let Hm := fresh "Hm" in
      destruct (decode_modrm r x b l) as [[[[? ?] ?] ?] |] eqn:Hm;
      [rewrite (decode_modrm_app _ _ _ _ _ _ _ _ tail Hm) | discriminate]
  | H : match cond_of_cc ?c with Some _ => _ | None => None end = Some _ |- _ =>
      destruct (cond_of_cc c); [| discriminate]
  end;
  try assumption.

Theorem decode_x86_raw_prefix_ext : forall pc bs raw len tail,
    decode_x86_raw pc bs = Some (raw, len) ->
    decode_x86_raw pc (bs ++ tail) = Some (raw, len).
Proof.
  intros pc bs raw len tail H.
  destruct bs as [| b0 rest0]; [discriminate |].
  cbn [app]. unfold decode_x86_raw in *.
  destruct (negb (byte_ok b0)); [discriminate |].
  set (body := fun (has_rex rex_w rex_r rex_x rex_b : bool) (pfx_len : nat) (after_rex : list Z) =>
    match after_rex with
    | [] => None
    | op :: r1 =>
        if negb (byte_ok op) then None
        else decode_x86_raw pc (if has_rex then b0 :: op :: r1 else op :: r1)
    end).
  (* Handle REX and non-REX uniformly by generalizing the REX tuple. *)
  clear body.
  assert (Htail : forall has_rex rex_w rex_r rex_x rex_b pfx_len after_rex,
    (if (64 <=? b0) && (b0 <=? 79) then
       let lo := b0 - 64 in
       (true, negb (Z.land lo 8 =? 0), negb (Z.land lo 4 =? 0),
        negb (Z.land lo 2 =? 0), negb (Z.land lo 1 =? 0), 1%nat, rest0)
     else (false, false, false, false, false, 0%nat, b0 :: rest0)) =
    (has_rex, rex_w, rex_r, rex_x, rex_b, pfx_len, after_rex) ->
    (if (64 <=? b0) && (b0 <=? 79) then
       let lo := b0 - 64 in
       (true, negb (Z.land lo 8 =? 0), negb (Z.land lo 4 =? 0),
        negb (Z.land lo 2 =? 0), negb (Z.land lo 1 =? 0), 1%nat, rest0 ++ tail)
     else (false, false, false, false, false, 0%nat, (b0 :: rest0) ++ tail)) =
    (has_rex, rex_w, rex_r, rex_x, rex_b, pfx_len, after_rex ++ tail)).
  { intros ? ? ? ? ? ? ? Heq. destruct ((64 <=? b0) && (b0 <=? 79)); inversion Heq; subst; reflexivity. }
  remember (if (64 <=? b0) && (b0 <=? 79) then
              let lo := b0 - 64 in
              (true, negb (Z.land lo 8 =? 0), negb (Z.land lo 4 =? 0),
               negb (Z.land lo 2 =? 0), negb (Z.land lo 1 =? 0), 1%nat, rest0)
            else (false, false, false, false, false, 0%nat, b0 :: rest0)) as tup eqn:Etup.
  destruct tup as [[[[[[has_rex rex_w] rex_r] rex_x] rex_b] pfx_len] after_rex].
  specialize (Htail _ _ _ _ _ _ _ eq_refl). cbn [app] in Htail.
  rewrite Htail. clear Htail Etup.
  destruct after_rex as [| op r1]; [discriminate |]. cbn [app].
  destruct (negb (byte_ok op)); [discriminate |].
  (* 1 *)
  destruct (op =? 195); [exact H |].
  destruct (op =? 235); [step_app_branch tail |].
  destruct (op =? 233); [step_app_branch tail |].
  destruct (op =? 232); [step_app_branch tail |].
  destruct ((112 <=? op) && (op <=? 127)); [step_app_branch tail |].
  (* 2 *)
  destruct (op =? 15).
  { destruct r1 as [| op2 r2]; [discriminate |]. cbn [app].
    destruct (negb (byte_ok op2)); [discriminate |].
    destruct (op2 =? 11); [exact H |].
    destruct ((128 <=? op2) && (op2 <=? 143)); [step_app_branch tail |].
    destruct ((144 <=? op2) && (op2 <=? 159)).
    { destruct has_rex; [discriminate |].
      destruct (cond_of_cc (op2 - 144)); [| discriminate].
      destruct r2 as [| b2 r3]; [discriminate |]. cbn [app]. exact H. }
    destruct (op2 =? 182); [step_app_branch tail |].
    destruct (op2 =? 175); [step_app_branch tail | discriminate]. }
  (* 3 *)
  destruct ((184 <=? op) && (op <=? 191)); [step_app_branch tail |].
  (* 4 *)
  destruct (op =? 199).
  { destruct (rex_w || rex_r); [discriminate |].
    destruct (decode_modrm false rex_x rex_b r1) as [[[[ext rm] mlen] r2] |] eqn:Hm; [| discriminate].
    rewrite (decode_modrm_app _ _ _ _ _ _ _ _ tail Hm).
    destruct ext; [| discriminate | discriminate].
    step_app_branch tail. }
  (* 5, 6, 7 *)
  destruct (op =? 137); [step_app_branch tail |].
  destruct (op =? 139); [step_app_branch tail |].
  destruct (op =? 141); [step_app_branch tail |].
  (* 8 *)
  destruct (op =? 131).
  { destruct rex_r; [discriminate |].
    destruct (decode_modrm false rex_x rex_b r1) as [[[[ext rm] mlen] r2] |] eqn:Hm; [| discriminate].
    rewrite (decode_modrm_app _ _ _ _ _ _ _ _ tail Hm).
    destruct r2 as [| immb r3]; [discriminate |]. cbn [app]. exact H. }
  destruct (op =? 129); [step_app_branch tail |].
  (* 9, 10, 11 *)
  destruct ((op mod 8 =? 5) && (op <? 64)); [step_app_branch tail |].
  destruct ((op mod 8 =? 1) && (op <? 64)); [step_app_branch tail |].
  destruct ((op mod 8 =? 3) && (op <? 64)); [step_app_branch tail |].
  (* 12 *)
  destruct (op =? 209); [step_app_branch tail |].
  destruct (op =? 193).
  { destruct (rex_w || rex_r); [discriminate |].
    destruct (decode_modrm false rex_x rex_b r1) as [[[[ext rm] mlen] r2] |] eqn:Hm; [| discriminate].
    rewrite (decode_modrm_app _ _ _ _ _ _ _ _ tail Hm).
    destruct ext as [| p | p]; try discriminate; try split_small_pos p;
    destruct rm; try discriminate;
    destruct r2 as [| cnt r3]; try discriminate; cbn [app]; exact H. }
  (* 13 *)
  destruct (op =? 107).
  { destruct rex_w; [discriminate |].
    destruct (decode_modrm rex_r rex_x rex_b r1) as [[[[rdn rm] mlen] r2] |] eqn:Hm; [| discriminate].
    rewrite (decode_modrm_app _ _ _ _ _ _ _ _ tail Hm).
    destruct rm; try discriminate.
    destruct r2 as [| immb r3]; [discriminate |]. cbn [app]. exact H. }
  destruct (op =? 105).
  { destruct rex_w; [discriminate |].
    destruct (decode_modrm rex_r rex_x rex_b r1) as [[[[rdn rm] mlen] r2] |] eqn:Hm; [| discriminate].
    rewrite (decode_modrm_app _ _ _ _ _ _ _ _ tail Hm).
    destruct rm; try discriminate. step_app_branch tail. }
  (* 14 *)
  destruct (op =? 169); [step_app_branch tail |].
  destruct (op =? 133); [step_app_branch tail |].
  destruct (op =? 247).
  { destruct (rex_w || rex_r); [discriminate |].
    destruct (decode_modrm false rex_x rex_b r1) as [[[[ext rm] mlen] r2] |] eqn:Hm; [| discriminate].
    rewrite (decode_modrm_app _ _ _ _ _ _ _ _ tail Hm).
    destruct ext as [| p | p]; try discriminate; try split_small_pos p;
    destruct rm; try discriminate; step_app_branch tail. }
  (* 15 *)
  destruct (op =? 255).
  { destruct has_rex; [discriminate |].
    destruct r1 as [| b1 r2]; [discriminate |]. cbn [app]. exact H. }
  discriminate.
Qed.

(** Shifting every PC-relative target of a [raw_sfi_ins] by runtime load
    bias [bias]. *)
Definition shift_raw_ins (bias : Z) (r : raw_sfi_ins) : raw_sfi_ins :=
  match r with
  | RIns i => RIns i
  | RCmpRip reg a => RCmpRip reg (bias + a)
  | RLeaRipRbp a => RLeaRipRbp (bias + a)
  | RJmp tgt => RJmp (bias + tgt)
  | RJcc cc tgt => RJcc cc (bias + tgt)
  | RCall tgt => RCall (bias + tgt)
  end.

Ltac step_shift_branch :=
  repeat match goal with
  | H : None = Some _ |- _ => discriminate
  | H : Some _ = Some _ |- _ => inversion H; subst; clear H
  | H : option_map _ ?e = Some _ |- _ =>
      destruct e; cbn [option_map] in *; [| discriminate]
  | H : (if ?c then _ else _) = Some _ |- _ =>
      destruct c; [| try discriminate]; try discriminate
  | H : match ?l with [] => None | _ :: _ => _ end = Some _ |- _ =>
      destruct l as [| ? ?]; [discriminate |]
  | H : match read_u32_list ?l with Some _ => _ | None => None end = Some _ |- _ =>
      destruct (read_u32_list l) as [[? ?] |]; [| discriminate]
  | H : match decode_modrm ?r ?x ?b ?l with Some _ => _ | None => None end = Some _ |- _ =>
      destruct (decode_modrm r x b l) as [[[[? ?] ?] ?] |]; [| discriminate]
  | H : match cond_of_cc ?c with Some _ => _ | None => None end = Some _ |- _ =>
      destruct (cond_of_cc c); [| discriminate]
  | H : match gpr_of_num ?n with Some _ => _ | None => None end = Some _ |- _ =>
      destruct (gpr_of_num n); [| discriminate]
  | H : match rm_to_op32 ?rm with Some _ => _ | None => None end = Some _ |- _ =>
      destruct (rm_to_op32 rm); [| discriminate]
  | H : match rm_to_mem_op32 ?rm with Some _ => _ | None => None end = Some _ |- _ =>
      destruct (rm_to_mem_op32 rm); [| discriminate]
  | H : match alu_of_op ?a with Some _ => _ | None => None end = Some _ |- _ =>
      destruct (alu_of_op a); [| discriminate]
  end;
  try (simpl; f_equal; f_equal; try (f_equal; lia)).

Theorem decode_x86_raw_shift : forall bias pc bs raw len,
    decode_x86_raw pc bs = Some (raw, len) ->
    decode_x86_raw (bias + pc) bs = Some (shift_raw_ins bias raw, len).
Proof.
  intros bias pc bs raw len H.
  destruct bs as [| b0 rest0]; [discriminate |].
  unfold decode_x86_raw in *.
  destruct (negb (byte_ok b0)); [discriminate |].
  destruct (if (64 <=? b0) && (b0 <=? 79) then
              let lo := b0 - 64 in
              (true, negb (Z.land lo 8 =? 0), negb (Z.land lo 4 =? 0),
               negb (Z.land lo 2 =? 0), negb (Z.land lo 1 =? 0), 1%nat, rest0)
            else (false, false, false, false, false, 0%nat, b0 :: rest0))
    as [[[[[[has_rex rex_w] rex_r] rex_x] rex_b] pfx_len] after_rex].
  destruct after_rex as [| op r1]; [discriminate |].
  destruct (negb (byte_ok op)); [discriminate |].
  destruct (op =? 195); [solve [step_shift_branch] |].
  destruct (op =? 235); [solve [step_shift_branch] |].
  destruct (op =? 233); [solve [step_shift_branch] |].
  destruct (op =? 232); [solve [step_shift_branch] |].
  destruct ((112 <=? op) && (op <=? 127)); [solve [step_shift_branch] |].
  destruct (op =? 15).
  { destruct r1 as [| op2 r2]; [discriminate |].
    destruct (negb (byte_ok op2)); [discriminate |].
    destruct (op2 =? 11); [step_shift_branch |].
    destruct ((128 <=? op2) && (op2 <=? 143)); [step_shift_branch |].
    destruct ((144 <=? op2) && (op2 <=? 159)).
    { destruct has_rex; [discriminate |].
      destruct (cond_of_cc (op2 - 144)); [| discriminate].
      destruct r2 as [| b2 r3]; [discriminate |].
      destruct b2 as [| p | p]; try discriminate; try split_small_pos p; step_shift_branch. }
    destruct (op2 =? 182).
    { destruct (rex_w || rex_x || rex_b); [discriminate |].
      destruct (decode_modrm rex_r false false r2) as [[[[rdn rm] mlen] r3] |]; [| discriminate].
      destruct rm as [rn | | |]; try discriminate; destruct rn; try discriminate; step_shift_branch. }
    destruct (op2 =? 175); [step_shift_branch | discriminate]. }
  destruct ((184 <=? op) && (op <=? 191)); [step_shift_branch |].
  destruct (op =? 199).
  { destruct (rex_w || rex_r); [discriminate |].
    destruct (decode_modrm false rex_x rex_b r1) as [[[[ext rm] mlen] r2] |]; [| discriminate].
    destruct ext; [| discriminate | discriminate].
    destruct (read_u32_list r2) as [[u r3] |]; [| discriminate].
    destruct rm as [| off base | disp base idx sc |]; try discriminate;
    try (destruct base as [| p | p]; try discriminate; try split_small_pos p);
    try (destruct sc as [| p | p]; try discriminate; try split_small_pos p);
    step_shift_branch. }
  destruct (op =? 137).
  { destruct (decode_modrm rex_r rex_x rex_b r1) as [[[[rsn rm] mlen] r2] |]; [| discriminate].
    destruct rex_w.
    - destruct rsn as [| p | p]; try discriminate; try split_small_pos p;
      destruct rm as [rn | | |]; try discriminate;
      destruct rn as [| p | p]; try discriminate; try split_small_pos p; step_shift_branch.
    - destruct (gpr_of_num rsn); [| discriminate].
      destruct rm as [rn | off base | disp base idx sc |]; try discriminate;
      try (destruct base as [| p | p]; try discriminate; try split_small_pos p);
      try (destruct sc as [| p | p]; try discriminate; try split_small_pos p);
      step_shift_branch. }
  destruct (op =? 139).
  { destruct (decode_modrm rex_r rex_x rex_b r1) as [[[[rdn rm] mlen] r2] |]; [| discriminate].
    destruct rex_w.
    - destruct rdn as [| p | p]; try discriminate; try split_small_pos p;
      destruct rm as [| | disp base idx sc |]; try discriminate;
      destruct disp; try discriminate;
      destruct base as [| p | p]; try discriminate; try split_small_pos p;
      destruct idx; try discriminate;
      destruct sc as [| p | p]; try discriminate; try split_small_pos p;
      step_shift_branch.
    - step_shift_branch. }
  destruct (op =? 141).
  { destruct (decode_modrm rex_r rex_x rex_b r1) as [[[[rdn rm] mlen] r2] |]; [| discriminate].
    destruct rex_w.
    - destruct rdn as [| p | p]; try discriminate; try split_small_pos p;
      destruct rm as [| off base | | disp]; try discriminate;
      try (destruct base as [| p | p]; try discriminate; try split_small_pos p);
      step_shift_branch.
    - destruct (gpr_of_num rdn); [| discriminate].
      destruct rm as [| | disp base idx sc |]; try discriminate;
      destruct disp; try discriminate;
      destruct base as [| p | p]; try discriminate; try split_small_pos p;
      destruct idx as [| p | p]; try discriminate; try split_small_pos p;
      destruct sc as [| p | p]; try discriminate; try split_small_pos p;
      step_shift_branch. }
  destruct (op =? 131).
  { destruct rex_r; [discriminate |].
    destruct (decode_modrm false rex_x rex_b r1) as [[[[ext rm] mlen] r2] |]; [| discriminate].
    destruct r2 as [| immb r3]; [discriminate |].
    destruct (byte_ok immb); [| discriminate].
    destruct (decode_alu_imm ext rex_w rm (wrap32_s8 immb) (sign_ext8 immb)) as [ri |] eqn:Ha; [| discriminate].
    cbn [option_map] in *. inversion H; subst; clear H.
    unfold decode_alu_imm in Ha; destruct rex_w.
    - destruct ext as [| p | p]; try discriminate; try split_small_pos p;
      destruct rm as [rn | | |]; try discriminate;
      destruct rn as [| p | p]; try discriminate; try split_small_pos p;
      inversion Ha; subst; reflexivity.
    - destruct (ext =? 7); [destruct (rm_to_op32 rm); inversion Ha; subst; reflexivity |].
      destruct (alu_of_op ext); [| discriminate].
      destruct rm as [rn | | |]; try discriminate.
      destruct (gpr_of_num rn); inversion Ha; subst; reflexivity. }
  destruct (op =? 129).
  { destruct rex_r; [discriminate |].
    destruct (decode_modrm false rex_x rex_b r1) as [[[[ext rm] mlen] r2] |]; [| discriminate].
    destruct (read_u32_list r2) as [[u r3] |]; [| discriminate].
    destruct (decode_alu_imm ext rex_w rm u (sign_ext32 u)) as [ri |] eqn:Ha; [| discriminate].
    cbn [option_map] in *. inversion H; subst; clear H.
    unfold decode_alu_imm in Ha; destruct rex_w.
    - destruct ext as [| p | p]; try discriminate; try split_small_pos p;
      destruct rm as [rn | | |]; try discriminate;
      destruct rn as [| p | p]; try discriminate; try split_small_pos p;
      inversion Ha; subst; reflexivity.
    - destruct (ext =? 7); [destruct (rm_to_op32 rm); inversion Ha; subst; reflexivity |].
      destruct (alu_of_op ext); [| discriminate].
      destruct rm as [rn | | |]; try discriminate.
      destruct (gpr_of_num rn); inversion Ha; subst; reflexivity. }
  destruct ((op mod 8 =? 5) && (op <? 64)); [step_shift_branch |].
  destruct ((op mod 8 =? 1) && (op <? 64)).
  { destruct rex_w; [discriminate |].
    destruct (decode_modrm rex_r rex_x rex_b r1) as [[[[rsn rm] mlen] r2] |]; [| discriminate].
    destruct (gpr_of_num rsn); [| discriminate].
    destruct (op / 8 =? 7); [step_shift_branch |].
    destruct (alu_of_op (op / 8)); [| discriminate].
    destruct rm; try discriminate; step_shift_branch. }
  destruct ((op mod 8 =? 3) && (op <? 64)).
  { destruct (decode_modrm rex_r rex_x rex_b r1) as [[[[rdn rm] mlen] r2] |]; [| discriminate].
    destruct rex_w.
    - destruct (op / 8 =? 7); [| discriminate].
      destruct rdn as [| p | p]; try discriminate; try split_small_pos p;
      destruct rm; try discriminate; step_shift_branch.
    - step_shift_branch. }
  destruct (op =? 209).
  { destruct (rex_w || rex_r); [discriminate |].
    destruct (decode_modrm false rex_x rex_b r1) as [[[[ext rm] mlen] r2] |]; [| discriminate].
    destruct ext as [| p | p]; try discriminate; try split_small_pos p;
    destruct rm; try discriminate; step_shift_branch. }
  destruct (op =? 193).
  { destruct (rex_w || rex_r); [discriminate |].
    destruct (decode_modrm false rex_x rex_b r1) as [[[[ext rm] mlen] r2] |]; [| discriminate].
    destruct ext as [| p | p]; try discriminate; try split_small_pos p;
    destruct rm; try discriminate; step_shift_branch. }
  destruct (op =? 107).
  { destruct rex_w; [discriminate |].
    destruct (decode_modrm rex_r rex_x rex_b r1) as [[[[rdn rm] mlen] r2] |]; [| discriminate].
    destruct rm; try discriminate; step_shift_branch. }
  destruct (op =? 105).
  { destruct rex_w; [discriminate |].
    destruct (decode_modrm rex_r rex_x rex_b r1) as [[[[rdn rm] mlen] r2] |]; [| discriminate].
    destruct rm; try discriminate; step_shift_branch. }
  destruct (op =? 169); [step_shift_branch |].
  destruct (op =? 133).
  { destruct rex_w; [discriminate |].
    destruct (decode_modrm rex_r rex_x rex_b r1) as [[[[rsn rm] mlen] r2] |]; [| discriminate].
    destruct rm; try discriminate; step_shift_branch. }
  destruct (op =? 247).
  { destruct (rex_w || rex_r); [discriminate |].
    destruct (decode_modrm false rex_x rex_b r1) as [[[[ext rm] mlen] r2] |]; [| discriminate].
    destruct ext as [| p | p]; try discriminate; try split_small_pos p;
    destruct rm; try discriminate; step_shift_branch. }
  destruct (op =? 255).
  { destruct has_rex; [discriminate |].
    destruct r1 as [| b1 r2]; [discriminate |].
    destruct b1 as [| p | p]; try discriminate; try split_small_pos p; step_shift_branch. }
  discriminate.
Qed.

Definition is_direct_sfi_ins (i : sfi_ins) : bool :=
  match i with
  | ICmpStackLimit | ICmpRootsLimit | ILeaTable _
  | IJmp _ | IJcc _ _ | ITailDirect _ | ICallDirect _ | ICallRt _ | IBad => false
  | _ => true
  end.

Lemma decode_alu_imm_direct : forall alu_op rw rm imm imms i,
    decode_alu_imm alu_op rw rm imm imms = Some (RIns i) ->
    is_direct_sfi_ins i = true.
Proof.
  intros alu_op rw rm imm imms i H.
  unfold decode_alu_imm in H.
  destruct rw.
  - destruct alu_op as [| p | p]; try discriminate; try split_small_pos p;
    destruct rm as [rn | | |]; try discriminate;
    destruct rn as [| p | p]; try discriminate; try split_small_pos p;
    inversion H; reflexivity.
  - destruct (alu_op =? 7).
    + destruct (rm_to_op32 rm); inversion H; reflexivity.
    + destruct (alu_of_op alu_op); [| discriminate].
      destruct rm as [rn | | |]; try discriminate.
      destruct (gpr_of_num rn); inversion H; reflexivity.
Qed.

Ltac step_direct_branch :=
  repeat match goal with
  | H : None = Some _ |- _ => discriminate
  | H : Some _ = Some _ |- _ => inversion H; subst; clear H
  | H : option_map _ ?e = Some _ |- _ =>
      destruct e; cbn [option_map] in *; [| discriminate]
  | H : (if ?c then _ else _) = Some _ |- _ =>
      destruct c; [| try discriminate]; try discriminate
  | H : match ?l with [] => None | _ :: _ => _ end = Some _ |- _ =>
      destruct l as [| ? ?]; [discriminate |]
  | H : match read_u32_list ?l with Some _ => _ | None => None end = Some _ |- _ =>
      destruct (read_u32_list l) as [[? ?] |]; [| discriminate]
  | H : match decode_modrm ?r ?x ?b ?l with Some _ => _ | None => None end = Some _ |- _ =>
      destruct (decode_modrm r x b l) as [[[[? ?] ?] ?] |]; [| discriminate]
  | H : match cond_of_cc ?c with Some _ => _ | None => None end = Some _ |- _ =>
      destruct (cond_of_cc c); [| discriminate]
  | H : match gpr_of_num ?n with Some _ => _ | None => None end = Some _ |- _ =>
      destruct (gpr_of_num n); [| discriminate]
  | H : match rm_to_op32 ?rm with Some _ => _ | None => None end = Some _ |- _ =>
      destruct (rm_to_op32 rm); [| discriminate]
  | H : match rm_to_mem_op32 ?rm with Some _ => _ | None => None end = Some _ |- _ =>
      destruct (rm_to_mem_op32 rm); [| discriminate]
  | H : match alu_of_op ?a with Some _ => _ | None => None end = Some _ |- _ =>
      destruct (alu_of_op a); [| discriminate]
  end;
  try reflexivity; try discriminate.

Lemma decode_x86_raw_direct : forall pc bs i len,
    decode_x86_raw pc bs = Some (RIns i, len) ->
    is_direct_sfi_ins i = true.
Proof.
  intros pc bs i len H.
  destruct bs as [| b0 rest0]; [discriminate |].
  unfold decode_x86_raw in H.
  destruct (negb (byte_ok b0)); [discriminate |].
  destruct (if (64 <=? b0) && (b0 <=? 79) then
              let lo := b0 - 64 in
              (true, negb (Z.land lo 8 =? 0), negb (Z.land lo 4 =? 0),
               negb (Z.land lo 2 =? 0), negb (Z.land lo 1 =? 0), 1%nat, rest0)
            else (false, false, false, false, false, 0%nat, b0 :: rest0))
    as [[[[[[has_rex rex_w] rex_r] rex_x] rex_b] pfx_len] after_rex].
  destruct after_rex as [| op r1]; [discriminate |].
  destruct (negb (byte_ok op)); [discriminate |].
  destruct (op =? 195); [step_direct_branch |].
  destruct (op =? 235); [step_direct_branch |].
  destruct (op =? 233); [step_direct_branch |].
  destruct (op =? 232); [step_direct_branch |].
  destruct ((112 <=? op) && (op <=? 127)); [step_direct_branch |].
  destruct (op =? 15).
  { destruct r1 as [| op2 r2]; [discriminate |].
    destruct (negb (byte_ok op2)); [discriminate |].
    destruct (op2 =? 11); [step_direct_branch |].
    destruct ((128 <=? op2) && (op2 <=? 143)); [step_direct_branch |].
    destruct ((144 <=? op2) && (op2 <=? 159)).
    { destruct has_rex; [discriminate |].
      destruct (cond_of_cc (op2 - 144)); [| discriminate].
      destruct r2 as [| b2 r3]; [discriminate |].
      destruct b2 as [| p | p]; try discriminate; try split_small_pos p; step_direct_branch. }
    destruct (op2 =? 182).
    { destruct (rex_w || rex_x || rex_b); [discriminate |].
      destruct (decode_modrm rex_r false false r2) as [[[[rdn rm] mlen] r3] |]; [| discriminate].
      destruct rm as [rn | | |]; try discriminate; destruct rn; try discriminate; step_direct_branch. }
    destruct (op2 =? 175); [step_direct_branch | discriminate]. }
  destruct ((184 <=? op) && (op <=? 191)); [step_direct_branch |].
  destruct (op =? 199).
  { destruct (rex_w || rex_r); [discriminate |].
    destruct (decode_modrm false rex_x rex_b r1) as [[[[ext rm] mlen] r2] |]; [| discriminate].
    destruct ext; [| discriminate | discriminate].
    destruct (read_u32_list r2) as [[u r3] |]; [| discriminate].
    destruct rm as [| off base | disp base idx sc |]; try discriminate;
    try (destruct base as [| p | p]; try discriminate; try split_small_pos p);
    try (destruct sc as [| p | p]; try discriminate; try split_small_pos p);
    step_direct_branch. }
  destruct (op =? 137).
  { destruct (decode_modrm rex_r rex_x rex_b r1) as [[[[rsn rm] mlen] r2] |]; [| discriminate].
    destruct rex_w.
    - destruct rsn as [| p | p]; try discriminate; try split_small_pos p;
      destruct rm as [rn | | |]; try discriminate;
      destruct rn as [| p | p]; try discriminate; try split_small_pos p; step_direct_branch.
    - destruct (gpr_of_num rsn); [| discriminate].
      destruct rm as [rn | off base | disp base idx sc |]; try discriminate;
      try (destruct base as [| p | p]; try discriminate; try split_small_pos p);
      try (destruct sc as [| p | p]; try discriminate; try split_small_pos p);
      step_direct_branch. }
  destruct (op =? 139).
  { destruct (decode_modrm rex_r rex_x rex_b r1) as [[[[rdn rm] mlen] r2] |]; [| discriminate].
    destruct rex_w.
    - destruct rdn as [| p | p]; try discriminate; try split_small_pos p;
      destruct rm as [| | disp base idx sc |]; try discriminate;
      destruct disp; try discriminate;
      destruct base as [| p | p]; try discriminate; try split_small_pos p;
      destruct idx; try discriminate;
      destruct sc as [| p | p]; try discriminate; try split_small_pos p;
      step_direct_branch.
    - step_direct_branch. }
  destruct (op =? 141).
  { destruct (decode_modrm rex_r rex_x rex_b r1) as [[[[rdn rm] mlen] r2] |]; [| discriminate].
    destruct rex_w.
    - destruct rdn as [| p | p]; try discriminate; try split_small_pos p;
      destruct rm as [| off base | | disp]; try discriminate;
      try (destruct base as [| p | p]; try discriminate; try split_small_pos p);
      step_direct_branch.
    - destruct (gpr_of_num rdn); [| discriminate].
      destruct rm as [| | disp base idx sc |]; try discriminate;
      destruct disp; try discriminate;
      destruct base as [| p | p]; try discriminate; try split_small_pos p;
      destruct idx as [| p | p]; try discriminate; try split_small_pos p;
      destruct sc as [| p | p]; try discriminate; try split_small_pos p;
      step_direct_branch. }
  destruct (op =? 131).
  { destruct rex_r; [discriminate |].
    destruct (decode_modrm false rex_x rex_b r1) as [[[[ext rm] mlen] r2] |]; [| discriminate].
    destruct r2 as [| immb r3]; [discriminate |].
    destruct (byte_ok immb); [| discriminate].
    destruct (decode_alu_imm ext rex_w rm (wrap32_s8 immb) (sign_ext8 immb)) as [ri |] eqn:Ha; [| discriminate].
    cbn [option_map] in H; inversion H; subst; clear H.
    eapply decode_alu_imm_direct; exact Ha. }
  destruct (op =? 129).
  { destruct rex_r; [discriminate |].
    destruct (decode_modrm false rex_x rex_b r1) as [[[[ext rm] mlen] r2] |]; [| discriminate].
    destruct (read_u32_list r2) as [[u r3] |]; [| discriminate].
    destruct (decode_alu_imm ext rex_w rm u (sign_ext32 u)) as [ri |] eqn:Ha; [| discriminate].
    cbn [option_map] in H; inversion H; subst; clear H.
    eapply decode_alu_imm_direct; exact Ha. }
  destruct ((op mod 8 =? 5) && (op <? 64)); [step_direct_branch |].
  destruct ((op mod 8 =? 1) && (op <? 64)).
  { destruct rex_w; [discriminate |].
    destruct (decode_modrm rex_r rex_x rex_b r1) as [[[[rsn rm] mlen] r2] |]; [| discriminate].
    destruct (gpr_of_num rsn); [| discriminate].
    destruct (op / 8 =? 7); [step_direct_branch |].
    destruct (alu_of_op (op / 8)); [| discriminate].
    destruct rm; try discriminate; step_direct_branch. }
  destruct ((op mod 8 =? 3) && (op <? 64)).
  { destruct (decode_modrm rex_r rex_x rex_b r1) as [[[[rdn rm] mlen] r2] |]; [| discriminate].
    destruct rex_w.
    - destruct (op / 8 =? 7); [| discriminate].
      destruct rdn as [| p | p]; try discriminate; try split_small_pos p;
      destruct rm; try discriminate; step_direct_branch.
    - step_direct_branch. }
  destruct (op =? 209).
  { destruct (rex_w || rex_r); [discriminate |].
    destruct (decode_modrm false rex_x rex_b r1) as [[[[ext rm] mlen] r2] |]; [| discriminate].
    destruct ext as [| p | p]; try discriminate; try split_small_pos p;
    destruct rm; try discriminate; step_direct_branch. }
  destruct (op =? 193).
  { destruct (rex_w || rex_r); [discriminate |].
    destruct (decode_modrm false rex_x rex_b r1) as [[[[ext rm] mlen] r2] |]; [| discriminate].
    destruct ext as [| p | p]; try discriminate; try split_small_pos p;
    destruct rm; try discriminate; step_direct_branch. }
  destruct (op =? 107).
  { destruct rex_w; [discriminate |].
    destruct (decode_modrm rex_r rex_x rex_b r1) as [[[[rdn rm] mlen] r2] |]; [| discriminate].
    destruct rm; try discriminate; step_direct_branch. }
  destruct (op =? 105).
  { destruct rex_w; [discriminate |].
    destruct (decode_modrm rex_r rex_x rex_b r1) as [[[[rdn rm] mlen] r2] |]; [| discriminate].
    destruct rm; try discriminate; step_direct_branch. }
  destruct (op =? 169); [step_direct_branch |].
  destruct (op =? 133).
  { destruct rex_w; [discriminate |].
    destruct (decode_modrm rex_r rex_x rex_b r1) as [[[[rsn rm] mlen] r2] |]; [| discriminate].
    destruct rm; try discriminate; step_direct_branch. }
  destruct (op =? 247).
  { destruct (rex_w || rex_r); [discriminate |].
    destruct (decode_modrm false rex_x rex_b r1) as [[[[ext rm] mlen] r2] |]; [| discriminate].
    destruct ext as [| p | p]; try discriminate; try split_small_pos p;
    destruct rm; try discriminate; step_direct_branch. }
  destruct (op =? 255).
  { destruct has_rex; [discriminate |].
    destruct r1 as [| b1 r2]; [discriminate |].
    destruct b1 as [| p | p]; try discriminate; try split_small_pos p; step_direct_branch. }
  discriminate.
Qed.

(** ## Concrete Byte-Level x86-64 Machine Semantics

    A [byte_state] pairs the concrete 64-bit virtual instruction pointer
    [bs_rip] with [Backend.Amd64Machine.machine]. Execution knows nothing
    about function names, instruction indices, or abstract return-address
    tags: every instruction is fetched directly from [bytes (bs_mach bs)],
    decoded with [AnfSfiDisasm.decode_x86_raw], and executed on concrete
    registers, flags, and memory. *)

Record byte_state := mkbst {
  bs_rip : Z;
  bs_mach : machine
}.

Inductive byte_step_res :=
| ByteOk (bs' : byte_state)
| ByteRtCall (sym : string) (collects : bool) (next_rip : Z) (m_call : machine)
| ByteTrap
| ByteHalt (ret_val : Z) (m_end : machine)
| ByteFault.

Definition flags_of_amd64 (fl : flag -> bool) : sfi_flags :=
  mkflags (fl ZF) (fl CF) (fl SF) (fl OF).

Definition mach_set_flags (fl : sfi_flags) (m : machine) : machine :=
  mkMachine (regs m) (flags_to_amd64 fl) (bytes m) (mapped m).

Definition mach_set_regs (rs : gpr -> Z) (m : machine) : machine :=
  mkMachine rs (flags m) (bytes m) (mapped m).

Definition eval_op32_mach (m : machine) (o : op32) : option Z :=
  match o with
  | O32Imm k => Some (wrap S32 k)
  | O32Reg r => Some (wrap S32 (regs m r))
  | O32Stack off =>
      let a := wrap S64 (regs m RSP + off) in
      if all_mapped 4%nat (mapped m) a then Some (read_at S32 (bytes m) a) else None
  | O32Root off =>
      let a := wrap S64 (regs m R15 + off) in
      if all_mapped 4%nat (mapped m) a then Some (read_at S32 (bytes m) a) else None
  | O32Arena disp idx =>
      let a := wrap S64 (regs m R14 + 2 * regs m idx + disp) in
      if all_mapped 4%nat (mapped m) a then Some (read_at S32 (bytes m) a) else None
  end.

Definition eval_ir_mach (m : machine) (o : imm_or_reg) : Z :=
  match o with
  | IRImm k => wrap S32 k
  | IRReg r => wrap S32 (regs m r)
  end.

(** Execute one byte-level x86-64 instruction at [bs_rip bs].
    [plt_at] maps each linked `.plt` stub address to `(sym, collects)`;
    [host_ret] is the host's concrete 64-bit return address at the bottom
    of the SFI call stack. *)
Definition byte_step
  (plt_at : Z -> option (string * bool)) (host_ret : Z) (bs : byte_state) : byte_step_res :=
  let rip := bs_rip bs in
  let m := bs_mach bs in
  let win := fetch_bytes (bytes m) rip 12%nat in
  match decode_x86_raw rip win with
  | None => ByteFault
  | Some (raw, ilen) =>
      if negb (all_mapped ilen (mapped m) rip) then ByteFault
      else
        let next_rip := wrap S64 (rip + Z.of_nat ilen) in
        let adv (m' : machine) := ByteOk (mkbst next_rip m') in
        match raw with
        | RCmpRip RSP addr =>
            let a := wrap S64 addr in
            if all_mapped 8%nat (mapped m) a then
              let lim := read_at S64 (bytes m) a in
              adv (mach_set_flags (flags_cmp S64 (regs m RSP) lim) m)
            else ByteFault
        | RCmpRip RAX addr =>
            let a := wrap S64 addr in
            if all_mapped 8%nat (mapped m) a then
              let lim := read_at S64 (bytes m) a in
              adv (mach_set_flags (flags_cmp S64 (regs m RAX) lim) m)
            else ByteFault
        | RCmpRip _ _ => ByteFault
        | RLeaRipRbp addr =>
            adv (mach_set_regs (reg_set (regs m) RBP addr) m)
        | RJmp tgt =>
            ByteOk (mkbst (wrap S64 tgt) m)
        | RJcc cc tgt =>
            if eval_cond cc (flags_of_amd64 (flags m)) then
              ByteOk (mkbst (wrap S64 tgt) m)
            else adv m
        | RCall tgt =>
            let t := wrap S64 tgt in
            match plt_at t with
            | Some (sym, collects) => ByteRtCall sym collects next_rip m
            | None =>
                let new_sp := wrap S64 (regs m RSP - 8) in
                if all_mapped 8%nat (mapped m) new_sp then
                  let mem' := write_at S64 (bytes m) new_sp next_rip in
                  let m' := mkMachine (reg_set (regs m) RSP new_sp) (flags m) mem' (mapped m) in
                  ByteOk (mkbst t m')
                else ByteFault
            end
        | RIns ins =>
            match ins with
            | IMov32 src dst =>
                match eval_op32_mach m src with
                | None => ByteFault
                | Some v => adv (mach_set_regs (reg_set32 (regs m) dst v) m)
                end
            | ILea32DoubleR12 dst =>
                adv (mach_set_regs (reg_set32 (regs m) dst (wrap S32 (2 * regs m R12))) m)
            | IAlu32 op src dst =>
                match eval_op32_mach m src with
                | None => ByteFault
                | Some v =>
                    adv (mach_set_regs (reg_set32 (regs m) dst (eval_alu32 op (regs m dst) v)) m)
                end
            | IImul32Imm k src dst =>
                let res := wrap S32 (wrap S32 (regs m src) * wrap S32 k) in
                adv (mach_set_regs (reg_set32 (regs m) dst res) m)
            | INeg32 dst =>
                let res := wrap S32 (- wrap S32 (regs m dst)) in
                adv (mach_set_regs (reg_set32 (regs m) dst res) m)
            | ISetccAl cc =>
                let b := if eval_cond cc (flags_of_amd64 (flags m)) then 1 else 0 in
                let old := regs m RAX in
                let nw := (old - (old mod 256)) + b in
                adv (mach_set_regs (reg_set (regs m) RAX nw) m)
            | IMovzblAl dst =>
                adv (mach_set_regs (reg_set32 (regs m) dst (regs m RAX mod 256)) m)
            | IStoreStack32 src off =>
                let a := wrap S64 (regs m RSP + off) in
                if all_mapped 4%nat (mapped m) a then
                  adv (set_bytes (write_at S32 (bytes m) a (eval_ir_mach m src)) m)
                else ByteFault
            | IStoreRoot32 src off =>
                let a := wrap S64 (regs m R15 + off) in
                if all_mapped 4%nat (mapped m) a then
                  adv (set_bytes (write_at S32 (bytes m) a (eval_ir_mach m src)) m)
                else ByteFault
            | IStoreArena32 src disp idx =>
                let a := wrap S64 (regs m R14 + 2 * regs m idx + disp) in
                if all_mapped 4%nat (mapped m) a then
                  adv (set_bytes (write_at S32 (bytes m) a (eval_ir_mach m src)) m)
                else ByteFault
            | ICmp32 rhs lhs =>
                match eval_op32_mach m rhs, eval_op32_mach m lhs with
                | Some r, Some l => adv (mach_set_flags (flags_cmp S32 l r) m)
                | _, _ => ByteFault
                end
            | ITest32 rhs lhs =>
                adv (mach_set_flags (flags_test S32 (eval_ir_mach m lhs) (eval_ir_mach m rhs)) m)
            | ISubRsp n =>
                adv (mach_set_regs (reg_set (regs m) RSP (regs m RSP - n)) m)
            | IAddRsp n =>
                adv (mach_set_regs (reg_set (regs m) RSP (regs m RSP + n)) m)
            | ILeaRoot off dst =>
                adv (mach_set_regs (reg_set (regs m) dst (regs m R15 + off)) m)
            | IAddR15 n =>
                adv (mach_set_regs (reg_set (regs m) R15 (regs m R15 + n)) m)
            | ISubR15 n =>
                adv (mach_set_regs (reg_set (regs m) R15 (regs m R15 - n)) m)
            | IMovR14Rdi =>
                adv (mach_set_regs (reg_set (regs m) RDI (regs m R14)) m)
            | IMovR15Rsi =>
                adv (mach_set_regs (reg_set (regs m) RSI (regs m R15)) m)
            | ILoadTableInd =>
                let a := wrap S64 (regs m RBP + 4 * regs m RAX) in
                if all_mapped 8%nat (mapped m) a then
                  let v := read_at S64 (bytes m) a in
                  adv (mach_set_regs (reg_set (regs m) RBP v) m)
                else ByteFault
            | ITailInd =>
                ByteOk (mkbst (regs m RBP) m)
            | ICallInd =>
                let new_sp := wrap S64 (regs m RSP - 8) in
                if all_mapped 8%nat (mapped m) new_sp then
                  let mem' := write_at S64 (bytes m) new_sp next_rip in
                  let m' := mkMachine (reg_set (regs m) RSP new_sp) (flags m) mem' (mapped m) in
                  ByteOk (mkbst (regs m RBP) m')
                else ByteFault
            | IRet =>
                let sp := regs m RSP in
                if all_mapped 8%nat (mapped m) sp then
                  let ret_w := read_at S64 (bytes m) sp in
                  let new_sp := wrap S64 (sp + 8) in
                  let m' := mach_set_regs (reg_set (regs m) RSP new_sp) m in
                  if ret_w =? host_ret then ByteHalt (wrap S32 (regs m RAX)) m'
                  else ByteOk (mkbst ret_w m')
                else ByteFault
            | IUd2 => ByteTrap
            | _ => ByteFault
            end
        end
  end.

(** A runtime helper transition at the byte level obeys the exact same
    ABI and sandbox-isolation contract as [AnfSfiSound.rt_step_ok]. *)
Record byte_rt_step (cfg : sandbox_cfg) (m m' : machine) : Prop := mkbrt {
  brt_mapped_eq : mapped m' = mapped m;
  brt_r14 : regs m' R14 = regs m R14;
  brt_r15 : regs m' R15 = regs m R15;
  brt_rsp : regs m' RSP = regs m RSP;
  brt_r13 : regs m' R13 = regs m R13;
  brt_rax32 : 0 <= regs m' RAX < 2 ^ 32;
  brt_r12_32 : 0 <= regs m' R12 < 2 ^ 32;
  brt_regs64 : forall r, 0 <= regs m' r < 2 ^ 64;
  brt_mem_isolated : forall a, ~ in_arena cfg a -> ~ in_roots cfg a -> bytes m' a = bytes m a
}.

(** Multi-step byte-level execution interleaved with allowlisted `.plt`
    runtime helper calls. *)
Inductive byte_exec
  (cfg : sandbox_cfg) (plt_at : Z -> option (string * bool)) (host_ret : Z)
  : nat -> byte_state -> byte_state -> Prop :=
| BExecRefl : forall bs,
    byte_exec cfg plt_at host_ret 0%nat bs bs
| BExecStep : forall n bs bs1 bs2,
    byte_step plt_at host_ret bs = ByteOk bs1 ->
    byte_exec cfg plt_at host_ret n bs1 bs2 ->
    byte_exec cfg plt_at host_ret (S n) bs bs2
| BExecRt : forall n bs sym col next_rip m_call m1 bs2,
    byte_step plt_at host_ret bs = ByteRtCall sym col next_rip m_call ->
    byte_rt_step cfg m_call m1 ->
    byte_exec cfg plt_at host_ret n (mkbst next_rip m1) bs2 ->
    byte_exec cfg plt_at host_ret (S n) bs bs2.

(** ## Simulation Between Byte-Level Execution and [AnfSfi.sfi_step]

    A [loaded_prog_ok] witness packages the concrete virtual addresses and
    memory invariants of a verified ELF64 image mapped at load bias [bias].
    [AnfSfiElfSound.v] constructs this witness directly from
    [AnfSfiElfVerify.verify_sfi_elf]. *)

Record loaded_prog_ok
  (cfg : sandbox_cfg) (p : sfi_prog)
  (code_at : string -> nat -> option Z)
  (plt_at : Z -> option (string * bool))
  (stack_lim_addr roots_lim_addr trap_addr host_ret : Z)
  (m0 : machine) : Prop := mklpok {
  lp_host_ret : cfg_ret_code cfg None = host_ret;
  lp_trap_range : 0 < trap_addr /\ trap_addr + 2 < 2 ^ 48;
  lp_trap_mapped : all_mapped 2%nat (mapped m0) trap_addr = true;
  lp_trap_bytes : Z.land (bytes m0 trap_addr) 255 = 15 /\
                  Z.land (bytes m0 (trap_addr + 1)) 255 = 11;
  lp_trap_outside : forall a, trap_addr <= a < trap_addr + 2 -> ~ in_sandbox cfg a;
  lp_bss_stack_range : 0 < stack_lim_addr /\ stack_lim_addr + 8 < 2 ^ 48;
  lp_bss_stack_mapped : all_mapped 8%nat (mapped m0) stack_lim_addr = true;
  lp_bss_stack_val : read_at S64 (bytes m0) stack_lim_addr = cfg_stack_limit cfg;
  lp_bss_stack_outside : forall a, stack_lim_addr <= a < stack_lim_addr + 8 -> ~ in_sandbox cfg a;
  lp_bss_roots_range : 0 < roots_lim_addr /\ roots_lim_addr + 8 < 2 ^ 48;
  lp_bss_roots_mapped : all_mapped 8%nat (mapped m0) roots_lim_addr = true;
  lp_bss_roots_val : read_at S64 (bytes m0) roots_lim_addr = cfg_roots_limit cfg;
  lp_bss_roots_outside : forall a, roots_lim_addr <= a < roots_lim_addr + 8 -> ~ in_sandbox cfg a;
  lp_plt_no_fn : forall fn addr, cfg_code_addr cfg fn = Some addr -> plt_at addr = None;
  lp_func_code : forall f pc ins,
      In f (sp_funcs p) ->
      nth_error (sf_code f) pc = Some ins ->
      exists addr raw ilen,
        code_at (sf_name f) pc = Some addr /\
        0 < addr /\ addr + Z.of_nat ilen < 2 ^ 48 /\
        (1 <= ilen /\ ilen <= 12)%nat /\
        (pc = 0%nat -> cfg_code_addr cfg (sf_name f) = Some addr) /\
        cfg_ret_code cfg (Some (sf_name f, pc)) = addr /\
        all_mapped ilen (mapped m0) addr = true /\
        (forall a, addr <= a < addr + 12 -> ~ in_sandbox cfg a) /\
        decode_x86_raw addr (fetch_bytes (bytes m0) addr 12%nat) = Some (raw, ilen) /\
        ((S pc < length (sf_code f))%nat -> code_at (sf_name f) (S pc) = Some (addr + Z.of_nat ilen)) /\
        match raw with
        | RIns i => ins = i
        | RCmpRip RSP a => ins = ICmpStackLimit /\ a = stack_lim_addr
        | RCmpRip RAX a => ins = ICmpRootsLimit /\ a = roots_lim_addr
        | RCmpRip _ _ => False
        | RLeaRipRbp a => exists tbl, ins = ILeaTable tbl /\ cfg_table_addr cfg tbl = Some a
        | RJmp tgt =>
            (ins = IJmp TTrap /\ tgt = trap_addr) \/
            (exists lpc, ins = IJmp (TLocal lpc) /\ code_at (sf_name f) lpc = Some tgt) \/
            (exists fn', ins = ITailDirect fn' /\ cfg_code_addr cfg fn' = Some tgt)
        | RJcc cc tgt =>
            (ins = IJcc cc TTrap /\ tgt = trap_addr) \/
            (exists lpc, ins = IJcc cc (TLocal lpc) /\ code_at (sf_name f) lpc = Some tgt)
        | RCall tgt =>
            (exists sym rte, ins = ICallRt sym /\ find_rt p sym = Some rte /\
                             0 <= tgt /\ tgt < 2 ^ 48 /\
                             plt_at tgt = Some (sym, rt_collects rte)) \/
            (exists fn', ins = ICallDirect fn' /\ cfg_code_addr cfg fn' = Some tgt /\
                         plt_at tgt = None)
        end
}.

(** Simulation relation between a concrete [byte_state] and an abstract
    [sfi_state]. Either both are at the exact same instruction, or the
    byte machine just branched to `anf_trap` and will execute `ud2` on its
    very next step. *)
Inductive sim_state
  (cfg : sandbox_cfg) (p : sfi_prog)
  (code_at : string -> nat -> option Z) (trap_addr : Z) (m0 : machine)
  : byte_state -> sfi_state -> Prop :=
| SimRun : forall bs s addr,
    code_at (st_fn s) (st_pc s) = Some addr ->
    bs_rip bs = addr ->
    regs (bs_mach bs) = st_regs s ->
    flags_of_amd64 (flags (bs_mach bs)) = st_flags s ->
    bytes (bs_mach bs) = st_mem s ->
    mapped (bs_mach bs) = st_mapped s ->
    mapped (bs_mach bs) = mapped m0 ->
    (forall a, ~ in_sandbox cfg a -> bytes (bs_mach bs) a = bytes m0 a) ->
    sim_state cfg p code_at trap_addr m0 bs s
| SimAtTrap : forall bs s,
    bs_rip bs = trap_addr ->
    bytes (bs_mach bs) = st_mem s ->
    mapped (bs_mach bs) = mapped m0 ->
    (forall a, ~ in_sandbox cfg a -> bytes (bs_mach bs) a = bytes m0 a) ->
    sim_state cfg p code_at trap_addr m0 bs s.

Lemma read_at_ext : forall z m1 m2 a,
    (forall k, a <= k < a + Z.of_nat (size_bytes z) -> m1 k = m2 k) ->
    read_at z m1 a = read_at z m2 a.
Proof.
  intros z m1 m2 a H. unfold read_at.
  assert (Hrb : forall n p,
    (forall k, p <= k < p + Z.of_nat n -> m1 k = m2 k) ->
    read_bytes n m1 p = read_bytes n m2 p).
  { induction n as [| n' IH]; intros p Hp; cbn [read_bytes]; [reflexivity |].
    f_equal; [f_equal; apply Hp; lia | f_equal; apply IH; intros k Hk; apply Hp; lia]. }
  apply Hrb. exact H.
Qed.

Lemma eval_op32_mach_eq : forall m s o,
    regs m = st_regs s -> bytes m = st_mem s -> mapped m = st_mapped s ->
    eval_op32_mach m o = eval_op32 s o.
Proof.
  intros m s o Hr Hb Hm. destruct o; unfold eval_op32_mach, eval_op32;
    rewrite ?Hr, ?Hb, ?Hm; reflexivity.
Qed.

Lemma eval_ir_mach_eq : forall m s o,
    regs m = st_regs s -> eval_ir_mach m o = eval_ir s o.
Proof. intros m s o Hr. destruct o; unfold eval_ir_mach, eval_ir; rewrite ?Hr; reflexivity. Qed.

Lemma find_func_in : forall p nm f, find_func p nm = Some f -> In f (sp_funcs p) /\ sf_name f = nm.
Proof.
  intros p nm f H. unfold find_func in H. apply find_some in H as [Hin Heq].
  apply String.eqb_eq in Heq. auto.
Qed.

Lemma check_func_next_in_bounds : forall p f pc a ins,
    check_func p f = true ->
    nth_error (sf_code f) pc = Some ins ->
    ZMap.find (Z.of_nat pc) (infer_func p f) = Some a ->
    match ins with
    | ICallDirect _ | ICallInd | ICallRt _ => (S pc < length (sf_code f))%nat
    | _ => True
    end.
Proof.
  intros p f pc a ins Hcf Hnth Hfind.
  destruct (check_func_at p f pc ins a Hcf Hnth Hfind) as [succs [Hci Hsucc]].
  destruct ins; try exact I; unfold check_ins, check_ins_with in Hci;
  try (destruct (as_rbp a); try discriminate);
  repeat match type of Hci with
  | match ?e with Some _ => _ | None => None end = Some _ => destruct e; [| discriminate]
  | (if ?b then _ else None) = Some _ => destruct b; [| discriminate]
  end;
  inversion Hci; subst succs;
  exact (proj1 (Hsucc (S pc) _ (or_introl eq_refl))).
Qed.

Lemma trap_step_is_trap : forall cfg p code_at plt_at sl rl trap_addr host_ret m0 bs s,
    loaded_prog_ok cfg p code_at plt_at sl rl trap_addr host_ret m0 ->
    sim_state cfg p code_at trap_addr m0 bs s ->
    bs_rip bs = trap_addr ->
    byte_step plt_at host_ret bs = ByteTrap.
Proof.
  intros cfg p code_at plt_at sl rl trap_addr host_ret m0 bs s Hlp Hsim Hrip.
  assert (Hout : forall a, ~ in_sandbox cfg a -> bytes (bs_mach bs) a = bytes m0 a)
    by (inversion Hsim; assumption).
  assert (Hmmap : mapped (bs_mach bs) = mapped m0)
    by (inversion Hsim; assumption).
  unfold byte_step; cbv zeta; rewrite Hrip.
  destruct (lp_trap_bytes _ _ _ _ _ _ _ _ _ Hlp) as [Hb0 Hb1].
  assert (Hwin : exists t, fetch_bytes (bytes (bs_mach bs)) trap_addr 12%nat = 15 :: 11 :: t).
  { cbn [fetch_bytes]. rewrite Hout by (apply (lp_trap_outside _ _ _ _ _ _ _ _ _ Hlp); lia).
    rewrite Hout by (apply (lp_trap_outside _ _ _ _ _ _ _ _ _ Hlp); lia).
    rewrite Hb0, Hb1. eexists; reflexivity. }
  destruct Hwin as [t Ht]. rewrite Ht.
  pose proof (encode_decode_ud2 trap_addr t) as Hud2. cbn [app] in Hud2. rewrite Hud2.
  rewrite Hmmap, (lp_trap_mapped _ _ _ _ _ _ _ _ _ Hlp). reflexivity.
Qed.

(** Single-step lockstep simulation from concrete byte-level x86-64
    execution to [AnfSfi.sfi_step]. *)
Theorem byte_step_simulates_sfi_step :
  forall cfg p code_at plt_at sl rl trap_addr host_ret m0 bs s,
    cfg_wf cfg p ->
    sfi_valid p = true ->
    loaded_prog_ok cfg p code_at plt_at sl rl trap_addr host_ret m0 ->
    state_inv cfg p s ->
    sim_state cfg p code_at trap_addr m0 bs s ->
    match byte_step plt_at host_ret bs with
    | ByteFault => False
    | ByteTrap => True
    | ByteHalt rv m_end =>
        (forall a, ~ in_sandbox cfg a -> bytes m_end a = bytes m0 a) /\
        (exists bsp, read_at S64 (bytes m_end) bsp = host_ret)
    | ByteOk bs' =>
        (sim_state cfg p code_at trap_addr m0 bs' s /\ bs_rip bs' = trap_addr) \/
        (exists s', sfi_step cfg p s = StepOk s' /\
                    sim_state cfg p code_at trap_addr m0 bs' s')
    | ByteRtCall sym col next_rip m_call =>
        exists nfn npc,
          sfi_step cfg p s = StepRtCall sym col nfn npc s /\
          code_at nfn npc = Some next_rip /\
          regs m_call = st_regs s /\
          flags_of_amd64 (flags m_call) = st_flags s /\
          bytes m_call = st_mem s /\
          mapped m_call = st_mapped s /\
          mapped m_call = mapped m0 /\
          (forall a, ~ in_sandbox cfg a -> bytes m_call a = bytes m0 a) /\
          rt_call_pre cfg col s
    end.
Proof.
  intros cfg p code_at plt_at sl rl trap_addr host_ret m0 bs s Hwf Hval Hlp Hinv Hsim.
  destruct Hsim as [bs s addr Hca Hrip Hregs Hfls Hmem Hmmap Hmmap0 Hout | bs s Hrip Hmem Hmmap0 Hout].
  2:{ rewrite (trap_step_is_trap _ _ _ _ _ _ _ _ _ bs s Hlp (SimAtTrap _ _ _ _ _ bs s Hrip Hmem Hmmap0 Hout) Hrip).
      exact I. }
  pose proof (sfi_step_sound cfg p s Hwf Hval Hinv) as Hsnd.
  destruct Hinv as [f a_abs entry_sp entry_rp frames Hff Hpc_lt Hcert Hsat Hsw Hmwf].
  destruct (find_func_in _ _ _ Hff) as [Hfin Hfnm].
  destruct (nth_error (sf_code f) (st_pc s)) as [ins |] eqn:Hnth;
    [| exfalso; apply nth_error_None in Hnth; lia].
  destruct (lp_func_code _ _ _ _ _ _ _ _ _ Hlp f (st_pc s) ins Hfin Hnth)
    as [addr0 [raw [ilen [Hca0 [Haddr_pos [Haddr_hi [Hilen [Hpc0 [Hret0 [Hmap0 [Hout0 [Hdec0 [Hnext0 Hres]]]]]]]]]]]]].
  rewrite Hfnm in Hca0. rewrite Hca in Hca0. inversion Hca0 as [Haeq]; rewrite <- Haeq in *; clear Haeq Hca0.
  assert (Hfetch_eq : fetch_bytes (bytes (bs_mach bs)) addr 12%nat = fetch_bytes (bytes m0) addr 12%nat).
  { apply fetch_bytes_ext. intros k Hk. apply Hout. apply Hout0. lia. }
  assert (Hwrap_next : wrap S64 (addr + Z.of_nat ilen) = addr + Z.of_nat ilen)
    by (apply wrap64_small; lia).
  assert (Hmmap_s : st_mapped s = mapped m0) by (rewrite <- Hmmap; exact Hmmap0).
  assert (Hmap_s : all_mapped ilen (st_mapped s) addr = true)
    by (rewrite Hmmap_s; exact Hmap0).
  unfold byte_step; cbv zeta; rewrite Hrip, Hfetch_eq, Hdec0, Hmmap, Hmap_s, Hwrap_next; simpl negb.
  assert (Hsfi_unfold : sfi_step cfg p s =
    let next_s regs0 fl0 mem0 :=
      StepOk (mkst (st_fn s) (S (st_pc s)) regs0 fl0 mem0 (st_mapped s)) in
    match ins with
    | IMov32 src dst => match eval_op32 s src with None => StepFault | Some v => next_s (reg_set32 (st_regs s) dst v) (st_flags s) (st_mem s) end
    | ILea32DoubleR12 dst => next_s (reg_set32 (st_regs s) dst (wrap S32 (2 * st_regs s R12))) (st_flags s) (st_mem s)
    | IAlu32 op src dst => match eval_op32 s src with None => StepFault | Some v => next_s (reg_set32 (st_regs s) dst (eval_alu32 op (st_regs s dst) v)) (st_flags s) (st_mem s) end
    | IImul32Imm k src dst => next_s (reg_set32 (st_regs s) dst (wrap S32 (wrap S32 (st_regs s src) * wrap S32 k))) (st_flags s) (st_mem s)
    | INeg32 dst => next_s (reg_set32 (st_regs s) dst (wrap S32 (- wrap S32 (st_regs s dst)))) (st_flags s) (st_mem s)
    | ISetccAl cc => let b := if eval_cond cc (st_flags s) then 1 else 0 in let old := st_regs s RAX in next_s (reg_set (st_regs s) RAX ((old - old mod 256) + b)) (st_flags s) (st_mem s)
    | IMovzblAl dst => next_s (reg_set32 (st_regs s) dst (st_regs s RAX mod 256)) (st_flags s) (st_mem s)
    | IStoreStack32 src off => let a := wrap S64 (st_regs s RSP + off) in if all_mapped 4%nat (st_mapped s) a then next_s (st_regs s) (st_flags s) (write_at S32 (st_mem s) a (eval_ir s src)) else StepFault
    | IStoreRoot32 src off => let a := wrap S64 (st_regs s R15 + off) in if all_mapped 4%nat (st_mapped s) a then next_s (st_regs s) (st_flags s) (write_at S32 (st_mem s) a (eval_ir s src)) else StepFault
    | IStoreArena32 src disp idx => let a := wrap S64 (st_regs s R14 + 2 * st_regs s idx + disp) in if all_mapped 4%nat (st_mapped s) a then next_s (st_regs s) (st_flags s) (write_at S32 (st_mem s) a (eval_ir s src)) else StepFault
    | ICmp32 rhs lhs => match eval_op32 s rhs, eval_op32 s lhs with Some r, Some l => next_s (st_regs s) (flags_cmp S32 l r) (st_mem s) | _, _ => StepFault end
    | ITest32 rhs lhs => next_s (st_regs s) (flags_test S32 (eval_ir s lhs) (eval_ir s rhs)) (st_mem s)
    | ISubRsp n => next_s (reg_set (st_regs s) RSP (st_regs s RSP - n)) (st_flags s) (st_mem s)
    | IAddRsp n => next_s (reg_set (st_regs s) RSP (st_regs s RSP + n)) (st_flags s) (st_mem s)
    | ICmpStackLimit => next_s (st_regs s) (flags_cmp S64 (st_regs s RSP) (cfg_stack_limit cfg)) (st_mem s)
    | ILeaRoot off dst => next_s (reg_set (st_regs s) dst (st_regs s R15 + off)) (st_flags s) (st_mem s)
    | ICmpRootsLimit => next_s (st_regs s) (flags_cmp S64 (st_regs s RAX) (cfg_roots_limit cfg)) (st_mem s)
    | IAddR15 n => next_s (reg_set (st_regs s) R15 (st_regs s R15 + n)) (st_flags s) (st_mem s)
    | ISubR15 n => next_s (reg_set (st_regs s) R15 (st_regs s R15 - n)) (st_flags s) (st_mem s)
    | IMovR14Rdi => next_s (reg_set (st_regs s) RDI (st_regs s R14)) (st_flags s) (st_mem s)
    | IMovR15Rsi => next_s (reg_set (st_regs s) RSI (st_regs s R15)) (st_flags s) (st_mem s)
    | ILeaTable tbl => match cfg_table_addr cfg tbl with None => StepFault | Some a => next_s (reg_set (st_regs s) RBP a) (st_flags s) (st_mem s) end
    | ILoadTableInd => let a := wrap S64 (st_regs s RBP + 4 * st_regs s RAX) in if all_mapped 8%nat (st_mapped s) a then next_s (reg_set (st_regs s) RBP (read_at S64 (st_mem s) a)) (st_flags s) (st_mem s) else StepFault
    | IJmp TTrap => StepTrap
    | IJmp (TLocal pc') => StepOk (mkst (st_fn s) pc' (st_regs s) (st_flags s) (st_mem s) (st_mapped s))
    | IJcc cc tgt => if eval_cond cc (st_flags s) then match tgt with TTrap => StepTrap | TLocal pc' => StepOk (mkst (st_fn s) pc' (st_regs s) (st_flags s) (st_mem s) (st_mapped s)) end else next_s (st_regs s) (st_flags s) (st_mem s)
    | ITailDirect fn => match find_func p fn with None => StepFault | Some _ => StepOk (mkst fn 0%nat (st_regs s) (st_flags s) (st_mem s) (st_mapped s)) end
    | ITailInd => match resolve_code_addr cfg p (st_regs s RBP) with None => StepFault | Some fn => StepOk (mkst fn 0%nat (st_regs s) (st_flags s) (st_mem s) (st_mapped s)) end
    | ICallDirect fn => match find_func p fn with None => StepFault | Some _ => let new_sp := wrap S64 (st_regs s RSP - 8) in if all_mapped 8%nat (st_mapped s) new_sp then StepOk (mkst fn 0%nat (reg_set (st_regs s) RSP new_sp) (st_flags s) (write_at S64 (st_mem s) new_sp (cfg_ret_code cfg (Some (st_fn s, S (st_pc s))))) (st_mapped s)) else StepFault end
    | ICallInd => match resolve_code_addr cfg p (st_regs s RBP) with None => StepFault | Some fn => let new_sp := wrap S64 (st_regs s RSP - 8) in if all_mapped 8%nat (st_mapped s) new_sp then StepOk (mkst fn 0%nat (reg_set (st_regs s) RSP new_sp) (st_flags s) (write_at S64 (st_mem s) new_sp (cfg_ret_code cfg (Some (st_fn s, S (st_pc s))))) (st_mapped s)) else StepFault end
    | ICallRt sym => match find_rt p sym with None => StepFault | Some rte => StepRtCall sym (rt_collects rte) (st_fn s) (S (st_pc s)) s end
    | IRet => let sp := st_regs s RSP in if all_mapped 8%nat (st_mapped s) sp then let ret_w := read_at S64 (st_mem s) sp in let new_sp := wrap S64 (sp + 8) in match decode_ret cfg p ret_w with None => StepFault | Some None => StepHalt (wrap S32 (st_regs s RAX)) (mkst (st_fn s) (st_pc s) (reg_set (st_regs s) RSP new_sp) (st_flags s) (st_mem s) (st_mapped s)) | Some (Some (fn', pc')) => StepOk (mkst fn' pc' (reg_set (st_regs s) RSP new_sp) (st_flags s) (st_mem s) (st_mapped s)) end else StepFault
    | IUd2 => StepTrap
    | IBad => StepFault
    end) by (unfold sfi_step; rewrite Hff, Hnth; reflexivity).
  cbv zeta in Hsfi_unfold.
  assert (Hcf : check_func p f = true).
  { rewrite sfi_valid_eq in Hval. apply andb_prop in Hval as [_ Hfs].
    rewrite forallb_forall in Hfs. apply Hfs. exact Hfin. }
  assert (Hnext_step : forall s', sfi_step cfg p s = StepOk s' ->
                         st_fn s' = st_fn s -> st_pc s' = S (st_pc s) ->
                         code_at (st_fn s) (S (st_pc s)) = Some (addr + Z.of_nat ilen)).
  { intros s' Hst Hfn' Hpc'. rewrite Hst in Hsnd. destruct Hsnd as [Hinv' _].
    destruct Hinv' as [f' ? ? ? ? Hff' Hlt' _ _ _ _].
    rewrite Hfn', Hff in Hff'; inversion Hff'; subst f'.
    rewrite Hpc' in Hlt'. rewrite <- Hfnm. apply Hnext0. exact Hlt'. }
  destruct raw as [ins0 | rreg raddr | taddr | jtgt | jcc jtgt | ctgt].
  - (* RIns ins0 *)
    subst ins0.
    pose proof (decode_x86_raw_direct _ _ _ _ Hdec0) as Hdir.
    destruct ins; simpl in Hdir; try discriminate;
    try (rewrite Hsfi_unfold in Hsnd; contradiction).
    + (* IMov32 *)
      rewrite (eval_op32_mach_eq (bs_mach bs) s src Hregs Hmem Hmmap).
      rewrite Hsfi_unfold in Hsnd. destruct (eval_op32 s src) as [v |] eqn:Ev; [| simpl in Hsnd; contradiction].
      right. eexists. split; [rewrite Hsfi_unfold, ?Ev; reflexivity |].
      eapply SimRun; simpl; try eassumption; try reflexivity.
      * eapply Hnext_step; [rewrite Hsfi_unfold, ?Ev; reflexivity | reflexivity | reflexivity].
      * rewrite Hregs; reflexivity.
    + (* ILea32DoubleR12 *)
      right. eexists. split; [rewrite Hsfi_unfold; reflexivity |].
      eapply SimRun; simpl; try eassumption; try reflexivity.
      * eapply Hnext_step; [rewrite Hsfi_unfold; reflexivity | reflexivity | reflexivity].
      * rewrite Hregs; reflexivity.
    + (* IAlu32 *)
      rewrite (eval_op32_mach_eq (bs_mach bs) s src Hregs Hmem Hmmap).
      rewrite Hsfi_unfold in Hsnd. destruct (eval_op32 s src) as [v |] eqn:Ev; [| simpl in Hsnd; contradiction].
      right. eexists. split; [rewrite Hsfi_unfold, ?Ev; reflexivity |].
      eapply SimRun; simpl; try eassumption; try reflexivity.
      * eapply Hnext_step; [rewrite Hsfi_unfold, ?Ev; reflexivity | reflexivity | reflexivity].
      * rewrite Hregs; reflexivity.
    + (* IImul32Imm *)
      right. eexists. split; [rewrite Hsfi_unfold; reflexivity |].
      eapply SimRun; simpl; try eassumption; try reflexivity.
      * eapply Hnext_step; [rewrite Hsfi_unfold; reflexivity | reflexivity | reflexivity].
      * rewrite Hregs; reflexivity.
    + (* INeg32 *)
      right. eexists. split; [rewrite Hsfi_unfold; reflexivity |].
      eapply SimRun; simpl; try eassumption; try reflexivity.
      * eapply Hnext_step; [rewrite Hsfi_unfold; reflexivity | reflexivity | reflexivity].
      * rewrite Hregs; reflexivity.
    + (* ISetccAl *)
      right. eexists. split; [rewrite Hsfi_unfold; reflexivity |].
      eapply SimRun; simpl; try eassumption; try reflexivity.
      * eapply Hnext_step; [rewrite Hsfi_unfold; reflexivity | reflexivity | reflexivity].
      * rewrite Hfls, Hregs; reflexivity.
    + (* IMovzblAl *)
      right. eexists. split; [rewrite Hsfi_unfold; reflexivity |].
      eapply SimRun; simpl; try eassumption; try reflexivity.
      * eapply Hnext_step; [rewrite Hsfi_unfold; reflexivity | reflexivity | reflexivity].
      * rewrite Hregs; reflexivity.
    + (* IStoreStack32 *)
      rewrite Hregs, Hmem, (eval_ir_mach_eq (bs_mach bs) s src Hregs).
      rewrite Hsfi_unfold in Hsnd.
      destruct (all_mapped 4%nat (st_mapped s) (wrap S64 (st_regs s RSP + off))) eqn:Em; [| simpl in Hsnd; contradiction].
      destruct Hsnd as [_ Hmem_iso].
      right. eexists. split; [rewrite Hsfi_unfold, ?Em; reflexivity |].
      eapply SimRun; simpl; try eassumption; try reflexivity.
      * eapply Hnext_step; [rewrite Hsfi_unfold, ?Em; reflexivity | reflexivity | reflexivity].
      * intros k Hk. cbn [st_mem] in Hmem_iso. rewrite Hmem_iso by exact Hk. rewrite <- Hmem. apply Hout. exact Hk.
    + (* IStoreRoot32 *)
      rewrite Hregs, Hmem, (eval_ir_mach_eq (bs_mach bs) s src Hregs).
      rewrite Hsfi_unfold in Hsnd.
      destruct (all_mapped 4%nat (st_mapped s) (wrap S64 (st_regs s R15 + off))) eqn:Em; [| simpl in Hsnd; contradiction].
      destruct Hsnd as [_ Hmem_iso].
      right. eexists. split; [rewrite Hsfi_unfold, ?Em; reflexivity |].
      eapply SimRun; simpl; try eassumption; try reflexivity.
      * eapply Hnext_step; [rewrite Hsfi_unfold, ?Em; reflexivity | reflexivity | reflexivity].
      * intros k Hk. cbn [st_mem] in Hmem_iso. rewrite Hmem_iso by exact Hk. rewrite <- Hmem. apply Hout. exact Hk.
    + (* IStoreArena32 *)
      rewrite Hregs, Hmem, (eval_ir_mach_eq (bs_mach bs) s src Hregs).
      rewrite Hsfi_unfold in Hsnd.
      destruct (all_mapped 4%nat (st_mapped s) (wrap S64 (st_regs s R14 + 2 * st_regs s idx + disp))) eqn:Em; [| simpl in Hsnd; contradiction].
      destruct Hsnd as [_ Hmem_iso].
      right. eexists. split; [rewrite Hsfi_unfold, ?Em; reflexivity |].
      eapply SimRun; simpl; try eassumption; try reflexivity.
      * eapply Hnext_step; [rewrite Hsfi_unfold, ?Em; reflexivity | reflexivity | reflexivity].
      * intros k Hk. cbn [st_mem] in Hmem_iso. rewrite Hmem_iso by exact Hk. rewrite <- Hmem. apply Hout. exact Hk.
    + (* ICmp32 *)
      rewrite (eval_op32_mach_eq (bs_mach bs) s rhs Hregs Hmem Hmmap),
              (eval_op32_mach_eq (bs_mach bs) s lhs Hregs Hmem Hmmap).
      rewrite Hsfi_unfold in Hsnd.
      destruct (eval_op32 s rhs) as [rv |] eqn:Er; [| simpl in Hsnd; contradiction].
      destruct (eval_op32 s lhs) as [lv |] eqn:El; [| simpl in Hsnd; contradiction].
      right. eexists. split; [rewrite Hsfi_unfold, ?Er, ?El; reflexivity |].
      eapply SimRun; simpl; try eassumption; try reflexivity.
      eapply Hnext_step; [rewrite Hsfi_unfold, ?Er, ?El; reflexivity | reflexivity | reflexivity].
    + (* ITest32 *)
      rewrite (eval_ir_mach_eq (bs_mach bs) s rhs Hregs),
              (eval_ir_mach_eq (bs_mach bs) s lhs Hregs).
      right. eexists. split; [rewrite Hsfi_unfold; reflexivity |].
      eapply SimRun; simpl; try eassumption; try reflexivity.
      eapply Hnext_step; [rewrite Hsfi_unfold; reflexivity | reflexivity | reflexivity].
    + (* ISubRsp *)
      right. eexists. split; [rewrite Hsfi_unfold; reflexivity |].
      eapply SimRun; simpl; try eassumption; try reflexivity.
      * eapply Hnext_step; [rewrite Hsfi_unfold; reflexivity | reflexivity | reflexivity].
      * rewrite Hregs; reflexivity.
    + (* IAddRsp *)
      right. eexists. split; [rewrite Hsfi_unfold; reflexivity |].
      eapply SimRun; simpl; try eassumption; try reflexivity.
      * eapply Hnext_step; [rewrite Hsfi_unfold; reflexivity | reflexivity | reflexivity].
      * rewrite Hregs; reflexivity.
    + (* ILeaRoot *)
      right. eexists. split; [rewrite Hsfi_unfold; reflexivity |].
      eapply SimRun; simpl; try eassumption; try reflexivity.
      * eapply Hnext_step; [rewrite Hsfi_unfold; reflexivity | reflexivity | reflexivity].
      * rewrite Hregs; reflexivity.
    + (* IAddR15 *)
      right. eexists. split; [rewrite Hsfi_unfold; reflexivity |].
      eapply SimRun; simpl; try eassumption; try reflexivity.
      * eapply Hnext_step; [rewrite Hsfi_unfold; reflexivity | reflexivity | reflexivity].
      * rewrite Hregs; reflexivity.
    + (* ISubR15 *)
      right. eexists. split; [rewrite Hsfi_unfold; reflexivity |].
      eapply SimRun; simpl; try eassumption; try reflexivity.
      * eapply Hnext_step; [rewrite Hsfi_unfold; reflexivity | reflexivity | reflexivity].
      * rewrite Hregs; reflexivity.
    + (* IMovR14Rdi *)
      right. eexists. split; [rewrite Hsfi_unfold; reflexivity |].
      eapply SimRun; simpl; try eassumption; try reflexivity.
      * eapply Hnext_step; [rewrite Hsfi_unfold; reflexivity | reflexivity | reflexivity].
      * rewrite Hregs; reflexivity.
    + (* IMovR15Rsi *)
      right. eexists. split; [rewrite Hsfi_unfold; reflexivity |].
      eapply SimRun; simpl; try eassumption; try reflexivity.
      * eapply Hnext_step; [rewrite Hsfi_unfold; reflexivity | reflexivity | reflexivity].
      * rewrite Hregs; reflexivity.
    + (* ILoadTableInd *)
      rewrite Hregs, Hmem.
      rewrite Hsfi_unfold in Hsnd.
      destruct (all_mapped 8%nat (st_mapped s) (wrap S64 (st_regs s RBP + 4 * st_regs s RAX))) eqn:Em; [| simpl in Hsnd; contradiction].
      right. eexists. split; [rewrite Hsfi_unfold, ?Em; reflexivity |].
      eapply SimRun; simpl; try eassumption; try reflexivity.
      * eapply Hnext_step; [rewrite Hsfi_unfold, ?Em; reflexivity | reflexivity | reflexivity].
    + (* ITailInd *)
      rewrite Hsfi_unfold in Hsnd.
      destruct (resolve_code_addr cfg p (st_regs s RBP)) as [fn' |] eqn:Hrc; [| simpl in Hsnd; contradiction].
      destruct Hsnd as [Hinv' _].
      destruct Hinv' as [f' ? ? ? ? Hff' Hlt' _ _ _ _]; simpl in Hff', Hlt'.
      destruct (find_func_in _ _ _ Hff') as [Hfin' Hfnm'].
      destruct (nth_error (sf_code f') 0%nat) as [ins' |] eqn:Hnth';
        [| exfalso; apply nth_error_None in Hnth'; lia].
      destruct (lp_func_code _ _ _ _ _ _ _ _ _ Hlp f' 0%nat ins' Hfin' Hnth')
        as [addr' [_ [_ [Hca' [_ [_ [_ [Hpc0' _]]]]]]]].
      rewrite Hfnm' in Hca', Hpc0'.
      assert (Hrbp_eq : regs (bs_mach bs) RBP = addr').
      { unfold resolve_code_addr in Hrc.
        destruct (find _ (sp_funcs p)) as [ff |] eqn:Hfnd; [| discriminate].
        apply find_some in Hfnd as [Hff_in Hff_eq].
        inversion Hrc as [Hfeq]; rewrite Hfeq in Hff_eq.
        rewrite Hpc0' in Hff_eq by reflexivity.
        apply Z.eqb_eq in Hff_eq. rewrite Hregs; lia. }
      right. eexists. split; [rewrite Hsfi_unfold, ?Hrc; reflexivity |].
      eapply SimRun; simpl; try eassumption; try reflexivity.
    + (* ICallInd *)
      rewrite Hregs, Hmem.
      rewrite Hsfi_unfold in Hsnd.
      destruct (resolve_code_addr cfg p (st_regs s RBP)) as [fn' |] eqn:Hrc; [| simpl in Hsnd; contradiction].
      destruct (all_mapped 8%nat (st_mapped s) (wrap S64 (st_regs s RSP - 8))) eqn:Em; [| simpl in Hsnd; contradiction].
      destruct Hsnd as [Hinv' Hmem_iso].
      destruct Hinv' as [f' ? ? ? ? Hff' Hlt' _ _ _ _]; simpl in Hff', Hlt'.
      destruct (find_func_in _ _ _ Hff') as [Hfin' Hfnm'].
      destruct (nth_error (sf_code f') 0%nat) as [ins' |] eqn:Hnth';
        [| exfalso; apply nth_error_None in Hnth'; lia].
      destruct (lp_func_code _ _ _ _ _ _ _ _ _ Hlp f' 0%nat ins' Hfin' Hnth')
        as [addr' [_ [_ [Hca' [_ [_ [_ [Hpc0' _]]]]]]]].
      rewrite Hfnm' in Hca', Hpc0'.
      assert (Hrbp_eq : st_regs s RBP = addr').
      { unfold resolve_code_addr in Hrc.
        destruct (find _ (sp_funcs p)) as [ff |] eqn:Hfnd; [| discriminate].
        apply find_some in Hfnd as [Hff_in Hff_eq].
        inversion Hrc as [Hfeq]; rewrite Hfeq in Hff_eq.
        rewrite Hpc0' in Hff_eq by reflexivity.
        apply Z.eqb_eq in Hff_eq; lia. }
      assert (Hspc_lt : (S (st_pc s) < length (sf_code f))%nat)
        by (exact (check_func_next_in_bounds p f (st_pc s) a_abs ICallInd Hcf Hnth Hcert)).
      destruct (nth_error (sf_code f) (S (st_pc s))) as [ins_n |] eqn:Hnth_n;
        [| exfalso; apply nth_error_None in Hnth_n; lia].
      destruct (lp_func_code _ _ _ _ _ _ _ _ _ Hlp f (S (st_pc s)) ins_n Hfin Hnth_n)
        as [addr_n [_ [_ [Hca_n [_ [_ [_ [_ [Hret_n _]]]]]]]]].
      pose proof (Hnext0 Hspc_lt) as Hnx. rewrite Hnx in Hca_n; inversion Hca_n as [Hne]; rewrite <- Hne in Hret_n; clear Hne Hca_n.
      rewrite Hfnm in Hret_n.
      right. eexists. split; [rewrite Hsfi_unfold, ?Hrc, ?Em; reflexivity |].
      rewrite Hrbp_eq, Hret_n.
      eapply SimRun; simpl; try eassumption; try reflexivity.
      intros k Hk. rewrite <- Hret_n. cbn [st_mem] in Hmem_iso. rewrite Hmem_iso by exact Hk. rewrite <- Hmem. apply Hout. exact Hk.
    + (* IRet *)
      rewrite Hregs, Hmem.
      rewrite Hsfi_unfold in Hsnd.
      destruct (all_mapped 8%nat (st_mapped s) (st_regs s RSP)) eqn:Em; [| simpl in Hsnd; contradiction].
      destruct (decode_ret cfg p (read_at S64 (st_mem s) (st_regs s RSP))) as [[ [fn' pc'] | ] |] eqn:Hdr;
        [| | contradiction].
      * (* internal return *)
        destruct Hsnd as [Hinv' _].
        destruct Hinv' as [f' ? ? ? ? Hff' Hlt' _ _ _ _]; simpl in Hff', Hlt'.
        destruct (find_func_in _ _ _ Hff') as [Hfin' Hfnm'].
        destruct (nth_error (sf_code f') pc') as [ins' |] eqn:Hnth';
          [| exfalso; apply nth_error_None in Hnth'; lia].
        destruct (lp_func_code _ _ _ _ _ _ _ _ _ Hlp f' pc' ins' Hfin' Hnth')
          as [addr' [_ [_ [Hca' [_ [_ [_ [_ [Hret' _]]]]]]]]].
        rewrite Hfnm' in Hca', Hret'.
        assert (Hret_eq : read_at S64 (st_mem s) (st_regs s RSP) = addr').
        { unfold decode_ret in Hdr.
          destruct (read_at S64 (st_mem s) (st_regs s RSP) =? cfg_ret_code cfg None); [discriminate |].
          assert (Hdf : forall fs w fn0 pc0,
            decode_funcs cfg w fs = Some (Some (fn0, pc0)) -> w = cfg_ret_code cfg (Some (fn0, pc0))).
          { induction fs as [| fx fr IHf]; intros w fn0 pc0 Hd; [discriminate |].
            cbn [decode_funcs] in Hd.
            assert (Hdp : forall n w0, decode_pcs cfg (sf_name fx) w0 n = Some (Some (fn0, pc0)) ->
              w0 = cfg_ret_code cfg (Some (fn0, pc0))).
            { induction n as [| n' IHn]; intros w0 Hdp0; [discriminate |].
              cbn [decode_pcs] in Hdp0. destruct (w0 =? cfg_ret_code cfg (Some (sf_name fx, n'))) eqn:Ew.
              - apply Z.eqb_eq in Ew. inversion Hdp0; subst fn0 pc0. exact Ew.
              - exact (IHn w0 Hdp0). }
            destruct (decode_pcs cfg (sf_name fx) w (length (sf_code fx))) as [r0 |] eqn:Hp0.
            - inversion Hd; subst. exact (Hdp _ _ Hp0).
            - exact (IHf _ _ _ Hd). }
          rewrite (Hdf _ _ _ _ Hdr). exact Hret'. }
        assert (Hne_host : (read_at S64 (st_mem s) (st_regs s RSP) =? host_ret) = false).
        { apply Z.eqb_neq. intro Heq. rewrite <- (lp_host_ret _ _ _ _ _ _ _ _ _ Hlp) in Heq.
          rewrite Hret_eq, <- Hret' in Heq.
          apply (wf_ret_enc_inj _ _ Hwf) in Heq;
            [discriminate | exists f'; repeat split; [exact Hfin' | exact Hfnm' | exact Hlt'] | exact I]. }
        rewrite Hne_host.
        right. eexists. split; [rewrite Hsfi_unfold, ?Em, ?Hdr; reflexivity |].
        eapply SimRun; simpl; try eassumption; try reflexivity.
      * (* host return -> ByteHalt *)
        assert (Hret_host : read_at S64 (st_mem s) (st_regs s RSP) = host_ret).
        { unfold decode_ret in Hdr.
          destruct (read_at S64 (st_mem s) (st_regs s RSP) =? cfg_ret_code cfg None) eqn:Ew.
          - apply Z.eqb_eq in Ew. rewrite Ew. exact (lp_host_ret _ _ _ _ _ _ _ _ _ Hlp).
          - exfalso.
            assert (Hdf_none : forall fs w, decode_funcs cfg w fs <> Some None).
            { induction fs as [| fx fr IHf]; intros w Hd; [discriminate |].
              cbn [decode_funcs] in Hd.
              assert (Hdp_none : forall n w0, decode_pcs cfg (sf_name fx) w0 n <> Some None).
              { induction n as [| n' IHn]; intros w0 Hdp0; [discriminate |].
                cbn [decode_pcs] in Hdp0. destruct (w0 =? cfg_ret_code cfg (Some (sf_name fx, n'))); [discriminate | exact (IHn _ Hdp0)]. }
              destruct (decode_pcs cfg (sf_name fx) w (length (sf_code fx))) as [r0 |] eqn:Hp0;
                [inversion Hd; subst; exact (Hdp_none _ _ Hp0) | exact (IHf _ Hd)]. }
            exact (Hdf_none _ _ Hdr). }
        rewrite Hret_host, Z.eqb_refl.
        split.
        -- intros k Hk. simpl. apply Hout. exact Hk.
        -- exists (st_regs s RSP). simpl. rewrite Hmem. exact Hret_host.
    + (* IUd2 *) exact I.
  - (* RCmpRip *)
    destruct rreg; try contradiction.
    + (* RAX -> ICmpRootsLimit *)
      destruct Hres as [-> ->].
      destruct (lp_bss_roots_range _ _ _ _ _ _ _ _ _ Hlp) as [Hr1 Hr2].
      rewrite wrap64_small by lia. rewrite <- Hmmap, Hmmap0, (lp_bss_roots_mapped _ _ _ _ _ _ _ _ _ Hlp).
      assert (Hlim_eq : read_at S64 (bytes (bs_mach bs)) rl = cfg_roots_limit cfg).
      { rewrite (read_at_ext S64 (bytes (bs_mach bs)) (bytes m0) rl).
        - exact (lp_bss_roots_val _ _ _ _ _ _ _ _ _ Hlp).
        - intros k Hk. apply Hout. apply (lp_bss_roots_outside _ _ _ _ _ _ _ _ _ Hlp). simpl in Hk; lia. }
      rewrite Hlim_eq, Hregs.
      right. eexists. split; [rewrite Hsfi_unfold; reflexivity |].
      eapply SimRun; simpl; try eassumption; try reflexivity.
      eapply Hnext_step; [rewrite Hsfi_unfold; reflexivity | reflexivity | reflexivity].
    + (* RSP -> ICmpStackLimit *)
      destruct Hres as [-> ->].
      destruct (lp_bss_stack_range _ _ _ _ _ _ _ _ _ Hlp) as [Hs1 Hs2].
      rewrite wrap64_small by lia. rewrite <- Hmmap, Hmmap0, (lp_bss_stack_mapped _ _ _ _ _ _ _ _ _ Hlp).
      assert (Hlim_eq : read_at S64 (bytes (bs_mach bs)) sl = cfg_stack_limit cfg).
      { rewrite (read_at_ext S64 (bytes (bs_mach bs)) (bytes m0) sl).
        - exact (lp_bss_stack_val _ _ _ _ _ _ _ _ _ Hlp).
        - intros k Hk. apply Hout. apply (lp_bss_stack_outside _ _ _ _ _ _ _ _ _ Hlp). simpl in Hk; lia. }
      rewrite Hlim_eq, Hregs.
      right. eexists. split; [rewrite Hsfi_unfold; reflexivity |].
      eapply SimRun; simpl; try eassumption; try reflexivity.
      eapply Hnext_step; [rewrite Hsfi_unfold; reflexivity | reflexivity | reflexivity].
  - (* RLeaRipRbp *)
    destruct Hres as [tbl [-> Htbl]].
    right. eexists. split; [rewrite Hsfi_unfold, Htbl; reflexivity |].
    eapply SimRun; simpl; try eassumption; try reflexivity.
    + eapply Hnext_step; [rewrite Hsfi_unfold, Htbl; reflexivity | reflexivity | reflexivity].
    + rewrite Hregs; reflexivity.
  - (* RJmp *)
    destruct Hres as [[-> ->] | [[lpc [-> Hlpc]] | [fn' [-> Hfn']]]].
    + (* TTrap -> SimAtTrap *)
      destruct (lp_trap_range _ _ _ _ _ _ _ _ _ Hlp).
      rewrite wrap64_small by lia.
      left. split; [eapply SimAtTrap; simpl; try reflexivity; eassumption | reflexivity].
    + (* TLocal *)
      rewrite Hsfi_unfold in Hsnd. destruct Hsnd as [Hinv' _].
      destruct Hinv' as [f' ? ? ? ? Hff' Hlt' _ _ _ _]; simpl in Hff', Hlt'.
      rewrite Hff in Hff'; inversion Hff'; subst f'.
      destruct (nth_error (sf_code f) lpc) as [ins' |] eqn:Hnth';
        [| exfalso; apply nth_error_None in Hnth'; lia].
      destruct (lp_func_code _ _ _ _ _ _ _ _ _ Hlp f lpc ins' Hfin Hnth')
        as [addr' [_ [ilen' [Hca' [Hpos' [Hhi' _]]]]]].
      rewrite Hca' in Hlpc; inversion Hlpc; subst addr'.
      rewrite wrap64_small by lia.
      right. eexists. split; [rewrite Hsfi_unfold; reflexivity |].
      eapply SimRun; simpl; try eassumption; try reflexivity.
      rewrite <- Hfnm; exact Hca'.
    + (* ITailDirect *)
      rewrite Hsfi_unfold in Hsnd.
      destruct (find_func p fn') as [f' |] eqn:Hff'; [| simpl in Hsnd; contradiction].
      destruct (find_func_in _ _ _ Hff') as [Hfin' Hfnm'].
      destruct Hsnd as [Hinv' _].
      destruct Hinv' as [f'' ? ? ? ? Hff'' Hlt'' _ _ _ _]; simpl in Hff'', Hlt''.
      rewrite Hff' in Hff''; inversion Hff''; subst f''.
      destruct (nth_error (sf_code f') 0%nat) as [ins' |] eqn:Hnth';
        [| exfalso; apply nth_error_None in Hnth'; lia].
      destruct (lp_func_code _ _ _ _ _ _ _ _ _ Hlp f' 0%nat ins' Hfin' Hnth')
        as [addr' [_ [ilen' [Hca' [Hpos' [Hhi' [_ [Hpc0' _]]]]]]]].
      rewrite Hfnm' in Hca', Hpc0'. rewrite Hpc0' in Hfn'; [| reflexivity].
      inversion Hfn'; subst addr'.
      rewrite wrap64_small by lia.
      right. eexists. split; [rewrite Hsfi_unfold, ?Hff'; reflexivity |].
      eapply SimRun; simpl; try eassumption; try reflexivity.
  - (* RJcc *)
    rewrite Hfls.
    destruct Hres as [[-> ->] | [lpc [-> Hlpc]]].
    + (* TTrap *)
      destruct (eval_cond jcc (st_flags s)) eqn:Ec.
      * destruct (lp_trap_range _ _ _ _ _ _ _ _ _ Hlp).
        rewrite wrap64_small by lia.
        left. split; [eapply SimAtTrap; simpl; try reflexivity; eassumption | reflexivity].
      * right. eexists. split; [rewrite Hsfi_unfold, ?Ec; reflexivity |].
        eapply SimRun; simpl; try eassumption; try reflexivity.
        eapply Hnext_step; [rewrite Hsfi_unfold, ?Ec; reflexivity | reflexivity | reflexivity].
    + (* TLocal *)
      destruct (eval_cond jcc (st_flags s)) eqn:Ec.
      * rewrite Hsfi_unfold, ?Ec in Hsnd. destruct Hsnd as [Hinv' _].
        destruct Hinv' as [f' ? ? ? ? Hff' Hlt' _ _ _ _]; simpl in Hff', Hlt'.
        rewrite Hff in Hff'; inversion Hff'; subst f'.
        destruct (nth_error (sf_code f) lpc) as [ins' |] eqn:Hnth';
          [| exfalso; apply nth_error_None in Hnth'; lia].
        destruct (lp_func_code _ _ _ _ _ _ _ _ _ Hlp f lpc ins' Hfin Hnth')
          as [addr' [_ [ilen' [Hca' [Hpos' [Hhi' _]]]]]].
        rewrite Hca' in Hlpc; inversion Hlpc; subst addr'.
        rewrite wrap64_small by lia.
        right. eexists. split; [rewrite Hsfi_unfold, ?Ec; reflexivity |].
        eapply SimRun; simpl; try eassumption; try reflexivity.
        rewrite <- Hfnm; exact Hca'.
      * right. eexists. split; [rewrite Hsfi_unfold, ?Ec; reflexivity |].
        eapply SimRun; simpl; try eassumption; try reflexivity.
        eapply Hnext_step; [rewrite Hsfi_unfold, ?Ec; reflexivity | reflexivity | reflexivity].
  - (* RCall *)
    destruct Hres as [[sym [rte [-> [Hrt [Htlo [Hthi Hplt]]]]]] | [fn' [-> [Hfn' Hnoplt]]]].
    + (* ICallRt *)
      assert (Hspc_lt : (S (st_pc s) < length (sf_code f))%nat)
        by (exact (check_func_next_in_bounds p f (st_pc s) a_abs (ICallRt sym) Hcf Hnth Hcert)).
      pose proof (Hnext0 Hspc_lt) as Hnx. rewrite Hfnm in Hnx.
      rewrite Hsfi_unfold, Hrt in Hsnd. destruct Hsnd as [_ [Hpre _]].
      rewrite wrap64_small by lia. rewrite Hplt.
      exists (st_fn s), (S (st_pc s)).
      split; [rewrite Hsfi_unfold, Hrt; reflexivity |].
      split; [exact Hnx |].
      split; [exact Hregs |].
      split; [exact Hfls |].
      split; [exact Hmem |].
      split; [exact Hmmap |].
      split; [exact Hmmap0 |].
      split; [exact Hout | exact Hpre].
    + (* ICallDirect *)
      rewrite Hsfi_unfold in Hsnd.
      destruct (find_func p fn') as [f' |] eqn:Hff'; [| simpl in Hsnd; contradiction].
      destruct (find_func_in _ _ _ Hff') as [Hfin' Hfnm'].
      destruct (all_mapped 8%nat (st_mapped s) (wrap S64 (st_regs s RSP - 8))) eqn:Em; [| simpl in Hsnd; contradiction].
      destruct Hsnd as [Hinv' Hmem_iso].
      destruct Hinv' as [f'' ? ? ? ? Hff'' Hlt'' _ _ _ _]; simpl in Hff'', Hlt''.
      rewrite Hff' in Hff''; inversion Hff''; subst f''.
      destruct (nth_error (sf_code f') 0%nat) as [ins' |] eqn:Hnth';
        [| exfalso; apply nth_error_None in Hnth'; lia].
      destruct (lp_func_code _ _ _ _ _ _ _ _ _ Hlp f' 0%nat ins' Hfin' Hnth')
        as [addr' [_ [ilen' [Hca' [Hpos' [Hhi' [_ [Hpc0' _]]]]]]]].
      rewrite Hfnm' in Hca', Hpc0'. rewrite Hpc0' in Hfn'; [| reflexivity].
      inversion Hfn'; subst addr'.
      rewrite wrap64_small by lia. rewrite Hnoplt, Hregs, Hmem, Em.
      assert (Hspc_lt : (S (st_pc s) < length (sf_code f))%nat)
        by (exact (check_func_next_in_bounds p f (st_pc s) a_abs (ICallDirect fn') Hcf Hnth Hcert)).
      destruct (nth_error (sf_code f) (S (st_pc s))) as [ins_n |] eqn:Hnth_n;
        [| exfalso; apply nth_error_None in Hnth_n; lia].
      destruct (lp_func_code _ _ _ _ _ _ _ _ _ Hlp f (S (st_pc s)) ins_n Hfin Hnth_n)
        as [addr_n [_ [_ [Hca_n [_ [_ [_ [_ [Hret_n _]]]]]]]]].
      pose proof (Hnext0 Hspc_lt) as Hnx. rewrite Hnx in Hca_n; inversion Hca_n as [Hne]; rewrite <- Hne in Hret_n; clear Hne Hca_n.
      rewrite Hfnm in Hret_n.
      right. eexists. split; [rewrite Hsfi_unfold, ?Hff', ?Em; reflexivity |].
      rewrite Hret_n.
      eapply SimRun; simpl; try eassumption; try reflexivity.
      intros k Hk. rewrite <- Hret_n. cbn [st_mem] in Hmem_iso. rewrite Hmem_iso by exact Hk. rewrite <- Hmem. apply Hout. exact Hk.
Qed.

(** ## Multi-Step Byte-Level Soundness Theorem

    Composing [byte_step_simulates_sfi_step] with [AnfSfiSound.sfi_exec_sound]
    and [AnfSfiSound.anf_sfi_sound] yields direct byte-level safety, host
    memory isolation, return-address integrity, and runtime-call
    preconditions for any multi-step fetch-decode-execute run. *)

Lemma byte_exec_sim :
  forall cfg p code_at plt_at sl rl trap_addr host_ret m0 n bs0 bs' s0,
    cfg_wf cfg p ->
    sfi_valid p = true ->
    loaded_prog_ok cfg p code_at plt_at sl rl trap_addr host_ret m0 ->
    state_inv cfg p s0 ->
    sim_state cfg p code_at trap_addr m0 bs0 s0 ->
    byte_exec cfg plt_at host_ret n bs0 bs' ->
    exists m s',
      sfi_exec cfg p m s0 s' /\
      state_inv cfg p s' /\
      sim_state cfg p code_at trap_addr m0 bs' s' /\
      (forall a, ~ in_sandbox cfg a -> bytes (bs_mach bs') a = bytes m0 a).
Proof.
  intros cfg p code_at plt_at sl rl trap_addr host_ret m0 n bs0 bs' s0 Hwf Hval Hlp Hinv0 Hsim0 Hexec.
  revert s0 Hinv0 Hsim0.
  induction Hexec; intros s0 Hinv0 Hsim0.
  - exists 0%nat, s0; repeat split; [constructor | exact Hinv0 | exact Hsim0 | inversion Hsim0; assumption].
  - pose proof (byte_step_simulates_sfi_step _ _ _ _ _ _ _ _ _ _ _ Hwf Hval Hlp Hinv0 Hsim0) as Hstep.
    rewrite H in Hstep.
    destruct Hstep as [[Hsim1 _] | [s1 [Hs1 Hsim1]]].
    + exact (IHHexec s0 Hinv0 Hsim1).
    + pose proof (sfi_step_sound cfg p s0 Hwf Hval Hinv0) as Hsnd.
      rewrite Hs1 in Hsnd. destruct Hsnd as [Hinv1 _].
      destruct (IHHexec s1 Hinv1 Hsim1) as [m [s' [Hex [Hinv' [Hsim' Hout']]]]].
      exists (S m), s'; repeat split; [eapply ExecStep; eauto | exact Hinv' | exact Hsim' | exact Hout'].
  - pose proof (byte_step_simulates_sfi_step _ _ _ _ _ _ _ _ _ _ _ Hwf Hval Hlp Hinv0 Hsim0) as Hstep.
    rewrite H in Hstep.
    destruct Hstep as [nfn [npc [Hsrt [Hca_n [Hrm [Hfm [Hbm [Hmm [Hmm0 [Houtm _]]]]]]]]]].
    set (s1 := mkst nfn npc (regs m1) (flags_of_amd64 (flags m1)) (bytes m1) (mapped m1)).
    assert (Hrt_s : rt_step_ok cfg sym col s0 s1 nfn npc).
    { destruct H0. constructor; simpl; try assumption; try reflexivity;
      try (rewrite <- Hrm; assumption); try (rewrite <- Hmm; assumption).
      intros a Ha1 Ha2; rewrite <- Hbm; apply brt_mem_isolated0; assumption. }
    pose proof (sfi_step_sound cfg p s0 Hwf Hval Hinv0) as Hsnd.
    rewrite Hsrt in Hsnd. destruct Hsnd as [_ [_ Hrt_ok]].
    destruct (Hrt_ok s1 Hrt_s) as [Hinv1 _].
    assert (Hsim1 : sim_state cfg p code_at trap_addr m0 (mkbst next_rip m1) s1).
    { destruct H0. eapply SimRun; simpl; try reflexivity; try exact Hca_n.
      - rewrite brt_mapped_eq0; exact Hmm0.
      - intros a Ha.
        rewrite brt_mem_isolated0; [apply Houtm; exact Ha | |];
        intro Hin; apply Ha; unfold in_sandbox; auto. }
    destruct (IHHexec s1 Hinv1 Hsim1) as [m [s' [Hex [Hinv' [Hsim' Hout']]]]].
    exists (S m), s'; repeat split; [eapply ExecRt; eauto | exact Hinv' | exact Hsim' | exact Hout'].
Qed.

Theorem byte_exec_sound :
  forall cfg p code_at plt_at sl rl trap_addr host_ret m0 fn entry_rip n bs',
    cfg_wf cfg p ->
    sfi_valid p = true ->
    loaded_prog_ok cfg p code_at plt_at sl rl trap_addr host_ret m0 ->
    code_at fn 0%nat = Some entry_rip ->
    entry_state cfg p fn (mkst fn 0%nat (regs m0) (flags_of_amd64 (flags m0)) (bytes m0) (mapped m0)) ->
    byte_exec cfg plt_at host_ret n (mkbst entry_rip m0) bs' ->
    byte_step plt_at host_ret bs' <> ByteFault /\
    (forall a, ~ in_sandbox cfg a -> bytes (bs_mach bs') a = bytes m0 a) /\
    (exists bsp, read_at S64 (bytes (bs_mach bs')) bsp = host_ret) /\
    (forall sym col next_rip m_call,
        byte_step plt_at host_ret bs' = ByteRtCall sym col next_rip m_call ->
        regs m_call RDI = cfg_arena_base cfg /\
        cfg_roots_base cfg <= regs m_call RSI /\
        (if col then regs m_call RSI + 4 else regs m_call RSI) <= cfg_roots_limit cfg /\
        regs m_call RSI mod 4 = 0 /\
        cfg_stack_limit cfg < regs m_call RSP /\
        0 <= regs m_call R12 < 2 ^ 32 /\
        0 <= regs m_call R13 < 2 ^ 32).
Proof.
  intros cfg p code_at plt_at sl rl trap_addr host_ret m0 fn entry_rip n bs'
         Hwf Hval Hlp Hca0 Hen Hexec.
  set (s0 := mkst fn 0%nat (regs m0) (flags_of_amd64 (flags m0)) (bytes m0) (mapped m0)).
  pose proof (entry_state_inv cfg p fn s0 Hwf Hval Hen) as Hinv0.
  assert (Hsim0 : sim_state cfg p code_at trap_addr m0 (mkbst entry_rip m0) s0).
  { eapply SimRun; simpl; try reflexivity; exact Hca0. }
  destruct (byte_exec_sim _ _ _ _ _ _ _ _ _ _ _ _ _ Hwf Hval Hlp Hinv0 Hsim0 Hexec)
    as [m [s' [Hsex [Hinv' [Hsim' Hout']]]]].
  pose proof (anf_sfi_sound cfg p fn s0 s' m Hwf Hval Hen Hsex) as [_ [_ [_ [bsp Hret]]]].
  pose proof (byte_step_simulates_sfi_step _ _ _ _ _ _ _ _ _ _ _ Hwf Hval Hlp Hinv' Hsim') as Hstep.
  split; [| split; [| split]].
  - intro Hflt. rewrite Hflt in Hstep. exact Hstep.
  - exact Hout'.
  - exists bsp.
    assert (Hbm : bytes (bs_mach bs') = st_mem s') by (inversion Hsim'; assumption).
    rewrite Hbm, Hret. exact (lp_host_ret _ _ _ _ _ _ _ _ _ Hlp).
  - intros sym col next_rip m_call Hrt.
    rewrite Hrt in Hstep.
    destruct Hstep as [_ [_ [_ [_ [Hrm [_ [_ [_ [_ [_ Hpre]]]]]]]]]].
    rewrite Hrm. exact Hpre.
Qed.
