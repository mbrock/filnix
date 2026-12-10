(** Connecting raw ELF64 verification directly to concrete x86-64 machine
    execution closes the end-to-end soundness loop for proof-certified
    software fault isolation. This module proves that whenever
    [AnfSfiElfVerify.verify_sfi_elf] accepts a raw ELF64 shared object,
    the decoded functions, dispatch tables, and runtime-helper stubs form
    a well-formed [AnfSfi.sandbox_cfg] and satisfy every machine-level
    invariant required by [AnfSfiByteExec.loaded_prog_ok].

    Composing that witness with [AnfSfiByteExec.byte_exec_sound] yields
    [verify_sfi_elf_sound] and [verify_sfi_elf_top_sound]. For any load
    bias and any valid sandbox allocation outside the mapped ELF image,
    every multi-step concrete fetch-decode-execute run of the loaded
    shared object never faults, leaves every host byte outside the arena,
    shadow roots, and SFI stack untouched, preserves the host return
    address on the stack, and enforces every runtime-helper precondition
    at every `.plt` call site. *)

From Stdlib Require Import String ZArith List Bool Lia Sorted Permutation.
From Nanofil Require Import Maps.
From Backend Require Import Text Encode Amd64Word Amd64Memory Amd64Machine.
From Anf Require Import AnfSfi AnfSfiValid AnfSfiSound AnfSfiDecode AnfSfiDisasm
                        AnfSfiEncodeSound AnfSfiElfVerify AnfSfiByteExec.
Import ListNotations.
Local Open Scope Z_scope.

(** ## Map, List, and Byte-Slice Helpers

    The verifier stores string tables in hashed [Backend.Encode.smap] maps
    and address tables in [Nanofil.Maps.ZMap] balanced trees. The helper
    lemmas below recover standard lookup, uniqueness, and slice-equality
    facts from those data structures without exposing their internal
    representations in later proofs. *)

Lemma assoc_drop_neq : forall (A : Type) s k (l : list (string * A)),
    k <> s ->
    assoc k (assoc_drop s l) = assoc k l.
Proof.
  intros A s k l Hne. induction l as [| [k' v'] r IH]; simpl; [reflexivity |].
  destruct (String.eqb k' s) eqn:Es.
  - apply String.eqb_eq in Es. subst k'.
    destruct (String.eqb s k) eqn:Esk; [apply String.eqb_eq in Esk; congruence | reflexivity].
  - simpl. destruct (String.eqb k' k); [reflexivity | exact IH].
Qed.

Lemma sm_find_add : forall (A : Type) k s (v : A) m,
    sm_find k (sm_add s v m) = if String.eqb s k then Some v else sm_find k m.
Proof.
  intros A k s v m. unfold sm_find, sm_add.
  destruct (Z.eq_dec (string_hash s 0) (string_hash k 0)) as [Eh | Eh].
  - rewrite ZF.add_eq_o by exact Eh. simpl.
    destruct (String.eqb s k) eqn:Ek; [reflexivity |].
    apply String.eqb_neq in Ek.
    rewrite assoc_drop_neq by auto.
    rewrite <- Eh. destruct (ZMap.find (string_hash s 0) m); reflexivity.
  - rewrite ZF.add_neq_o by exact Eh.
    destruct (String.eqb s k) eqn:Ek; [| reflexivity].
    apply String.eqb_eq in Ek. subst. contradiction.
Qed.

Lemma no_dup_strings_go_ok : forall xs seen,
    (fix go (l : list string) (m : smap bool) : bool :=
       match l with
       | [] => true
       | x :: r =>
           match sm_find x m with
           | Some true => false
           | _ => go r (sm_add x true m)
           end
       end) xs seen = true ->
    NoDup xs /\ (forall x, In x xs -> sm_find x seen <> Some true).
Proof.
  induction xs as [| x r IH]; intros seen H.
  - split; [constructor | intros ? []].
  - simpl in H. destruct (sm_find x seen) as [[] |] eqn:Ef; [discriminate | |];
    destruct (IH (sm_add x true seen) H) as [Hnd Hnot];
    split;
    [ constructor;
      [ intro Hin; apply (Hnot x Hin); rewrite sm_find_add, String.eqb_refl; reflexivity
      | exact Hnd ]
    | intros y [<- | Hin]; [rewrite Ef; discriminate |];
      specialize (Hnot y Hin); rewrite sm_find_add in Hnot;
      destruct (String.eqb x y) eqn:Exy; [apply String.eqb_eq in Exy; subst; rewrite Ef; discriminate | exact Hnot]
    | constructor;
      [ intro Hin; apply (Hnot x Hin); rewrite sm_find_add, String.eqb_refl; reflexivity
      | exact Hnd ]
    | intros y [<- | Hin]; [rewrite Ef; discriminate |];
      specialize (Hnot y Hin); rewrite sm_find_add in Hnot;
      destruct (String.eqb x y) eqn:Exy; [apply String.eqb_eq in Exy; subst; rewrite Ef; discriminate | exact Hnot] ].
Qed.

Lemma no_dup_strings_ok : forall xs,
    no_dup_strings xs = true -> NoDup xs.
Proof.
  intros xs H. exact (proj1 (no_dup_strings_go_ok xs sm_empty H)).
Qed.

Lemma zmap_find_in_elements : forall (A : Type) k (v : A) m,
    ZMap.find k m = Some v -> In (k, v) (ZMap.elements m).
Proof.
  intros A k v m H.
  apply ZMap.find_2 in H.
  apply ZMap.elements_1 in H.
  apply SetoidList.InA_alt in H.
  destruct H as [[k' v'] [[Hk Hv] Hin]]. simpl in Hk, Hv. subst. exact Hin.
Qed.

Lemma zmap_elements_in_find : forall (A : Type) k (v : A) m,
    In (k, v) (ZMap.elements m) -> ZMap.find k m = Some v.
Proof.
  intros A k v m Hin.
  apply ZMap.find_1. apply ZMap.elements_2.
  apply SetoidList.InA_alt. exists (k, v). split; [split; reflexivity | exact Hin].
Qed.

Lemma zmap_elements_keys_sorted : forall (A : Type) (m : ZMap.t A),
    StronglySorted Z.lt (map fst (ZMap.elements m)).
Proof.
  intros A m.
  pose proof (ZMap.elements_3 m) as Hs.
  assert (Hconv : forall l, Sorted (ZMap.lt_key (elt:=A)) l ->
                            StronglySorted Z.lt (map fst l)).
  { intros l Hsa. induction Hsa as [| [k v] l Hsa' IH Hhd].
    - constructor.
    - simpl. constructor; [exact IH |].
      induction Hsa' as [| [k2 v2] l2 Hsa2 IH2 Hhd2]; [constructor |].
      inversion Hhd; subst. change (k < k2) in H0.
      constructor; [exact H0 |].
      apply Forall_forall. intros x Hx.
      inversion IH; subst.
      rewrite Forall_forall in H3. specialize (H3 x Hx). lia. }
  exact (Hconv _ Hs).
Qed.

Lemma plt_keys_in_range_ok : forall plt_lo plt_sz plt_map k sym,
    plt_keys_in_range plt_lo plt_sz plt_map = true ->
    ZMap.find k plt_map = Some sym ->
    plt_lo <= k < plt_lo + plt_sz.
Proof.
  intros plt_lo plt_sz plt_map k sym Hrng Hf.
  unfold plt_keys_in_range in Hrng.
  rewrite forallb_forall in Hrng.
  pose proof (zmap_find_in_elements _ k sym plt_map Hf) as Hin.
  specialize (Hrng (k, sym) Hin). simpl in Hrng.
  apply andb_prop in Hrng as [Hlo Hhi].
  apply Z.leb_le in Hlo. apply Z.ltb_lt in Hhi. lia.
Qed.

Lemma fetch_bytes_snoc : forall mem pos k,
    fetch_bytes mem pos (S k) = fetch_bytes mem pos k ++ [Z.land (mem (pos + Z.of_nat k)) 255].
Proof.
  intros mem pos k. revert pos.
  induction k as [| k' IH]; intros pos.
  - simpl. rewrite Z.add_0_r. reflexivity.
  - change (fetch_bytes mem pos (S (S k')))
      with (Z.land (mem pos) 255 :: fetch_bytes mem (pos + 1) (S k')).
    change (fetch_bytes mem pos (S k'))
      with (Z.land (mem pos) 255 :: fetch_bytes mem (pos + 1) k').
    rewrite IH. simpl.
    replace (pos + 1 + Z.of_nat k') with (pos + Z.of_nat (S k')) by lia.
    reflexivity.
Qed.

Lemma read_slice_fast_go_eq : forall img_b k pos acc,
    (fix go (n : nat) (p : Z) (a : list Z) : list Z :=
       match n with
       | O => a
       | S n' => go n' (p - 1) (Z.land (img_b p) byte_mask :: a)
       end) k (pos + Z.of_nat k - 1) acc = fetch_bytes img_b pos k ++ acc.
Proof.
  intros img_b k. induction k as [| k' IH]; intros pos acc; [reflexivity |].
  cbn -[fetch_bytes].
  replace (pos + Z.pos (Pos.of_succ_nat k') - 1 - 1) with (pos + Z.of_nat k' - 1) by lia.
  rewrite IH, fetch_bytes_snoc, <- app_assoc. simpl.
  unfold byte_mask.
  replace (pos + Z.pos (Pos.of_succ_nat k') - 1) with (pos + Z.of_nat k') by lia.
  reflexivity.
Qed.

Lemma read_slice_fast_eq_fetch : forall img_b pos hi,
    read_slice_fast img_b pos hi = fetch_bytes img_b pos (Z.to_nat (Z.min 12 (hi - pos))).
Proof.
  intros img_b pos hi. unfold read_slice_fast.
  rewrite read_slice_fast_go_eq, app_nil_r. reflexivity.
Qed.

Lemma match_bytes_at_trap : forall img_len img_b pos,
    match_bytes_at img_len img_b pos [15; 11] = true ->
    0 <= pos /\ pos + 2 <= img_len /\
    Z.land (img_b pos) 255 = 15 /\ Z.land (img_b (pos + 1)) 255 = 11.
Proof.
  intros img_len img_b pos H. unfold match_bytes_at in H.
  destruct (((0 <=? pos) && (pos <? img_len) && (rd8 img_len img_b pos =? 15))) eqn:E0; [| discriminate].
  destruct (((0 <=? pos + 1) && (pos + 1 <? img_len) && (rd8 img_len img_b (pos + 1) =? 11))) eqn:E1; [| discriminate].
  apply andb_prop in E0 as [E0r E0v]. apply andb_prop in E0r as [Hp0 Hpl0].
  apply andb_prop in E1 as [E1r E1v]. apply andb_prop in E1r as [Hp1 Hpl1].
  apply Z.leb_le in Hp0. apply Z.ltb_lt in Hpl0.
  apply Z.leb_le in Hp1. apply Z.ltb_lt in Hpl1.
  apply Z.eqb_eq in E0v. apply Z.eqb_eq in E1v.
  unfold rd8 in E0v, E1v.
  replace ((0 <=? pos) && (pos <? img_len)) with true in E0v by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
  replace ((0 <=? pos + 1) && (pos + 1 <? img_len)) with true in E1v by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
  repeat split; try lia; assumption.
Qed.

Lemma read_u32_list_len : forall l v r,
    read_u32_list l = Some (v, r) ->
    length l = (4 + length r)%nat.
Proof.
  intros l v r H. unfold read_u32_list in H.
  destruct l as [| b0 [| b1 [| b2 [| b3 t]]]]; try discriminate.
  destruct (byte_ok b0 && byte_ok b1 && byte_ok b2 && byte_ok b3); [inversion H; subst; reflexivity | discriminate].
Qed.

Lemma read_disp_len : forall md l d n r,
    read_disp md l = Some (d, n, r) ->
    length l = (n + length r)%nat.
Proof.
  intros md l d n r H. unfold read_disp in H.
  repeat match goal with
  | H : match ?x with _ => _ end = Some _ |- _ => destruct x eqn:?; try discriminate
  | H : (if ?x then _ else _) = Some _ |- _ => destruct x eqn:?; try discriminate
  | H : read_u32_list _ = Some _ |- _ => apply read_u32_list_len in H
  | H : option_map _ ?x = Some _ |- _ => destruct x eqn:?; [simpl in H | discriminate]
  | H : Some _ = Some _ |- _ => inversion H; subst; clear H; simpl in *; lia
  end.
Qed.

Lemma decode_modrm_len : forall rr rx rb l rg m n r,
    decode_modrm rr rx rb l = Some (rg, m, n, r) ->
    length l = (n + length r)%nat.
Proof.
  intros rr rx rb l rg m n r H. unfold decode_modrm in H.
  repeat match goal with
  | H : match ?x with _ => _ end = Some _ |- _ => destruct x eqn:?; try discriminate
  | H : (if ?x then _ else _) = Some _ |- _ => destruct x eqn:?; try discriminate
  | H : read_u32_list _ = Some _ |- _ => apply read_u32_list_len in H
  | H : read_disp _ _ = Some _ |- _ => apply read_disp_len in H
  | H : option_map _ ?x = Some _ |- _ => destruct x eqn:?; [simpl in H | discriminate]
  | H : Some _ = Some _ |- _ => inversion H; subst; clear H; simpl in *; lia
  end.
Qed.

Lemma decode_x86_raw_len_le : forall pc bs raw ilen,
    decode_x86_raw pc bs = Some (raw, ilen) ->
    (ilen <= length bs)%nat.
Proof.
  intros pc bs raw ilen H.
  unfold decode_x86_raw in H.
  destruct bs as [| b0 rest]; [discriminate |].
  destruct (negb (byte_ok b0)); [discriminate |].
  destruct ((64 <=? b0) && (b0 <=? 79)); simpl in H;
  repeat match goal with
  | H : match ?x with _ => _ end = Some _ |- _ => destruct x eqn:?; try discriminate
  | H : (if ?x then _ else _) = Some _ |- _ => destruct x eqn:?; try discriminate
  | H : read_u32_list _ = Some _ |- _ => apply read_u32_list_len in H
  | H : decode_modrm _ _ _ _ = Some _ |- _ => apply decode_modrm_len in H
  | H : option_map _ ?x = Some _ |- _ => destruct x eqn:?; [simpl in H | discriminate]
  | H : Some _ = Some _ |- _ => inversion H; subst; clear H; simpl in *; lia
  end.
Qed.

(** ## Linear Disassembly Invariants for [scan_text_bytes]

    Every byte of `.text` outside the verified C entry stubs is either a
    canonical alignment NOP or a decoded x86-64 instruction recorded by
    [scan_text_bytes]. The predicates and lemmas below track exact decode
    slices, instruction lengths, strict address ordering, and byte-level
    contiguity whenever no alignment NOP or stub gap separates two
    consecutive instructions. *)

Definition insn_dec_ok (img_b : Z -> Z) (text_lo text_hi pos : Z)
                       (raw : raw_sfi_ins) (ilen : nat) : Prop :=
  exists lim,
    text_lo <= pos /\
    pos + Z.of_nat ilen <= lim /\
    lim <= text_hi /\
    (1 <= ilen /\ ilen <= 12)%nat /\
    decode_x86_raw pos (read_slice_fast img_b pos lim) = Some (raw, ilen).

Fixpoint acc_insns_ok (img_b : Z -> Z) (text_lo text_hi : Z)
                      (cur_pos : Z) (after_gap : bool)
                      (acc : list (Z * raw_sfi_ins * bool)) : Prop :=
  match acc with
  | [] => True
  | (p, raw, g) :: rest =>
      exists ilen,
        insn_dec_ok img_b text_lo text_hi p raw ilen /\
        p + Z.of_nat ilen <= cur_pos /\
        (after_gap = false -> cur_pos = p + Z.of_nat ilen) /\
        acc_insns_ok img_b text_lo text_hi p g rest
  end.

Lemma acc_insns_ok_mono : forall img_b text_lo text_hi cur1 cur2 g1 acc,
    cur1 <= cur2 ->
    acc_insns_ok img_b text_lo text_hi cur1 g1 acc ->
    acc_insns_ok img_b text_lo text_hi cur2 true acc.
Proof.
  intros img_b text_lo text_hi cur1 cur2 g1 [| [[p raw] g] rest] Hle H; simpl in *; [exact I |].
  destruct H as [ilen [Hdec [Hpe [_ Hrest]]]].
  exists ilen. repeat split; try assumption; [lia | discriminate].
Qed.

(** Forward chain invariant on the chronological instruction list produced
    by reversing [scan_text_bytes]'s accumulator. *)
Fixpoint insns_chain_ok (img_b : Z -> Z) (text_lo text_hi : Z)
                        (l : list (Z * raw_sfi_ins * bool)) : Prop :=
  match l with
  | [] => True
  | (p, raw, g) :: rest =>
      exists ilen,
        insn_dec_ok img_b text_lo text_hi p raw ilen /\
        match rest with
        | [] => True
        | (p2, _, g2) :: _ =>
            p + Z.of_nat ilen <= p2 /\
            (g2 = false -> p2 = p + Z.of_nat ilen)
        end /\
        insns_chain_ok img_b text_lo text_hi rest
  end.

Lemma acc_to_chain_app : forall img_b text_lo text_hi acc tail cur g,
    acc_insns_ok img_b text_lo text_hi cur g acc ->
    insns_chain_ok img_b text_lo text_hi tail ->
    match tail with
    | [] => True
    | (p2, _, g2) :: _ => cur <= p2 /\ (g2 = false -> g = false /\ cur = p2)
    end ->
    insns_chain_ok img_b text_lo text_hi (rev acc ++ tail).
Proof.
  intros img_b text_lo text_hi acc.
  induction acc as [| [[p raw] g0] rest IH]; intros tail cur g Hacc Htail Hlink; simpl.
  - exact Htail.
  - rewrite <- app_assoc. simpl.
    destruct Hacc as [ilen [Hdec [Hpe [Hgap Hrest]]]].
    apply (IH ((p, raw, g0) :: tail) p g0 Hrest).
    + simpl. exists ilen. repeat split; [exact Hdec | | exact Htail].
      destruct tail as [| [[p2 raw2] g2] tail']; [exact I |].
      destruct Hlink as [Hcp Hgf]. split; [lia |].
      intro Hg2. destruct (Hgf Hg2) as [Hgf0 Heq]. subst p2. exact (Hgap Hgf0).
    + simpl. split; [lia | intro Hg0; split; [exact Hg0 | reflexivity]].
Qed.

Lemma scan_text_bytes_go_ok : forall img_b text_lo text_hi fuel pos after_gap sts acc res,
    text_lo <= pos ->
    pos <= text_hi ->
    acc_insns_ok img_b text_lo text_hi pos after_gap acc ->
    (fix go (fuel0 : nat) (pos0 : Z) (ag : bool) (sts0 : list (Z * Z))
            (acc0 : list (Z * raw_sfi_ins * bool))
      : option (list (Z * raw_sfi_ins * bool)) :=
       if text_hi <=? pos0 then
         if (pos0 =? text_hi) && match sts0 with [] => true | _ => false end then
           Some (rev acc0)
         else None
       else
         match fuel0 with
         | O => None
         | S fuel' =>
             match sts0 with
             | (s, e) :: rsts =>
                 if pos0 =? s then
                   if (pos0 <? e) && (e <=? text_hi) then go fuel' e true rsts acc0
                   else None
                 else if s <? pos0 then None
                 else
                   let lim := s in
                   let slice := read_slice_fast img_b pos0 lim in
                   match match_nop_len slice with
                   | Some nlen =>
                       let pos' := pos0 + Z.of_nat nlen in
                       if pos' <=? lim then go fuel' pos' true sts0 acc0 else None
                   | None =>
                       match decode_x86_raw pos0 slice with
                       | Some (raw, ilen) =>
                           let pos' := pos0 + Z.of_nat ilen in
                           if (0 <? Z.of_nat ilen) && (pos' <=? lim) then
                             go fuel' pos' false sts0 ((pos0, raw, ag) :: acc0)
                           else None
                       | None => None
                       end
                   end
             | [] =>
                 let slice := read_slice_fast img_b pos0 text_hi in
                 match match_nop_len slice with
                 | Some nlen =>
                     let pos' := pos0 + Z.of_nat nlen in
                     if pos' <=? text_hi then go fuel' pos' true [] acc0 else None
                 | None =>
                     match decode_x86_raw pos0 slice with
                     | Some (raw, ilen) =>
                         let pos' := pos0 + Z.of_nat ilen in
                         if (0 <? Z.of_nat ilen) && (pos' <=? text_hi) then
                           go fuel' pos' false [] ((pos0, raw, ag) :: acc0)
                         else None
                     | None => None
                     end
                 end
             end
         end) fuel pos after_gap sts acc = Some res ->
    (forall s e, In (s, e) sts -> e <= text_hi) ->
    (forall s e, In (s, e) sts -> s <= e) ->
    insns_chain_ok img_b text_lo text_hi res.
Proof.
  intros img_b text_lo text_hi fuel.
  induction fuel as [| fuel' IH]; intros pos after_gap sts acc res Hlo Hhi Hacc Hgo Hsts_hi Hsts_ord.
  - destruct (text_hi <=? pos) eqn:Ehi; [| discriminate].
    destruct ((pos =? text_hi) && match sts with [] => true | _ => false end) eqn:Eend; [| discriminate].
    inversion Hgo; subst res.
    replace (rev acc) with (rev acc ++ []) by (rewrite app_nil_r; reflexivity).
    eapply acc_to_chain_app; [exact Hacc | exact I | exact I].
  - destruct (text_hi <=? pos) eqn:Ehi.
    + destruct ((pos =? text_hi) && match sts with [] => true | _ => false end) eqn:Eend; [| discriminate].
      inversion Hgo; subst res.
      replace (rev acc) with (rev acc ++ []) by (rewrite app_nil_r; reflexivity).
      eapply acc_to_chain_app; [exact Hacc | exact I | exact I].
    + apply Z.leb_gt in Ehi.
      destruct sts as [| [s e] rsts]; cbv zeta in Hgo.
      * destruct (match_nop_len (read_slice_fast img_b pos text_hi)) as [nlen |] eqn:Enop; cbv zeta in Hgo.
        -- destruct (pos + Z.of_nat nlen <=? text_hi) eqn:Epl; [| discriminate].
           apply Z.leb_le in Epl.
           eapply IH; [| | | exact Hgo | exact Hsts_hi | exact Hsts_ord]; try lia.
           eapply acc_insns_ok_mono; [| exact Hacc]; lia.
        -- destruct (decode_x86_raw pos (read_slice_fast img_b pos text_hi)) as [[raw ilen] |] eqn:Edec; [| discriminate]; cbv zeta in Hgo.
           destruct ((0 <? Z.of_nat ilen) && (pos + Z.of_nat ilen <=? text_hi)) eqn:Eok; [| discriminate].
           apply andb_prop in Eok as [Hpos Hle].
           apply Z.ltb_lt in Hpos. apply Z.leb_le in Hle.
           pose proof (decode_x86_raw_len_le _ _ _ _ Edec) as Hlen_le.
           rewrite read_slice_fast_eq_fetch, fetch_bytes_len in Hlen_le.
           eapply IH; [| | | exact Hgo | exact Hsts_hi | exact Hsts_ord]; try lia.
           simpl. exists ilen. split; [| split; [lia | split; [intros; reflexivity | exact Hacc]]].
           exists text_hi. repeat split; try lia; exact Edec.
      * destruct (pos =? s) eqn:Eps.
        -- destruct ((pos <? e) && (e <=? text_hi)) eqn:Epe; [| discriminate].
           apply andb_prop in Epe as [Hpe Hehi].
           apply Z.ltb_lt in Hpe. apply Z.leb_le in Hehi.
           eapply IH; [| | | exact Hgo
                      | intros s0 e0 Hin; apply (Hsts_hi s0 e0); right; exact Hin
                      | intros s0 e0 Hin; apply (Hsts_ord s0 e0); right; exact Hin]; try lia.
           eapply acc_insns_ok_mono; [| exact Hacc]; lia.
        -- destruct (s <? pos) eqn:Esp; [discriminate |]; cbv zeta in Hgo.
           assert (Hs_hi : s <= text_hi).
           { pose proof (Hsts_hi s e (or_introl eq_refl)).
             pose proof (Hsts_ord s e (or_introl eq_refl)). lia. }
           destruct (match_nop_len (read_slice_fast img_b pos s)) as [nlen |] eqn:Enop; cbv zeta in Hgo.
           ++ destruct (pos + Z.of_nat nlen <=? s) eqn:Epl; [| discriminate].
              apply Z.leb_le in Epl.
              eapply IH; [| | | exact Hgo | exact Hsts_hi | exact Hsts_ord]; try lia.
              eapply acc_insns_ok_mono; [| exact Hacc]; lia.
           ++ destruct (decode_x86_raw pos (read_slice_fast img_b pos s)) as [[raw ilen] |] eqn:Edec; [| discriminate]; cbv zeta in Hgo.
              destruct ((0 <? Z.of_nat ilen) && (pos + Z.of_nat ilen <=? s)) eqn:Eok; [| discriminate].
              apply andb_prop in Eok as [Hpos Hle].
              apply Z.ltb_lt in Hpos. apply Z.leb_le in Hle.
              pose proof (decode_x86_raw_len_le _ _ _ _ Edec) as Hlen_le.
              rewrite read_slice_fast_eq_fetch, fetch_bytes_len in Hlen_le.
              eapply IH; [| | | exact Hgo | exact Hsts_hi | exact Hsts_ord]; try lia.
              simpl. exists ilen. split; [| split; [lia | split; [intros; reflexivity | exact Hacc]]].
              exists s. repeat split; try lia; exact Edec.
Qed.

Lemma sorted_ranges_disjoint_bounds : forall lo hi sts,
    sorted_ranges_disjoint lo hi sts = true ->
    (forall s e, In (s, e) sts -> lo <= s /\ s < e /\ e <= hi).
Proof.
  intros lo hi sts. unfold sorted_ranges_disjoint.
  revert lo. induction sts as [| [s e] r IH]; intros lo H s0 e0 Hin.
  - inversion Hin.
  - simpl in H. apply andb_prop in H as [H1 Hr]. apply andb_prop in H1 as [Hlo Hse].
    apply Z.leb_le in Hlo. apply Z.ltb_lt in Hse.
    destruct Hin as [Heq | Hin'].
    + inversion Heq; subst.
      assert (He_hi : forall cur xs,
        (fix go (c : Z) (l : list (Z * Z)) : bool :=
           match l with
           | [] => c <=? hi
           | (a, b) :: xr => (c <=? a) && (a <? b) && go b xr
           end) cur xs = true -> cur <= hi).
      { intros cur xs; revert cur; induction xs as [| [a b] xr IHx]; intros cur Hx; simpl in Hx.
        - apply Z.leb_le in Hx; exact Hx.
        - apply andb_prop in Hx as [Hab Hxr]. apply andb_prop in Hab as [Hca Hab'].
          apply Z.leb_le in Hca. apply Z.ltb_lt in Hab'. specialize (IHx b Hxr). lia. }
      specialize (He_hi e0 r Hr). lia.
    + specialize (IH e Hr s0 e0 Hin'). lia.
Qed.

Lemma scan_text_bytes_ok : forall img_b text_lo text_hi stubs insns,
    text_lo <= text_hi ->
    (forall s e, In (s, e) stubs -> s <= e /\ e <= text_hi) ->
    scan_text_bytes img_b text_lo text_hi stubs = Some insns ->
    insns_chain_ok img_b text_lo text_hi insns.
Proof.
  intros img_b text_lo text_hi stubs insns Hle Hst Hscan.
  unfold scan_text_bytes in Hscan.
  eapply scan_text_bytes_go_ok; [| | | exact Hscan | |]; [lia | lia | exact I | |];
  intros s e Hin; destruct (Hst s e Hin); assumption.
Qed.

Lemma insns_chain_sorted : forall img_b text_lo text_hi insns,
    insns_chain_ok img_b text_lo text_hi insns ->
    StronglySorted Z.lt (map (fun x => fst (fst x)) insns).
Proof.
  intros img_b text_lo text_hi insns.
  induction insns as [| [[p raw] g] rest IH]; intro H; [constructor |].
  simpl in H. destruct H as [ilen [Hdec [Hnext Hrest]]].
  destruct Hdec as [lim [Hp0 [Hpl [Hli [[Hi1 _] _]]]]].
  simpl. constructor; [exact (IH Hrest) |].
  destruct rest as [| [[p2 raw2] g2] rest']; [constructor |].
  destruct Hnext as [Hle _].
  specialize (IH Hrest). inversion IH; subst.
  simpl. constructor; [lia |].
  rewrite Forall_forall in *. intros x Hx. specialize (H2 x Hx). lia.
Qed.

(** ## Function Partitioning and Contiguity Invariants

    Every instruction preceded by an alignment NOP or C stub carries
    [gap = true] and is inserted into [seeds0] by [collect_fn_seeds].
    Cross-chunk tail-jump refinement only adds seeds, so every non-initial
    instruction inside any final chunk has [gap = false] and therefore
    follows its predecessor at exact offset [pos + ilen]. *)

Lemma collect_fn_seeds_go_mono : forall roots_lim (plt_map : ZMap.t string) prev insns m a,
    ZMap.find a m = Some true ->
    ZMap.find a
      ((fix go (p0 : option raw_sfi_ins) (l : list (Z * raw_sfi_ins * bool)) (m0 : ZMap.t bool)
          : ZMap.t bool :=
          match l with
          | [] => m0
          | (addr, raw, gap) :: r =>
              let m1 := if gap then ZMap.add addr true m0 else m0 in
              let m2 :=
                match raw with
                | RIns (ISubRsp _) =>
                    if match p0 with
                       | None => true
                       | Some (RIns IRet) | Some (RIns IUd2) | Some (RIns ITailInd) | Some (RJmp _) => true
                       | _ => false
                       end then ZMap.add addr true m1 else m1
                | RIns (ILeaRoot _ RAx) =>
                    if match p0 with
                       | None => true
                       | Some (RIns IRet) | Some (RIns IUd2) | Some (RIns ITailInd) | Some (RJmp _) => true
                       | _ => false
                       end then
                      match r with
                      | (_, RCmpRip RAx rl, false) :: _ =>
                          if rl =? roots_lim then ZMap.add addr true m1 else m1
                      | _ => m1
                      end
                    else m1
                | RCall tgt =>
                    match ZMap.find tgt plt_map with
                    | Some _ => m1
                    | None => ZMap.add tgt true m1
                    end
                | RJmp tgt =>
                    match p0 with
                    | Some (RIns (IAddRsp _)) => ZMap.add tgt true m1
                    | _ => m1
                    end
                | _ => m1
                end in
              go (Some raw) r m2
          end) prev insns m) = Some true.
Proof.
  intros roots_lim plt_map prev insns. revert prev.
  induction insns as [| [[addr raw] gap] r IH]; intros prev m a Ha; simpl; [exact Ha |].
  assert (Hadd : forall k m0, ZMap.find a m0 = Some true -> ZMap.find a (ZMap.add k true m0) = Some true).
  { intros k m0 Hm0. destruct (Z.eq_dec k a) as [<- | Hne];
    [rewrite ZF.add_eq_o by reflexivity; reflexivity | rewrite ZF.add_neq_o by exact Hne; exact Hm0]. }
  apply IH.
  assert (Hm1 : ZMap.find a (if gap then ZMap.add addr true m else m) = Some true).
  { destruct gap; [apply Hadd; exact Ha | exact Ha]. }
  destruct raw as [ins0 | | | tgt | | tgt]; try exact Hm1.
  - destruct ins0; try exact Hm1.
    + destruct (match prev with None => true | Some (RIns IRet) | Some (RIns IUd2) | Some (RIns ITailInd) | Some (RJmp _) => true | _ => false end);
      [apply Hadd |]; exact Hm1.
    + destruct dst; try exact Hm1.
      destruct (match prev with None => true | Some (RIns IRet) | Some (RIns IUd2) | Some (RIns ITailInd) | Some (RJmp _) => true | _ => false end); try exact Hm1.
      destruct r as [| [[? r2] g2] r']; try exact Hm1.
      destruct r2; try exact Hm1. destruct r; try exact Hm1. destruct g2; try exact Hm1.
      destruct (_ =? roots_lim); [apply Hadd |]; exact Hm1.
  - destruct prev as [[ins0 | | | | |] |]; try exact Hm1.
    destruct ins0; try exact Hm1. apply Hadd; exact Hm1.
  - destruct (ZMap.find tgt plt_map); [exact Hm1 | apply Hadd; exact Hm1].
Qed.

Lemma collect_fn_seeds_gaps : forall run_addr roots_lim relro_map plt_map insns pos raw,
    In (pos, raw, true) insns ->
    ZMap.find pos (collect_fn_seeds run_addr roots_lim relro_map plt_map insns) = Some true.
Proof.
  intros run_addr roots_lim relro_map plt_map insns pos raw Hin.
  unfold collect_fn_seeds.
  generalize (fold_left (fun m p => ZMap.add (snd p) true m) (ZMap.elements relro_map)
                        (ZMap.add run_addr true (ZMap.empty bool))) as m0.
  generalize (@None raw_sfi_ins) as prev.
  induction insns as [| [[addr r0] gap] rest IH]; intros prev m0; [inversion Hin |].
  destruct Hin as [Heq | Hin'].
  - inversion Heq; subst addr r0 gap. simpl.
    apply collect_fn_seeds_go_mono.
    assert (Hadd : forall k m, ZMap.find pos m = Some true -> ZMap.find pos (ZMap.add k true m) = Some true).
    { intros k m Hm. destruct (Z.eq_dec k pos) as [<- | Hne];
      [rewrite ZF.add_eq_o by reflexivity; reflexivity | rewrite ZF.add_neq_o by exact Hne; exact Hm]. }
    assert (Hm1 : ZMap.find pos (ZMap.add pos true m0) = Some true) by (rewrite ZF.add_eq_o by reflexivity; reflexivity).
    destruct raw as [ins0 | | | tgt | | tgt]; try exact Hm1.
    + destruct ins0; try exact Hm1.
      * destruct (match prev with None => true | Some (RIns IRet) | Some (RIns IUd2) | Some (RIns ITailInd) | Some (RJmp _) => true | _ => false end);
        [apply Hadd |]; exact Hm1.
      * destruct dst; try exact Hm1.
        destruct (match prev with None => true | Some (RIns IRet) | Some (RIns IUd2) | Some (RIns ITailInd) | Some (RJmp _) => true | _ => false end); try exact Hm1.
        destruct rest as [| [[? r2] g2] r']; try exact Hm1.
        destruct r2; try exact Hm1. destruct r; try exact Hm1. destruct g2; try exact Hm1.
        destruct (_ =? roots_lim); [apply Hadd |]; exact Hm1.
    + destruct prev as [[ins0 | | | | |] |]; try exact Hm1.
      destruct ins0; try exact Hm1. apply Hadd; exact Hm1.
    + destruct (ZMap.find tgt plt_map); [exact Hm1 | apply Hadd; exact Hm1].
  - simpl. apply IH. exact Hin'.
Qed.

Lemma refine_seeds_cross_jmp_mono : forall trap_addr sd chs a,
    ZMap.find a sd = Some true ->
    ZMap.find a (fst (refine_seeds_cross_jmp trap_addr sd chs)) = Some true.
Proof.
  intros trap_addr sd chs a Ha.
  unfold refine_seeds_cross_jmp.
  assert (Hbody : forall fstart fend (body : list (Z * raw_sfi_ins)) m ch,
    ZMap.find a m = Some true ->
    ZMap.find a (fst (fold_left
      (fun a2 p =>
         let '(m2, ch2) := a2 in
         match snd p with
         | RJmp tgt =>
             if (tgt =? trap_addr) || ((fstart <=? tgt) && (tgt <=? fend)) then a2
             else
               match ZMap.find tgt m2 with
               | Some true => a2
               | _ => (ZMap.add tgt true m2, true)
               end
         | _ => a2
         end) body (m, ch))) = Some true).
  { intros fstart fend body. induction body as [| [p0 r0] br IHb]; intros m ch Hm; simpl; [exact Hm |].
    destruct r0; try (apply IHb; exact Hm).
    destruct ((tgt =? trap_addr) || ((fstart <=? tgt) && (tgt <=? fend))); [apply IHb; exact Hm |].
    destruct (ZMap.find tgt m) as [[] |]; [apply IHb; exact Hm | |];
    apply IHb; destruct (Z.eq_dec tgt a) as [<- | Hne];
    try (rewrite ZF.add_eq_o by reflexivity; reflexivity);
    rewrite ZF.add_neq_o by exact Hne; exact Hm. }
  assert (Hchs : forall (cs : list (Z * Z * list (Z * raw_sfi_ins))) m ch,
    ZMap.find a m = Some true ->
    ZMap.find a (fst (fold_left
      (fun acc ch0 =>
         let '(m0, changed) := acc in
         let '(fstart, fend, body) := ch0 in
         fold_left
           (fun a2 p =>
              let '(m2, ch2) := a2 in
              match snd p with
              | RJmp tgt =>
                  if (tgt =? trap_addr) || ((fstart <=? tgt) && (tgt <=? fend)) then a2
                  else
                    match ZMap.find tgt m2 with
                    | Some true => a2
                    | _ => (ZMap.add tgt true m2, true)
                    end
              | _ => a2
              end) body (m0, changed)) cs (m, ch))) = Some true).
  { induction cs as [| [[fs fe] body] cr IHc]; intros m ch Hm; simpl; [exact Hm |].
    destruct (fold_left _ body (m, ch)) as [m' ch'] eqn:Eb.
    apply IHc.
    replace m' with (fst (m', ch')) by reflexivity.
    rewrite <- Eb. apply Hbody. exact Hm. }
  exact (Hchs chs sd false Ha).
Qed.

Lemma drop_lt_spec : forall a ss is_start ss',
    StronglySorted Z.lt ss ->
    (fix drop_lt (a0 : Z) (s0 : list Z) : bool * list Z :=
       match s0 with
       | [] => (false, [])
       | s :: r =>
           if s <? a0 then drop_lt a0 r
           else if s =? a0 then (true, r)
           else (false, s0)
       end) a ss = (is_start, ss') ->
    StronglySorted Z.lt ss' /\
    (is_start = true <-> In a ss) /\
    (forall x, a < x -> In x ss -> In x ss').
Proof.
  intros a ss. induction ss as [| s r IH]; intros is_start ss' Hss H.
  - simpl in H. inversion H; subst. repeat split; [constructor | discriminate | intros [] | intros ? ? []].
  - inversion Hss; subst. simpl in H.
    destruct (s <? a) eqn:Elt.
    + apply Z.ltb_lt in Elt.
      destruct (IH is_start ss' H2 H) as [Hs' [Hin Hgt]].
      repeat split; [exact Hs' | | |].
      * intro Ht. right. apply Hin. exact Ht.
      * intros [<- | Hr]; [lia | apply Hin; exact Hr].
      * intros x Hx [<- | Hr]; [lia | apply Hgt; assumption].
    + apply Z.ltb_ge in Elt.
      destruct (s =? a) eqn:Eeq.
      * apply Z.eqb_eq in Eeq. subst s. inversion H; subst.
        split; [exact H2 | split; [split; [intro; left; reflexivity | intro; reflexivity] |]].
        intros x Hx [<- | Hr]; [lia | exact Hr].
      * apply Z.eqb_neq in Eeq. inversion H; subst.
        split; [exact Hss | split; [split; [discriminate |] | intros x Hx Hin; exact Hin]].
        intros [<- | Hr]; [lia |].
        rewrite Forall_forall in H3. specialize (H3 a Hr). lia.
Qed.

Definition chunk_body_ok (img_b : Z -> Z) (text_lo text_hi : Z)
                         (faddr : Z) (body : list (Z * raw_sfi_ins)) : Prop :=
  (exists raw0 rest, body = (faddr, raw0) :: rest) /\
  forall pc pos raw,
    nth_error body pc = Some (pos, raw) ->
    exists ilen,
      insn_dec_ok img_b text_lo text_hi pos raw ilen /\
      (forall pos' raw', nth_error body (S pc) = Some (pos', raw') -> pos' = pos + Z.of_nat ilen).

Lemma chunk_body_snoc_ok : forall img_b text_lo text_hi faddr body pos raw ilen,
    chunk_body_ok img_b text_lo text_hi faddr body ->
    insn_dec_ok img_b text_lo text_hi pos raw ilen ->
    (forall pos0 raw0, nth_error body (length body - 1)%nat = Some (pos0, raw0) ->
       exists ilen0, insn_dec_ok img_b text_lo text_hi pos0 raw0 ilen0 /\ pos = pos0 + Z.of_nat ilen0) ->
    chunk_body_ok img_b text_lo text_hi faddr (body ++ [(pos, raw)]).
Proof.
  intros img_b text_lo text_hi faddr body pos raw ilen [Hhd Hbody] Hdec Hlast.
  split.
  - destruct Hhd as [raw0 [rest ->]]. exists raw0, (rest ++ [(pos, raw)]). reflexivity.
  - intros pc p r Hnth.
    destruct (Nat.lt_ge_cases pc (length body)) as [Hlt | Hge].
    + rewrite nth_error_app1 in Hnth by exact Hlt.
      destruct (Hbody pc p r Hnth) as [il [Hd Hnx]].
      exists il. split; [exact Hd |].
      intros p' r' Hnth'.
      destruct (Nat.lt_ge_cases (S pc) (length body)) as [Hlt' | Hge'].
      * rewrite nth_error_app1 in Hnth' by exact Hlt'. exact (Hnx p' r' Hnth').
      * assert (Hpc_last : pc = (length body - 1)%nat) by lia.
        subst pc.
        rewrite nth_error_app2 in Hnth' by lia.
        replace (S (length body - 1) - length body)%nat with 0%nat in Hnth' by lia.
        simpl in Hnth'. inversion Hnth'; subst p' r'.
        destruct (Hlast p r Hnth) as [il0 [Hd0 Heq]].
        (* il and il0 come from decoding the same instruction at p *)
        destruct Hd as [lim1 [Hp1 [Hpl1 [Hli1 [_ Hdec1]]]]].
        destruct Hd0 as [lim2 [Hp2 [Hpl2 [Hli2 [_ Hdec2]]]]].
        assert (Hsame_il : il = il0).
        { pose proof (decode_x86_raw_prefix_ext p (read_slice_fast img_b p lim1) r il
            (fetch_bytes img_b (p + Z.of_nat (Z.to_nat (Z.min 12 (lim1 - p)))) (12 - Z.to_nat (Z.min 12 (lim1 - p)))%nat)
            Hdec1) as H1.
          pose proof (decode_x86_raw_prefix_ext p (read_slice_fast img_b p lim2) r il0
            (fetch_bytes img_b (p + Z.of_nat (Z.to_nat (Z.min 12 (lim2 - p)))) (12 - Z.to_nat (Z.min 12 (lim2 - p)))%nat)
            Hdec2) as H2.
          rewrite read_slice_fast_eq_fetch, <- fetch_bytes_split in H1 by lia.
          rewrite read_slice_fast_eq_fetch, <- fetch_bytes_split in H2 by lia.
          replace (Z.to_nat (Z.min 12 (lim1 - p)) + (12 - Z.to_nat (Z.min 12 (lim1 - p))))%nat with 12%nat in H1 by lia.
          replace (Z.to_nat (Z.min 12 (lim2 - p)) + (12 - Z.to_nat (Z.min 12 (lim2 - p))))%nat with 12%nat in H2 by lia.
          rewrite H1 in H2. inversion H2. reflexivity. }
        subst il0. exact Heq.
    + rewrite nth_error_app2 in Hnth by exact Hge.
      destruct (pc - length body)%nat as [| k] eqn:Ek; simpl in Hnth; [| destruct k; discriminate].
      inversion Hnth; subst p r.
      exists ilen. split; [exact Hdec |].
      intros p' r' Hnth'. rewrite nth_error_app2 in Hnth' by lia.
      replace (S pc - length body)%nat with 1%nat in Hnth' by lia. discriminate.
Qed.

Lemma split_into_chunks_ok : forall img_b text_lo text_hi sd insns chunks,
    insns_chain_ok img_b text_lo text_hi insns ->
    (forall pos raw, In (pos, raw, true) insns -> ZMap.find pos sd = Some true) ->
    split_into_chunks sd insns = Some chunks ->
    (forall faddr fend body, In (faddr, fend, body) chunks -> chunk_body_ok img_b text_lo text_hi faddr body) /\
    concat (map (fun ch => map fst (snd ch)) chunks) = map (fun x => fst (fst x)) insns.
Proof.
  intros img_b text_lo text_hi sd insns chunks Hchain Hgaps Hspl.
  unfold split_into_chunks in Hspl.
  set (seed_addrs := map fst (ZMap.elements sd)) in *.
  assert (Hseed_sorted : StronglySorted Z.lt seed_addrs) by (exact (zmap_elements_keys_sorted _ sd)).
  assert (Hseed_in : forall pos, ZMap.find pos sd = Some true -> In pos seed_addrs).
  { intros pos Hf. unfold seed_addrs.
    apply in_map_iff. exists (pos, true). split; [reflexivity | apply zmap_find_in_elements; exact Hf]. }
  (* Generalize the inner loop of split_into_chunks *)
  assert (Hgo :
    forall l cur ss acc res,
      insns_chain_ok img_b text_lo text_hi l ->
      (forall pos raw, In (pos, raw, true) l -> In pos seed_addrs) ->
      StronglySorted Z.lt ss ->
      (match l with
       | [] => True
       | (a0, _, _) :: _ => forall x, a0 <= x -> In x seed_addrs -> In x ss
       end) ->
      (forall faddr fend body, In (faddr, fend, body) acc -> chunk_body_ok img_b text_lo text_hi faddr body) ->
      (match cur with
       | None => True
       | Some (a, hi, rs) =>
           chunk_body_ok img_b text_lo text_hi a (rev rs) /\
           match rs with
           | [] => False
           | (last_p, last_r) :: _ =>
               exists ilen, insn_dec_ok img_b text_lo text_hi last_p last_r ilen /\
               match l with
               | [] => True
               | (p2, _, g2) :: _ => last_p + Z.of_nat ilen <= p2 /\ (g2 = false -> p2 = last_p + Z.of_nat ilen)
               end
           end
       end) ->
      (fix go (c0 : option (Z * Z * list (Z * raw_sfi_ins)))
              (ss0 : list Z)
              (l0 : list (Z * raw_sfi_ins * bool))
              (acc0 : list (Z * Z * list (Z * raw_sfi_ins)))
        : option (list (Z * Z * list (Z * raw_sfi_ins))) :=
         match l0 with
         | [] =>
             match c0 with
             | None => Some (rev acc0)
             | Some (a, hi, rs) => Some (rev ((a, hi, rev rs) :: acc0))
             end
         | (addr, raw, _) :: r =>
             let '(is_start, ss') :=
               (fix drop_lt (a : Z) (s0 : list Z) : bool * list Z :=
                  match s0 with
                  | [] => (false, [])
                  | s :: r0 =>
                      if s <? a then drop_lt a r0
                      else if s =? a then (true, r0)
                      else (false, s0)
                  end) addr ss0 in
             if is_start then
               let acc' :=
                 match c0 with
                 | None => acc0
                 | Some (a, hi, rs) => (a, hi, rev rs) :: acc0
                 end in
               go (Some (addr, addr, [(addr, raw)])) ss' r acc'
             else
               match c0 with
               | None => None
               | Some (a, _, rs) => go (Some (a, addr, (addr, raw) :: rs)) ss' r acc0
               end
         end) cur ss l acc = Some res ->
      (forall faddr fend body, In (faddr, fend, body) res -> chunk_body_ok img_b text_lo text_hi faddr body) /\
      concat (map (fun ch => map fst (snd ch)) res) =
        concat (map (fun ch => map fst (snd ch)) (rev acc)) ++
        (match cur with None => [] | Some (_, _, rs) => map fst (rev rs) end) ++
        map (fun x => fst (fst x)) l).
  { induction l as [| [[addr raw] gap] r IHl]; intros cur ss acc res Hch Hgp Hss Hss_cov Hacc Hcur Hrun.
    - simpl in Hrun. destruct cur as [[[a hi] rs] |]; inversion Hrun; subst res.
      + split.
        * intros faddr fend body Hin. apply in_app_or in Hin.
          destruct Hin as [Hin' | [Heq | []]].
          -- rewrite <- in_rev in Hin'. exact (Hacc _ _ _ Hin').
          -- inversion Heq; subst. exact (proj1 Hcur).
        * rewrite map_app, concat_app. simpl. rewrite !app_nil_r. reflexivity.
      + split.
        * intros faddr fend body Hin. rewrite <- in_rev in Hin. exact (Hacc _ _ _ Hin).
        * simpl. rewrite !app_nil_r. reflexivity.
    - simpl in Hrun.
      simpl in Hch. destruct Hch as [ilen [Hdec [Hnx Hrch]]].
      destruct Hdec as [lim [Hpos0 [Hpl [Hli [[Hi1 Hi12] Hdecr]]]]].
      assert (Hdec' : insn_dec_ok img_b text_lo text_hi addr raw ilen)
        by (exists lim; repeat split; try lia; exact Hdecr).
      destruct ((fix drop_lt (a : Z) (s0 : list Z) : bool * list Z :=
                   match s0 with
                   | [] => (false, [])
                   | s :: r0 =>
                       if s <? a then drop_lt a r0
                       else if s =? a then (true, r0)
                       else (false, s0)
                   end) addr ss) as [is_start ss'] eqn:Edl.
      destruct (drop_lt_spec addr ss is_start ss' Hss Edl) as [Hss' [Hin_s Hgt_s]].
      assert (Hss'_cov : match r with
                         | [] => True
                         | (a0, _, _) :: _ => forall x, a0 <= x -> In x seed_addrs -> In x ss'
                         end).
      { destruct r as [| [[a0 r0] g0] r']; [exact I |].
        destruct Hnx as [Hle _].
        intros x Hx Hxin. apply Hgt_s; [lia |]. apply Hss_cov; [lia | exact Hxin]. }
      assert (Hgp' : forall pos0 raw0, In (pos0, raw0, true) r -> In pos0 seed_addrs)
        by (intros pos0 raw0 Hin0; apply (Hgp pos0 raw0); right; exact Hin0).
      destruct is_start.
      + set (acc' := match cur with None => acc | Some (a, hi, rs) => (a, hi, rev rs) :: acc end).
        assert (Hacc' : forall faddr fend body, In (faddr, fend, body) acc' -> chunk_body_ok img_b text_lo text_hi faddr body).
        { intros faddr fend body Hin. unfold acc' in Hin.
          destruct cur as [[[a hi] rs] |]; [| exact (Hacc _ _ _ Hin)].
          destruct Hin as [Heq | Hin']; [inversion Heq; subst; exact (proj1 Hcur) | exact (Hacc _ _ _ Hin')]. }
        assert (Hcur' : chunk_body_ok img_b text_lo text_hi addr (rev [(addr, raw)]) /\
                        exists il, insn_dec_ok img_b text_lo text_hi addr raw il /\
                        match r with
                        | [] => True
                        | (p2, _, g2) :: _ => addr + Z.of_nat il <= p2 /\ (g2 = false -> p2 = addr + Z.of_nat il)
                        end).
        { split.
          - simpl. split; [exists raw, []; reflexivity |].
            intros [| k] p0 r0 Hn; simpl in Hn; [| destruct k; discriminate].
            inversion Hn; subst p0 r0. exists ilen. split; [exact Hdec' |].
            intros ? ? Hn'. discriminate.
          - exists ilen. split; [exact Hdec' | exact Hnx]. }
        destruct (IHl (Some (addr, addr, [(addr, raw)])) ss' acc' res Hrch Hgp' Hss' Hss'_cov Hacc' Hcur' Hrun)
          as [Hok Hcat].
        split; [exact Hok |].
        rewrite Hcat. unfold acc'.
        destruct cur as [[[a hi] rs] |]; simpl; [| reflexivity].
        rewrite map_app, concat_app. simpl. rewrite !app_nil_r, <- app_assoc. reflexivity.
      + destruct cur as [[[a hi] rs] |]; [| discriminate].
        destruct Hcur as [Hcb Hlast].
        destruct rs as [| [last_p last_r] rs']; [contradiction |].
        destruct Hlast as [il_last [Hdec_last [Hle_last Hgap_last]]].
        assert (Hgap_false : gap = false).
        { destruct gap; [| reflexivity].
          exfalso. assert (Hin_a : In addr seed_addrs) by (apply (Hgp addr raw); left; reflexivity).
          assert (Hin_ss : In addr ss) by (apply Hss_cov; [lia | exact Hin_a]).
          apply Hin_s in Hin_ss. discriminate. }
        specialize (Hgap_last Hgap_false).
        assert (Hcb' : chunk_body_ok img_b text_lo text_hi a (rev ((addr, raw) :: (last_p, last_r) :: rs'))).
        { simpl. change (rev rs' ++ [(last_p, last_r)] ++ [(addr, raw)])
                 with (rev ((last_p, last_r) :: rs') ++ [(addr, raw)]).
          eapply chunk_body_snoc_ok; [exact Hcb | exact Hdec' |].
          intros pos0 raw0 Hnth_last.
          simpl in Hnth_last. rewrite length_app in Hnth_last. simpl in Hnth_last.
          rewrite nth_error_app2 in Hnth_last by lia.
          replace (length (rev rs') + 1 - 1 - length (rev rs'))%nat with 0%nat in Hnth_last by lia.
          simpl in Hnth_last. inversion Hnth_last; subst pos0 raw0.
          exists il_last. split; [exact Hdec_last | exact Hgap_last]. }
        assert (Hcur' : chunk_body_ok img_b text_lo text_hi a (rev ((addr, raw) :: (last_p, last_r) :: rs')) /\
                        exists il, insn_dec_ok img_b text_lo text_hi addr raw il /\
                        match r with
                        | [] => True
                        | (p2, _, g2) :: _ => addr + Z.of_nat il <= p2 /\ (g2 = false -> p2 = addr + Z.of_nat il)
                        end).
        { split; [exact Hcb' | exists ilen; split; [exact Hdec' | exact Hnx]]. }
        destruct (IHl (Some (a, addr, (addr, raw) :: (last_p, last_r) :: rs')) ss' acc res
                      Hrch Hgp' Hss' Hss'_cov Hacc Hcur' Hrun) as [Hok Hcat].
        split; [exact Hok |].
        rewrite Hcat. simpl. rewrite !map_app. simpl.
        rewrite <- !app_assoc. simpl. reflexivity. }
  assert (Hinit_cov : match insns with
                      | [] => True
                      | (a0, _, _) :: _ => forall x, a0 <= x -> In x seed_addrs -> In x seed_addrs
                      end) by (destruct insns as [| [[? ?] ?] ?]; [exact I | intros x _ Hx; exact Hx]).
  destruct (Hgo insns None seed_addrs [] chunks Hchain
                (fun pos raw Hin => Hseed_in pos (Hgaps pos raw Hin))
                Hseed_sorted Hinit_cov
                (fun _ _ _ H => match H with end)
                I Hspl) as [Hok Hcat].
  split; [exact Hok |].
  simpl in Hcat. exact Hcat.
Qed.

Lemma split_fix_ok : forall img_b text_lo text_hi trap_addr insns fuel sd chunks,
    insns_chain_ok img_b text_lo text_hi insns ->
    (forall pos raw, In (pos, raw, true) insns -> ZMap.find pos sd = Some true) ->
    (fix split_fix (f0 : nat) (s0 : ZMap.t bool) : option (list (Z * Z * list (Z * raw_sfi_ins))) :=
       match f0 with
       | O => split_into_chunks s0 insns
       | S f' =>
           match split_into_chunks s0 insns with
           | None => None
           | Some chs =>
               let '(sd', ch) := refine_seeds_cross_jmp trap_addr s0 chs in
               if ch then split_fix f' sd' else Some chs
           end
       end) fuel sd = Some chunks ->
    (forall faddr fend body, In (faddr, fend, body) chunks -> chunk_body_ok img_b text_lo text_hi faddr body) /\
    concat (map (fun ch => map fst (snd ch)) chunks) = map (fun x => fst (fst x)) insns.
Proof.
  intros img_b text_lo text_hi trap_addr insns fuel.
  induction fuel as [| fuel' IH]; intros sd chunks Hch Hgaps Hsf.
  - eapply split_into_chunks_ok; eassumption.
  - simpl in Hsf. destruct (split_into_chunks sd insns) as [chs |] eqn:Es; [| discriminate].
    destruct (refine_seeds_cross_jmp trap_addr sd chs) as [sd' ch] eqn:Er.
    destruct ch.
    + eapply IH; [exact Hch | | exact Hsf].
      intros pos raw Hin.
      replace sd' with (fst (sd', true)) by reflexivity.
      rewrite <- Er. apply refine_seeds_cross_jmp_mono. apply (Hgaps pos raw); exact Hin.
    + inversion Hsf; subst chs. eapply split_into_chunks_ok; eassumption.
Qed.

(** ## Global Address Injectivity and Table/Resolution Soundness

    Because the concatenation of all instruction addresses across all chunks
    equals the strictly increasing address stream of [scan_text_bytes], no
    two distinct [(chunk_index, pc)] pairs ever share a virtual address.
    The lemmas below derive function-map, local-PC-map, table-map, and
    instruction-resolution soundness from that global ordering. *)

Lemma strongly_sorted_nth_lt : forall l i j a b,
    StronglySorted Z.lt l ->
    nth_error l i = Some a ->
    nth_error l j = Some b ->
    (i < j)%nat ->
    a < b.
Proof.
  intros l. induction l as [| x xs IH]; intros i j a b Hs Hi Hj Hlt.
  - destruct i; discriminate.
  - inversion Hs; subst.
    destruct i as [| i']; destruct j as [| j']; try lia.
    + simpl in Hi, Hj. inversion Hi; subst x.
      rewrite Forall_forall in H2. apply H2. eapply nth_error_In; exact Hj.
    + simpl in Hi, Hj. apply (IH i' j' a b H1 Hi Hj); lia.
Qed.

Lemma strongly_sorted_nth_inj : forall l i j a,
    StronglySorted Z.lt l ->
    nth_error l i = Some a ->
    nth_error l j = Some a ->
    i = j.
Proof.
  intros l i j a Hs Hi Hj.
  destruct (Nat.lt_trichotomy i j) as [Hlt | [Heq | Hgt]].
  - exfalso. pose proof (strongly_sorted_nth_lt l i j a a Hs Hi Hj Hlt). lia.
  - exact Heq.
  - exfalso. pose proof (strongly_sorted_nth_lt l j i a a Hs Hj Hi Hgt). lia.
Qed.

Lemma concat_nth_pos : forall (A : Type) (ls : list (list A)) i pc x,
    nth_error ls i = Some (nth i ls []) ->
    (i < length ls)%nat ->
    nth_error (nth i ls []) pc = Some x ->
    exists k,
      nth_error (concat ls) k = Some x /\
      k = (length (concat (firstn i ls)) + pc)%nat.
Proof.
  intros A ls. induction ls as [| h t IH]; intros i pc x _ Hlt Hpc; [simpl in Hlt; lia |].
  destruct i as [| i'].
  - simpl in *. exists pc. split; [| reflexivity].
    rewrite nth_error_app1; [exact Hpc | apply nth_error_Some; congruence].
  - simpl in *.
    assert (Hi'_lt : (i' < length t)%nat) by lia.
    destruct (IH i' pc x (nth_error_nth' t [] Hi'_lt) Hi'_lt Hpc) as [k [Hk Hkeq]].
    exists (length h + k)%nat. split.
    + rewrite nth_error_app2 by lia. replace (length h + k - length h)%nat with k by lia. exact Hk.
    + rewrite length_app. lia.
Qed.

Lemma concat_strongly_sorted_inj : forall (ls : list (list Z)) i1 pc1 i2 pc2 a,
    StronglySorted Z.lt (concat ls) ->
    (i1 < length ls)%nat ->
    (i2 < length ls)%nat ->
    nth_error (nth i1 ls []) pc1 = Some a ->
    nth_error (nth i2 ls []) pc2 = Some a ->
    i1 = i2 /\ pc1 = pc2.
Proof.
  intros ls i1 pc1 i2 pc2 a Hs Hi1 Hi2 H1 H2.
  destruct (concat_nth_pos Z ls i1 pc1 a (nth_error_nth' ls [] Hi1) Hi1 H1) as [k1 [Hk1 Hk1eq]].
  destruct (concat_nth_pos Z ls i2 pc2 a (nth_error_nth' ls [] Hi2) Hi2 H2) as [k2 [Hk2 Hk2eq]].
  pose proof (strongly_sorted_nth_inj _ k1 k2 a Hs Hk1 Hk2) as Heqk.
  assert (Hpc1_lt : (pc1 < length (nth i1 ls []))%nat) by (apply nth_error_Some; congruence).
  assert (Hpc2_lt : (pc2 < length (nth i2 ls []))%nat) by (apply nth_error_Some; congruence).
  assert (Hle_prefix : forall u v, (u < v)%nat -> (v < length ls)%nat ->
    (length (concat (firstn u ls)) + length (nth u ls []) <= length (concat (firstn v ls)))%nat).
  { intros u v Huv Hv.
    assert (Hsp : firstn v ls = firstn u ls ++ nth u ls [] :: firstn (v - S u) (skipn (S u) ls)).
    { clear -Huv Hv. revert u v Huv Hv. induction ls as [| h t IH]; intros u v Huv Hv; [simpl in Hv; lia |].
      destruct u as [| u']; destruct v as [| v']; try lia; simpl; [rewrite Nat.sub_0_r; reflexivity |].
      f_equal. apply IH; simpl in *; lia. }
    rewrite Hsp, concat_app, length_app. simpl. rewrite length_app. lia. }
  destruct (Nat.lt_trichotomy i1 i2) as [Hlt | [Heqi | Hgt]].
  - exfalso. pose proof (Hle_prefix i1 i2 Hlt Hi2). lia.
  - subst i2. split; [reflexivity | lia].
  - exfalso. pose proof (Hle_prefix i2 i1 Hgt Hi1). lia.
Qed.

Lemma build_local_pc_map_go_sound : forall body idx ts l m a pc,
    (forall a0 pc0, ZMap.find a0 m = Some pc0 -> exists raw, nth_error body pc0 = Some (a0, raw)) ->
    (forall k p, nth_error l k = Some p -> nth_error body (idx + k)%nat = Some p) ->
    ZMap.find a
      ((fix go (i : nat) (ts0 : list Z) (l0 : list (Z * raw_sfi_ins)) (m0 : ZMap.t nat) : ZMap.t nat :=
          match ts0, l0 with
          | [], _ | _, [] => m0
          | _, (addr, _) :: r =>
              let '(hit, ts') :=
                (fix drop_lt (a0 : Z) (ts1 : list Z) : bool * list Z :=
                   match ts1 with
                   | [] => (false, [])
                   | t :: r1 =>
                       if t <? a0 then drop_lt a0 r1
                       else if t =? a0 then (true, r1)
                       else (false, ts1)
                   end) addr ts0 in
              let m' := if hit then ZMap.add addr i m0 else m0 in
              go (S i) ts' r m'
          end) idx ts l m) = Some pc ->
    exists raw, nth_error body pc = Some (a, raw).
Proof.
  intros body idx ts l. revert idx ts.
  induction l as [| [addr raw0] r IH]; intros idx ts m a pc Hm Hl Hf.
  - destruct ts; exact (Hm a pc Hf).
  - destruct ts as [| t ts']; [exact (Hm a pc Hf) |].
    simpl in Hf.
    destruct ((fix drop_lt (a0 : Z) (ts1 : list Z) : bool * list Z :=
                 match ts1 with
                 | [] => (false, [])
                 | t0 :: r1 =>
                     if t0 <? a0 then drop_lt a0 r1
                     else if t0 =? a0 then (true, r1)
                     else (false, ts1)
                 end) addr (t :: ts')) as [hit ts''] eqn:Edl.
    eapply IH; [| | exact Hf].
    + intros a0 pc0 Hf0. destruct hit; [| exact (Hm a0 pc0 Hf0)].
      destruct (Z.eq_dec addr a0) as [<- | Hne].
      * rewrite ZF.add_eq_o in Hf0 by reflexivity. inversion Hf0; subst pc0.
        exists raw0. pose proof (Hl 0%nat (addr, raw0) eq_refl) as H0.
        rewrite Nat.add_0_r in H0. exact H0.
      * rewrite ZF.add_neq_o in Hf0 by exact Hne. exact (Hm a0 pc0 Hf0).
    + intros k p Hk. replace (S idx + k)%nat with (idx + S k)%nat by lia.
      apply Hl. exact Hk.
Qed.

Lemma build_local_pc_map_sound : forall trap_addr fstart fend body a pc,
    ZMap.find a (build_local_pc_map trap_addr fstart fend body) = Some pc ->
    exists raw, nth_error body pc = Some (a, raw).
Proof.
  intros trap_addr fstart fend body a pc H.
  unfold build_local_pc_map in H.
  destruct (ZMap.is_empty _); [rewrite ZF.empty_o in H; discriminate |].
  eapply build_local_pc_map_go_sound; [| | exact H].
  - intros a0 pc0 H0. rewrite ZF.empty_o in H0. discriminate.
  - intros k p Hk. exact Hk.
Qed.

Lemma fn_map_fold_ok : forall run_addr (chunks : list (Z * Z * list (Z * raw_sfi_ins))) m a fnm,
    (ZMap.find a (fold_left (fun acc ch => let '(faddr, _, _) := ch in ZMap.add faddr (fn_name_of_addr run_addr faddr) acc)
                            chunks m) = Some fnm ->
     ZMap.find a m = Some fnm \/
     exists fend body, In (a, fend, body) chunks /\ fn_name_of_addr run_addr a = fnm) /\
    (forall faddr fend body,
        NoDup (map (fun ch => fst (fst ch)) chunks) ->
        In (faddr, fend, body) chunks ->
        ZMap.find faddr (fold_left (fun acc ch => let '(fa, _, _) := ch in ZMap.add fa (fn_name_of_addr run_addr fa) acc)
                                   chunks m) = Some (fn_name_of_addr run_addr faddr)).
Proof.
  intros run_addr chunks.
  induction chunks as [| [[fa fe] bd] rest IH]; intros m a fnm.
  - split; [intro H; left; exact H | intros ? ? ? _ []].
  - simpl. split.
    + intro H. destruct (proj1 (IH (ZMap.add fa (fn_name_of_addr run_addr fa) m) a fnm) H) as [Hm | Hex].
      * destruct (Z.eq_dec fa a) as [<- | Hne].
        -- rewrite ZF.add_eq_o in Hm by reflexivity. inversion Hm; subst.
           right. exists fe, bd. split; [left; reflexivity | reflexivity].
        -- rewrite ZF.add_neq_o in Hm by exact Hne. left; exact Hm.
      * destruct Hex as [fend [body [Hin Heq]]]. right. exists fend, body. split; [right; exact Hin | exact Heq].
    + intros faddr fend body Hnd Hin. inversion Hnd; subst.
      destruct Hin as [Heq | Hin'].
      * inversion Heq; subst fa fe bd.
        assert (Hpres : forall (cs : list (Z * Z * list (Z * raw_sfi_ins))) m0,
          ~ In faddr (map (fun ch => fst (fst ch)) cs) ->
          ZMap.find faddr m0 = Some (fn_name_of_addr run_addr faddr) ->
          ZMap.find faddr (fold_left (fun acc ch => let '(fa0, _, _) := ch in ZMap.add fa0 (fn_name_of_addr run_addr fa0) acc) cs m0)
          = Some (fn_name_of_addr run_addr faddr)).
        { induction cs as [| [[f0 e0] b0] r0 IHr]; intros m0 Hni Hm0; simpl in *; [exact Hm0 |].
          apply IHr; [intro H; apply Hni; right; exact H |].
          rewrite ZF.add_neq_o; [exact Hm0 | intro He; apply Hni; left; exact He]. }
        apply Hpres; [exact H1 | rewrite ZF.add_eq_o by reflexivity; reflexivity].
      * exact (proj2 (IH (ZMap.add fa (fn_name_of_addr run_addr fa) m) a fnm) faddr fend body H2 Hin').
Qed.

Lemma get_es_ok : forall relro_map fn_map ta fuel k acc es,
    (fix get_es (f0 : nat) (k0 : Z) (a0 : list string) : option (list string) :=
       match f0 with
       | O => Some (rev a0)
       | S f' =>
           match ZMap.find (ta + 8 * k0) relro_map with
           | Some faddr =>
               match ZMap.find faddr fn_map with
               | Some fnm => get_es f' (k0 + 1) (fnm :: a0)
               | None => None
               end
           | None => None
           end
       end) fuel k acc = Some es ->
    length es = (length acc + fuel)%nat /\
    (forall j, (j < fuel)%nat ->
       exists faddr fnm,
         nth_error es (length acc + j)%nat = Some fnm /\
         ZMap.find (ta + 8 * (k + Z.of_nat j)) relro_map = Some faddr /\
         ZMap.find faddr fn_map = Some fnm) /\
    (forall j, (j < length acc)%nat -> nth_error es j = nth_error (rev acc) j).
Proof.
  intros relro_map fn_map ta fuel.
  induction fuel as [| fuel' IH]; intros k acc es H; cbn -[Z.mul Z.add] in H.
  - inversion H; subst es. split; [rewrite length_rev; lia | split; [intros j Hj; lia | intros; reflexivity]].
  - destruct (ZMap.find (ta + 8 * k) relro_map) as [faddr |] eqn:Er; [| discriminate].
    destruct (ZMap.find faddr fn_map) as [fnm |] eqn:Ef; [| discriminate].
    destruct (IH (k + 1) (fnm :: acc) es H) as [Hlen [Hnew Hold]].
    simpl in Hlen. repeat split; [lia | |].
    + intros [| j'] Hj.
      * exists faddr, fnm. repeat split.
        -- rewrite Nat.add_0_r.
           pose proof (Hold (length acc) ltac:(simpl; lia)) as H0.
           rewrite H0. simpl. rewrite nth_error_app2 by (rewrite length_rev; lia).
           rewrite length_rev, Nat.sub_diag. reflexivity.
        -- rewrite Z.add_0_r. exact Er.
        -- exact Ef.
      * destruct (Hnew j' ltac:(lia)) as [fa' [fn' [Hn [Hr' Hf']]]].
        exists fa', fn'. repeat split.
        -- replace (length acc + S j')%nat with (S (length acc) + j')%nat by lia. exact Hn.
        -- replace (k + Z.of_nat (S j')) with (k + 1 + Z.of_nat j') by lia. exact Hr'.
        -- exact Hf'.
    + intros j Hj.
      pose proof (Hold j ltac:(simpl; lia)) as H0.
      rewrite H0. simpl. rewrite nth_error_app1 by (rewrite length_rev; lia). reflexivity.
Qed.

Lemma tables_fold_ok : forall relro_map fn_map raw_tbls ok0 ts0 tm0 ok1 ts1 tm1,
    fold_left
      (fun acc tb =>
         let '(ok, ts, tm) := acc in
         if negb ok then acc
         else
           let '(ar, ta, tc) := tb in
           let tname := ("anf_fns" ++ decimal (Z.of_nat ar))%string in
           match ZMap.find ta tm with
           | Some _ => (false, ts, tm)
           | None =>
               let fix get_es (fuel : nat) (k : Z) (es : list string) : option (list string) :=
                 match fuel with
                 | O => Some (rev es)
                 | S fuel' =>
                     match ZMap.find (ta + 8 * k) relro_map with
                     | Some faddr =>
                         match ZMap.find faddr fn_map with
                         | Some fnm => get_es fuel' (k + 1) (fnm :: es)
                         | None => None
                         end
                     | None => None
                     end
                 end in
               match get_es (Z.to_nat tc) 0 [] with
               | Some es => (true, mkstbl tname ar es :: ts, ZMap.add ta tname tm)
               | None => (false, ts, tm)
               end
           end)
      raw_tbls (ok0, ts0, tm0) = (ok1, ts1, tm1) ->
    ok1 = true ->
    ok0 = true /\
    (forall a tn, ZMap.find a tm0 = Some tn -> ZMap.find a tm1 = Some tn) /\
    (forall a tn, ZMap.find a tm1 = Some tn ->
       ZMap.find a tm0 = Some tn \/
       exists ar tc, In (ar, a, tc) raw_tbls /\ tn = ("anf_fns" ++ decimal (Z.of_nat ar))%string) /\
    length ts1 = (length ts0 + length raw_tbls)%nat /\
    (forall i ar ta tc,
       nth_error raw_tbls i = Some (ar, ta, tc) ->
       exists t,
         nth_error (rev ts1) (length ts0 + i)%nat = Some t /\
         st_name t = ("anf_fns" ++ decimal (Z.of_nat ar))%string /\
         st_arity t = ar /\
         length (st_entries t) = Z.to_nat tc /\
         ZMap.find ta tm1 = Some (st_name t) /\
         (forall k, (k < length (st_entries t))%nat ->
            exists faddr fnm,
              nth_error (st_entries t) k = Some fnm /\
              ZMap.find (ta + 8 * Z.of_nat k) relro_map = Some faddr /\
              ZMap.find faddr fn_map = Some fnm)) /\
    (forall j, (j < length ts0)%nat -> nth_error (rev ts1) j = nth_error (rev ts0) j).
Proof.
  intros relro_map fn_map raw_tbls.
  induction raw_tbls as [| [[ar ta] tc] rest IH];
    intros ok0 ts0 tm0 ok1 ts1 tm1 Hf Hok1.
  - cbn [fold_left] in Hf. inversion Hf; subst.
    split; [reflexivity | split; [auto | split; [intros a tn H; left; exact H | split; [simpl; lia | split; [intros ? ? ? ? Hn; destruct i; discriminate | auto]]]]].
  - cbn [fold_left] in Hf.
    destruct ok0; cbn [negb] in Hf.
    2:{ exfalso. destruct (IH false ts0 tm0 ok1 ts1 tm1 Hf Hok1) as [Habs _]; discriminate. }
    cbv zeta in Hf.
    destruct (ZMap.find ta tm0) as [? |] eqn:Edup.
    { exfalso.
      destruct (IH false ts0 tm0 ok1 ts1 tm1 Hf Hok1) as [Habs _]; discriminate. }
    destruct ((fix get_es (fuel : nat) (k : Z) (es : list string) : option (list string) :=
                 match fuel with
                 | O => Some (rev es)
                 | S fuel' =>
                     match ZMap.find (ta + 8 * k) relro_map with
                     | Some faddr =>
                         match ZMap.find faddr fn_map with
                         | Some fnm => get_es fuel' (k + 1) (fnm :: es)
                         | None => None
                         end
                     | None => None
                     end
                 end) (Z.to_nat tc) 0 []) as [es |] eqn:Ees.
    2:{ exfalso. destruct (IH false ts0 tm0 ok1 ts1 tm1 Hf Hok1) as [Habs _]; discriminate. }
    set (tname := ("anf_fns" ++ decimal (Z.of_nat ar))%string) in *.
    destruct (IH true (mkstbl tname ar es :: ts0) (ZMap.add ta tname tm0) ok1 ts1 tm1 Hf Hok1)
      as [_ [Htm_pres [Htm_inv [Hlen [Hnth Hold]]]]].
    destruct (get_es_ok relro_map fn_map ta (Z.to_nat tc) 0 [] es Ees) as [Hes_len [Hes_k _]].
    simpl in Hes_len.
    split; [reflexivity | split; [| split; [| split; [| split]]]].
    + intros a tn Ha. apply Htm_pres.
      destruct (Z.eq_dec ta a) as [<- | Hne]; [rewrite Edup in Ha; discriminate | rewrite ZF.add_neq_o by exact Hne; exact Ha].
    + intros a tn Ha. destruct (Htm_inv a tn Ha) as [Hm | [ar' [tc' [Hin Heq]]]].
      * destruct (Z.eq_dec ta a) as [<- | Hne].
        -- rewrite ZF.add_eq_o in Hm by reflexivity. inversion Hm; subst tn.
           right. exists ar, tc. split; [left; reflexivity | reflexivity].
        -- rewrite ZF.add_neq_o in Hm by exact Hne. left; exact Hm.
      * right. exists ar', tc'. split; [right; exact Hin | exact Heq].
    + simpl in *; lia.
    + intros [| i'] ar0 ta0 tc0 Hni; simpl in Hni.
      * inversion Hni; subst ar0 ta0 tc0.
        exists (mkstbl tname ar es). repeat split; simpl; try reflexivity; try exact Hes_len.
        -- rewrite Nat.add_0_r.
           pose proof (Hold (length ts0) ltac:(simpl; lia)) as H0.
           rewrite H0. simpl. rewrite nth_error_app2 by (rewrite length_rev; lia).
           rewrite length_rev, Nat.sub_diag. reflexivity.
        -- apply Htm_pres. rewrite ZF.add_eq_o by reflexivity. reflexivity.
        -- intros k Hk. rewrite Hes_len in Hk.
           destruct (Hes_k k Hk) as [faddr [fnm [Hne [Hr Hf']]]].
           simpl in Hne. rewrite Z.add_0_l in Hr.
           exists faddr, fnm. repeat split; assumption.
      * destruct (Hnth i' ar0 ta0 tc0 Hni) as [t [Hnt [Hnm [Har [Hle [Htm Hk]]]]]].
        exists t. repeat split; try assumption.
        replace (length ts0 + S i')%nat with (length (mkstbl tname ar es :: ts0) + i')%nat by (simpl; lia).
        exact Hnt.
    + intros j Hj.
      pose proof (Hold j ltac:(simpl; lia)) as H0.
      rewrite H0. simpl. rewrite nth_error_app1 by (rewrite length_rev; lia). reflexivity.
Qed.

Lemma res_code_fold_ok : forall ctx (body : list (Z * raw_sfi_ins)) cs0 cs1,
    fold_left
      (fun ca p =>
         match ca with
         | None => None
         | Some cs =>
             match resolve_raw_ins ctx (snd p) with
             | Some ins => Some (ins :: cs)
             | None => None
             end
         end) body (Some cs0) = Some cs1 ->
    length cs1 = (length cs0 + length body)%nat /\
    (forall pc pos raw,
       nth_error body pc = Some (pos, raw) ->
       exists ins, nth_error (rev cs1) (length cs0 + pc)%nat = Some ins /\
                   resolve_raw_ins ctx raw = Some ins) /\
    (forall j, (j < length cs0)%nat -> nth_error (rev cs1) j = nth_error (rev cs0) j).
Proof.
  intros ctx body. induction body as [| [pos raw] rest IH]; intros cs0 cs1 Hf; simpl in Hf.
  - inversion Hf; subst. split; [simpl; lia | split; [intros ? ? ? Hn; destruct pc; discriminate | auto]].
  - destruct (resolve_raw_ins ctx raw) as [ins |] eqn:Er.
    2:{ exfalso.
        assert (Hnone : forall (xs : list (Z * raw_sfi_ins)), fold_left (fun ca p => match ca with None => None | Some cs => match resolve_raw_ins ctx (snd p) with Some i => Some (i :: cs) | None => None end end) xs None = None)
          by (induction xs; simpl; auto).
        rewrite Hnone in Hf. discriminate. }
    destruct (IH (ins :: cs0) cs1 Hf) as [Hlen [Hnth Hold]].
    repeat split; [simpl in *; lia | |].
    + intros [| pc'] p0 r0 Hn; simpl in Hn.
      * inversion Hn; subst p0 r0. exists ins. split; [| exact Er].
        rewrite Nat.add_0_r.
        pose proof (Hold (length cs0) ltac:(simpl; lia)) as H0.
        rewrite H0. simpl. rewrite nth_error_app2 by (rewrite length_rev; lia).
        rewrite length_rev, Nat.sub_diag. reflexivity.
      * destruct (Hnth pc' p0 r0 Hn) as [ins' [Hn' Er']].
        exists ins'. split; [| exact Er'].
        replace (length cs0 + S pc')%nat with (length (ins :: cs0) + pc')%nat by (simpl; lia).
        exact Hn'.
    + intros j Hj.
      pose proof (Hold j ltac:(simpl; lia)) as H0.
      rewrite H0. simpl. rewrite nth_error_app1 by (rewrite length_rev; lia). reflexivity.
Qed.

Lemma res_chunks_fold_ok : forall run_addr trap_vaddr stack_lim roots_lim tbl_addr_map plt_map fn_map chunks out0 out1,
    fold_left
      (fun acc ch =>
         match acc with
         | None => None
         | Some out =>
             let '(faddr, fend, body) := ch in
             let fnm := fn_name_of_addr run_addr faddr in
             let lpc_map := build_local_pc_map trap_vaddr faddr fend body in
             let plt_rt_at a :=
               match ZMap.find a plt_map with
               | Some sym =>
                   if existsb (fun e => String.eqb (rt_sym e) sym) sfi_runtime_allowlist
                   then Some sym else None
               | None => None
               end in
             let ctx := mkdctx trap_vaddr stack_lim roots_lim
                               (fun a => ZMap.find a tbl_addr_map)
                               plt_rt_at
                               (fun a => ZMap.find a fn_map)
                               (fun a => ZMap.find a lpc_map) in
             let code_opt :=
               fold_left
                 (fun ca p =>
                    match ca with
                    | None => None
                    | Some cs =>
                        match resolve_raw_ins ctx (snd p) with
                        | Some ins => Some (ins :: cs)
                        | None => None
                        end
                    end) body (Some []) in
             match code_opt with
             | None => None
             | Some cs_r => Some ((fnm, rev cs_r) :: out)
             end
         end) chunks (Some out0) = Some out1 ->
    length out1 = (length out0 + length chunks)%nat /\
    (forall i faddr fend body,
       nth_error chunks i = Some (faddr, fend, body) ->
       exists code,
         nth_error (rev out1) (length out0 + i)%nat = Some (fn_name_of_addr run_addr faddr, code) /\
         length code = length body /\
         let lpc_map := build_local_pc_map trap_vaddr faddr fend body in
         let plt_rt_at a :=
           match ZMap.find a plt_map with
           | Some sym =>
               if existsb (fun e => String.eqb (rt_sym e) sym) sfi_runtime_allowlist
               then Some sym else None
           | None => None
           end in
         let ctx := mkdctx trap_vaddr stack_lim roots_lim
                           (fun a => ZMap.find a tbl_addr_map)
                           plt_rt_at
                           (fun a => ZMap.find a fn_map)
                           (fun a => ZMap.find a lpc_map) in
         forall pc pos raw,
           nth_error body pc = Some (pos, raw) ->
           exists ins, nth_error code pc = Some ins /\ resolve_raw_ins ctx raw = Some ins) /\
    (forall j, (j < length out0)%nat -> nth_error (rev out1) j = nth_error (rev out0) j).
Proof.
  intros run_addr trap_vaddr stack_lim roots_lim tbl_addr_map plt_map fn_map chunks.
  induction chunks as [| [[faddr fend] body] rest IH]; intros out0 out1 Hf; cbn [fold_left] in Hf.
  - inversion Hf; subst. split; [simpl; lia | split; [intros ? ? ? ? Hn; destruct i; discriminate | auto]].
  - cbv zeta in Hf.
    set (lpc_map := build_local_pc_map trap_vaddr faddr fend body) in *.
    set (plt_rt_at := fun a => match ZMap.find a plt_map with
                               | Some sym => if existsb (fun e => String.eqb (rt_sym e) sym) sfi_runtime_allowlist then Some sym else None
                               | None => None
                               end) in *.
    set (ctx := mkdctx trap_vaddr stack_lim roots_lim
                       (fun a => ZMap.find a tbl_addr_map) plt_rt_at
                       (fun a => ZMap.find a fn_map) (fun a => ZMap.find a lpc_map)) in *.
    destruct (fold_left (fun ca p => match ca with None => None | Some cs => match resolve_raw_ins ctx (snd p) with Some ins => Some (ins :: cs) | None => None end end) body (Some [])) as [cs_r |] eqn:Ecode.
    2:{ exfalso.
        assert (Hnone : forall (A B : Type) (f : option B -> A -> option B) (xs : list A),
          (forall x, f None x = None) -> fold_left f xs None = None)
          by (intros A B f xs Hf0; induction xs; simpl; [reflexivity | rewrite Hf0; exact IHxs]).
        rewrite Hnone in Hf; [discriminate | intro; reflexivity]. }
    destruct (res_code_fold_ok ctx body [] cs_r Ecode) as [Hclen [Hcnth _]].
    simpl in Hclen.
    destruct (IH ((fn_name_of_addr run_addr faddr, rev cs_r) :: out0) out1 Hf) as [Hlen [Hnth Hold]].
    repeat split; [simpl in *; lia | |].
    + intros [| i'] fa0 fe0 bd0 Hni; simpl in Hni.
      * inversion Hni; subst fa0 fe0 bd0.
        exists (rev cs_r). repeat split.
        -- rewrite Nat.add_0_r.
           pose proof (Hold (length out0) ltac:(simpl; lia)) as H0.
           rewrite H0. simpl. rewrite nth_error_app2 by (rewrite length_rev; lia).
           rewrite length_rev, Nat.sub_diag. reflexivity.
        -- rewrite length_rev; exact Hclen.
        -- cbv zeta. intros pc pos raw Hnb. exact (Hcnth pc pos raw Hnb).
      * destruct (Hnth i' fa0 fe0 bd0 Hni) as [code [Hnc [Hlenc Hres]]].
        exists code. repeat split; [| exact Hlenc | exact Hres].
        replace (length out0 + S i')%nat with (length ((fn_name_of_addr run_addr faddr, rev cs_r) :: out0) + i')%nat by (simpl; lia).
        exact Hnc.
    + intros j Hj.
      pose proof (Hold j ltac:(simpl; lia)) as H0.
      rewrite H0. simpl. rewrite nth_error_app1 by (rewrite length_rev; lia). reflexivity.
Qed.

Lemma build_funcs_fold_ok : forall ar_final frames_m roots_m assembled acc,
    length (rev (fold_left (fun a p =>
                              let '(nm, code) := p in
                              let ar := match sm_find nm ar_final with Some x => x | None => 0%nat end in
                              let fr := match sm_find nm frames_m with Some x => x | None => 0 end in
                              let rt := match sm_find nm roots_m with Some x => x | None => 0 end in
                              mksf nm ar fr rt code :: a) assembled acc))
    = (length acc + length assembled)%nat /\
    (forall i nm code,
       nth_error assembled i = Some (nm, code) ->
       exists f,
         nth_error (rev (fold_left (fun a p =>
                                      let '(n0, c0) := p in
                                      let ar := match sm_find n0 ar_final with Some x => x | None => 0%nat end in
                                      let fr := match sm_find n0 frames_m with Some x => x | None => 0 end in
                                      let rt := match sm_find n0 roots_m with Some x => x | None => 0 end in
                                      mksf n0 ar fr rt c0 :: a) assembled acc)) (length acc + i)%nat = Some f /\
         sf_name f = nm /\ sf_code f = code) /\
    (forall j, (j < length acc)%nat ->
       nth_error (rev (fold_left (fun a p =>
                                    let '(n0, c0) := p in
                                    let ar := match sm_find n0 ar_final with Some x => x | None => 0%nat end in
                                    let fr := match sm_find n0 frames_m with Some x => x | None => 0 end in
                                    let rt := match sm_find n0 roots_m with Some x => x | None => 0 end in
                                    mksf n0 ar fr rt c0 :: a) assembled acc)) j = nth_error (rev acc) j).
Proof.
  intros ar_final frames_m roots_m assembled.
  induction assembled as [| [nm code] rest IH]; intros acc; cbn [fold_left length].
  - split; [rewrite length_rev; lia | split; [intros ? ? ? Hn; destruct i; discriminate | auto]].
  - set (f0 := mksf nm (match sm_find nm ar_final with Some x => x | None => 0%nat end)
                       (match sm_find nm frames_m with Some x => x | None => 0 end)
                       (match sm_find nm roots_m with Some x => x | None => 0 end) code).
    destruct (IH (f0 :: acc)) as [Hlen [Hnth Hold]].
    repeat split; [simpl in *; lia | |].
    + intros [| i'] nm0 code0 Hn; simpl in Hn.
      * inversion Hn; subst nm0 code0. exists f0. repeat split.
        rewrite Nat.add_0_r.
        pose proof (Hold (length acc) ltac:(simpl; lia)) as H0.
        cbv zeta in H0 |- *. rewrite H0. simpl. rewrite nth_error_app2 by (rewrite length_rev; lia).
        rewrite length_rev, Nat.sub_diag. reflexivity.
      * destruct (Hnth i' nm0 code0 Hn) as [f [Hnf [Hnm Hcd]]].
        exists f. repeat split; try assumption.
        replace (length acc + S i')%nat with (length (f0 :: acc) + i')%nat by (simpl; lia).
        exact Hnf.
    + intros j Hj.
      pose proof (Hold j ltac:(simpl; lia)) as H0.
      cbv zeta in H0 |- *. rewrite H0. simpl. rewrite nth_error_app1 by (rewrite length_rev; lia). reflexivity.
Qed.

(** ## Structural Witness Extracted from [verify_sfi_elf_detail]

    Inverting [verify_sfi_elf_detail img_len img_b = inl evp] yields a single
    bundle [evp_structural_ok] collecting every bound, contiguity, ordering,
    resolution, table, and validity property needed to construct [cfg_wf],
    [mem_wf], and [loaded_prog_ok]. *)

Record evp_structural_ok (img_len : Z) (img_b : Z -> Z) (evp : elf_verified_prog) : Prop := mkevpsok {
  es_valid : sfi_valid (evp_prog evp) = true;
  es_nodup_funcs : NoDup (map sf_name (sp_funcs (evp_prog evp)));
  es_nodup_tables : NoDup (map st_name (sp_tables (evp_prog evp)));
  es_rt_allowlist : sp_rt (evp_prog evp) = sfi_runtime_allowlist;
  es_text_bounds : 0 <= evp_text_lo evp /\ evp_text_lo evp + 2 <= evp_text_hi evp /\
                   evp_text_hi evp <= img_len /\ img_len < 2 ^ 47;
  es_trap_eq : evp_trap evp = evp_text_lo evp;
  es_trap_bytes : Z.land (img_b (evp_trap evp)) 255 = 15 /\
                  Z.land (img_b (evp_trap evp + 1)) 255 = 11;
  es_bss_bounds : 0 <= evp_stack_lim evp /\
                  evp_roots_lim evp = evp_stack_lim evp + 8 /\
                  evp_stack_lim evp + 16 < 2 ^ 47;
  es_relro_bounds : 0 <= evp_relro_lo evp /\ 0 <= evp_relro_sz evp /\
                    evp_relro_lo evp + evp_relro_sz evp < 2 ^ 47;
  es_plt_bounds : evp_text_hi evp <= evp_plt_lo evp /\ 0 <= evp_plt_sz evp /\
                  evp_plt_lo evp + evp_plt_sz evp <= img_len;
  es_plt_keys : forall k sym,
      ZMap.find k (evp_plt_map evp) = Some sym ->
      evp_plt_lo evp <= k < evp_plt_lo evp + evp_plt_sz evp;
  es_chunks_len : length (sp_funcs (evp_prog evp)) = length (evp_chunks evp);
  es_chunks_sorted : StronglySorted Z.lt (concat (map (fun ch => map fst (snd ch)) (evp_chunks evp)));
  es_chunks_body : forall faddr fend body,
      In (faddr, fend, body) (evp_chunks evp) ->
      chunk_body_ok img_b (evp_text_lo evp) (evp_text_hi evp) faddr body;
  es_fn_map_inv : forall a fnm,
      ZMap.find a (evp_fn_map evp) = Some fnm ->
      exists fend body, In (a, fend, body) (evp_chunks evp) /\
                        fn_name_of_addr (evp_run evp) a = fnm;
  es_chunks_funcs : forall i faddr fend body f,
      nth_error (evp_chunks evp) i = Some (faddr, fend, body) ->
      nth_error (sp_funcs (evp_prog evp)) i = Some f ->
      sf_name f = fn_name_of_addr (evp_run evp) faddr /\
      length (sf_code f) = length body /\
      let lpc_map := build_local_pc_map (evp_trap evp) faddr fend body in
      let plt_rt_at a :=
        match ZMap.find a (evp_plt_map evp) with
        | Some sym =>
            if existsb (fun e => String.eqb (rt_sym e) sym) sfi_runtime_allowlist
            then Some sym else None
        | None => None
        end in
      let ctx := mkdctx (evp_trap evp) (evp_stack_lim evp) (evp_roots_lim evp)
                        (fun a => ZMap.find a (evp_tbl_addr_map evp))
                        plt_rt_at
                        (fun a => ZMap.find a (evp_fn_map evp))
                        (fun a => ZMap.find a lpc_map) in
      forall pc pos raw ins,
        nth_error body pc = Some (pos, raw) ->
        nth_error (sf_code f) pc = Some ins ->
        resolve_raw_ins ctx raw = Some ins;
  es_raw_tbls_bounds : forall ar ta tc,
      In (ar, ta, tc) (evp_raw_tbls evp) ->
      0 < tc /\ evp_relro_lo evp <= ta /\ ta + 8 * tc <= evp_relro_lo evp + evp_relro_sz evp;
  es_tables_len : length (sp_tables (evp_prog evp)) = length (evp_raw_tbls evp);
  es_tables_corresp : forall i ar ta tc t,
      nth_error (evp_raw_tbls evp) i = Some (ar, ta, tc) ->
      nth_error (sp_tables (evp_prog evp)) i = Some t ->
      st_name t = ("anf_fns" ++ decimal (Z.of_nat ar))%string /\
      st_arity t = ar /\
      length (st_entries t) = Z.to_nat tc /\
      ZMap.find ta (evp_tbl_addr_map evp) = Some (st_name t) /\
      (forall k, (k < length (st_entries t))%nat ->
         exists faddr fnm,
           nth_error (st_entries t) k = Some fnm /\
           ZMap.find (ta + 8 * Z.of_nat k) (evp_relro_map evp) = Some faddr /\
           ZMap.find faddr (evp_fn_map evp) = Some fnm);
  es_tbl_map_inv : forall a tn,
      ZMap.find a (evp_tbl_addr_map evp) = Some tn ->
      exists ar tc, In (ar, a, tc) (evp_raw_tbls evp) /\
                    tn = ("anf_fns" ++ decimal (Z.of_nat ar))%string
}.

Lemma verify_elf_layout_stubs_ok : forall img_len img_b lay,
    verify_elf_layout img_len img_b = inl lay ->
    sorted_ranges_disjoint (el_text_lo lay) (el_text_hi lay) (el_stubs_sorted lay) = true.
Proof.
  intros img_len img_b lay H.
  unfold verify_elf_layout in H.
  repeat match goal with
  | H : (if ?c then _ else _) = inl _ |- _ => destruct c eqn:?; try discriminate
  | H : match ?x with _ => _ end = inl _ |- _ => destruct x eqn:?; try discriminate
  end.
  inversion H; subst lay; simpl.
  match goal with
  | H1 : (_ && sorted_ranges_disjoint _ _ _) = true |- _ =>
      apply andb_prop in H1 as [_ H2]; exact H2
  end.
Qed.

Lemma verify_sfi_elf_detail_structural : forall img_len img_b evp,
    verify_sfi_elf_detail img_len img_b = inl evp ->
    evp_structural_ok img_len img_b evp.
Proof.
  intros img_len img_b evp Hdet.
  unfold verify_sfi_elf_detail in Hdet.
  destruct (verify_elf_layout img_len img_b) as [lay | err] eqn:Elay; [| discriminate].
  pose proof (verify_elf_layout_stubs_ok _ _ _ Elay) as Hstubs_disj.
  unfold verify_elf_code in Hdet.
  cbv zeta in Hdet.
  set (text_lo := el_text_lo lay) in *.
  set (text_hi := el_text_hi lay) in *.
  set (trap_vaddr := el_trap lay) in *.
  set (run_addr := el_run lay) in *.
  set (stack_lim := el_stack_lim lay) in *.
  set (roots_lim := el_roots_lim lay) in *.
  set (relro_lo := el_relro_lo lay) in *.
  set (relro_sz := el_relro_sz lay) in *.
  set (relro_hi := relro_lo + relro_sz) in *.
  set (relro_map := el_relro_map lay) in *.
  set (plt_lo := el_plt_lo lay) in *.
  set (plt_sz := el_plt_sz lay) in *.
  set (plt_map := el_plt_map lay) in *.
  set (stubs_sorted := el_stubs_sorted lay) in *.
  set (raw_tbls := el_raw_tbls lay) in *.
  destruct (negb _) eqn:Ebnd; [discriminate |].
  apply negb_false_iff in Ebnd.
  repeat (apply andb_prop in Ebnd as [Ebnd ?]).
  destruct (scan_text_bytes img_b text_lo text_hi stubs_sorted) as [insns |] eqn:Escan; [| discriminate].
  set (seeds0 := collect_fn_seeds run_addr roots_lim relro_map plt_map insns) in *.
  destruct ((fix split_fix (fuel : nat) (sd : ZMap.t bool)
              : option (list (Z * Z * list (Z * raw_sfi_ins))) :=
              match fuel with
              | O => split_into_chunks sd insns
              | S fuel' =>
                  match split_into_chunks sd insns with
                  | None => None
                  | Some chs =>
                      let '(sd', ch) := refine_seeds_cross_jmp trap_vaddr sd chs in
                      if ch then split_fix fuel' sd' else Some chs
                  end
              end) 8%nat seeds0) as [chunks |] eqn:Espl; [| discriminate].
  set (fn_map := fold_left (fun m ch => let '(faddr, _, _) := ch in ZMap.add faddr (fn_name_of_addr run_addr faddr) m) chunks (ZMap.empty string)) in *.
  match type of Hdet with
  | match ?T with _ => _ end = inl evp =>
      destruct T as [[tbls_ok tables_r] tbl_addr_map] eqn:Etbls
  end.
  destruct (negb tbls_ok) eqn:Etok; [discriminate |]. apply negb_false_iff in Etok.
  set (tables := rev tables_r) in *.
  match type of Hdet with
  | match ?T with _ => _ end = inl evp =>
      destruct T as [assembled_r |] eqn:Eres; [| discriminate]
  end.
  set (assembled := rev assembled_r) in *.
  match type of Hdet with
  | match ?T with _ => _ end = inl evp =>
      destruct T as [pinned ar_1] eqn:Ep1
  end.
  match type of Hdet with
  | match ?T with _ => _ end = inl evp =>
      destruct T as [[frames_m roots_m] ar_2] eqn:Ep2
  end.
  match type of Hdet with
  | context [if negb (no_dup_strings (map sf_name ?F) && no_dup_strings (map st_name tables)) then _ else _] =>
      set (funcs := F) in *
  end.
  destruct (negb (no_dup_strings (map sf_name funcs) && no_dup_strings (map st_name tables))) eqn:End; [discriminate |].
  apply negb_false_iff in End. apply andb_prop in End as [Hnd_f Hnd_t].
  destruct (negb (match find_func (mksp funcs tables sfi_runtime_allowlist) "anf_run"%string with Some f => Nat.eqb (sf_arity f) 0%nat | None => false end)) eqn:Erun; [discriminate |].
  destruct (sfi_valid (mksp funcs tables sfi_runtime_allowlist)) eqn:Eval; [| destruct (find _ _); discriminate].
  inversion Hdet; subst evp; clear Hdet.
  repeat match goal with
  | H : (_ <=? _) = true |- _ => apply Z.leb_le in H
  | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
  | H : (_ =? _) = true |- _ => apply Z.eqb_eq in H
  end.
  assert (Hchain : insns_chain_ok img_b text_lo text_hi insns).
  { eapply scan_text_bytes_ok; [lia | | exact Escan].
    intros s e Hin. pose proof (sorted_ranges_disjoint_bounds text_lo text_hi stubs_sorted Hstubs_disj s e Hin). lia. }
  assert (Hgaps0 : forall pos raw, In (pos, raw, true) insns -> ZMap.find pos seeds0 = Some true)
    by (intros pos raw Hin; exact (collect_fn_seeds_gaps _ _ _ _ _ pos raw Hin)).
  destruct (split_fix_ok img_b text_lo text_hi trap_vaddr insns 8%nat seeds0 chunks Hchain Hgaps0 Espl)
    as [Hcb Hcat].
  assert (Hsorted : StronglySorted Z.lt (concat (map (fun ch => map fst (snd ch)) chunks))).
  { rewrite Hcat. exact (insns_chain_sorted _ _ _ _ Hchain). }
  destruct (tables_fold_ok relro_map fn_map raw_tbls true [] (ZMap.empty string) tbls_ok tables_r tbl_addr_map Etbls Etok)
    as [_ [_ [Htm_inv [Htlen [Htnth _]]]]].
  destruct (res_chunks_fold_ok run_addr trap_vaddr stack_lim roots_lim tbl_addr_map plt_map fn_map chunks [] assembled_r Eres)
    as [Halen [Hanth _]].
  simpl in Htlen, Halen.
  assert (Hflen_and_nth : length funcs = length assembled /\
    (forall i nm code, nth_error assembled i = Some (nm, code) ->
       exists f, nth_error funcs i = Some f /\ sf_name f = nm /\ sf_code f = code)).
  { unfold funcs.
    match goal with
    | |- context [rev (fold_left (fun acc p =>
          match p with
          | (nm, code) =>
              {| sf_name := nm;
                 sf_arity := match sm_find nm ?AF with Some a => a | None => 0%nat end;
                 sf_frame := match sm_find nm ?FM with Some y => y | None => 0 end;
                 sf_roots := match sm_find nm ?RM with Some z => z | None => 0 end;
                 sf_code := code |} :: acc
          end) assembled [])] =>
        destruct (build_funcs_fold_ok AF FM RM assembled []) as [Hl [Hn _]]
    end.
    simpl in Hl, Hn. split; [exact Hl | exact Hn]. }
  destruct Hflen_and_nth as [Hflen Hfnth].
  match goal with
  | Htrap : match_bytes_at img_len img_b trap_vaddr [15; 11] = true,
    Hplt : plt_keys_in_range plt_lo plt_sz plt_map = true,
    Hrtb : forallb _ raw_tbls = true |- _ =>
      destruct (match_bytes_at_trap _ _ _ Htrap) as [_ [_ [Htb0 Htb1]]];
      econstructor; simpl
  end.
  - exact Eval.
  - exact (no_dup_strings_ok _ Hnd_f).
  - exact (no_dup_strings_ok _ Hnd_t).
  - reflexivity.
  - repeat split; lia.
  - assumption.
  - split; assumption.
  - repeat split; lia.
  - repeat split; lia.
  - repeat split; lia.
  - intros k sym Hf. eapply plt_keys_in_range_ok; eassumption.
  - rewrite Hflen. unfold assembled. rewrite length_rev; exact Halen.
  - exact Hsorted.
  - exact Hcb.
  - intros a fnm Hf.
    destruct (proj1 (fn_map_fold_ok run_addr chunks (ZMap.empty string) a fnm) Hf) as [Hemp | Hex].
    + rewrite ZF.empty_o in Hemp. discriminate.
    + exact Hex.
  - intros i faddr fend body f Hnc Hnf.
    destruct (Hanth i faddr fend body Hnc) as [code [Hna [Hlenc Hres]]].
    destruct (Hfnth i (fn_name_of_addr run_addr faddr) code Hna) as [f' [Hnf' [Hnm Hcd]]].
    rewrite Hnf in Hnf'. inversion Hnf'; subst f'.
    repeat split; [exact Hnm | rewrite Hcd; exact Hlenc |].
    intros pc pos raw ins Hnb Hni. rewrite Hcd in Hni.
    destruct (Hres pc pos raw Hnb) as [ins' [Hni' Hrr]].
    rewrite Hni in Hni'. inversion Hni'; subst ins'. exact Hrr.
  - intros ar ta tc Hin.
    match goal with
    | Hrtb : forallb _ raw_tbls = true |- _ =>
        rewrite forallb_forall in Hrtb; specialize (Hrtb (ar, ta, tc) Hin); simpl in Hrtb;
        apply andb_prop in Hrtb as [Hr1 Hr2]; apply andb_prop in Hr1 as [Hr0 Hr1'];
        apply Z.ltb_lt in Hr0; apply Z.leb_le in Hr1'; apply Z.leb_le in Hr2;
        unfold relro_hi in Hr2; repeat split; lia
    end.
  - unfold tables. rewrite length_rev; exact Htlen.
  - intros i ar ta tc t Hnr Hnt.
    destruct (Htnth i ar ta tc Hnr) as [t' [Hnt' Hrest]].
    unfold tables in Hnt. simpl in Hnt'. rewrite Hnt in Hnt'. inversion Hnt'; subst t'. exact Hrest.
  - intros a tn Hf.
    destruct (Htm_inv a tn Hf) as [Hemp | Hex].
    + rewrite ZF.empty_o in Hemp. discriminate.
    + exact Hex.
Qed.

(** ## Concrete Loaded ELF64 Machine Witness and End-to-End Soundness

    Given a verified ELF64 image [evp], a runtime load bias [bias], and
    sandbox parameters [sp], we construct the exact virtual-address map
    [cfg_of_elf], the instruction-address map [code_at_of_elf], and the
    allowlisted `.plt` map [plt_at_of_elf]. We then prove [cfg_wf],
    [mem_wf], and [loaded_prog_ok] directly from the physical loading
    invariants of `dlopen` and the Fil-C SFI entry door. *)

Record elf_sandbox_params := mkesp {
  esp_arena_base : Z;
  esp_roots_base : Z;
  esp_roots_limit : Z;
  esp_stack_limit : Z;
  esp_stack_top : Z;
  esp_host_ret : Z;
  esp_bias : Z
}.

Record elf_sandbox_ok (evp : elf_verified_prog) (sp : elf_sandbox_params) : Prop := mkespok {
  eso_bias_range : 0 < esp_bias sp /\ esp_bias sp < 2 ^ 47;
  eso_host_ret_range : 0 <= esp_host_ret sp < 2 ^ 64;
  eso_host_ret_outside_text :
    esp_host_ret sp < esp_bias sp + evp_text_lo evp \/
    esp_bias sp + evp_text_hi evp <= esp_host_ret sp;
  eso_arena_range : 0 < esp_arena_base sp /\ esp_arena_base sp + arena_bytes < 2 ^ 48;
  eso_roots_range : 0 < esp_roots_base sp /\ esp_roots_base sp <= esp_roots_limit sp /\
                    esp_roots_limit sp + max_root_bytes < 2 ^ 48;
  eso_roots_align : esp_roots_base sp mod 4 = 0 /\ esp_roots_limit sp mod 4 = 0;
  eso_stack_range : max_frame_bytes <= esp_stack_limit sp /\
                    esp_stack_limit sp <= esp_stack_top sp /\
                    esp_stack_top sp < 2 ^ 48;
  eso_stack_align : esp_stack_limit sp mod 8 = 0 /\ esp_stack_top sp mod 8 = 0;
  eso_disj_ar : esp_arena_base sp + arena_bytes <= esp_roots_base sp \/
                esp_roots_limit sp <= esp_arena_base sp;
  eso_disj_as : esp_arena_base sp + arena_bytes <= esp_stack_limit sp \/
                esp_stack_top sp <= esp_arena_base sp;
  eso_disj_rs : esp_roots_limit sp <= esp_stack_limit sp \/
                esp_stack_top sp <= esp_roots_base sp
}.

Definition chunk_body_of_fn (chunks : list (Z * Z * list (Z * raw_sfi_ins))) (run_addr : Z) (fn : string)
  : option (list (Z * raw_sfi_ins)) :=
  match find (fun ch => String.eqb (fn_name_of_addr run_addr (fst (fst ch))) fn) chunks with
  | Some (_, _, body) => Some body
  | None => None
  end.

Definition code_at_of_elf (evp : elf_verified_prog) (bias : Z) (fn : string) (pc : nat) : option Z :=
  match chunk_body_of_fn (evp_chunks evp) (evp_run evp) fn with
  | Some body =>
      match nth_error body pc with
      | Some (pos, _) => Some (bias + pos)
      | None => None
      end
  | None => None
  end.

Definition plt_at_of_elf (evp : elf_verified_prog) (bias : Z) (a : Z) : option (string * bool) :=
  match ZMap.find (a - bias) (evp_plt_map evp) with
  | Some sym =>
      match find_rt (evp_prog evp) sym with
      | Some rte => Some (sym, rt_collects rte)
      | None => None
      end
  | None => None
  end.

Definition cfg_of_elf (evp : elf_verified_prog) (sp : elf_sandbox_params) : sandbox_cfg :=
  mkcfg (esp_arena_base sp) (esp_roots_base sp) (esp_roots_limit sp)
        (esp_stack_limit sp) (esp_stack_top sp)
        (fun tname =>
           match find (fun tb => String.eqb ("anf_fns" ++ decimal (Z.of_nat (fst (fst tb))))%string tname)
                      (evp_raw_tbls evp) with
           | Some (_, ta, _) => Some (esp_bias sp + ta)
           | None => None
           end)
        (fun fn => code_at_of_elf evp (esp_bias sp) fn 0%nat)
        (fun loc =>
           match loc with
           | None => esp_host_ret sp
           | Some (fn, pc) =>
               match code_at_of_elf evp (esp_bias sp) fn pc with
               | Some a => a
               | None => 0
               end
           end).

(** Physical memory invariants established by `dlopen` and `anf_native_enter`
    when the verified ELF64 image is mapped at [esp_bias sp]. *)
Record elf_loaded_memory (img_len : Z) (img_b : Z -> Z)
                         (evp : elf_verified_prog) (sp : elf_sandbox_params)
                         (m0 : machine) : Prop := mkelm {
  elm_text_mapped : forall p,
      evp_text_lo evp <= p < evp_text_hi evp ->
      mapped m0 (esp_bias sp + p) = true /\
      Z.land (bytes m0 (esp_bias sp + p)) 255 = Z.land (img_b p) 255;
  elm_text_outside : forall a,
      esp_bias sp + evp_text_lo evp <= a < esp_bias sp + evp_text_hi evp + 12 ->
      ~ in_sandbox (cfg_of_elf evp sp) a;
  elm_relro_relocated : forall slot target,
      ZMap.find slot (evp_relro_map evp) = Some target ->
      all_mapped 8%nat (mapped m0) (esp_bias sp + slot) = true /\
      read_at S64 (bytes m0) (esp_bias sp + slot) = esp_bias sp + target;
  elm_relro_outside : forall a,
      esp_bias sp + evp_relro_lo evp <= a < esp_bias sp + evp_relro_lo evp + evp_relro_sz evp ->
      ~ in_sandbox (cfg_of_elf evp sp) a;
  elm_bss_stack_mapped : all_mapped 8%nat (mapped m0) (esp_bias sp + evp_stack_lim evp) = true;
  elm_bss_stack_val : read_at S64 (bytes m0) (esp_bias sp + evp_stack_lim evp) = esp_stack_limit sp;
  elm_bss_roots_mapped : all_mapped 8%nat (mapped m0) (esp_bias sp + evp_roots_lim evp) = true;
  elm_bss_roots_val : read_at S64 (bytes m0) (esp_bias sp + evp_roots_lim evp) = esp_roots_limit sp;
  elm_bss_outside : forall a,
      esp_bias sp + evp_stack_lim evp <= a < esp_bias sp + evp_stack_lim evp + 16 ->
      ~ in_sandbox (cfg_of_elf evp sp) a;
  elm_arena_mapped : forall a, in_arena (cfg_of_elf evp sp) a -> mapped m0 a = true;
  elm_roots_mapped : forall a, in_roots (cfg_of_elf evp sp) a -> mapped m0 a = true;
  elm_stack_mapped : forall a, in_stack (cfg_of_elf evp sp) a -> mapped m0 a = true
}.

Lemma nodup_map_find_nth : forall (A : Type) (key : A -> string) (l : list A) i x,
    NoDup (map key l) ->
    nth_error l i = Some x ->
    find (fun y => String.eqb (key y) (key x)) l = Some x.
Proof.
  intros A key l. induction l as [| h t IH]; intros i x Hnd Hn.
  - destruct i; discriminate.
  - simpl in Hnd. inversion Hnd; subst.
    destruct i as [| i']; simpl in *.
    + inversion Hn; subst h. rewrite String.eqb_refl. reflexivity.
    + destruct (String.eqb (key h) (key x)) eqn:Ek.
      * apply String.eqb_eq in Ek. exfalso. apply H1.
        rewrite Ek. apply in_map. eapply nth_error_In; exact Hn.
      * exact (IH i' x H2 Hn).
Qed.

Lemma chunks_names_eq_funcs_names : forall img_len img_b evp,
    evp_structural_ok img_len img_b evp ->
    map (fun ch => fn_name_of_addr (evp_run evp) (fst (fst ch))) (evp_chunks evp) =
    map sf_name (sp_funcs (evp_prog evp)).
Proof.
  intros img_len img_b evp Hs.
  apply nth_error_ext. intro i.
  rewrite !nth_error_map.
  destruct (nth_error (evp_chunks evp) i) as [[[fa fe] bd] |] eqn:Ec;
  destruct (nth_error (sp_funcs (evp_prog evp)) i) as [f |] eqn:Ef.
  - simpl. f_equal. symmetry.
    exact (proj1 (es_chunks_funcs _ _ _ Hs i fa fe bd f Ec Ef)).
  - exfalso. apply nth_error_None in Ef.
    assert (Hi : (i < length (evp_chunks evp))%nat) by (apply nth_error_Some; congruence).
    pose proof (es_chunks_len _ _ _ Hs). lia.
  - exfalso. apply nth_error_None in Ec.
    assert (Hi : (i < length (sp_funcs (evp_prog evp)))%nat) by (apply nth_error_Some; congruence).
    pose proof (es_chunks_len _ _ _ Hs). lia.
  - reflexivity.
Qed.

Lemma raw_tbls_names_eq_tables_names : forall img_len img_b evp,
    evp_structural_ok img_len img_b evp ->
    map (fun tb => ("anf_fns" ++ decimal (Z.of_nat (fst (fst tb))))%string) (evp_raw_tbls evp) =
    map st_name (sp_tables (evp_prog evp)).
Proof.
  intros img_len img_b evp Hs.
  apply nth_error_ext. intro i.
  rewrite !nth_error_map.
  destruct (nth_error (evp_raw_tbls evp) i) as [[[ar ta] tc] |] eqn:Er;
  destruct (nth_error (sp_tables (evp_prog evp)) i) as [t |] eqn:Et.
  - simpl. f_equal. symmetry.
    exact (proj1 (es_tables_corresp _ _ _ Hs i ar ta tc t Er Et)).
  - exfalso. apply nth_error_None in Et.
    assert (Hi : (i < length (evp_raw_tbls evp))%nat) by (apply nth_error_Some; congruence).
    pose proof (es_tables_len _ _ _ Hs). lia.
  - exfalso. apply nth_error_None in Er.
    assert (Hi : (i < length (sp_tables (evp_prog evp)))%nat) by (apply nth_error_Some; congruence).
    pose proof (es_tables_len _ _ _ Hs). lia.
  - reflexivity.
Qed.

Lemma chunk_body_of_fn_nth : forall img_len img_b evp i faddr fend body,
    evp_structural_ok img_len img_b evp ->
    nth_error (evp_chunks evp) i = Some (faddr, fend, body) ->
    chunk_body_of_fn (evp_chunks evp) (evp_run evp) (fn_name_of_addr (evp_run evp) faddr) = Some body.
Proof.
  intros img_len img_b evp i faddr fend body Hs Hnth.
  unfold chunk_body_of_fn.
  assert (Hnd : NoDup (map (fun ch => fn_name_of_addr (evp_run evp) (fst (fst ch))) (evp_chunks evp))).
  { rewrite (chunks_names_eq_funcs_names _ _ _ Hs). exact (es_nodup_funcs _ _ _ Hs). }
  pose proof (nodup_map_find_nth _ (fun ch => fn_name_of_addr (evp_run evp) (fst (fst ch)))
                (evp_chunks evp) i (faddr, fend, body) Hnd Hnth) as Hf.
  simpl in Hf. rewrite Hf. reflexivity.
Qed.

Lemma code_at_of_elf_inj : forall img_len img_b evp bias fn1 pc1 fn2 pc2 a,
    evp_structural_ok img_len img_b evp ->
    code_at_of_elf evp bias fn1 pc1 = Some a ->
    code_at_of_elf evp bias fn2 pc2 = Some a ->
    fn1 = fn2 /\ pc1 = pc2.
Proof.
  intros img_len img_b evp bias fn1 pc1 fn2 pc2 a Hs H1 H2.
  unfold code_at_of_elf, chunk_body_of_fn in H1, H2.
  destruct (find (fun ch => String.eqb (fn_name_of_addr (evp_run evp) (fst (fst ch))) fn1) (evp_chunks evp))
    as [[[fa1 fe1] bd1] |] eqn:Ef1; [| discriminate].
  destruct (find (fun ch => String.eqb (fn_name_of_addr (evp_run evp) (fst (fst ch))) fn2) (evp_chunks evp))
    as [[[fa2 fe2] bd2] |] eqn:Ef2; [| discriminate].
  destruct (nth_error bd1 pc1) as [[pos1 raw1] |] eqn:Ep1; [| discriminate].
  destruct (nth_error bd2 pc2) as [[pos2 raw2] |] eqn:Ep2; [| discriminate].
  inversion H1; inversion H2; subst.
  assert (Hpos : pos1 = pos2) by lia. subst pos2.
  apply find_some in Ef1 as [Hin1 Heq1]. apply String.eqb_eq in Heq1.
  apply find_some in Ef2 as [Hin2 Heq2]. apply String.eqb_eq in Heq2.
  simpl in Heq1, Heq2.
  apply In_nth_error in Hin1 as [i1 Hi1].
  apply In_nth_error in Hin2 as [i2 Hi2].
  set (ls := map (fun ch => map fst (snd ch)) (evp_chunks evp)).
  assert (Hi1_lt : (i1 < length ls)%nat).
  { unfold ls. rewrite length_map. apply nth_error_Some; congruence. }
  assert (Hi2_lt : (i2 < length ls)%nat).
  { unfold ls. rewrite length_map. apply nth_error_Some; congruence. }
  assert (Hls1 : nth i1 ls [] = map fst bd1).
  { pose proof (nth_error_nth' ls [] Hi1_lt) as Hn.
    change (nth_error ls i1) with (nth_error (map (fun ch => map fst (snd ch)) (evp_chunks evp)) i1) in Hn.
    rewrite nth_error_map, Hi1 in Hn. simpl in Hn. inversion Hn. reflexivity. }
  assert (Hls2 : nth i2 ls [] = map fst bd2).
  { pose proof (nth_error_nth' ls [] Hi2_lt) as Hn.
    change (nth_error ls i2) with (nth_error (map (fun ch => map fst (snd ch)) (evp_chunks evp)) i2) in Hn.
    rewrite nth_error_map, Hi2 in Hn. simpl in Hn. inversion Hn. reflexivity. }
  assert (Hnp1 : nth_error (nth i1 ls []) pc1 = Some pos1) by (rewrite Hls1, nth_error_map, Ep1; reflexivity).
  assert (Hnp2 : nth_error (nth i2 ls []) pc2 = Some pos1) by (rewrite Hls2, nth_error_map, Ep2; reflexivity).
  destruct (concat_strongly_sorted_inj ls i1 pc1 i2 pc2 pos1 (es_chunks_sorted _ _ _ Hs) Hi1_lt Hi2_lt Hnp1 Hnp2)
    as [-> ->].
  rewrite Hi1 in Hi2. inversion Hi2; subst. split; congruence.
Qed.

Lemma code_at_of_elf_bounds : forall img_len img_b evp bias fn pc a,
    evp_structural_ok img_len img_b evp ->
    code_at_of_elf evp bias fn pc = Some a ->
    bias + evp_text_lo evp <= a < bias + evp_text_hi evp.
Proof.
  intros img_len img_b evp bias fn pc a Hs Hca.
  unfold code_at_of_elf, chunk_body_of_fn in Hca.
  destruct (find _ (evp_chunks evp)) as [[[fa fe] bd] |] eqn:Ef; [| discriminate].
  destruct (nth_error bd pc) as [[pos raw] |] eqn:Ep; [| discriminate].
  inversion Hca; subst a.
  apply find_some in Ef as [Hin _].
  destruct (es_chunks_body _ _ _ Hs _ _ _ Hin) as [_ Hbd].
  destruct (Hbd pc pos raw Ep) as [ilen [[lim [Hlo [Hpl [Hli [[Hi1 _] _]]]]] _]].
  lia.
Qed.

Lemma elf_cfg_wf : forall img_len img_b evp sp m0,
    evp_structural_ok img_len img_b evp ->
    elf_sandbox_ok evp sp ->
    elf_loaded_memory img_len img_b evp sp m0 ->
    cfg_wf (cfg_of_elf evp sp) (evp_prog evp).
Proof.
  intros img_len img_b evp sp m0 Hs Hso Hlm.
  destruct (es_text_bounds _ _ _ Hs) as [Htlo [Hthi [Htimg Himg]]].
  destruct (es_relro_bounds _ _ _ Hs) as [Hrlo [Hrsz Hrhi]].
  destruct (eso_bias_range _ _ Hso) as [Hb0 Hb1].
  constructor; cbn [cfg_of_elf cfg_arena_base cfg_roots_base cfg_roots_limit cfg_stack_limit cfg_stack_top cfg_table_addr cfg_code_addr cfg_ret_code].
  - exact (eso_arena_range _ _ Hso).
  - exact (eso_roots_range _ _ Hso).
  - exact (eso_roots_align _ _ Hso).
  - exact (eso_stack_range _ _ Hso).
  - exact (eso_stack_align _ _ Hso).
  - exact (eso_disj_ar _ _ Hso).
  - exact (eso_disj_as _ _ Hso).
  - exact (eso_disj_rs _ _ Hso).
  - intros [ [fn pc] | ] Hloc.
    + destruct Hloc as [f [Hfin [Hfnm Hlt]]].
      destruct (code_at_of_elf evp (esp_bias sp) fn pc) as [a |] eqn:Hca; [| lia].
      pose proof (code_at_of_elf_bounds _ _ _ _ _ _ _ Hs Hca). lia.
    + exact (eso_host_ret_range _ _ Hso).
  - intros [ [fn1 pc1] | ] [ [fn2 pc2] | ] Hl1 Hl2 Heq.
    + assert (Hca_some : forall fn pc, valid_ret_loc (evp_prog evp) (Some (fn, pc)) ->
                exists a, code_at_of_elf evp (esp_bias sp) fn pc = Some a).
      { intros fn pc [f [Hfin [Hfnm Hlt]]].
        apply In_nth_error in Hfin as [i Hi].
        assert (Hi_c : (i < length (evp_chunks evp))%nat)
          by (rewrite <- (es_chunks_len _ _ _ Hs); apply nth_error_Some; congruence).
        destruct (nth_error (evp_chunks evp) i) as [[[fa fe] bd] |] eqn:Ec;
          [| exfalso; apply nth_error_None in Ec; lia].
        destruct (es_chunks_funcs _ _ _ Hs i fa fe bd f Ec Hi) as [Hnm [Hlb _]].
        unfold code_at_of_elf. rewrite <- Hfnm, Hnm.
        rewrite (chunk_body_of_fn_nth _ _ _ i fa fe bd Hs Ec).
        destruct (nth_error bd pc) as [[pos raw] |] eqn:Ep;
          [exists (esp_bias sp + pos); reflexivity | exfalso; apply nth_error_None in Ep; lia]. }
      destruct (Hca_some fn1 pc1 Hl1) as [a1 H1].
      destruct (Hca_some fn2 pc2 Hl2) as [a2 H2].
      rewrite H1, H2 in Heq. subst a2.
      destruct (code_at_of_elf_inj _ _ _ _ _ _ _ _ _ Hs H1 H2) as [-> ->]. reflexivity.
    + exfalso. destruct Hl1 as [f [Hfin [Hfnm Hlt]]].
      apply In_nth_error in Hfin as [i Hi].
      assert (Hi_c : (i < length (evp_chunks evp))%nat)
        by (rewrite <- (es_chunks_len _ _ _ Hs); apply nth_error_Some; congruence).
      destruct (nth_error (evp_chunks evp) i) as [[[fa fe] bd] |] eqn:Ec;
        [| exfalso; apply nth_error_None in Ec; lia].
      destruct (es_chunks_funcs _ _ _ Hs i fa fe bd f Ec Hi) as [Hnm [Hlb _]].
      assert (Hca : exists a, code_at_of_elf evp (esp_bias sp) fn1 pc1 = Some a).
      { unfold code_at_of_elf. rewrite <- Hfnm, Hnm, (chunk_body_of_fn_nth _ _ _ i fa fe bd Hs Ec).
        destruct (nth_error bd pc1) as [[pos raw] |] eqn:Ep;
          [exists (esp_bias sp + pos); reflexivity | exfalso; apply nth_error_None in Ep; lia]. }
      destruct Hca as [a Hca]. rewrite Hca in Heq.
      pose proof (code_at_of_elf_bounds _ _ _ _ _ _ _ Hs Hca).
      destruct (eso_host_ret_outside_text _ _ Hso); lia.
    + exfalso. destruct Hl2 as [f [Hfin [Hfnm Hlt]]].
      apply In_nth_error in Hfin as [i Hi].
      assert (Hi_c : (i < length (evp_chunks evp))%nat)
        by (rewrite <- (es_chunks_len _ _ _ Hs); apply nth_error_Some; congruence).
      destruct (nth_error (evp_chunks evp) i) as [[[fa fe] bd] |] eqn:Ec;
        [| exfalso; apply nth_error_None in Ec; lia].
      destruct (es_chunks_funcs _ _ _ Hs i fa fe bd f Ec Hi) as [Hnm [Hlb _]].
      assert (Hca : exists a, code_at_of_elf evp (esp_bias sp) fn2 pc2 = Some a).
      { unfold code_at_of_elf. rewrite <- Hfnm, Hnm, (chunk_body_of_fn_nth _ _ _ i fa fe bd Hs Ec).
        destruct (nth_error bd pc2) as [[pos raw] |] eqn:Ep;
          [exists (esp_bias sp + pos); reflexivity | exfalso; apply nth_error_None in Ep; lia]. }
      destruct Hca as [a Hca]. rewrite Hca in Heq.
      pose proof (code_at_of_elf_bounds _ _ _ _ _ _ _ Hs Hca).
      destruct (eso_host_ret_outside_text _ _ Hso); lia.
    + reflexivity.
  - intros f1 f2 addr H1 H2.
    exact (proj1 (code_at_of_elf_inj _ _ _ _ _ _ _ _ _ Hs H1 H2)).
  - intros f addr Hca.
    pose proof (code_at_of_elf_bounds _ _ _ _ _ _ _ Hs Hca). lia.
  - intros f Hfin.
    apply In_nth_error in Hfin as [i Hi].
    assert (Hi_c : (i < length (evp_chunks evp))%nat)
      by (rewrite <- (es_chunks_len _ _ _ Hs); apply nth_error_Some; congruence).
    destruct (nth_error (evp_chunks evp) i) as [[[fa fe] bd] |] eqn:Ec;
      [| exfalso; apply nth_error_None in Ec; lia].
    destruct (es_chunks_funcs _ _ _ Hs i fa fe bd f Ec Hi) as [Hnm _].
    destruct (es_chunks_body _ _ _ Hs fa fe bd (nth_error_In _ _ Ec)) as [[raw0 [rest ->]] _].
    exists (esp_bias sp + fa). unfold code_at_of_elf.
    rewrite Hnm, (chunk_body_of_fn_nth _ _ _ i fa fe ((fa, raw0) :: rest) Hs Ec). reflexivity.
  - intros t Htin.
    apply In_nth_error in Htin as [i Hi].
    assert (Hi_r : (i < length (evp_raw_tbls evp))%nat)
      by (rewrite <- (es_tables_len _ _ _ Hs); apply nth_error_Some; congruence).
    destruct (nth_error (evp_raw_tbls evp) i) as [[[ar ta] tc] |] eqn:Er;
      [| exfalso; apply nth_error_None in Er; lia].
    destruct (es_tables_corresp _ _ _ Hs i ar ta tc t Er Hi) as [Htnm [_ [Hlen _]]].
    pose proof (es_raw_tbls_bounds _ _ _ Hs ar ta tc (nth_error_In _ _ Er)) as [Htc [Hlo Hhi]].
    assert (Hnd_r : NoDup (map (fun tb => ("anf_fns" ++ decimal (Z.of_nat (fst (fst tb))))%string) (evp_raw_tbls evp))).
    { rewrite (raw_tbls_names_eq_tables_names _ _ _ Hs). exact (es_nodup_tables _ _ _ Hs). }
    pose proof (nodup_map_find_nth _ (fun tb => ("anf_fns" ++ decimal (Z.of_nat (fst (fst tb))))%string)
                  (evp_raw_tbls evp) i (ar, ta, tc) Hnd_r Er) as Hf.
    cbn [fst] in Hf. rewrite Htnm, Hf.
    exists (esp_bias sp + ta). repeat split; [lia | rewrite Hlen; lia |].
    intros a Ha. apply (elm_relro_outside _ _ _ _ _ Hlm). rewrite Hlen in Ha. lia.
Qed.

Lemma elf_mem_wf : forall img_len img_b evp sp m0,
    evp_structural_ok img_len img_b evp ->
    elf_sandbox_ok evp sp ->
    elf_loaded_memory img_len img_b evp sp m0 ->
    mem_wf (cfg_of_elf evp sp) (evp_prog evp) (bytes m0) (mapped m0).
Proof.
  intros img_len img_b evp sp m0 Hs Hso Hlm.
  constructor.
  - exact (elm_arena_mapped _ _ _ _ _ Hlm).
  - exact (elm_roots_mapped _ _ _ _ _ Hlm).
  - exact (elm_stack_mapped _ _ _ _ _ Hlm).
  - intros t base Htin Hta k Hk.
    apply In_nth_error in Htin as [i Hi].
    assert (Hi_r : (i < length (evp_raw_tbls evp))%nat)
      by (rewrite <- (es_tables_len _ _ _ Hs); apply nth_error_Some; congruence).
    destruct (nth_error (evp_raw_tbls evp) i) as [[[ar ta] tc] |] eqn:Er;
      [| exfalso; apply nth_error_None in Er; lia].
    destruct (es_tables_corresp _ _ _ Hs i ar ta tc t Er Hi) as [Htnm [Har [Hlen [_ Hentry]]]].
    assert (Hnd_r : NoDup (map (fun tb => ("anf_fns" ++ decimal (Z.of_nat (fst (fst tb))))%string) (evp_raw_tbls evp))).
    { rewrite (raw_tbls_names_eq_tables_names _ _ _ Hs). exact (es_nodup_tables _ _ _ Hs). }
    pose proof (nodup_map_find_nth _ (fun tb => ("anf_fns" ++ decimal (Z.of_nat (fst (fst tb))))%string)
                  (evp_raw_tbls evp) i (ar, ta, tc) Hnd_r Er) as Hf.
    cbn [cfg_of_elf cfg_table_addr] in Hta. cbn [fst] in Hf. rewrite Htnm, Hf in Hta. inversion Hta; subst base.
    destruct (Hentry k Hk) as [faddr [fnm [Hne [Hrel Hfnm]]]].
    destruct (elm_relro_relocated _ _ _ _ _ Hlm (ta + 8 * Z.of_nat k) faddr Hrel) as [Hmap Hrd].
    replace (esp_bias sp + ta + 8 * Z.of_nat k) with (esp_bias sp + (ta + 8 * Z.of_nat k)) by lia.
    split; [exact Hmap |].
    (* Recover the function f and its arity from sfi_valid *)
    pose proof (es_valid _ _ _ Hs) as Hval.
    rewrite sfi_valid_eq in Hval. apply andb_prop in Hval as [Hts _].
    rewrite forallb_forall in Hts. specialize (Hts t (nth_error_In _ _ Hi)).
    unfold check_table in Hts. apply andb_prop in Hts as [_ Hts]. rewrite forallb_forall in Hts.
    specialize (Hts fnm (nth_error_In _ _ Hne)).
    destruct (find_func (evp_prog evp) fnm) as [f |] eqn:Hff; [| discriminate].
    apply Nat.eqb_eq in Hts.
    destruct (es_fn_map_inv _ _ _ Hs faddr fnm Hfnm) as [fend [body [Hcin Hfn_eq]]].
    apply In_nth_error in Hcin as [j Hj].
    destruct (es_chunks_body _ _ _ Hs faddr fend body (nth_error_In _ _ Hj)) as [[raw0 [rest ->]] _].
    exists fnm, f, (esp_bias sp + faddr). repeat split; try assumption.
    simpl. unfold code_at_of_elf. rewrite <- Hfn_eq.
    rewrite (chunk_body_of_fn_nth _ _ _ j faddr fend ((faddr, raw0) :: rest) Hs Hj). reflexivity.
Qed.

Lemma elf_loaded_prog_ok : forall img_len img_b evp sp m0,
    evp_structural_ok img_len img_b evp ->
    elf_sandbox_ok evp sp ->
    elf_loaded_memory img_len img_b evp sp m0 ->
    loaded_prog_ok (cfg_of_elf evp sp) (evp_prog evp)
                   (code_at_of_elf evp (esp_bias sp))
                   (plt_at_of_elf evp (esp_bias sp))
                   (esp_bias sp + evp_stack_lim evp)
                   (esp_bias sp + evp_roots_lim evp)
                   (esp_bias sp + evp_trap evp)
                   (esp_host_ret sp) m0.
Proof.
  intros img_len img_b evp sp m0 Hs Hso Hlm.
  destruct (es_text_bounds _ _ _ Hs) as [Htlo [Hthi [Htimg Himg]]].
  destruct (es_bss_bounds _ _ _ Hs) as [Hslo [Hrleq Hshi]].
  destruct (es_plt_bounds _ _ _ Hs) as [Hplo [Hpsz Hphi]].
  destruct (eso_bias_range _ _ Hso) as [Hb0 Hb1].
  pose proof (es_trap_eq _ _ _ Hs) as Hteq.
  destruct (es_trap_bytes _ _ _ Hs) as [Htb0 Htb1].
  constructor.
  - reflexivity.
  - lia.
  - apply all_mapped_spec. intros i Hi.
    replace (esp_bias sp + evp_trap evp + i) with (esp_bias sp + (evp_trap evp + i)) by lia.
    apply (elm_text_mapped _ _ _ _ _ Hlm). lia.
  - split.
    + rewrite (proj2 (elm_text_mapped _ _ _ _ _ Hlm (evp_trap evp) ltac:(lia))). exact Htb0.
    + replace (esp_bias sp + evp_trap evp + 1) with (esp_bias sp + (evp_trap evp + 1)) by lia.
      rewrite (proj2 (elm_text_mapped _ _ _ _ _ Hlm (evp_trap evp + 1) ltac:(lia))). exact Htb1.
  - intros a Ha. apply (elm_text_outside _ _ _ _ _ Hlm). lia.
  - lia.
  - exact (elm_bss_stack_mapped _ _ _ _ _ Hlm).
  - exact (elm_bss_stack_val _ _ _ _ _ Hlm).
  - intros a Ha. apply (elm_bss_outside _ _ _ _ _ Hlm). lia.
  - lia.
  - exact (elm_bss_roots_mapped _ _ _ _ _ Hlm).
  - exact (elm_bss_roots_val _ _ _ _ _ Hlm).
  - intros a Ha. apply (elm_bss_outside _ _ _ _ _ Hlm). lia.
  - intros fn addr Hca. simpl in Hca.
    pose proof (code_at_of_elf_bounds _ _ _ _ _ _ _ Hs Hca) as [Hlo Hhi].
    unfold plt_at_of_elf.
    destruct (ZMap.find (addr - esp_bias sp) (evp_plt_map evp)) as [sym |] eqn:Ep; [| reflexivity].
    exfalso. pose proof (es_plt_keys _ _ _ Hs _ _ Ep). lia.
  - intros f pc ins Hfin Hnth.
    apply In_nth_error in Hfin as [i Hi].
    assert (Hi_c : (i < length (evp_chunks evp))%nat)
      by (rewrite <- (es_chunks_len _ _ _ Hs); apply nth_error_Some; congruence).
    destruct (nth_error (evp_chunks evp) i) as [[[fa fe] bd] |] eqn:Ec;
      [| exfalso; apply nth_error_None in Ec; lia].
    destruct (es_chunks_funcs _ _ _ Hs i fa fe bd f Ec Hi) as [Hfnm [Hblen Hres]].
    assert (Hpc_lt : (pc < length bd)%nat)
      by (rewrite <- Hblen; apply nth_error_Some; congruence).
    destruct (nth_error bd pc) as [[pos raw] |] eqn:Eb;
      [| exfalso; apply nth_error_None in Eb; lia].
    destruct (es_chunks_body _ _ _ Hs fa fe bd (nth_error_In _ _ Ec)) as [Hhd Hbd_ok].
    destruct (Hbd_ok pc pos raw Eb) as [ilen [Hdec Hnext]].
    destruct Hdec as [lim [Hpos_lo [Hplim [Hlim_hi [[Hi1 Hi12] Hdecr]]]]].
    pose proof (Hres pc pos raw ins Eb Hnth) as Hrr.
    assert (Hca_f : code_at_of_elf evp (esp_bias sp) (sf_name f) pc = Some (esp_bias sp + pos)).
    { unfold code_at_of_elf. rewrite Hfnm, (chunk_body_of_fn_nth _ _ _ i fa fe bd Hs Ec), Eb. reflexivity. }
    exists (esp_bias sp + pos), (shift_raw_ins (esp_bias sp) raw), ilen.
    repeat split.
    + exact Hca_f.
    + lia.
    + lia.
    + exact Hi1.
    + exact Hi12.
    + intro Hpc0. subst pc. exact Hca_f.
    + simpl. rewrite Hca_f. reflexivity.
    + apply all_mapped_spec. intros j Hj.
      replace (esp_bias sp + pos + j) with (esp_bias sp + (pos + j)) by lia.
      apply (elm_text_mapped _ _ _ _ _ Hlm). lia.
    + intros a Ha. apply (elm_text_outside _ _ _ _ _ Hlm). lia.
    + set (k := Z.to_nat (Z.min 12 (lim - pos))).
      assert (Hk_le : (k <= 12)%nat) by (unfold k; lia).
      replace 12%nat with (k + (12 - k))%nat by lia.
      rewrite fetch_bytes_split.
      assert (Hpref : fetch_bytes (bytes m0) (esp_bias sp + pos) k = read_slice_fast img_b pos lim).
      { rewrite read_slice_fast_eq_fetch. fold k.
        assert (Hfeq : forall n p,
          (forall j, (j < n)%nat -> Z.land (bytes m0 (esp_bias sp + p + Z.of_nat j)) 255 = Z.land (img_b (p + Z.of_nat j)) 255) ->
          fetch_bytes (bytes m0) (esp_bias sp + p) n = fetch_bytes img_b p n).
        { induction n as [| n' IHn]; intros p Hp; [reflexivity |].
          cbn [fetch_bytes]. f_equal.
          - pose proof (Hp 0%nat ltac:(lia)) as H0. rewrite !Z.add_0_r in H0. exact H0.
          - replace (esp_bias sp + p + 1) with (esp_bias sp + (p + 1)) by lia.
            apply IHn. intros j Hj.
            pose proof (Hp (S j) ltac:(lia)) as HS.
            replace (esp_bias sp + (p + 1) + Z.of_nat j) with (esp_bias sp + p + Z.of_nat (S j)) by lia.
            replace (p + 1 + Z.of_nat j) with (p + Z.of_nat (S j)) by lia.
            exact HS. }
        apply Hfeq. intros j Hj.
        replace (esp_bias sp + pos + Z.of_nat j) with (esp_bias sp + (pos + Z.of_nat j)) by lia.
        apply (elm_text_mapped _ _ _ _ _ Hlm). unfold k in Hj. lia. }
      rewrite Hpref.
      pose proof (decode_x86_raw_prefix_ext pos (read_slice_fast img_b pos lim) raw ilen
                    (fetch_bytes (bytes m0) (esp_bias sp + pos + Z.of_nat k) (12 - k)%nat)
                    Hdecr) as Hext.
      exact (decode_x86_raw_shift (esp_bias sp) pos _ raw ilen Hext).
    + intro Hspc.
      assert (Hspc_b : (S pc < length bd)%nat) by lia.
      destruct (nth_error bd (S pc)) as [[pos' raw'] |] eqn:Eb';
        [| exfalso; apply nth_error_None in Eb'; lia].
      pose proof (Hnext pos' raw' eq_refl) as Hpos'.
      unfold code_at_of_elf. rewrite Hfnm, (chunk_body_of_fn_nth _ _ _ i fa fe bd Hs Ec), Eb'.
      f_equal. lia.
    + (* Resolve raw instruction cases *)
      destruct raw as [ins0 | rreg raddr | taddr | jtgt | jcc jtgt | ctgt];
      cbn [resolve_raw_ins shift_raw_ins dc_trap dc_stack_limit dc_roots_limit dc_table_at dc_plt_at dc_func_at dc_local_pc option_map] in Hrr |- *.
      * inversion Hrr; reflexivity.
      * destruct rreg; try discriminate.
        -- destruct (raddr =? evp_roots_lim evp) eqn:Er; [| discriminate].
           apply Z.eqb_eq in Er. inversion Hrr; subst. split; [reflexivity | lia].
        -- destruct (raddr =? evp_stack_lim evp) eqn:Es; [| discriminate].
           apply Z.eqb_eq in Es. inversion Hrr; subst. split; [reflexivity | lia].
      * destruct (ZMap.find taddr (evp_tbl_addr_map evp)) as [tbl |] eqn:Et; [| discriminate].
        inversion Hrr; subst ins.
        destruct (es_tbl_map_inv _ _ _ Hs taddr tbl Et) as [ar [tc [Hrt_in Htnm]]].
        apply In_nth_error in Hrt_in as [ti Hti].
        assert (Hnd_r : NoDup (map (fun tb => ("anf_fns" ++ decimal (Z.of_nat (fst (fst tb))))%string) (evp_raw_tbls evp))).
        { rewrite (raw_tbls_names_eq_tables_names _ _ _ Hs). exact (es_nodup_tables _ _ _ Hs). }
        pose proof (nodup_map_find_nth _ (fun tb => ("anf_fns" ++ decimal (Z.of_nat (fst (fst tb))))%string)
                      (evp_raw_tbls evp) ti (ar, taddr, tc) Hnd_r Hti) as Hf.
        cbn [fst] in Hf. exists tbl. split; [reflexivity |]. cbn [cfg_of_elf cfg_table_addr]. rewrite Htnm, Hf. reflexivity.
      * destruct (jtgt =? evp_trap evp) eqn:Etr.
        -- apply Z.eqb_eq in Etr. inversion Hrr; subst. left; split; [reflexivity | lia].
        -- destruct (ZMap.find jtgt (build_local_pc_map (evp_trap evp) fa fe bd)) as [lpc |] eqn:Elpc.
           ++ inversion Hrr; subst ins. right; left. exists lpc. split; [reflexivity |].
              destruct (build_local_pc_map_sound _ _ _ _ _ _ Elpc) as [r0 Hnb].
              unfold code_at_of_elf. rewrite Hfnm, (chunk_body_of_fn_nth _ _ _ i fa fe bd Hs Ec), Hnb. reflexivity.
           ++ destruct (ZMap.find jtgt (evp_fn_map evp)) as [fn' |] eqn:Efn; [| discriminate].
              inversion Hrr; subst ins. right; right. exists fn'. split; [reflexivity |].
              destruct (es_fn_map_inv _ _ _ Hs jtgt fn' Efn) as [fe' [bd' [Hcin' Hnm']]].
              apply In_nth_error in Hcin' as [j Hj].
              destruct (es_chunks_body _ _ _ Hs jtgt fe' bd' (nth_error_In _ _ Hj)) as [[r0 [rs ->]] _].
              cbn [cfg_of_elf cfg_code_addr]. unfold code_at_of_elf. rewrite <- Hnm', (chunk_body_of_fn_nth _ _ _ j jtgt fe' ((jtgt, r0) :: rs) Hs Hj).
              reflexivity.
      * destruct (jtgt =? evp_trap evp) eqn:Etr.
        -- apply Z.eqb_eq in Etr. inversion Hrr; subst. left; split; [reflexivity | lia].
        -- destruct (ZMap.find jtgt (build_local_pc_map (evp_trap evp) fa fe bd)) as [lpc |] eqn:Elpc; [| discriminate].
           inversion Hrr; subst ins. right. exists lpc. split; [reflexivity |].
           destruct (build_local_pc_map_sound _ _ _ _ _ _ Elpc) as [r0 Hnb].
           unfold code_at_of_elf. rewrite Hfnm, (chunk_body_of_fn_nth _ _ _ i fa fe bd Hs Ec), Hnb. reflexivity.
      * destruct (ZMap.find ctgt (evp_plt_map evp)) as [sym |] eqn:Eplt.
        -- destruct (existsb (fun e => String.eqb (rt_sym e) sym) sfi_runtime_allowlist) eqn:Eal.
           ++ inversion Hrr; subst ins. left.
              rewrite existsb_exists in Eal. destruct Eal as [rte0 [Hrte_in Hrte_eq]].
              assert (Hfrt : exists rte, find_rt (evp_prog evp) sym = Some rte).
              { unfold find_rt. rewrite (es_rt_allowlist _ _ _ Hs).
                destruct (find (fun e => String.eqb (rt_sym e) sym) sfi_runtime_allowlist) as [rte |] eqn:Ef.
                - exists rte; reflexivity.
                - exfalso. eapply find_none in Ef; [| exact Hrte_in]. rewrite Hrte_eq in Ef. discriminate. }
              destruct Hfrt as [rte Hfrt].
              pose proof (es_plt_keys _ _ _ Hs ctgt sym Eplt) as [Hp0 Hp1].
              exists sym, rte. repeat split; [exact Hfrt | lia | lia |].
              unfold plt_at_of_elf.
              replace (esp_bias sp + ctgt - esp_bias sp) with ctgt by lia.
              rewrite Eplt, Hfrt. reflexivity.
           ++ destruct (ZMap.find ctgt (evp_fn_map evp)) as [fn' |] eqn:Efn; [| discriminate].
              exfalso.
              pose proof (es_plt_keys _ _ _ Hs ctgt sym Eplt) as [Hp0 Hp1].
              destruct (es_fn_map_inv _ _ _ Hs ctgt fn' Efn) as [fe' [bd' [Hcin' _]]].
              destruct (es_chunks_body _ _ _ Hs ctgt fe' bd' Hcin') as [[r0 [rs Hbd']] Hbdok].
              subst bd'. destruct (Hbdok 0%nat ctgt r0 eq_refl) as [il [[lm [Hlo0 [Hpl0 [Hli0 [[Hi0 _] _]]]]] _]].
              lia.
        -- destruct (ZMap.find ctgt (evp_fn_map evp)) as [fn' |] eqn:Efn; [| discriminate].
           inversion Hrr; subst ins. right. exists fn'.
           destruct (es_fn_map_inv _ _ _ Hs ctgt fn' Efn) as [fe' [bd' [Hcin' Hnm']]].
           apply In_nth_error in Hcin' as [j Hj].
           destruct (es_chunks_body _ _ _ Hs ctgt fe' bd' (nth_error_In _ _ Hj)) as [[r0 [rs ->]] _].
           repeat split.
           ++ cbn [cfg_of_elf cfg_code_addr]. unfold code_at_of_elf. rewrite <- Hnm', (chunk_body_of_fn_nth _ _ _ j ctgt fe' ((ctgt, r0) :: rs) Hs Hj).
              reflexivity.
           ++ unfold plt_at_of_elf.
              replace (esp_bias sp + ctgt - esp_bias sp) with ctgt by lia.
              rewrite Eplt. reflexivity.
Qed.

(** Entry register and stack conditions established by `anf_main` or
    `anf_applyN` right when control transfers to a verified internal
    function [fn] at [entry_rip]. *)
Inductive elf_entry_regs (evp : elf_verified_prog) (sp : elf_sandbox_params)
                         (fn : string) (m0 : machine) : Prop :=
| mkeer (eer_func : sfi_func) :
    find_func (evp_prog evp) fn = Some eer_func ->
    (forall r, 0 <= regs m0 r < 2 ^ 64) ->
    regs m0 R14 = esp_arena_base sp ->
    (esp_roots_base sp <= regs m0 R15 <= esp_roots_limit sp /\
     regs m0 R15 mod 4 = 0) ->
    (esp_stack_limit sp <= regs m0 RSP /\
     regs m0 RSP + 8 + incoming_stack_bytes (sf_arity eer_func) <= esp_stack_top sp /\
     regs m0 RSP mod 8 = 0) ->
    read_at S64 (bytes m0) (regs m0 RSP) = esp_host_ret sp ->
    (forall r, z32_entry (sf_arity eer_func) r = true -> 0 <= regs m0 r < 2 ^ 32) ->
    elf_entry_regs evp sp fn m0.

(** Master end-to-end raw-ELF64 soundness theorem: any ELF64 shared object
    accepted by [verify_sfi_elf_detail] and loaded at any bias [esp_bias sp]
    satisfies complete fault-freedom, host-memory isolation, return-address
    integrity, and runtime-helper ABI preconditions under concrete
    byte-level x86-64 execution. *)
Theorem verify_sfi_elf_sound :
  forall img_len img_b evp sp m0 fn entry_rip n bs',
    verify_sfi_elf_detail img_len img_b = inl evp ->
    elf_sandbox_ok evp sp ->
    elf_loaded_memory img_len img_b evp sp m0 ->
    code_at_of_elf evp (esp_bias sp) fn 0%nat = Some entry_rip ->
    elf_entry_regs evp sp fn m0 ->
    byte_exec (cfg_of_elf evp sp) (plt_at_of_elf evp (esp_bias sp)) (esp_host_ret sp)
              n (mkbst entry_rip m0) bs' ->
    byte_step (plt_at_of_elf evp (esp_bias sp)) (esp_host_ret sp) bs' <> ByteFault /\
    (forall a, ~ in_sandbox (cfg_of_elf evp sp) a -> bytes (bs_mach bs') a = bytes m0 a) /\
    (exists bsp, read_at S64 (bytes (bs_mach bs')) bsp = esp_host_ret sp) /\
    (forall sym col next_rip m_call,
        byte_step (plt_at_of_elf evp (esp_bias sp)) (esp_host_ret sp) bs' = ByteRtCall sym col next_rip m_call ->
        regs m_call RDI = esp_arena_base sp /\
        esp_roots_base sp <= regs m_call RSI /\
        (if col then regs m_call RSI + 4 else regs m_call RSI) <= esp_roots_limit sp /\
        regs m_call RSI mod 4 = 0 /\
        esp_stack_limit sp < regs m_call RSP /\
        0 <= regs m_call R12 < 2 ^ 32 /\
        0 <= regs m_call R13 < 2 ^ 32).
Proof.
  intros img_len img_b evp sp m0 fn entry_rip n bs' Hdet Hso Hlm Hca0 Her Hexec.
  pose proof (verify_sfi_elf_detail_structural _ _ _ Hdet) as Hs.
  pose proof (elf_cfg_wf _ _ _ _ _ Hs Hso Hlm) as Hwf.
  pose proof (elf_mem_wf _ _ _ _ _ Hs Hso Hlm) as Hmwf.
  pose proof (elf_loaded_prog_ok _ _ _ _ _ Hs Hso Hlm) as Hlp.
  assert (Hen : entry_state (cfg_of_elf evp sp) (evp_prog evp) fn
                  (mkst fn 0%nat (regs m0) (flags_of_amd64 (flags m0)) (bytes m0) (mapped m0))).
  { destruct Her as [f Hff Hr64 Hr14 Hr15 Hrsp Hret Hz32].
    eapply mkentry with (en_func := f); simpl; try reflexivity; try assumption; exact Hmwf. }
  exact (byte_exec_sound (cfg_of_elf evp sp) (evp_prog evp)
           (code_at_of_elf evp (esp_bias sp)) (plt_at_of_elf evp (esp_bias sp))
           (esp_bias sp + evp_stack_lim evp) (esp_bias sp + evp_roots_lim evp)
           (esp_bias sp + evp_trap evp) (esp_host_ret sp) m0 fn entry_rip n bs'
           Hwf (es_valid _ _ _ Hs) Hlp Hca0 Hen Hexec).
Qed.

(** Corollary stated directly in terms of the extracted top-level entry
    point [AnfSfiElfVerify.verify_sfi_elf]. *)
Theorem verify_sfi_elf_top_sound :
  forall img_len img_b info,
    verify_sfi_elf img_len img_b = ElfOk info ->
    exists evp,
      evp_info evp = info /\
      sfi_valid (evp_prog evp) = true /\
      forall sp m0 fn entry_rip n bs',
        elf_sandbox_ok evp sp ->
        elf_loaded_memory img_len img_b evp sp m0 ->
        code_at_of_elf evp (esp_bias sp) fn 0%nat = Some entry_rip ->
        elf_entry_regs evp sp fn m0 ->
        byte_exec (cfg_of_elf evp sp) (plt_at_of_elf evp (esp_bias sp)) (esp_host_ret sp)
                  n (mkbst entry_rip m0) bs' ->
        byte_step (plt_at_of_elf evp (esp_bias sp)) (esp_host_ret sp) bs' <> ByteFault /\
        (forall a, ~ in_sandbox (cfg_of_elf evp sp) a -> bytes (bs_mach bs') a = bytes m0 a) /\
        (exists bsp, read_at S64 (bytes (bs_mach bs')) bsp = esp_host_ret sp) /\
        (forall sym col next_rip m_call,
            byte_step (plt_at_of_elf evp (esp_bias sp)) (esp_host_ret sp) bs' = ByteRtCall sym col next_rip m_call ->
            regs m_call RDI = esp_arena_base sp /\
            esp_roots_base sp <= regs m_call RSI /\
            (if col then regs m_call RSI + 4 else regs m_call RSI) <= esp_roots_limit sp /\
            regs m_call RSI mod 4 = 0 /\
            esp_stack_limit sp < regs m_call RSP /\
            0 <= regs m_call R12 < 2 ^ 32 /\
            0 <= regs m_call R13 < 2 ^ 32).
Proof.
  intros img_len img_b info H.
  unfold verify_sfi_elf in H.
  destruct (verify_sfi_elf_detail img_len img_b) as [evp | msg] eqn:E; [| discriminate].
  inversion H; subst info.
  exists evp. split; [reflexivity | split; [exact (es_valid _ _ _ (verify_sfi_elf_detail_structural _ _ _ E)) |]].
  intros sp m0 fn entry_rip n bs' Hso Hlm Hca0 Her Hexec.
  exact (verify_sfi_elf_sound img_len img_b evp sp m0 fn entry_rip n bs' E Hso Hlm Hca0 Her Hexec).
Qed.

