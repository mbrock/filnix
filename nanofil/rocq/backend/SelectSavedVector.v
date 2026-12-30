(** A jump buffer saves the [[lower]] words that the collector must
    still find after a function overwrites its stack slots. The special
    object's public bounds are empty. We need the allocator's private
    payload size to check a read from the saved vector. *)

From Stdlib Require Import Bool ZArith Lia.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Step EmitInst SelectRuntime.
Local Open Scope Z_scope.

(** The frame's [[origin]] gives the total slot count and the number
    of final slots reserved for jump buffers. A saving function has
    no stack auxiliaries. The runtime reserves the largest unsigned
    count for origins that do not describe an ordinary frame. *)
Definition final_slot v p o j b :=
  let info := word_at v o in
  let field off := read_at S32 (bytes v) (info + off) in
  let n := field 16 in let sites := field 36 in
  let slot := p + 16 + 8*j in
  (0 <? o) && (o + 8 <=? 2^64) && accessible S64 o v &&
  (0 <? info) && (info + 44 <=? 2^64) && accessible S32 (info+16) v &&
  accessible S32 (info+36) v && accessible S32 (info+40) v &&
  (field 40 =? 0) && (n <? 2^32-1) && (sites <=? n) &&
  (n-sites <=? j) && (j <? n) && (0 <? p) && (slot+8 <=? 2^64) &&
  accessible S64 slot v && (word_at v slot =? b).

(** Fil-C 0.687 stores the special tag in the high bits of the
    auxiliary word. The low bits point back to the payload. *)
Definition jump_header v b :=
  (16 <=? b) && (b <? 2^48) && (b mod 16 =? 0) &&
  accessible S64 (b-16) v && accessible S64 (b-8) v &&
  (word_at v (b-16) =? b) && (word_at v (b-8) mod 2^48 =? b) &&
  (Z.land (word_at v (b-8)) special_type_mask =? 7 * 2^55).

(** On AMD64 the saved frame pointer starts at byte 344 and the
    buffer's own count occupies the last eight bytes before the vector.
    Check the whole vector even when the caller asks for its first word.
    The size excludes the header and may include allocator padding. *)
Definition saved_word v p o j b extent i :=
  let n := word_at v (b+376) in
  let a := b+384+8*i in
  if final_slot v p o j b && jump_header v b &&
     (384 <=? extent) && (b+extent <=? 2^48) &&
     accessible S64 (b+344) v && (word_at v (b+344) =? p) &&
     accessible S64 (b+376) v && (n =? read_at S32 (bytes v) (word_at v o+16)) &&
     (384+8*n <=? extent) && (0 <=? i) && (i <? n) && accessible S64 a v
  then Some (word_at v a) else None.

(** The caller supplies the private allocation and the active frame.
    The decoded number alone does not identify an object generation. *)
Definition saved_lower w (allocated : Z -> Z -> Prop) v origin b i d :=
  exists p o j extent, linked_frame v origin p o /\ listed w o (word_at v o) /\
    allocated b extent /\ saved_word v p o j b extent i = Some d.

(** Every byte of the selected word lies inside the private payload.
    The processor can read the word without wrapping its address. *)
Lemma saved_word_bounds v p o j b extent i d :
  saved_word v p o j b extent i = Some d ->
  let n := word_at v (b+376) in let a := b+384+8*i in
  final_slot v p o j b = true /\ jump_header v b = true /\
  word_at v (b+344) = p /\ n = read_at S32 (bytes v) (word_at v o+16) /\
  0 <= i < n /\ b+384 <= a /\ a+8 <= b+384+8*n /\
  b+384+8*n <= b+extent /\ b+extent <= 2^48 /\
  wrap S64 a = a /\ wrap S64 (a+7) = a+7 /\
  accessible S64 a v = true /\ word_at v a = d.
Proof.
  unfold saved_word. destruct (_ && _) eqn:Test; [|discriminate].
  injection 1 as <-. rewrite !andb_true_iff, !Z.leb_le, !Z.ltb_lt, !Z.eqb_eq in Test.
  destruct Test as [[[[[[[[[[[Slot Header] Size] End] _] Owner] _] Count] Fits] Low] High] Mapped].
  assert (Base : 16 <= b).
  { unfold jump_header in Header. rewrite !andb_true_iff, Z.leb_le in Header. tauto. }
  repeat split; try assumption; try (apply wrap_small; change (size_modulus S64) with (2^64)); lia.
Qed.

(** Both slots contain the same address, but only the second is a
    jump slot. The saved words differ so the index matters too. *)
Local Definition sample count tag :=
  let m := write_at S64 (fun _ => 0) 144 512 in
  let m := write_at S64 m 1536 1792 in
  let m := write_at S32 (write_at S32 m 1808 2) 1828 1 in
  let m := write_at S64 (write_at S64 m 528 131072) 536 131072 in
  let m := write_at S64 (write_at S64 m 131056 131072) 131064 (131072+tag*2^55) in
  let m := write_at S64 (write_at S64 m 131416 512) 131448 count in
  mkMachine (fun _ => 128) (fun _ => false)
    (write_at S64 (write_at S64 m 131456 64) 131464 96) (fun _ => true).

Example last_word : saved_lower arena_world (fun b size => b = 131072 /\ size = 400)
  (sample 2 7) 1536 131072 1 96.
Proof.
  exists 512,1536,1,400. split.
  - unfold linked_frame. apply current. vm_compute. discriminate.
  - split; [exists None; left; reflexivity|]. vm_compute. easy.
Qed.

Example truncated : saved_word (sample 2 7) 512 1536 1 131072 399 0 = None.
Proof. vm_compute. reflexivity. Qed.

Example count_mismatch : saved_word (sample 1 7) 512 1536 1 131072 400 0 = None.
Proof. vm_compute. reflexivity. Qed.

Example ordinary_slot : saved_word (sample 2 7) 512 1536 0 131072 400 0 = None.
Proof. vm_compute. reflexivity. Qed.

Example wrong_tag : saved_word (sample 2 1) 512 1536 1 131072 400 0 = None.
Proof. vm_compute. reflexivity. Qed.

Example past_end : saved_word (sample 2 7) 512 1536 1 131072 416 2 = None.
Proof. vm_compute. reflexivity. Qed.
