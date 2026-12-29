(** We connect a local data declaration to the words
    that its [[getter]] will return. The assembler
    places a header just before the payload. Its first
    word is the end of the rounded payload, and the
    second includes the read-only flag.

    We start with local data that needs no relocation.
    The IR interpreter and the linker can choose
    different addresses. They must agree on the size
    of the object and its [[capability]]. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Run Validate.
From Backend Require Import Asm Plan Abi Layout Emit EmitObject EmitData
  Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Checks.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The data declaration

    We recover the name, linkage and size from one
    module item. We keep the original items so the
    declaration also determines the emitted lines. *)

Record local_data := LocalData {
  local_symbol : string;
  local_readonly : bool;
  local_alignment : Z;
  local_items : list data_item
}.

Definition local_link d := if local_readonly d then LRo (TAtom "local") else LLocal.

Definition local_item d :=
  IData (TAtom (local_symbol d)) (local_link d) (local_alignment d) (local_items d).

Definition local_lines d :=
  data_object (TAtom (local_symbol d)) (local_link d) (local_alignment d) (local_items d).

Definition local_extent d := (items_size (local_items d) + 7) / 8 * 8.

Definition local_region d base := mkRegion (global_id base) (base + local_extent d) GlobalData Live.

Definition local_object d := data_object_symbol (local_symbol d).
Definition local_cache d := (".LpizlonatedGP_" ++ local_symbol d)%string.
Definition local_getter d := getter_symbol (local_symbol d).
Definition local_slow d := (".Lpizlonated_" ++ local_symbol d ++ "..slow")%string.

Definition plain_data d :=
  forallb data_item_ok (local_items d) &&
  match snd (payload_items (local_items d) 0 []) with [] => true | _ => false end.

Lemma local_layout d next globals regions :
  let base := align_up next (Z.max (local_alignment d) 16) in
  Run.layout (Some (next,globals,regions)) (local_item d) =
    Some (base + local_extent d + 16,
          put (TAtom (local_symbol d)) (mkPtr base (object_cap (global_id base) (local_readonly d))) globals,
          local_region d base :: regions).
Proof. destruct d as [name [] al its]; reflexivity. Qed.

(** ## Counting payload bytes

    Assembly directives have different sizes. We
    track the offset after each directive and then
    prove that both layouts round up the same size. *)

Lemma item_extent it off rs :
  data_item_ok it = true ->
  snd (fst (payload_item it off rs)) = off + item_size it /\ 0 <= item_size it.
Proof.
  destruct it; try destruct w; cbn [data_item_ok item_size width_bytes];
    intro Valid; try discriminate; split; try reflexivity; try lia.

  cbn [payload_item snd fst]. now rewrite Zlength_correct.
Qed.

Lemma payload_extent its off rs :
  forallb data_item_ok its = true ->
  let size := snd (fst (payload_items its off rs)) in
  off <= size /\ size = fold_left (fun s it => s + item_size it) its off.
Proof.
  revert off rs. induction its as [|it its IH]; intros off rs Valid.
  - split; [apply Z.le_refl|reflexivity].
  - apply andb_true_iff in Valid as [First Rest].
    pose proof (item_extent it off rs First) as [Size Pos].
    cbn [payload_items]. destruct (payload_item it off rs) as [[parts next] relocs].
    cbn [snd fst] in Size. specialize (IH next relocs Rest).
    destruct (payload_items its next relocs) as [[body total] pending].
    cbn [snd fst fold_left] in *. rewrite <- Size. split; [lia|exact (proj2 IH)].
Qed.

Lemma plain_extent d :
  plain_data d = true ->
  exists payload size,
    payload_items (local_items d) 0 [] = (payload,size,[]) /\
    Z.quot (size + 7) 8 * 8 = local_extent d.
Proof.
  unfold plain_data. rewrite andb_true_iff. intros [Valid Plain].
  pose proof (payload_extent _ 0 [] Valid) as Count.
  destruct (payload_items _ _ _) as [[payload size] relocs].
  cbn [snd fst] in Plain, Count. destruct relocs; [|discriminate].
  exists payload,size. split; [reflexivity|].
  destruct Count as [Positive Size]. rewrite Z.quot_div_nonneg by lia.
  unfold local_extent, items_size. now rewrite <- Size.
Qed.

(** ## The getter in the assembly

    The fast path reads the address and the lower
    bound from two consecutive cache words. If
    either is zero it branches to initialization. *)

Definition warm_lines d :=
  [ins "mov" "q" [rip (local_cache d);reg "rax"];
   ins "mov" "q" [rip_plus (local_cache d) 8;reg "rdx"];
   ins "test" "q" [reg "rax";reg "rax"];
   ins0 "jz" [sym (local_slow d)];
   ins "test" "q" [reg "rdx";reg "rdx"];
   ins0 "jz" [sym (local_slow d)];
   ins0 "ret" []].

Definition local_flags d := if local_readonly d then 3 else 1.

Definition header_lines d :=
  [label (local_object d);
   Dir (DQuad (EAdd (payload_of (local_object d)) (ELit (LInt (local_extent d)))));
   quad_int (local_flags d * 2 ^ 48)].

Definition cache_lines d :=
  [label (local_cache d);zero 16].

Theorem emitted_local d :
  plain_data d = true ->
  exists before body middle after,
    local_lines d =
      before ++ header_lines d ++ body ++ cache_lines d ++
      middle ++ label (local_getter d) :: warm_lines d ++ after.
Proof.
  intro Plain. destruct (plain_extent d Plain) as (payload & size & Items & Round).
  set (align := Z.max (local_alignment d) 16).
  set (sec := if local_readonly d then SDataRelRo else SData).
  exists ([section_line sec;p2align (Z.log2 align)] ++
          (if align - 16 >? 0 then [zero (align - 16)] else []) ++
          [type_line (local_object d) "object"]).
  exists (payload ++
          (if local_extent d - size >? 0 then [zero (local_extent d - size)] else []) ++
          [size_line (local_object d) (16 + local_extent d);section_line SBss;p2align 4]).
  exists [section_line SText;p2align 4;type_line (local_getter d) "function"].
  unfold local_lines, data_object. rewrite Items. unfold Layout.eight. rewrite Round.
  subst align sec. unfold local_link, header_lines, local_flags.
  destruct (local_readonly d); eexists; rewrite <- !app_assoc; reflexivity.
Qed.

(** ## Reading the linked header

    Each guard tests a single byte of the second
    header word. We check that the emitted value
    selects the right access policy in the guard. *)

Lemma local_flag_byte d base b :
  read_at S64 b (base-8) = local_flags d * 2^48 ->
  read_at S8 b (base-2) = local_flags d.
Proof.
  change (read_bytes (6+2) b (base-8) = local_flags d * 2^48 ->
          read_bytes 1 b (base-2) = local_flags d).
  rewrite (read_bytes_split 6 2). change (Z.of_nat 6) with 6.
  replace (base-8+6) with (base-2) by lia.
  pose proof (read_bytes_range 6 b (base-8)) as Small.
  change (0 <= read_bytes 6 b (base-8) < 2 ^ 48) in Small.
  intro Aux. assert (Flag : read_bytes 2 b (base-2) = local_flags d) by lia.
  rewrite (read_bytes_prefix 1 2) by lia. rewrite Flag.
  apply Z.mod_small. unfold local_flags. destruct (local_readonly d); cbn; lia.
Qed.

Record linked_header d base s := {
  global_upper_word : read_at S64 (bytes s) (base-16) = base + local_extent d;
  global_aux_word : read_at S64 (bytes s) (base-8) = local_flags d * 2^48
}.

Lemma global_shape d base s r ro :
  linked_header d base s ->
  header_at (set_reg S64 RCX base s) base r ro ->
  r_end r = base + local_extent d /\ r_life r = Live /\ ro = local_readonly d.
Proof.
  intros [Upper Aux] [_ _ _ End _ Free Readonly _].
  cbn [bytes set_reg] in End, Free, Readonly.
  rewrite (local_flag_byte _ _ _ Aux) in Free, Readonly.
  split; [congruence|]. unfold live_bit in Free.
  unfold local_flags in Free, Readonly.
  destruct (r_life r), (local_readonly d); cbn in Free, Readonly; intuition congruence.
Qed.
