(** A local object starts with two zero cache words.
    Its first [[getter]] call takes the slow path.
    For plain data there are no relocations. The path
    calls the runtime to start initialization and may
    call it again to finish the generation.

    We locate both branch targets in the complete
    assembly file. We also check the instructions
    that save a register, pass the cache and header
    addresses to the runtime and return a pointer. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Plan Abi Layout Emit EmitObject EmitData
  Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Checks Amd64Flow
  Amd64Procedure Amd64Labels Amd64ProcedureLoop Amd64LoopGuard Amd64FipCheck
  Amd64GetterLayout.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The emitted slow path

    The runtime returns a Boolean in AL. A zero
    skips the call that ends initialization. Either
    route uses the linked data symbol to form the
    result. *)

Definition local_done d := (".Lpizlonated_" ++ local_symbol d ++ "..inited")%string.
Definition begin_name := "filc_global_initialization_start".
Definition end_name := "filc_global_initialization_end".

Definition slow_lines d :=
  [label (local_slow d);
   ins "push" "q" [reg "rbx"];
   ins "mov" "q" [reg "rdi";reg "rbx"];
   ins "lea" "q" [rip (local_cache d);reg "rdx"];
   ins "lea" "q" [rip (local_object d);reg "rcx"];
   ins0 "call" [plt begin_name];
   ins "test" "b" [imm 1;reg "al"];
   ins0 "jz" [sym (local_done d)];
   ins "mov" "q" [reg "rbx";reg "rdi"];
   ins0 "call" [plt end_name];
   label (local_done d);
   ins "pop" "q" [reg "rbx"];
   ins "lea" "q" [ORip (payload_of (local_object d));reg "rax"];
   ins "mov" "q" [reg "rax";reg "rdx"];
   ins0 "ret" []].

Definition all_getter_lines d := warm_lines d ++ slow_lines d.

Record local_entry file d start : Prop := {
  local_start_pc : label_pc (code file) (local_getter d) = Some start;
  local_slow_pc : label_pc (code file) (local_slow d) = Some (start+8);
  local_done_pc : label_pc (code file) (local_done d) = Some (start+18);
  local_placed : placed_at (code file) start (all_getter_lines d)
}.

Lemma emitted_slow d :
  plain_data d = true ->
  exists pre post, local_lines d = pre ++ label (local_getter d) :: all_getter_lines d ++ post.
Proof.
  intro Plain. destruct (plain_extent d Plain) as (payload & size & Items & Round).
  set (align := Z.max (local_alignment d) 16).
  set (sec := if local_readonly d then SDataRelRo else SData).
  exists ([section_line sec;p2align (Z.log2 align)] ++
          (if (align - 16 >? 0)%Z then [zero (align - 16)] else []) ++
          [type_line (local_object d) "object"] ++ header_lines d ++ payload ++
          (if (local_extent d - size >? 0)%Z then [zero (local_extent d - size)] else []) ++
          [size_line (local_object d) (16 + local_extent d);section_line SBss;p2align 4] ++
          cache_lines d ++ [section_line SText;p2align 4;type_line (local_getter d) "function"]).
  exists []. unfold local_lines, data_object. rewrite Items. unfold Layout.eight. rewrite Round.
  subst align sec. unfold local_link, header_lines, local_flags.
  destruct (local_readonly d); rewrite <- !app_assoc; reflexivity.
Qed.

Lemma linked_label code name pc :
  unique_labels code = true ->
  nth_error code pc = Some (label name) ->
  label_pc code name = Some (S pc).
Proof.
  intros Unique Line. apply nth_error_split in Line as (pre & more & Here & <-).
  exact (label_pc_at _ _ _ _ Unique Here).
Qed.

Theorem compiled_local file d pre post :
  plain_data d = true -> unique_labels (code file) = true ->
  code file = pre ++ local_lines d ++ post ->
  exists start, local_entry file d start.
Proof.
  intros Plain Unique File.
  destruct (emitted_slow d Plain) as (xs & ys & Data).
  set (prefix := pre ++ xs).
  assert (At : code file = prefix ++ label (local_getter d) :: all_getter_lines d ++ ys ++ post).
  { unfold prefix. rewrite File, Data, <- !app_assoc. reflexivity. }
  set (start := S (List.length prefix)).
  assert (Placed : placed_at (code file) start (all_getter_lines d)).
  { rewrite At. intros k l Line. unfold start.
    rewrite nth_error_app2 by lia. replace (S (List.length prefix) + k - List.length prefix)
      with (S k) by lia. cbn [nth_error].
    rewrite nth_error_app1; [exact Line|]. apply nth_error_Some. now rewrite Line. }
  exists start. constructor.
  - eapply label_pc_at; eauto.
  - rewrite Nat.add_succ_r. apply linked_label; [exact Unique|]. now apply Placed.
  - rewrite Nat.add_succ_r. apply linked_label; [exact Unique|]. now apply Placed.
  - exact Placed.
Qed.

(** ## The empty cache

    We resolve both symbols and read the complete
    cache. The zero value in RAX sends the machine
    to the first instruction after the slow label. *)

Local Open Scope Z_scope.

Record cold_cache d rt gp base s : Prop := {
  cold_cache_location : symbol_address rt (local_cache d) = Some gp;
  cold_object_location : symbol_address rt (local_object d) = Some (base-16);
  cold_cache_range : 0 <= gp /\ gp+16 <= size_modulus S64;
  cold_object_range : 16 <= base < 2 ^ 48;
  cold_address_mapped : accessible S64 gp s = true;
  cold_lower_mapped : accessible S64 (gp+8) s = true;
  cold_address_empty : read_at S64 (bytes s) gp = 0;
  cold_lower_empty : read_at S64 (bytes s) (gp+8) = 0
}.

Definition cold_load s := set_reg S64 RAX 0 s.
Definition cold_pair s := set_reg S64 RDX 0 (cold_load s).
Definition cold_branch s h := set_flags h (binary_flags BTest S64 0 0) (cold_pair s).

Lemma initial_loads d rt gp base s h :
  cold_cache d rt gp base s ->
  procedure_step rt h (ins "mov" "q" [rip (local_cache d);reg "rax"]) s =
      Some (Continue None,cold_load s) /\
  procedure_step rt h (ins "mov" "q" [rip_plus (local_cache d) 8;reg "rdx"]) (cold_load s) =
      Some (Continue None,cold_pair s).
Proof.
  intros [G _ [A B] _ M N L R].
  assert (Range : (0 <=? gp) && (0 <=? 0) && (gp+0+8 <=? size_modulus S64) = true)
    by (rewrite !andb_true_iff, !Z.leb_le; lia).
  assert (Range' : (0 <=? gp) && (0 <=? 8) && (gp+8+8 <=? size_modulus S64) = true)
    by (rewrite !andb_true_iff, !Z.leb_le; lia).
  change (accessible S64 (gp+8) (cold_load s) = true) in N.
  cbn [ins rip rip_plus reg procedure_step rip_word]. unfold linked_word.
  rewrite G, Range, Range', Z.add_0_r, M, N, L.
  change (read_at S64 (bytes (cold_load s)) (gp+8) = 0) in R. now rewrite R.
Qed.

Definition init_test h s := set_flags h (binary_flags BTest S8 (get_reg S8 RAX s) 1) s.
Definition init_completed s := (Z.land (get_reg S8 RAX s) 1 =? 0).

Lemma initialization_test rt h s :
  procedure_step rt h (ins "test" "b" [imm 1;reg "al"]) s =
    Some (Continue None,init_test h s).
Proof. reflexivity. Qed.

Lemma initialization_branch rt h s first name :
  procedure_step rt h (ins0 "jz" [sym name]) (init_test first s) =
    Some (Continue (if init_completed s then Some name else None),init_test first s).
Proof. reflexivity. Qed.
