(** We ask what the ordinary register allocator emits
    when a store and a load share a [[proof]] across a
    block boundary. The first block stores a constant.
    The second reads one of the bytes it wrote.

    The constant matters to the emitter. Some constants
    fit in a store instruction. For the others, AMD64
    needs another register and the following instructions
    move one position further down the file. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Abi Layout Emit Regs Checks Compile Amd64Compiled
  Amd64Word Amd64Machine Amd64Asm Amd64AuditWorld Amd64AuditInterface
  Amd64RawAuthorityExamples.
From Nanofil Require Import IRNotation.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The input to lowering

    The [[check]] permits an eight-byte write. The
    load names exactly the same evidence, including
    when its displacement differs from the store's. *)

Definition byte_function n d :=
  ir_fn{ "export" "read_byte"(P %"p") -> (RClass W) {
    @"entry":
      %"chk0" : A = (Check 0 8 Write 1) %"p";
      store Wl [%"chk0" + 0] <- #n
      => goto "next";
    @"next":
      %"a" = %"p" +p #d;
      %"y" : W = (RawLoad (LdNarrow Ub) d) %"chk0"
      => ret %"y"
  } }.

Definition byte_ir n d := [IFunc (byte_function n d)].
Definition byte_sy n d := module_symbols (byte_ir n d).

Example original_function : byte_function 305419896 3 = checked_byte.
Proof. reflexivity. Qed.

Definition byte_lower n d :=
  item_code_allocated (byte_sy n d) (IFunc (byte_function n d)).

(** ## The two store sequences

    AMD64 sign-extends the immediate in a quadword store.
    A constant outside the signed 32-bit range needs a
    full-width move first. Both forms use the address
    already in [%rax]. *)

Inductive store_form :=
| ShortStore (i : Z)
| WideStore (i : Z).

Definition signed_literal n :=
  let u := n mod two64 in if u >=? two63 then u - two64 else u.

Definition choose_store n :=
  match integer_immediate false n with
  | Some i => ShortStore i
  | None => WideStore (signed_literal n)
  end.

Definition fits_store form :=
  match form with
  | ShortStore i => immediate_fits S64 i
  | WideStore i => wide_immediate_fits i
  end.

Definition store_lines form :=
  match form with
  | ShortStore i => [ins "mov" "q" [imm i; mem 0 "rax"]]
  | WideStore i =>
      [ins "movabs" "q" [imm i; reg "rdx"];
       ins "mov" "q" [reg "rdx"; mem 0 "rax"]]
  end.

Lemma signed_literal_range n :
  -two63 <= signed_literal n < two63.
Proof.
  unfold signed_literal.
  pose proof (Z.mod_pos_bound n two64 ltac:(unfold two64; lia)) as Bounds.
  destruct (n mod two64 >=? two63) eqn:High.
  - apply Z.geb_le in High. unfold two63,two64 in *. lia.
  - rewrite Z.geb_leb, Z.leb_gt in High. unfold two63,two64 in *. lia.
Qed.

Lemma store_fits n : fits_store (choose_store n) = true.
Proof.
  unfold choose_store, integer_immediate. fold (signed_literal n).
  destruct ((-two31 <=? signed_literal n) && (signed_literal n <=? two31 - 1)) eqn:Fit.
  - rewrite andb_true_iff, !Z.leb_le in Fit.
    change (((-two31 <=? signed_literal n) && (signed_literal n <? two31)) = true).
    rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. lia.
  - pose proof (signed_literal_range n) as Range.
    change (((-two63 <=? signed_literal n) && (signed_literal n <? two64)) = true).
    rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. unfold two64,two63 in *. lia.
Qed.

Lemma materialize_wide n :
  integer_immediate false n = None ->
  load_const_reg n false "rdx" "edx" =
    [ins "movabs" "q" [imm (signed_literal n); reg "rdx"]].
Proof.
  unfold integer_immediate, load_const_reg. fold (signed_literal n).
  destruct ((-two31 <=? signed_literal n) && (signed_literal n <=? two31 - 1)) eqn:Fit;
    [discriminate|].
  intros _. rewrite andb_false_iff, !Z.leb_gt in Fit.
  destruct ((0 <=? signed_literal n) && (signed_literal n <? two31)) eqn:Lo.
  - rewrite andb_true_iff, Z.leb_le, Z.ltb_lt in Lo. lia.
  - destruct ((-two31 <=? signed_literal n) && (signed_literal n <? 0)) eqn:Hi.
    + rewrite andb_true_iff, Z.leb_le, Z.ltb_lt in Hi. lia.
    + reflexivity.
Qed.

(** ## The layout of the emitted file

    The store begins at the same line for every byte
    displacement. We obtain the surrounding instructions
    from the ordinary compiler for a zero store. *)

Definition zero_code d :=
  match byte_lower 0 d with Some code => code | None => [] end.

Definition byte_template form d :=
  firstn 27 (zero_code d) ++ store_lines form ++ skipn 28 (zero_code d).

Lemma byte_range d :
  0 <= d < 8 -> d = 0 \/ d = 1 \/ d = 2 \/ d = 3 \/ d = 4 \/ d = 5 \/ d = 6 \/ d = 7.
Proof. lia. Qed.

Ltac each_byte d Range :=
  destruct (byte_range d Range) as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]].

(** We reduce lowering until we see the immediate selection.
    This leaves the literal symbolic even when the remaining
    instructions and labels are fully determined. The function
    calls no one and needs no data symbol, so the surrounding
    module can supply any symbol table. *)
Theorem byte_emission_symbols sy n d :
  0 <= d < 8 ->
  item_code_allocated sy (IFunc (byte_function n d)) = Some (byte_template (choose_store n) d).
Proof.
  intro Range. each_byte d Range.
  all: lazy -[integer_immediate load_const_reg choose_store byte_template
        lines_reach_safepoint rentry_lines rexc_exit_lines
        rcheck_fail_block not_function_block runreachable_block
        EmitObject.function_object_lines origins unreachable_message
        ins]; unfold choose_store;
    destruct (integer_immediate false n) as [v|] eqn:Imm;
    [vm_compute; reflexivity
    |rewrite (materialize_wide n Imm); generalize (signed_literal n);
     intro i; vm_compute; reflexivity].
Qed.

Corollary byte_emission n d :
  0 <= d < 8 -> byte_lower n d = Some (byte_template (choose_store n) d).
Proof. apply byte_emission_symbols. Qed.

(** ## The validator and the caller

    Every displacement in this range reuses the first check.
    The same argument supplies the capability in both layouts.
    The store can change the length of the code without changing
    the frame or the entry label. *)

Theorem byte_valid n d :
  0 <= d < 8 -> valid (byte_ir n d) = Some true.
Proof.
  intro Range. each_byte d Range. all: vm_compute; reflexivity.
Qed.

Definition byte_entry := "pizlonatedFIP1066_read_byte".
Definition byte_bounds := CallBounds 72 [RCX].
Definition byte_interface n d :=
  function_interface (byte_sy n d) (byte_function n d).

Lemma byte_caller_symbols sy n d :
  0 <= d < 8 ->
  option_map (fun spec => (bounds spec, symbol spec)) (function_interface sy (byte_function n d))
    = Some (byte_bounds,byte_entry).
Proof.
  intro Range. each_byte d Range. all: vm_compute; reflexivity.
Qed.

Corollary byte_caller n d :
  0 <= d < 8 ->
  option_map (fun spec => (bounds spec, symbol spec)) (byte_interface n d)
    = Some (byte_bounds,byte_entry).
Proof. apply byte_caller_symbols. Qed.

Theorem byte_module_emission n d :
  0 <= d < 8 ->
  force_pieces (module_code_allocated (byte_ir n d)) =
  Some [[byte_template (choose_store n) d]; []; [EmitModule.end_lines]].
Proof.
  intro Range. cbn [force_pieces module_code_allocated byte_ir all_some map app].
  unfold item_piece_allocated. fold (byte_sy n d). fold (byte_lower n d).
  rewrite (byte_emission n d Range). reflexivity.
Qed.
