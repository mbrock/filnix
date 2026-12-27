(** Given a [[raw-access|raw access]] in the final IR, which
    instructions implement it, and which check applies to
    them? We compute the start line of the implementation
    and recover the evidence for that very occurrence. This
    includes repeated accesses and unreachable blocks.

    A heap check guards a single operand. A local check uses
    the size of a named frame object. An access without an
    adjacent test uses the pointer in a live fact and needs
    earlier visits that justify its range. *)

From Stdlib Require Import List ZArith.
From Nanofil Require Import Term Maps Syntax.
From Nanofil Require Validate.
From Backend Require Import Asm Plan Abi Layout Emit Regs Compile Amd64Checks
  Amd64ReusedCheck Amd64ReusePosition Amd64Compiled Amd64LoopGuard Amd64NativeSite
  Amd64LocalAccess Amd64StaticUsesKinds Amd64StaticUsesMap Amd64StaticUsesMappedReuse
  Amd64StaticUsesMappedHeap Amd64StaticUsesMappedLocal.
Import ListNotations.
Local Open Scope list_scope.

(** ## The three ways to authorize an access

    Each constructor identifies the lines in the selected
    function and gives the corresponding operand theorems.
    The two paired cases retain the exact test that precedes
    the access, before preparation changes scheduled checks. *)

Inductive mapped_access sy md f pl code ordinal b k raw rest q x off need : Prop :=
| PairedHeap j test v side n r al :
    pending_check (b_insts b) k = Some test ->
    k = S j -> skipn j (b_insts b) = test :: raw :: rest ->
    heap_test q v n r al side test ->
    off = 0%Z -> supported_check n al -> covers_operand x need n r al ->
    mapped_heap sy f pl code ordinal b k raw q v side n r al x need ->
    mapped_access sy md f pl code ordinal b k raw rest q x off need
| PairedLocal j id start n r al :
    let test := Let q A (CheckLocal id start n r al) [] in
    pending_check (b_insts b) k = Some test ->
    k = S j -> skipn j (b_insts b) = test :: raw :: rest ->
    off = 0%Z -> local_parameters start n al -> covers_operand x need n r al ->
    mapped_local sy f pl code ordinal b k raw q id start n r al x need ->
    mapped_access sy md f pl code ordinal b k raw rest q x off need
| ReusedProof :
    pending_check (b_insts b) k = None ->
    standalone_kind raw q x off need ->
    mapped_reuse sy md f pl code ordinal b k raw q x off need ->
    mapped_access sy md f pl code ordinal b k raw rest q x off need.

Theorem mapped_position sy md f pl code ordinal b k raw rest q x off need :
  Validate.valid md = Some true -> In (IFunc f) md ->
  nth_error (fn_blocks f) ordinal = Some b ->
  skipn k (b_insts b) = raw :: rest ->
  Validate.raw_access raw = Some (q,x,off,need) ->
  lower_function sy f = Some pl ->
  (if setjmp_func f then Some (Emit.function_code false pl) else function_code_allocated sy f pl)
    = Some code ->
  positioned_use sy md f pl code ordinal b k raw q /\
  mapped_access sy md f pl code ordinal b k raw rest q x off need.
Proof.
  intros Valid Fn Block Here Raw Lower Emit. pose proof (nth_error_In _ _ Block) as Member.
  destruct (classified_native_position _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Valid Fn Block Here Raw Lower Emit) as (Position & Class).
  split; [exact Position|].
  destruct Class as [(test & j & Pending & Index & Before & _ & Shape & _)|(Pending & Reuse)].
  - destruct Shape as [(v & n & r & al & side & Test)|(id & start & n & r & al & ->)].
    + destruct (heap_position sy md f pl code ordinal b k raw rest q x off need test v side n r al
        Valid Fn Member Here Raw Pending Test Position) as (Zero & Size & Covers & Heap).
      eapply PairedHeap; eassumption.
    + destruct (local_position sy md f pl code ordinal b k raw rest q id start n r al x off need
        Valid Fn Member Here Raw Pending Lower Emit Position) as (Zero & Size & Covers & Local).
      eapply PairedLocal; eassumption.
  - apply ReusedProof; [exact Pending| |exact Reuse].
    exact (standalone_supported _ _ _ _ _ _ _ _ _ _ Valid Fn Member Here Raw Pending).
Qed.

(** ## All functions in the final module

    The ordinal of a function identifies its output piece.
    Inside that piece, block and instruction ordinals select
    the access. The ordinals count from zero. *)

Definition mapped_positions md outputs :=
  forall item f,
    let sy := module_symbols md in
    nth_error md item = Some (IFunc f) ->
    exists pl code,
      nth_error outputs item = Some [code] /\
      lower_function sy f = Some pl /\
      (if setjmp_func f then Some (Emit.function_code false pl)
       else function_code_allocated sy f pl) = Some code /\
      forall ordinal b k raw rest q x off need,
        nth_error (fn_blocks f) ordinal = Some b ->
        skipn k (b_insts b) = raw :: rest ->
        Validate.raw_access raw = Some (q,x,off,need) ->
        positioned_use sy md f pl code ordinal b k raw q /\
        mapped_access sy md f pl code ordinal b k raw rest q x off need.

Theorem validated_mapped_positions md outputs :
  Validate.valid md = Some true ->
  force_pieces (module_code_allocated md) = Some outputs ->
  mapped_positions md outputs.
Proof.
  intros Valid Forced item f sy Item.
  destruct (emitted_function_piece _ _ _ _ Forced Item) as (pl & code & Lower & Emit & Piece).
  exists pl,code. split; [exact Piece|]. split; [exact Lower|]. split; [exact Emit|].
  intros ordinal b k raw rest q x off need Block Here Raw.
  exact (mapped_position sy md f pl code ordinal b k raw rest q x off need
    Valid (nth_error_In _ _ Item) Block Here Raw Lower Emit).
Qed.
