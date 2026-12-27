(** A byte load can use any offset inside a checked word.
    We follow the [[validator]]'s choice through ordinary
    allocation to the exact memory operand. The stored
    constant can change the number of preceding instructions. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Abi Layout Emit Regs Checks Compile Amd64Word
  Amd64Machine Amd64Step Amd64Flow Amd64Procedure Amd64LoopAttempt
  Amd64NativeReuseSetup Amd64NativeReuse Amd64NativeReuseSites Amd64NativeTransfer
  Amd64ReusePosition Amd64StaticUsesMap Amd64RawAuthorityExamples Amd64ByteFamily
  Amd64CursorPermission Amd64CursorTransfer.
From Nanofil Require Import IRNotation.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The input to the byte load

    The live check covers the entire store. The load
    asks for one byte with read permission. In particular
    it needs no other checks to justify its bounds. *)

Definition word_fact :=
  mkFact (TAtom "chk0") (Tmp (TAtom "p")) 0 8 Write 1.

Definition byte_read d :=
  ir{ %"y" : W = (RawLoad (LdNarrow Ub) d) %"chk0" }.

Definition byte_next d :=
  ir_blk{ @"next":
    %"a" = %"p" +p #d;
    %"y" : W = (RawLoad (LdNarrow Ub) d) %"chk0"
    => ret %"y" }.

Definition byte_choice d :=
  ALoad (TAtom "y") W (LdNarrow Ub) d (AtValue (Tmp (TAtom "p"))).

Definition byte_steps em d := reuse_offset em (Tmp (TAtom "p")) (byte_choice d).

Theorem byte_witness n d :
  0 <= d < 8 ->
  cursor_witness (byte_ir n d) (byte_function n d) (byte_next d) 1 = Some (word_fact,[]).
Proof. intro Range. each_byte d Range. all: vm_compute; reflexivity. Qed.

(** The two store forms differ by a move that materializes
    the constant. We retain the line of the address setup
    even when this move shifts the rest of the block. *)
Definition byte_first form := (29 + List.length (store_lines form))%nat.

Definition byte_info sy f d :=
  match lower_function sy f with
  | Some pl =>
      match cursor_emitter sy f pl with
      | Some em => Some (reuse_reg em (Tmp (TAtom "p")),
          slot (reuse_context em) (KLower (KTmp (TAtom "p"))),
          option_map fst (located_lines sy f pl 1 1),byte_steps em d)
      | None => None
      end
  | None => None
  end.

Definition byte_position n d := byte_info (byte_sy n d) (byte_function n d) d.

Lemma byte_position_known n d :
  0 <= d < 8 ->
  byte_position n d = Some (Some HR10,Some 32,Some (byte_first (choose_store n)),1%nat).
Proof.
  intro Range. each_byte d Range.
  all: lazy -[integer_immediate load_const_reg choose_store byte_first
        byte_sy lines_reach_safepoint rentry_lines rexc_exit_lines
        rcheck_fail_block not_function_block runreachable_block
        EmitObject.function_object_lines origins unreachable_message
        ins]; unfold choose_store;
    destruct (integer_immediate false n) as [v|] eqn:Imm;
    [vm_compute; reflexivity
    |rewrite (materialize_wide n Imm); generalize (signed_literal n);
     intro i; vm_compute; reflexivity].
Qed.

(** ## Every attempt at the selected load

    We state the result for an arbitrary block with this
    byte load at its second instruction. This also covers
    a block that keeps other integer values live and spills
    the pointer. *)

Definition byte_visits code first em d :=
  forall rt hs entry s n v,
    arrives rt hs entry code s n (first + byte_steps em d)%nat v ->
    cursor_visit rt hs entry code s first em (byte_choice d) (TAtom "p") word_fact []
      (XLoad (LdNarrow Ub)) d Read S8 n v.

Theorem byte_selected sy md f pl code b rest first em d :
  valid md = Some true -> In (IFunc f) md ->
  nth_error (fn_blocks f) 1 = Some b ->
  skipn 1 (b_insts b) = byte_read d :: rest ->
  pending_check (b_insts b) 1 = None ->
  cursor_witness md f b 1 = Some (word_fact,[]) ->
  lower_function sy f = Some pl -> setjmp_func f = false ->
  function_code_allocated sy f pl = Some code ->
  cursor_emitter sy f pl = Some em ->
  option_map fst (located_lines sy f pl 1 1) = Some first ->
  reuse_emission f pl em /\ byte_visits code first em d.
Proof.
  intros Valid Fn Block Here Pending Witness Lower Ordinary Emit Context Location.
  assert (Raw : Validate.raw_access (byte_read d) =
    Some (TAtom "chk0",XLoad (LdNarrow Ub),d,Read)) by reflexivity.
  pose proof (cursor_site_selected sy md f pl code 1 b 1 _ _ _ _ _ _ _ _
    Valid Fn Block Here Pending Raw Witness Lower ltac:(now rewrite Ordinary)) as Site.
  destruct (cursor_scalar sy md f pl code 1 b 1 _ _ _ _ _ _ word_fact []
    (TAtom "p") em (byte_choice d) first S8
    Here Raw Witness Site eq_refl Context Location eq_refl eq_refl)
    as (Used & _ & Visits).
  exact (conj Used Visits).
Qed.

Local Lemma byte_layout sy f d code first :
  setjmp_func f = false -> item_code_allocated sy (IFunc f) = Some code ->
  byte_info sy f d = Some (Some HR10,Some 32,Some first,1%nat) ->
  exists pl em,
    lower_function sy f = Some pl /\
    function_code_allocated sy f pl = Some code /\
    cursor_emitter sy f pl = Some em /\
    option_map fst (located_lines sy f pl 1 1) = Some first /\
    reuse_reg em (Tmp (TAtom "p")) = Some HR10 /\
    slot (reuse_context em) (KLower (KTmp (TAtom "p"))) = Some 32 /\
    byte_steps em d = 1%nat.
Proof.
  intro Ordinary. unfold byte_info, item_code_allocated. rewrite Ordinary.
  destruct (lower_function sy f) as [pl|] eqn:Lower; [|discriminate].
  destruct (cursor_emitter sy f pl) as [em|] eqn:Context; [|discriminate 2].
  intros Emit Position. injection Position as Reg Slot At Steps.
  exists pl,em. exact (conj eq_refl (conj Emit (conj Context
    (conj At (conj Reg (conj Slot Steps)))))).
Qed.

(** The proof follows the real paths to the instruction.
    It still requires a representation of the pointer at
    the address setup to grant permission for that visit. *)
Theorem byte_family_cursor n d :
  let sy := byte_sy n d in
  let f := byte_function n d in
  let form := choose_store n in
  let code := byte_template form d in
  let first := byte_first form in
  0 <= d < 8 ->
  exists pl em,
    lower_function sy f = Some pl /\
    function_code_allocated sy f pl = Some code /\
    cursor_emitter sy f pl = Some em /\
    option_map fst (located_lines sy f pl 1 1) = Some first /\
    reuse_reg em (Tmp (TAtom "p")) = Some HR10 /\
    slot (reuse_context em) (KLower (KTmp (TAtom "p"))) = Some 32 /\
    byte_steps em d = 1%nat /\
    reuse_emission f pl em /\ byte_visits code first em d.
Proof.
  intros sy f form code first Range.
  destruct (byte_layout sy f d code first eq_refl
    (byte_emission n d Range) (byte_position_known n d Range))
    as (pl & em & Lower & Emit & Context & At & Reg & Slot & Steps).
  exists pl,em. split; [exact Lower|]. split; [exact Emit|].
  split; [exact Context|]. split; [exact At|]. split; [exact Reg|].
  split; [exact Slot|]. split; [exact Steps|].
  exact (byte_selected sy (byte_ir n d) f pl code (byte_next d) [] first em d
    (byte_valid _ _ Range) (or_introl eq_refl) eq_refl eq_refl eq_refl
    (byte_witness n d Range) Lower eq_refl Emit Context At).
Qed.

(** Altering the IR displacement to either neighboring
    byte outside the word defeats the witness lookup. *)
Example byte_outside n :
  cursor_witness (byte_ir n 8) (byte_function n 8) (byte_next 8) 1 = None /\
  cursor_witness (byte_ir n (-1)) (byte_function n (-1)) (byte_next (-1)) 1 = None.
Proof. vm_compute. now split. Qed.
