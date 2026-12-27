(** A native pointer load can read several words before it
    reaches the address in the object. The first is a header
    word that points to the [[aux|shadow array]]. If the array
    exists, the code reads the entry at the same byte offset
    as the address. An odd entry points to a [[box]] whose
    second word supplies the [[lower]] bound.

    We calculate the addresses for this particular machine.
    The code uses arithmetic modulo the word size, even if a
    corrupt header supplies the base of the array. *)

From Stdlib Require Import String List ZArith Bool Lia.
From Nanofil Require Import Term Syntax.
From Backend Require Import Asm Plan Layout EmitInst Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Checks Amd64Flow Amd64Aux Amd64Shadow
  Amd64Procedure Amd64LoopPointerLoad.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Addresses and results

    We compute each address from the two input registers and
    the byte map at the start of the load. A separate condition
    records that the machine could read every word it used. *)

Definition aux_field w := effective_address (mkAddress RCX (-8)) w.
Definition aux_word w := read_at S64 (bytes w) (aux_field w).
Definition array_pointer w := aux_word w mod 2 ^ 48.
Definition slot_delta w := get_reg S64 RAX w - get_reg S64 RCX w.
Definition slot_pointer w := wrap S64 (array_pointer w + slot_delta w).
Definition entry_word w := read_at S64 (bytes w) (slot_pointer w).
Definition direct_entry w := entry_word w mod 2 =? 0.
Definition box_pointer w := wrap S64 (entry_word w - 1 + 8).

Definition resolved_lower w :=
  if array_pointer w =? 0 then 0
  else if direct_entry w then entry_word w
  else read_at S64 (bytes w) (box_pointer w).

Definition saw_header w := accessible S64 (aux_field w) w = true.
Definition has_array w := saw_header w /\ (array_pointer w =? 0) = false.
Definition saw_entry w := has_array w /\ accessible S64 (slot_pointer w) w = true.
Definition has_box w := saw_entry w /\ direct_entry w = false.

Definition lookup_mapped w :=
  saw_header w /\
  if array_pointer w =? 0 then True
  else accessible S64 (slot_pointer w) w = true /\
       if direct_entry w then True else accessible S64 (box_pointer w) w = true.

(** ## The value in the scratch register

    We number lines starting at the first header read. Each
    condition describes the state before that line runs. All
    three paths meet at line 15 with the lower bound in [%rsi]. *)

Definition resolved w v :=
  lookup_mapped w /\ get_reg S64 RSI v = resolved_lower w.

Local Open Scope nat_scope.

Definition read_stage i w v :=
  match i with
  | 0 => True
  | 1 => saw_header w /\ get_reg S64 RDX v = aux_word w
  | 2 => saw_header w /\ get_reg S64 RDX v = aux_word w /\
         get_reg S64 RSI v = aux_pointer_mask
  | 3 => saw_header w /\ get_reg S64 RDX v = array_pointer w /\
         flags v ZF = (array_pointer w =? 0)%Z
  | 4 => has_array w /\ get_reg S64 RDX v = array_pointer w
  | 5 => has_array w /\ get_reg S64 RDX v = array_pointer w /\
         get_reg S64 RSI v = get_reg S64 RAX w
  | 6 => has_array w /\ get_reg S64 RDX v = array_pointer w /\
         get_reg S64 RSI v = wrap S64 (slot_delta w)
  | 7 => saw_entry w /\ get_reg S64 RSI v = entry_word w
  | 8 => saw_entry w /\ get_reg S64 RSI v = entry_word w /\
         flags v ZF = direct_entry w
  | 9 => has_box w /\ get_reg S64 RSI v = entry_word w
  | 10 => has_box w /\ get_reg S64 RSI v = wrap S64 (entry_word w - 1)
  | 11 => resolved w v
  | 13 => saw_header w /\ (array_pointer w =? 0)%Z = true
  | 14 | 15 => resolved w v
  | _ => False
  end.

(** We only need to follow jumps that stay inside the
    sequence. The two labels precede the instruction that
    clears a missing lower bound and the address load. *)
Definition read_successor cx b index i dst j :=
  match dst with
  | None => j = S i
  | Some name =>
      (name = local_label cx b index "nolower" /\ j = 13) \/
      (name = local_label cx b index "have" /\ j = 15)
  end.

Lemma distinct_read_labels cx b index :
  local_label cx b index "nolower" <> local_label cx b index "have".
Proof.
  intro Same. assert (Diff := local_label_eqb cx b index "nolower" "have").
  now rewrite Same, String.eqb_refl in Diff.
Qed.

(** ## The instruction that reads a word

    Each of the four reads has a specific destination register.
    The indexed move reads the old index in [%rsi] before
    replacing it with the shadow entry. *)

Inductive read_part := HeaderPart | ArrayPart | BoxPart | AddressPart.

Definition read_offset part :=
  match part with
  | HeaderPart => 0 | ArrayPart => 6 | BoxPart => 10 | AddressPart => 15
  end.

Definition read_instruction part :=
  match part with
  | HeaderPart => ins "mov" "q" [mem (-8) "rcx"; reg "rdx"]
  | ArrayPart => ins "mov" "q" [mem_index 0 "rdx" "rsi"; reg "rsi"]
  | BoxPart => ins "mov" "q" [mem 8 "rsi"; reg "rsi"]
  | AddressPart => ins "mov" "q" [mem 0 "rax"; reg "rax"]
  end.

Definition read_register part :=
  match part with HeaderPart => RDX | AddressPart => RAX | _ => RSI end.

Local Open Scope Z_scope.

Definition read_operand part v :=
  match part with
  | HeaderPart => aux_field v
  | ArrayPart => wrap S64 (get_reg S64 RDX v + get_reg S64 RSI v)
  | BoxPart => effective_address (mkAddress RSI 8) v
  | AddressPart => get_reg S64 RAX v
  end.

Definition read_target part w :=
  match part with
  | HeaderPart => aux_field w
  | ArrayPart => slot_pointer w
  | BoxPart => box_pointer w
  | AddressPart => get_reg S64 RAX w
  end.

Definition pointer_word_step part v p :=
  if accessible S64 p v then
    Some (Continue None, set_reg S64 (read_register part) (read_at S64 (bytes v) p) v)
  else None.

Lemma read_instruction_step rt h part v :
  procedure_step rt h (read_instruction part) v =
    pointer_word_step part v (read_operand part v).
Proof.
  unfold pointer_word_step. destruct part.
  - cbn [read_instruction procedure_step ins]. unfold flow_step.
    cbn [check_step extra_step ins mem reg].
    change (decode_line _) with (Some (ILoad S64 (mkAddress RCX (-8)) RDX)).
    cbn [step read_operand aux_field]. destruct (accessible _ _ _); reflexivity.
  - change (procedure_step rt h _ v) with
      (match indexed_move false (LInt 0) "rdx" "rsi" "rsi" v with
       | Some (dst,t,[]) => Some (Continue dst,t) | _ => None end).
    unfold indexed_move. change (indexed_address _ _ _ _) with
      (Some (wrap S64 (wrap S64 (get_reg S64 RDX v + 0) + get_reg S64 RSI v))).
    change (sized_register _ _) with (Some RSI).
    rewrite Z.add_0_r, wrap_add_l. cbn [read_operand]. destruct (accessible _ _ _); reflexivity.
  - cbn [read_instruction procedure_step ins]. unfold flow_step.
    cbn [check_step extra_step ins mem reg].
    change (decode_line _) with (Some (ILoad S64 (mkAddress RSI 8) RSI)).
    cbn [step read_operand]. destruct (accessible _ _ _); reflexivity.
  - cbn [read_instruction procedure_step ins]. unfold flow_step.
    cbn [check_step extra_step ins mem reg].
    change (decode_line _) with (Some (ILoad S64 (mkAddress RAX 0) RAX)).
    cbn [step read_operand]. unfold effective_address.
    cbn [address_base address_displacement]. rewrite Z.add_0_r, wrap_small by apply get_reg_range.
    destruct (accessible _ _ _); reflexivity.
Qed.

Lemma read_operand_exact part w v :
  load_input v = load_input w -> read_stage (read_offset part) w v ->
  read_operand part v = read_target part w.
Proof.
  intros Same State. unfold load_input in Same. injection Same as Address Base Bytes Map.
  destruct part; cbn [read_offset read_stage] in State.
  - unfold read_operand, read_target, aux_field, effective_address.
    cbn [address_base address_displacement]. now rewrite Base.
  - destruct State as (_ & Array & Delta). unfold read_operand, read_target, slot_pointer.
    now rewrite Array, Delta, wrap_add_r.
  - destruct State as [_ Box]. unfold read_operand, read_target, box_pointer, effective_address.
    cbn [address_base address_displacement]. now rewrite Box, wrap_add_l.
  - exact Address.
Qed.

Lemma read_instruction_success rt h part w v dst t :
  load_input v = load_input w -> read_stage (read_offset part) w v ->
  procedure_step rt h (read_instruction part) v = Some (Continue dst,t) ->
  dst = None /\ accessible S64 (read_target part w) w = true /\
    get_reg S64 (read_register part) t = read_at S64 (bytes w) (read_target part w).
Proof.
  intros Same State Step. rewrite read_instruction_step, (read_operand_exact _ _ _ Same State) in Step.
  unfold load_input in Same. injection Same as Address Base Bytes Map.
  unfold pointer_word_step, accessible in Step. rewrite Bytes, Map in Step.
  destruct (all_mapped _ _ _) eqn:OK; [|discriminate].
  injection Step as <- <-. split; [reflexivity|]. split; [exact OK|].
  rewrite get_set_reg_same by reflexivity. apply wrap_small, read_at_range.
Qed.
