(** We change one instruction at a time in the emitted
    byte load procedures. Each replacement still allows
    safe memory access. It changes which pointer a
    register or spill slot contains.

    The ordinary procedure checker accepts these
    changes. The additional location checks detect
    exactly which expected equations have disappeared. *)

From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Machine
  Amd64AuditState Amd64AuditWorld Amd64AuditClaims Amd64AuditCheck Amd64AuditControl
  Amd64AuditInfer Amd64AuditRun Amd64AuditABI Amd64AuditABIRun Amd64AuditExamples
  Amd64Location Amd64LocationChoice Amd64LocationCheck Amd64LocationPressure Amd64LocationSpills
  Amd64ByteFamily Amd64ByteCertificate Amd64LocationByte.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Changes to the register allocation

    We compare the same two proposed homes in every
    run. The first result tests the procedure. The next
    two test the original and the displaced pointer. *)

Definition inspect_locations a code pc original displaced :=
  let table := infer_table 2 code byte_entry starts weaker (abi_transfer a code byte_context) common in
  (abi_table a code byte_entry byte_context table,
   locations_at table pc (hint_words original),
   locations_at table pc (hint_words displaced)).

Definition register_test code :=
  inspect_locations byte_bounds code 30 original_hint (displaced_hint 3).

Definition register_code := byte_template (choose_store 305419896) 3.

Example registers_agree :
  register_test register_code = (true,true,true).
Proof. vm_compute. reflexivity. Qed.

Example displaced_off_by_one :
  register_test (at_line register_code 29 (ins "lea" "q" [mem 4 "r10";reg "r11"])) =
    (true,true,false).
Proof. vm_compute. reflexivity. Qed.

Example changed_base_register :
  register_test (at_line register_code 29 (ins "lea" "q" [mem 1 "r10";reg "r10"])) =
    (true,false,false).
Proof. vm_compute. reflexivity. Qed.

Example lost_lower_word :
  register_test (at_line register_code 29 (ins "mov" "q" [reg "rax";mem (-32) "rbp"])) =
    (true,false,false).
Proof. vm_compute. reflexivity. Qed.

(** ## Changes to the spill slots

    We redirect the store of the temporary address.
    If we overwrite the original address, the byte
    load now adds three twice. Byte six remains inside
    the word, so the procedure still passes its check. *)

Definition spill_test code :=
  inspect_locations pressure_bounds code 45 pressure_hint pressure_delta.

Example spills_agree :
  spill_test pressure_code = (true,true,true).
Proof. vm_compute. reflexivity. Qed.

Example displaced_spill_off_by_one :
  spill_test (at_line pressure_code 43 (ins "add" "q" [imm 4;reg "rax"])) =
    (true,true,false).
Proof. vm_compute. reflexivity. Qed.

Example overwritten_address_slot :
  spill_test (at_line pressure_code 44 (ins "mov" "q" [reg "rax";mem (-16) "rbp"])) =
    (true,false,false).
Proof. vm_compute. reflexivity. Qed.

Example overwritten_lower_slot :
  spill_test (at_line pressure_code 44 (ins "mov" "q" [reg "rax";mem (-96) "rbp"])) =
    (true,false,false).
Proof. vm_compute. reflexivity. Qed.


(** ## Changing only the hints

    The machine equations alone cannot tell which
    temporary the allocator assigned. We keep the
    code and proposed values unchanged, but give
    them the other pointer's name or number. *)

Definition try_displaced h :=
  emit_locations 2 pressure_symbols pressure_byte [(45%nat,[h])].

Example displaced_number :
  let wrong := LocationHint (TAtom "h") 0 (TAtom "p") 0 (hint_words pressure_delta) in
  inspect_locations pressure_bounds pressure_code 45 pressure_hint wrong = (true,true,true) /\
  try_displaced wrong = None.
Proof. vm_compute. now split. Qed.

Example displaced_owner :
  let wrong := LocationHint (TAtom "p") 0 (TAtom "p") 0 (hint_words pressure_delta) in
  inspect_locations pressure_bounds pressure_code 45 pressure_hint wrong = (true,true,true) /\
  try_displaced wrong = None.
Proof. vm_compute. now split. Qed.
