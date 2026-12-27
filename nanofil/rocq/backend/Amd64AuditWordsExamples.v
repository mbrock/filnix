(** These examples follow the register allocator's save
    and restore instructions through the procedure audit.
    We also change individual stores to test which facts
    the audit discards and which writes it rejects.

    We focus on straight runs of instructions here. The
    tests use the procedure decoder, the memory permission
    check and the update of register and stack words. *)

From Stdlib Require Import List String ZArith.
From Backend Require Import Asm Layout Emit Regs Amd64Word Amd64Machine
  Amd64Step Amd64AuditWorld Amd64AuditState Amd64AuditClaims Amd64AuditDecode
  Amd64AuditRegisters Amd64AuditEffect Amd64AuditPermit Amd64AuditWords.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Saving the input registers

    A push saves the old frame pointer. We reserve eight
    more bytes for the thread pointer and ask the allocator
    to place all five callee saves after it. *)

Local Definition bounds := CallBounds 56 [].
Local Definition saves := fst (place_callee_saves callee_saved_hregs 8 []).

Local Definition entry :=
  [ins "push" "q" [reg "rbp"];
   ins "mov" "q" [reg "rsp"; reg "rbp"];
   ins "sub" "q" [imm 48; reg "rsp"]] ++
  callee_save_stores saves ++
  [ins "mov" "q" [reg "rdi"; mem (-8) "rbp"]].

Local Definition next a op :=
  match touches op with
  | Operand addr n need =>
      match check_operand bounds (Knowledge a []) op addr n need with
      | Some stack => Some (update_words op stack a)
      | None => None
      end
  | Registers => Some (update_words op None a)
  | IndexedRead _ _ | IndexedWrite _ _ | Helper _ => None
  end.

Local Fixpoint inspect (code : list line) (a : facts) : option facts :=
  match code with
  | [] => Some a
  | l :: rest =>
      match audit_decode l with
      | Some op =>
          match next a op with
          | Some b => inspect rest b
          | None => None
          end
      | None => None
      end
  end.

Example entry_records_all_saves :
  option_map slots (inspect entry initial_facts) =
    Some [(-16,Origin RDI 0); (-56,Origin R15 0); (-48,Origin R14 0);
          (-40,Origin R13 0); (-32,Origin R12 0); (-24,Origin RBX 0);
          (-8,Origin RBP 0)].
Proof. vm_compute. reflexivity. Qed.

Example stack_and_frame_pointers :
  option_map (fun a => (known_reg a RSP, known_reg a RBP)) (inspect entry initial_facts) =
    Some (Some (Origin RSP (-56)),Some (Origin RSP (-8))).
Proof. vm_compute. reflexivity. Qed.

(** ## Reloading saved words

    We clear all five registers before restoring them.
    This forces the analysis to recover the input words
    from their slots. The return instruction advances the
    stack pointer past the caller's return address. *)

Local Definition clear_callee :=
  map (fun r => ins "xor" "q" [reg (hreg64 r); reg (hreg64 r)]) callee_saved_hregs.

Local Definition restored code :=
  inspect (entry ++ clear_callee ++ code ++ callee_save_restores saves ++ leave_ret) initial_facts.

Local Definition observed a := map (known_reg a) [RBX; R12; R13; R14; R15; RSP].

Example cleared_registers :
  option_map observed (inspect (entry ++ clear_callee) initial_facts) =
    Some [None; None; None; None; None; Some (Origin RSP (-56))].
Proof. vm_compute. reflexivity. Qed.

Example restored_registers :
  option_map observed (restored []) =
    Some [Some (Origin RBX 0); Some (Origin R12 0); Some (Origin R13 0);
          Some (Origin R14 0); Some (Origin R15 0); Some (Origin RSP 8)].
Proof. vm_compute. reflexivity. Qed.

(** A two-byte write straddles the last byte of the R12
    slot and the first byte of the RBX slot. The remaining
    three saves still recover their original values. *)

Example two_partial_overlaps :
  option_map observed (restored [ins "mov" "w" [imm 0; mem (-17) "rbp"]]) =
    Some [None; None; Some (Origin R13 0); Some (Origin R14 0);
          Some (Origin R15 0); Some (Origin RSP 8)].
Proof. vm_compute. reflexivity. Qed.

(** A word store through the stack pointer replaces the
    last save. The reload uses the frame pointer to reach
    the same slot. *)

Example replaced_via_stack_pointer :
  option_map observed (restored [ins "mov" "q" [reg "rdx"; mem 0 "rsp"]]) =
    Some [Some (Origin RBX 0); Some (Origin R12 0); Some (Origin R13 0);
          Some (Origin R14 0); Some (Origin RDX 0); Some (Origin RSP 8)].
Proof. vm_compute. reflexivity. Qed.

(** A ten-byte floating-point store covers the last save
    completely and reaches two bytes into its neighbor. *)

Example extended_store :
  option_map observed (restored [ins "fstp" "t" [mem 0 "rsp"]]) =
    Some [Some (Origin RBX 0); Some (Origin R12 0); Some (Origin R13 0);
          None; None; Some (Origin RSP 8)].
Proof. vm_compute. reflexivity. Qed.

(** The exchange might leave memory unchanged. We have
    to forget the old word because it can also succeed. *)

Example conditional_exchange :
  option_map observed (restored [ins "lock cmpxchg" "q" [reg "rdx"; mem 0 "rsp"]]) =
    Some [Some (Origin RBX 0); Some (Origin R12 0); Some (Origin R13 0);
          Some (Origin R14 0); None; Some (Origin RSP 8)].
Proof. vm_compute. reflexivity. Qed.

(** ## Frame boundaries and calls

    We test the first byte below the reserved stack area
    and the first byte of the return address. Both writes
    fail the permission check, although a read of the
    return address itself is valid. *)

Local Definition byte_store d base := ins "mov" "b" [imm 0; mem d base].

Example last_byte_and_return_address :
  option_map (fun _ => true) (restored [byte_store 7 "rbp"]) = Some true /\
  restored [byte_store 8 "rbp"] = None /\
  restored [byte_store (-1) "rsp"] = None.
Proof. vm_compute. repeat split. Qed.

(** Copying the frame pointer to a payload register does
    not grant a payload write into the stack. *)

Example no_payload_write_into_stack :
  let copy := ins "mov" "q" [reg "rbp"; reg "rax"] in
  option_map (fun _ => true) (restored [copy; byte_store (-8) "rbp"]) = Some true /\
  audit_decode (byte_store (-8) "rax") = Some (Immediate S8 0 (mkAddress RAX (-8))) /\
  restored [copy; byte_store (-8) "rax"] = None.
Proof. vm_compute. repeat split. Qed.

(** Suppose a helper preserves the stack slots and the
    callee-saved registers. The call forgets the origins in
    RDI and RSI, but the thread pointer still has
    a saved copy in the frame. *)

Local Definition after_helper a := update_words (Invoke "helper") None a.

Example helper_and_saved_thread :
  option_map (fun a =>
    let b := after_helper a in
    (known_reg b RDI, known_reg b RSI, known_reg b RBX, known_slot b (-16)))
    (inspect entry initial_facts) =
    Some (None,None,Some (Origin RBX 0),Some (Origin RDI 0)).
Proof. vm_compute. reflexivity. Qed.
