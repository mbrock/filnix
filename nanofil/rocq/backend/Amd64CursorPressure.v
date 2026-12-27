(** The address and the [[lower]] word both live in
    the frame when seven integers compete for registers.
    We check the two distinct slots against the actual
    allocation and follow every attempt at the byte load. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Abi Layout Regs Checks Compile Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Frame Amd64Flow Amd64Procedure Amd64Compiled
  Amd64NativeReuseSetup Amd64StaticUsesLines Amd64StaticUsesMap
  Amd64AuditWorld Amd64AuditClaims Amd64AuditControl Amd64AuditInfer Amd64AuditABIRun
  Amd64AuditInterface Amd64AuditABI Amd64ByteFamily Amd64ByteCertificate
  Amd64NativeReuseSites Amd64ReusePosition
  Amd64Location Amd64LocationPressure Amd64LocationCheck
  Amd64CursorPermission Amd64CursorTransfer Amd64CursorLocation
  Amd64CursorByte Amd64CursorByteTransfer.
From Nanofil Require Import IRNotation.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The spilled pointer

    We recover the fact at the same instruction index
    as before. A move and an addition now prepare the
    address. The load uses the result at line 47. *)

Definition pressure_next :=
  ir_blk{ @"next":
    code (ir[
      %"h" = %"p" +p #3;
      %"y" : W = (RawLoad (LdNarrow Ub) 3) %"chk0" ] ++ seven_uses) => ret %"y" }.

Definition spill_bounds := CallBounds 136 [RCX].
Definition spill_hint := argument_hint (PmSlot 16) 96.
Definition spill_table :=
  infer_table 2 pressure_code byte_entry starts weaker
    (abi_transfer spill_bounds pressure_code byte_context) common.

Lemma pressure_witness :
  cursor_witness pressure_module pressure_byte pressure_next 1 = Some (word_fact,[]).
Proof. vm_compute. reflexivity. Qed.

Lemma spill_hint_checked :
  abi_table spill_bounds pressure_code byte_entry byte_context spill_table = true /\
  hint_summary pressure_symbols pressure_byte spill_table 45 spill_hint =
    Some (spill_bounds,byte_entry,true,true).
Proof. vm_compute. now split. Qed.

Lemma spill_setup :
  exists pl em,
    lower_function pressure_symbols pressure_byte = Some pl /\
    function_code_allocated pressure_symbols pressure_byte pl = Some pressure_code /\
    cursor_emitter pressure_symbols pressure_byte pl = Some em /\
    option_map fst (located_lines pressure_symbols pressure_byte pl 1 1) = Some 45%nat /\
    byte_steps em 3 = 2%nat.
Proof.
  assert (Shape :
    match lower_function pressure_symbols pressure_byte with
    | Some pl =>
      match function_code_allocated pressure_symbols pressure_byte pl,
            cursor_emitter pressure_symbols pressure_byte pl with
      | Some _, Some em =>
          option_map fst (located_lines pressure_symbols pressure_byte pl 1 1) = Some 45%nat /\
          byte_steps em 3 = 2%nat
      | _, _ => False
      end
    | None => False
    end) by (vm_compute; now split).
  unfold pressure_code.
  destruct (lower_function _ _) as [pl|] eqn:Lower; [|contradiction].
  destruct (function_code_allocated _ _ _) as [code|] eqn:Emit; [|contradiction].
  destruct (cursor_emitter _ _ _) as [em|] eqn:Selected; [|contradiction].
  exists pl,em. exact (conj eq_refl (conj Emit (conj Selected Shape))).
Qed.

(** The address comes from the slot sixteen bytes below
    the frame pointer. The lower word lies ninety-six bytes
    below it. On every visit both words still agree with
    the arguments passed to this procedure. *)
Theorem pressure_caller_transfer :
  caller_byte spill_bounds byte_entry pressure_code 45 2 (PmSlot 16) 96 3.
Proof.
  destruct spill_setup as (pl & em & Lower & Emit & Selected & Index & Steps).
  destruct (byte_selected pressure_symbols pressure_module pressure_byte pl pressure_code
    pressure_next seven_uses 45 em 3 (proj2 pressure_final) (or_introl eq_refl)
    eq_refl eq_refl eq_refl pressure_witness Lower eq_refl Emit Selected Index)
    as (_ & Visits).
  destruct spill_hint_checked as [Table Summary].
  exact (byte_with_hint _ _ _ _ _ _ _ _ _ _ _ _ _ Lower eq_refl Selected Steps Visits
    Summary (abi_location_table _ _ _ _ _ Table)).
Qed.

(** ## Trying different claims

    Swapping the slots produces the wrong register
    assignment. Moving the original check by eight bytes
    instead asks for permission past the stored word. *)

Example spill_wrong_homes :
  hint_summary pressure_symbols pressure_byte spill_table 45 (argument_hint (PmSlot 96) 16) =
    Some (spill_bounds,byte_entry,false,true) /\
  hint_summary pressure_symbols pressure_byte spill_table 45 (argument_hint (PmSlot 16) 16) =
    Some (spill_bounds,byte_entry,false,true).
Proof. vm_compute. now split. Qed.

Example spill_wrong_span :
  claims_at spill_table 45 spill_hint (mkFact (TAtom "chk0") (Tmp (TAtom "p")) 8 16 Write 1) []
    = false.
Proof. vm_compute. reflexivity. Qed.
