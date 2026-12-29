(** A scalar load reads only the bytes of its operand. The instruction
    can extend those bytes as it writes the destination register, even
    when that register held the pointer before the [[check]]. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AuditDecodeProof
  Amd64AuditEffect Amd64AllocatedHome Amd64File Amd64LoopGuard Amd64RawLoad Located LocatedAllocation
  SelectTerms SelectRep SelectFile SelectLet SelectFootprint SelectScalar SelectSpill Gimso.
Import ListNotations.
Local Open Scope Z_scope.

(** Loading a floating-point number copies its bits without rounding.
    The processor uses an ordinary word move, so the same proof also
    covers a NaN with a nonzero payload. *)
Definition scalar_load t k := match t,k with
  | LdS,Single => Some S32
  | LdD,Double => Some S64
  | _,_ => integer_load t k end.

Definition scalar_target t k := match t with LdD => S64 | _ => load_target t k end.

(** The processor clears the high half of a 32-bit destination.
    Some unsigned loads can use that instruction even at class L. *)
Lemma register_result t k z x r u : scalar_load t k = Some z -> 0 <= x < size_modulus z ->
  let val := loaded_integer t k x in
  wrap (integer_size k) val = val /\
  set_reg (scalar_target t k) r (load_source t k z x) u = set_reg S64 r val u.
Proof.
  intros Width Range val. unfold val.
  assert (Bits : wrap (scalar_target t k) (load_source t k z x) = loaded_integer t k x).
  { destruct t as [| | | |[]], k; try discriminate Width;
      first [apply load_result; assumption | injection Width as <-; now apply wrap_small]. }
  rewrite <- Bits.
  destruct t as [| | | |[]], k; try discriminate Width;
    cbn [scalar_target load_target integer_size]; unfold set_reg; cbn [merge_reg];
    rewrite ?wrap_wrap, ?(wrap_wider S32 S64) by (cbn; lia); split; reflexivity.
Qed.

(** The file decoder must identify the same byte range that the
    processor reads. We state the access before assuming it succeeds. *)
Lemma load_decode rc d t k z r : scalar_load t k = Some z -> nm_find d (rc_reg rc) = r ->
  exists line op, rraw_load rc t k d = line :: write_back rc d r /\ audit_decode line = Some (Ordinary op) /\
    (forall code, local_call code line = None) /\ extra_decode line = None /\ is_ret line = false /\
    helper_form line = line /\ instruction_only line /\
    forall u, let x := effective_address (mkAddress RAX 0) u in
      attempted (Basic (Ordinary op)) u = Some (x,operand_size z,Read) /\
      forall h, Amd64Step.step h op u =
        if accessible z x u then Amd64Step.Next (set_reg (scalar_target t k) (target_reg r)
          (load_source t k z (read_at z (bytes u) x)) u) else Amd64Step.Fault MemoryFault.
Proof.
  intros Width Home. unfold rraw_load. rewrite Home.
  destruct t as [| | | |[]], k; try discriminate Width; injection Width as <-;
    destruct r as [[]|]; eexists; eexists; repeat split; intros; reflexivity.
Qed.

(** The [[flight]] can move the address away from the pointer in the
    source register. We take permission from that pointer and read
    the payload at the address the guard actually checked. *)
Theorem load_line {rt code} (a : addresses rt code) c lo l u rc d t k z r
    K ro arrays v lw cap p raw n rights al :
  scalar_load t k = Some z -> nm_find d (rc_reg rc) = r ->
  let x := get_reg S64 RAX u in let lf := lc_frame l in
  heap_on K (lc_mem l) ro arrays v -> lower_on K (lc_mem l) ro v lw cap ->
  mapped u = mapped v -> bytes u = bytes v -> In p (next_uses (lf_at lf)) ->
  lookup p (view (lo_place lo (lf_fn lf)) (lf_store lf)) = Some (WPtr (mkPtr raw cap)) ->
  operand_size z <= n -> access_res (lc_mem l) x cap n rights al = Some ok ->
  let val := loaded_integer t k (load_bytes (lc_mem l) x (operand_size z)) in
  wrap (integer_size k) val = val /\ exists line, rraw_load rc t k d = line :: write_back rc d r /\
    instruction_only line /\ permitted FileCall.owned a lo c l u line /\
    forall h pc, file_step a h pc line u = Some (Go (S pc),set_reg S64 (target_reg r) val u).
Proof.
  intros Width Home x lf Heap Root Map Bytes Use Value Size Pass val.
  destruct (payload_read _ _ _ _ _ _ _ _ _ _ _ z _ _ _ _ Heap Root Use Value Size Pass)
    as (Through & Access & Data).
  unfold accessible in Access. rewrite <- Map in Access. rewrite <- Bytes in Data.
  fold (accessible z x u) in Access.
  unfold val,operand_size. rewrite <- Data.
  destruct (register_result t k z _ (target_reg r) u Width (read_at_range z (bytes u) x)) as [Range Write].
  destruct (load_decode _ _ _ _ _ _ Width Home) as (line & op & Lines & Decode & Call & Extra & Ret & Form & Inst & Run).
  specialize (Run u). assert (Addr : effective_address (mkAddress RAX 0) u = x).
  { unfold effective_address. cbn [address_base address_displacement]. rewrite Z.add_0_r. apply wrap_small, get_reg_range. }
  rewrite Addr in Run. destruct Run as [Touch Step]. split; [exact Range|]. exists line.
  split; [exact Lines|]. split; [exact Inst|]. split.
  - exists (Basic (Ordinary op)). split; [unfold file_decode; now rewrite Call,Extra,Form,Decode|].
    intros addr len need A. rewrite file_attempted_basic,Touch in A. injection A as <- <- <-.
    right. right. split; [apply Call|now split].
  - intros h pc. unfold file_step. rewrite Call,Extra,Ret,Form,(audit_decode_sound _ _ _ _ _ Decode).
    cbn [audit_step]. rewrite Step,Access,Write. reflexivity.
Qed.
