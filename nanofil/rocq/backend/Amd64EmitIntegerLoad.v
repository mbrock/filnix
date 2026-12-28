(** A byte load can put a signed 64-bit value in
    a register. The address needs permission for one
    byte. We prove that the checker charges the width
    of the memory operand for every integer load
    the register allocator can select. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Layout EmitOps EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64AuditWorld Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditDecode
  Amd64AuditAccess Amd64AuditPermit Amd64Poll Amd64AuditEffect Amd64AuditCheck Amd64AuditDirect
  Amd64AuditRegisters Amd64AuditSpans Amd64AuditTable Amd64AuditRun Amd64AuditABI
  Amd64AuditABIRun Amd64AuditWords Amd64EmitStable Amd64EmitReuse Amd64EmitLinear
  Amd64EmitTable Amd64EmitPath Amd64EmitLocal Amd64EmitChain Amd64EmitLiteral
  Amd64EmitBounds Amd64AllocatedHome Amd64EmitStack Amd64LoopGuard.
From Backend Require Amd64RawLoad Amd64RawStore.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Operand sizes

    We use the same classification as the machine
    proofs of [[raw-access|raw loads and stores]]. It
    gives us the number of bytes at the address
    before any extension of the loaded value. *)

Definition reads_integer t k :=
  match Amd64RawLoad.integer_load t k with Some _ => true | None => false end.

Definition writes_integer w :=
  match Amd64RawStore.integer_store_size w with Some _ => true | None => false end.

Definition access_bytes x := fst (access_size_align x).

Lemma integer_read_size t k :
  reads_integer t k = true ->
  access_size_align (XLoad t) = (access_bytes (XLoad t),1) /\ 0 < access_bytes (XLoad t).
Proof.
  destruct t as [| | | |[]], k; intro Int; try discriminate; split; reflexivity.
Qed.

Lemma integer_write_size w :
  writes_integer w = true ->
  access_size_align (XWidth w) = (width_bytes w,1) /\ 0 < width_bytes w.
Proof. destruct w; intro Int; try discriminate; split; reflexivity. Qed.

Lemma integer_class t k :
  reads_integer t k = true -> k = W \/ k = L.
Proof. destruct t as [| | | |[]], k; intro Int; try discriminate; auto. Qed.

(** ## The destination register

    If a temporary has a register, the instruction
    writes there directly. If it has a slot, the
    emitter uses RAX and saves its value afterwards. *)

Definition destination (home : option hreg) :=
  match home with Some h => home_register h | None => RAX end.

Definition load_lines t k (home : option hreg) :=
  match load_op t k with
  | Some (op,suf,a) =>
      let dst := match home with
                 | Some h => if String.eqb a "eax" then hreg32 h else hreg64 h
                 | None => a
                 end in
      [ins op suf [mem 0 "rax";reg dst]]
  | None => todo "load type"
  end.

Lemma allocated_load_lines rc t k d :
  reads_integer t k = true ->
  let home := nm_find d (rc_reg rc) in
  rraw_load rc t k d =
    load_lines t k home ++
    match home with Some _ => [] | None => slot_store (rc_cx rc) "rax" (KTmp d) end.
Proof.
  intros Int home. unfold home, rraw_load.
  destruct t as [| | | |[]], k; try discriminate Int;
    destruct (nm_find d (rc_reg rc)); reflexivity.
Qed.

Lemma load_instructions rc t k d :
  reads_integer t k = true -> Forall instruction_only (rraw_load rc t k d).
Proof.
  intro Int. rewrite (allocated_load_lines _ _ _ _ Int).
  apply Forall_app. split.
  - unfold load_lines. destruct (load_op t k) as [[[op suf] a]|]; repeat constructor.
  - destruct (nm_find d (rc_reg rc)); [constructor|].
    unfold slot_store, with_slot. destruct (slot (rc_cx rc) (KTmp d)); repeat constructor.
Qed.

Inductive reads_rax (r : gpr) : instr -> Z -> Prop :=
| Copies z : reads_rax r (ILoad z (mkAddress RAX 0) r) (operand_size z)
| Extends sx z result :
    reads_rax r (ILoadExt sx z result (mkAddress RAX 0) r) (operand_size z).

Lemma decode_integer_load t k home :
  reads_integer t k = true ->
  exists l op,
    load_lines t k home = [l] /\ audit_decode l = Some (Ordinary op) /\
    reads_rax (destination home) op (access_bytes (XLoad t)).
Proof.
  intro Int. destruct t as [| | | |[]], k; try discriminate Int;
    destruct home as [[]|]; eexists; eexists.
  all: split; [reflexivity|]; split; [reflexivity|constructor].
Qed.


(** ## Retiring the old value

    A load can overwrite the register that holds
    the pointer at its last use. We require only
    that the next row no longer depends on the
    former contents of the destination. *)

Lemma load_preserves_other r op n k other :
  reads_rax r op n -> other <> r ->
  known_reg (update_registers (Ordinary op) k) other = known_reg k other.
Proof.
  intros Load Ne. destruct Load as [z|sx z result].
  - destruct z; try solve [apply remember_other; exact Ne].
    all: cbn [update_registers ordinary_registers tracked_result writes forget known_reg existsb];
      destruct (gpr_eqb other r) eqn:Eq; [now apply gpr_eqb_eq in Eq|reflexivity].
  - cbn [update_registers ordinary_registers tracked_result writes forget known_reg existsb].
    destruct (gpr_eqb other r) eqn:Eq; [now apply gpr_eqb_eq in Eq|reflexivity].
Qed.

Lemma release_result k post op r :
  weaker k post = true -> known_reg (words post) r = None ->
  (forall other, other <> r ->
    known_reg (update_registers op (words k)) other = known_reg (words k) other) ->
  weaker (propagate op None k) post = true.
Proof.
  intros Before Unknown Keep. rewrite knowledge_order in *.
  destruct Before as [[Regs Slots] Claims].
  split; [split|exact Claims].
  - intros q o Have. cbn [propagate words update_words].
    rewrite Keep; [now apply Regs|]. intros ->. congruence.
  - cbn [propagate words update_words]. now rewrite update_registers_slots.
Qed.

Theorem load_segment a code cx table pc pre post home t k :
  reads_integer t k = true -> authorized_rax pre (access_bytes (XLoad t)) Read ->
  weaker pre post = true -> known_reg (words post) (destination home) = None ->
  segment a code cx table pc pre (load_lines t k home) [Some pre] (Some post).
Proof.
  intros Int Access Less Unknown.
  destruct (decode_integer_load _ _ home Int) as (l & op & -> & Decode & Load).
  eapply segment_weaken.
  2: exact (release_result _ _ (Ordinary op) _ Less Unknown
      (fun q => load_preserves_other _ _ _ _ q Load)).
  assert (Permit : permission a pre (Ordinary op) = Some None).
  { eapply rax_permission; [reflexivity| | |exact Access]; now destruct Load. }
  destruct Load; apply segment_next.
  all: eapply (explain_instruction _ _ _ _ _ _ _ _ _ Decode);
    [apply learned_extends|unfold local_transfer; now rewrite Permit].
Qed.

(** ## Reloading a narrow operand

    A branch and a narrow store both take the low
    four bytes of a spilled integer. We allow any
    scratch register whose old value the certificate
    has already released. *)

Lemma decode_stack_read32 d name dst :
  fits_signed S32 (-d) = true -> register name = Some (S32,dst) ->
  audit_decode (ins "mov" "l" [mem (-d) "rbp";reg name]) =
    Some (Ordinary (ILoad S32 (mkAddress RBP (-d)) dst)).
Proof.
  intros Signed Name. lazy -[fits_signed register Z.opp]. now rewrite Signed, Name.
Qed.

Lemma scratch_read32 a code cx table pc k d name dst :
  base_known k -> known_reg (words k) dst = None -> fits_stack a d ->
  register name = Some (S32,dst) ->
  segment a code cx table pc k [ins "mov" "l" [mem (-d) "rbp";reg name]] [Some k] (Some k).
Proof.
  intros Base Scratch [Positive [Bound Width]] Name.
  set (op := Ordinary (ILoad S32 (mkAddress RBP (-d)) dst)).
  assert (Safe : permission a k op = Some None).
  { change (check_operand a k op (mkAddress RBP (-d)) 4 Read = Some None).
    unfold check_operand. rewrite (stack_address _ _ Base).
    change (allow_frame a (stack_position d) 4 Read = Some None).
    unfold allow_frame, stack_position.
    assert (Lo : (-stack_depth a <=? -8 + -d) = true) by (apply Z.leb_le; lia).
    assert (Hi : (-8 + -d + 4 <=? 8) = true) by (apply Z.leb_le; lia).
    now rewrite Lo, Hi. }
  apply segment_next. eapply explain_less.
  2: { apply (scratch_weaker _ op _ Scratch). intros other Ne.
       cbn [op update_registers ordinary_registers tracked_result writes forget known_reg existsb].
       destruct (gpr_eqb other dst) eqn:Eq; [now apply gpr_eqb_eq in Eq|reflexivity]. }
  eapply (explain_instruction a code cx pc k k _ op);
    [exact (decode_stack_read32 _ _ _ Width Name)|apply learned_extends|].
  unfold local_transfer. now rewrite Safe.
Qed.
