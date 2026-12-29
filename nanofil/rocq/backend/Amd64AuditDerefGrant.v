(** A function can read an object whose [[lower]]
    bound arrived in a pointer slot. We locate the
    argument that permitted the slot read and the
    shadow entry that supplied the next capability.

    The address comes from the primary word at
    the time of the read. The shadow lookup must
    return the lower word recorded for this slot
    on entry. The second object must be live and
    grant the full width of the attempted load. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Abi Layout Emit Regs Checks Compile
  Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Asm Amd64Checks
  Amd64Flow Amd64Procedure Amd64LoopGuard Amd64LoopAttempt
  Amd64PointerReadAttemptState Amd64PointerReadAttemptEntry
  Amd64AuditWorld Amd64AuditDecode Amd64AuditEffect Amd64AuditPermit
  Amd64AuditInterface Amd64AuditCompiler Amd64AuditSafety
  Amd64AuditShadowSpan Amd64AuditShadowLayout Amd64AuditShadowRoots
  Amd64AuditPointerSpill Amd64AuditLoadedGuard Amd64AuditLoadedRead Amd64AuditDerefPlan.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The two objects

    The incoming argument permits an aligned pointer
    read at the primary slot. The new lower word can
    grant only a read through this rule. The second
    address is exactly the word read from the slot. *)

Definition slot_permission sy f a w storage v p n need alignment :=
  let slot := get_reg S64 RAX v in
  let base := get_reg S64 RCX v in
  let lower := get_reg S64 RSI v in
  exists root src id obj,
    parameter_root sy f root /\ In root (root_registers a) /\
    base = root_word w root /\
    object_region (root_id w root) (m_regions (objects w)) = Some src /\
    base <= slot /\ slot+8 <= r_end src /\ slot mod 8 = 0 /\
    access_res (objects w) slot (authority w root) 8 Read 8 = Some ok /\
    accessible S64 slot v = true /\ p = read_at S64 (bytes v) slot /\
    lower = initial_lower w storage base slot /\
    addr id = lower /\ object_region id (m_regions (objects w)) = Some obj /\
    r_life obj = Live /\ lower <= p /\ p+n <= r_end obj /\ need = Read /\
    access_res (objects w) p (object_cap id (read_only w id)) n need alignment = Some ok.

Definition dereference_grant sy f a w p n need alignment :=
  exists storage v, shadow_layout a w storage /\ shadow_roots w storage /\
    slot_permission sy f a w storage v p n need alignment.

(** A particular visit has a stronger guarantee.
    We exhibit the earlier instruction in the same
    execution and the successful read that produced
    the address used now. *)

Definition earlier_slot sy f a w storage rt hs entry code tick p n need alignment :=
  exists k pc v, (k < tick)%nat /\
    arrives rt hs entry code (initial w) k pc v /\
    nth_error code pc = Some (read_instruction AddressPart) /\
    procedure_step rt (hs k pc) (read_instruction AddressPart) v =
      Some (Continue None,set_reg S64 RAX p v) /\
    slot_permission sy f a w storage v p n need alignment.

Lemma earlier_grant sy f a w storage rt hs entry code tick p n need alignment :
  shadow_layout a w storage -> shadow_roots w storage ->
  earlier_slot sy f a w storage rt hs entry code tick p n need alignment ->
  dereference_grant sy f a w p n need alignment.
Proof.
  intros Layout Roots (k & pc & v & _ & _ & _ & _ & Grant).
  exists storage,v. exact (conj Layout (conj Roots Grant)).
Qed.

(** ## Connecting the two permissions

    An ordinary integer load requires byte alignment.
    A guard can check a stricter alignment. We show
    that the same object permits the machine operand. *)

Lemma ordinary_read_alignment m lower ro p n al :
  access_res m p (object_cap lower ro) n Read al = Some ok ->
  access_res m p (object_cap lower ro) n Read 1 = Some ok.
Proof.
  destruct ro; unfold object_cap, access_res, cap_access_res;
    destruct (object_region _ _) as [obj|]; [|discriminate| |discriminate];
    destruct ((_ <=? _) && (_ <=? _)); try discriminate;
    cbn [readonly_access_res]; unfold aligned_res; now rewrite Z.mod_1_r.
Qed.

Lemma incoming_parameter sy f spec r :
  function_interface sy f = Some spec -> In r (root_registers (bounds spec)) ->
  parameter_root sy f r.
Proof.
  intros Spec Member.
  destruct (argument_authority sy f spec r Spec Member)
    as (pl & em & d & short & Lower & _ & _ & Param & Input & Assigned).
  rewrite (lowered_words _ _ _ Lower) in Input.
  exists d, short, pl. exact (conj Lower (conj Param (conj Input Assigned))).
Qed.

Theorem fetched_grant sy f spec w storage rt hs code cx plan tick t h l z dst al :
  function_interface sy f = Some spec -> well_placed (bounds spec) w ->
  matches_plan code (symbol spec) cx plan ->
  loaded_pair rt hs (symbol spec) code (bounds spec) w storage (pointer_pc plan) tick t ->
  fetched_payload rt h w l t z dst al ->
  earlier_slot sy f (bounds spec) w storage rt hs (symbol spec) code tick
    (get_reg S64 RAX t) (operand_size z) Read 1.
Proof.
  intros Spec Layout Plan
    (k & v & Earlier & Seen & (root & c & Base & Source & Lower & _) & Mapped & Value & Same)
    (id & Eq & _ & _ & _ & Permit & (obj & Found & Live & Begin & End) & _).
  destruct (pointer_region _ _ _ _ Layout Source) as (src & Region & Lo & Hi & Aligned).
  destruct Source as (Member & Readable).
  exists k,(pointer_pc plan),v. split; [exact Earlier|]. split; [exact Seen|].
  split; [exact (lookup_placed _ _ _ _ Plan 15%nat _ eq_refl)|].
  split.
  - rewrite read_instruction_step. unfold pointer_word_step.
    cbn [read_operand read_register]. now rewrite Mapped,Value.
  - rewrite <- Base in Lo. rewrite Same in Eq,Begin.
    exists root,src,id,obj. split; [exact (incoming_parameter _ _ _ _ Spec Member)|].
    split; [exact Member|]. split; [exact Base|]. split; [exact Region|].
    split; [exact Lo|]. split; [exact Hi|]. split; [exact Aligned|].
    split; [exact Readable|]. split; [exact Mapped|]. split; [exact Value|].
    split; [exact Lower|]. split; [exact Eq|]. split; [exact Found|]. split; [exact Live|].
    split; [exact Begin|]. split; [exact End|]. split; [reflexivity|].
    exact (ordinary_read_alignment _ _ _ _ _ _ Permit).
Qed.

(** A caller that only needs the original argument
    can forget the machine state of the earlier
    visit. The slot itself has the same permission
    required for a direct pointer read. *)

Corollary dereference_source sy f a w p n need alignment :
  dereference_grant sy f a w p n need alignment ->
  need = Read /\ exists slot, granted_by_argument sy f a w slot 8 Read 8.
Proof.
  intros (storage & v & _ & _ & root & src & id & obj & Param & Member & Base & Region &
            Lo & Hi & _ & Readable & _ & _ & _ & _ & _ & _ & _ & _ & ReadOnly & _).
  split; [exact ReadOnly|]. exists (get_reg S64 RAX v),root,src.
  rewrite <- Base. exact (conj Param (conj Member (conj Region (conj Lo (conj Hi Readable))))).
Qed.
