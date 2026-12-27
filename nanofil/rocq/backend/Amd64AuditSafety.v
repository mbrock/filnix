(** Suppose a caller passes a pointer with the address of
    its own return slot. Can a store through that pointer
    change where the function returns?

    Nanofil's optional assembly checker rules this out for
    every function it accepts. The caller supplies real
    [[capability|capabilities]] but can put any bits in the
    address words. We follow the instructions from entry,
    including paths that loop or end in a fault.

    The theorem concerns the AMD64 model and a fixed set
    of permissions during the call. It assumes the runtime
    respects the contract for a poll. It says nothing about
    whether the function computes the answer its author
    intended. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Abi Layout Emit Regs Checks Compile
  Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Asm Amd64Flow
  Amd64Procedure Amd64LoopAttempt Amd64AuditWorld Amd64AuditDecode
  Amd64AuditEffect Amd64AuditPermit Amd64AuditAccess Amd64AuditCheck
  Amd64AuditRun Amd64AuditABI Amd64AuditABIRun Amd64AuditInterface
  Amd64AuditCompiler Amd64AuditModule Amd64AuditNoWrite.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Permission at the instruction

    The decoder tells us the address, width and direction
    of a memory operand. For a payload access we name an
    actual pointer parameter whose incoming capability
    permits that operation. *)

Definition parameter_root sy f r :=
  let ws := fast_params (body_params f) in
  exists d short pl, lower_function sy f = Some pl /\
    In (P,d) (body_params f) /\
    In (Wf L (SrcSlot (KLower (KTmp d))), LocReg short)
       (combine ws (fst (fst (typed_locations ws (pl_return pl))))) /\
    sized_register S64 (reg (reg64 short)) = Some r.

Definition granted_by_argument sy f a w p n need alignment :=
  exists root obj,
    parameter_root sy f root /\
    In root (root_registers a) /\
    object_region (root_word w root) (m_regions (objects w)) = Some obj /\
    root_word w root <= p /\ p + n <= r_end obj /\
    access_res (objects w) p (authority w root) n need alignment = Some ok.

Lemma argument_permission sy f spec w p n need alignment :
  function_interface sy f = Some spec ->
  admitted_payload (bounds spec) w p n need alignment ->
  granted_by_argument sy f (bounds spec) w p n need alignment.
Proof.
  intros InterfaceOf (root & obj & Member & Access).
  destruct (argument_authority sy f spec root InterfaceOf Member)
    as (pl & em & d & short & Lower & _ & _ & Param & Input & Assigned).
  exists root, obj. split; [|exact (conj Member Access)].
  rewrite (lowered_words _ _ _ Lower) in Input.
  exists d, short, pl. exact (conj Lower (conj Param (conj Input Assigned))).
Qed.

(** ## All paths through the function

    Pick an instruction that the machine reaches after
    any number of steps. A payload operand must have
    permission even if the machine would fault there.
    Runtime calls have a separate contract. *)

Definition safe_entry sy f spec code :=
  forall w rt hs, well_placed (bounds spec) w -> poll_contract (bounds spec) w rt ->
  forall tick pc v, arrives rt hs (symbol spec) code (initial w) tick pc v ->
    intact (bounds spec) w v /\
    forall name suffix args, nth_error code pc = Some (Ins name suffix args) ->
    exists op, audit_decode (Ins name suffix args) = Some op /\
      (forall addr n need, touches op = Operand addr n need ->
        let p := effective_address addr v in
        allowed (bounds spec) w p n need /\
        (area_of addr = Payload ->
          granted_by_argument sy f (bounds spec) w p n need (alignment_of op))) /\
      forall act t, procedure_step rt (hs tick pc) (Ins name suffix args) v = Some (act,t) ->
        instruction_effect v t op /\ intact (bounds spec) w t /\
        forall target, act = Stop (Returned target) -> restored (bounds spec) w target t.

Lemma entry_permissions sy f spec code :
  function_interface sy f = Some spec ->
  procedure_abi (bounds spec) code (symbol spec) ->
  safe_entry sy f spec code.
Proof.
  intros Spec Checked w rt hs Layout Poll tick pc v Seen.
  destruct (Checked w rt hs Layout Poll tick pc v Seen) as [Intact Instructions].
  split; [exact Intact|]. intros name suffix args At.
  destruct (Instructions _ _ _ At)
    as [(op & stack & Decoded & _ & Before & After) Return].
  exists op. split; [exact Decoded|]. split.
  - intros addr n need Touch p.
    destruct (Before _ _ _ Touch) as (Allowed & _ & _ & _ & PayloadOk & _).
    split; [exact Allowed|]. intro User.
    exact (argument_permission _ _ _ _ _ _ _ _ Spec (PayloadOk User)).
  - intros act t Step.
    destruct (After _ _ Step) as (Effect & Kept & _).
    split; [exact Effect|]. split; [exact Kept|].
    intros target ->. exact (Return target t Step).
Qed.

(** ## Compiling a new module

    The result applies separately to every function in the
    final module. The machine runs the entire assembly file.
    We need no evidence about intermediate register values
    from the caller or the compiler. *)

Theorem audited_memory_safety rounds mode source md outputs :
  (compile_audited rounds mode source = Some (md,outputs) \/
   cc_audited rounds mode source = Some (md,outputs)) ->
  forall item f, nth_error md item = Some (IFunc f) ->
  exists spec,
    function_interface (module_symbols md) f = Some spec /\
    safe_entry (module_symbols md) f spec (output_lines outputs).
Proof.
  intro Success.
  assert (Entries : module_entries md outputs).
  { destruct Success as [Ordinary|Optimized].
    - exact (compile_module_entries _ _ _ _ _ Ordinary).
    - exact (cc_module_entries _ _ _ _ _ Optimized). }
  intros item f At.
  destruct (Entries _ _ At) as (spec & code & Spec & _ & _ & _ & ABI & _).
  exists spec. exact (conj Spec (entry_permissions _ _ _ _ Spec ABI)).
Qed.

Corollary no_return_slot_write sy f spec code w rt hs tick pc v name suffix args op addr width :
  safe_entry sy f spec code ->
  well_placed (bounds spec) w -> poll_contract (bounds spec) w rt ->
  arrives rt hs (symbol spec) code (initial w) tick pc v ->
  nth_error code pc = Some (Ins name suffix args) ->
  audit_decode (Ins name suffix args) = Some op ->
  touches op = Operand addr width Write ->
  effective_address addr v + width <= sp w \/ sp w + 8 <= effective_address addr v.
Proof.
  intros Safety Layout Poll Seen At Decoded Touch.
  destruct (Safety _ _ _ Layout Poll _ _ _ Seen) as [_ Every].
  destruct (Every _ _ _ At) as (actual & Decode & Permissions & _).
  rewrite Decoded in Decode. injection Decode as <-.
  exact (allowed_write_return _ _ _ _ Layout (proj1 (Permissions _ _ _ Touch))).
Qed.

Corollary no_store_without_authority sy f spec code w rt hs tick pc v
    name suffix args op addr width :
  safe_entry sy f spec code ->
  well_placed (bounds spec) w -> poll_contract (bounds spec) w rt ->
  no_writable_roots (bounds spec) w ->
  nth_error code pc = Some (Ins name suffix args) ->
  audit_decode (Ins name suffix args) = Some op ->
  touches op = Operand addr width Write -> area_of addr = Payload ->
  ~ arrives rt hs (symbol spec) code (initial w) tick pc v.
Proof.
  intros Safety Layout Poll Closed At Decoded Touch PayloadArea Seen.
  destruct (Safety _ _ _ Layout Poll _ _ _ Seen) as [_ Every].
  destruct (Every _ _ _ At) as (actual & Decode & Permissions & _).
  rewrite Decoded in Decode. injection Decode as <-.
  destruct (proj2 (Permissions _ _ _ Touch) PayloadArea)
    as (root & obj & _ & Grant).
  eapply (no_writable_payload _ _ _ _ _ Layout Closed (operand_positive _ _ _ _ Touch)).
  exists root, obj. exact Grant.
Qed.
