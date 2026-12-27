(** Each accepted procedure tells its caller which inputs
    it needs. What safety guarantee can the caller rely on
    across the different contracts?

    No attempted store may overlap the return word. Every
    payload access needs a [[capability]]. A pointer
    parameter can supply it in a register or a stack
    slot. If the function follows a pointer, the proof
    identifies the earlier slot read that gave it the
    next capability. A procedure can also create a local
    object or allocate a fresh object on the heap.

    We prove both properties at the instruction, even if a
    byte is missing and execution stops there. On return
    the machine also restores the caller's saved registers. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Abi Layout Emit Regs Checks Compile
  Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Asm Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64LoopAttempt Amd64PointerReadAttemptState
  Amd64AuditWorld Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditEffect
  Amd64AuditEffectProof Amd64AuditPermit Amd64AuditAccess Amd64AuditCheck
  Amd64AuditRun Amd64AuditABI Amd64AuditInterface Amd64AuditCompiler
  Amd64AuditSafety Amd64AuditIncoming Amd64AuditIncomingCompiler
  Amd64AuditPointerArguments Amd64AuditPointerView Amd64AuditPointerRun
  Amd64AuditPointerCompiler Amd64AuditPointerSafety Amd64AuditShadowLayout
  Amd64AuditShadowAttempt Amd64AuditShadowRun Amd64AuditShadowABI
  Amd64AuditShadowRoots Amd64AuditDerefGrant Amd64AuditDerefSafety
  Amd64AuditWriteLayout Amd64AuditWritePermission Amd64AuditWriteSafety Amd64AuditWriteRun
  Amd64AuditLocal Amd64AuditLocalCompiler Amd64AuditAlloc Amd64AuditAllocCompiler
  Amd64AuditContracts Amd64AuditContractReport.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The common guarantee

    The register contract uses the ordinary memory layout.
    The stack contract protects the extra argument words.
    The shadow contract also requires storage for metadata
    reads and a helper that preserves those bytes. When
    the function follows a pointer, the stored lower
    words must also denote genuine capabilities. A pointer
    store needs an isolated array and a contract for the
    marking barrier. Local objects require stack alignment
    and contracts for the failure handlers. An allocation
    requires a helper that keeps the old objects intact. *)

Definition contract_caller c f a w rt :=
  match c with
  | RegisterInputs => well_placed a w /\ poll_contract a w rt
  | StackInputs =>
      pointer_layout (pointer_offsets f) (argument_offsets f) a w /\
      pointer_contract (pointer_offsets f) (argument_offsets f) a w rt
  | ShadowInputs =>
      well_placed a w /\ poll_contract a w rt /\
      exists storage, shadow_layout a w storage /\ shadow_poll w storage rt
  | FollowInputs =>
      well_placed a w /\ poll_contract a w rt /\
      exists storage, shadow_layout a w storage /\ shadow_poll w storage rt /\
        shadow_roots w storage
  | StoreInputs => well_placed a w /\
      exists storage, store_layout a w storage /\ store_runtime a w storage rt
  | LocalInputs => well_placed a w /\ poll_contract a w rt /\ reporter_contract a w rt
  | AllocationInputs => well_placed a w /\ poll_contract a w rt /\ allocation_contract a w rt
  end.

Definition return_bytes w v :=
  forall x, sp w <= x < sp w + 8 -> bytes v x = bytes (initial w) x.

(** A heap allocation must have returned before this
    access in the same execution. We keep the original
    entry, flag choices and step count in the permission. *)
Definition contract_grant c sy f a w rt hs entry code tick pc p n need alignment :=
  granted_by_argument sy f a w p n need alignment \/
  match c with
  | StackInputs => stack_grant sy f w p n need alignment
  | FollowInputs => dereference_grant sy f a w p n need alignment
  | StoreInputs => store_marking_grant a w rt code pc p n need alignment
  | LocalInputs => local_grant sy f a w p n alignment
  | AllocationInputs => prior_grant rt hs entry code a w tick p n need alignment
  | RegisterInputs | ShadowInputs => False
  end.

Definition contract_operand c sy f a w rt hs entry code tick pc v op :=
  forall addr n need, touches op = Operand addr n need ->
    let p := effective_address addr v in
    0 < n /\ 0 <= p /\ p + n <= size_modulus S64 /\
    (need = Write -> p + n <= sp w \/ sp w + 8 <= p) /\
    (area_of addr = Payload ->
      contract_grant c sy f a w rt hs entry code tick pc p n need (alignment_of op)).

Definition contract_safe_entry c sy f spec code :=
  forall w rt hs, contract_caller c f (bounds spec) w rt ->
  forall tick pc v, arrives rt hs (symbol spec) code (initial w) tick pc v ->
    return_bytes w v /\
    forall name suffix os, nth_error code pc = Some (Ins name suffix os) ->
    exists op, audit_decode (Ins name suffix os) = Some op /\
      contract_operand c sy f (bounds spec) w rt hs (symbol spec) code tick pc v op /\
      forall act t, procedure_step rt (hs tick pc) (Ins name suffix os) v = Some (act,t) ->
        instruction_effect v t op /\ return_bytes w t /\
        forall target, act = Stop (Returned target) -> pointer_return w target t.

Lemma actual_return a w target t :
  restored a w target t -> pointer_return w target t.
Proof.
  intros [_ Word Stack Saved]. exact (conj Word (conj Stack Saved)).
Qed.

(** ## Ordinary operands and stack arguments

    An ordinary operand lies in one of the regions allowed
    by the call. A load from an extra argument slot has
    its own range proof and can never be a write. *)

Lemma ordinary_operand c sy f a w rt hs entry code tick pc v op :
  well_placed a w ->
  (forall addr n need, touches op = Operand addr n need ->
    let p := effective_address addr v in
    allowed a w p n need /\
    (area_of addr = Payload -> granted_by_argument sy f a w p n need (alignment_of op))) ->
  contract_operand c sy f a w rt hs entry code tick pc v op.
Proof.
  intros Layout Each addr n need Touch p.
  destruct (Each _ _ _ Touch) as [Allowed Grant].
  pose proof (operand_positive _ _ _ _ Touch) as Width.
  destruct (in_address_space _ _ _ _ _ Layout Width Allowed) as [Begin End].
  split; [exact Width|]. split; [exact Begin|]. split; [exact End|]. split.
  - intros ->. exact (allowed_write_return _ _ _ _ Layout Allowed).
  - intro User. left. exact (Grant User).
Qed.

Lemma stacked_operand sy f a w rt hs entry code tick pc v op :
  pointer_layout (pointer_offsets f) (argument_offsets f) a w ->
  parameter_access sy f a w v op ->
  contract_operand StackInputs sy f a w rt hs entry code tick pc v op.
Proof.
  intros Layout [_ Each] addr n need Touch p.
  destruct (Each _ _ _ Touch) as (Width & Begin & End & Permission & Grant).
  split; [exact Width|]. split; [exact Begin|]. split; [exact End|]. split.
  - intros ->. destruct Permission as [Allowed| [Impossible _]]; [|discriminate].
    exact (allowed_write_return _ _ _ _ (placed_call _ _ _ Layout) Allowed).
  - intro User. destruct (Grant User) as [Reg|Stack]; [now left|now right].
Qed.

Lemma register_safe sy f spec code :
  safe_entry sy f spec code ->
  contract_safe_entry RegisterInputs sy f spec code.
Proof.
  intros Safe w rt hs [Layout Poll] tick pc v Seen.
  destruct (Safe _ _ _ Layout Poll _ _ _ Seen) as [Intact Every].
  split; [exact (keep_return _ _ _ _ Intact)|]. intros name suffix os At.
  destruct (Every _ _ _ At) as (op & Decode & Permissions & Step).
  exists op. split; [exact Decode|]. split.
  - exact (ordinary_operand _ _ _ _ _ _ _ _ _ _ _ _ _ Layout Permissions).
  - intros act t Run. destruct (Step _ _ Run) as (Effect & Kept & Return).
    split; [exact Effect|]. split; [exact (keep_return _ _ _ _ Kept)|].
    intros target Stop. exact (actual_return _ _ _ _ (Return _ Stop)).
Qed.

Lemma stack_safe sy f spec code :
  pointer_safe_entry sy f spec code ->
  contract_safe_entry StackInputs sy f spec code.
Proof.
  intros Safe w rt hs [Layout Poll] tick pc v Seen.
  destruct (Safe _ _ _ Layout Poll _ _ _ Seen) as (Intact & _ & Every).
  split; [exact (keep_return _ _ _ _ Intact)|]. intros name suffix os At.
  destruct (Every _ _ _ At) as (op & Decode & Permissions & Step).
  exists op. split; [exact Decode|]. split.
  - exact (stacked_operand _ _ _ _ _ _ _ _ _ _ _ _ Layout Permissions).
  - intros act t Run. destruct (Step _ _ Run) as (Effect & Kept & _ & Return).
    exact (conj Effect (conj (keep_return _ _ _ _ Kept) Return)).
Qed.

(** ## Shadow reads

    The two additional instructions both read metadata.
    One uses an indexed address into the shadow array. The
    other reads the lower bound inside a box. Neither can
    write, and neither uses a payload address. *)

Lemma metadata_safe sy f rt h a w storage part l v hs entry code tick pc :
  metadata_attempt rt h a w storage part l v ->
  exists op, audit_decode l = Some op /\
    contract_operand ShadowInputs sy f a w rt hs entry code tick pc v op /\
    forall act t, procedure_step rt h l v = Some (act,t) ->
      instruction_effect v t op /\ bytes t = bytes v.
Proof.
  intros (Part & -> & _ & Begin & End & _ & _ & Read).
  assert (Op : exists op, audit_decode (read_instruction part) = Some op /\
      contract_operand ShadowInputs sy f a w rt hs entry code tick pc v op).
  { destruct Part as [->| ->].
    - exists (IndexedLoad (mkAddress RDX 0) RSI RSI).
      split; [reflexivity|]. intros addr n need Touch. discriminate.
    - exists (Ordinary (ILoad S64 (mkAddress RSI 8) RSI)).
      split; [reflexivity|]. intros addr n need Touch p. unfold p.
      cbn [touches ordinary_footprint] in Touch. injection Touch as <- <- <-.
      split; [reflexivity|]. split; [exact Begin|]. split.
      + change (read_operand BoxPart v + 8 <= 2 ^ 64). lia.
      + split; discriminate. }
  destruct Op as (op & Decode & Permission).
  exists op. split; [exact Decode|]. split; [exact Permission|].
  intros act t Step. split.
  - rewrite (audit_decode_sound rt h _ _ _ Decode) in Step.
    exact (audit_effect _ _ _ _ _ _ Step).
  - rewrite Read in Step. destruct (accessible _ _ _); [|discriminate].
    injection Step as _ <-. reflexivity.
Qed.

Lemma shadow_safe sy f spec code :
  function_interface sy f = Some spec ->
  shadow_procedure_abi (bounds spec) code (symbol spec) ->
  contract_safe_entry ShadowInputs sy f spec code.
Proof.
  intros Spec Safe w rt hs (Layout & Poll & storage & Metadata & Stable) tick pc v Seen.
  destruct (Safe _ _ _ _ Layout Metadata Poll Stable _ _ _ Seen) as (Intact & _ & Every).
  split; [exact (keep_return _ _ _ _ Intact)|]. intros name suffix os At.
  destruct (Every _ _ _ At)
    as [[(op & stack & Decode & _ & Before & After)|(part & Attempt)] Return].
  - exists op. split; [exact Decode|]. split.
    + apply ordinary_operand; [exact Layout|]. intros addr n need Touch p.
      destruct (Before _ _ _ Touch) as (Allowed & _ & _ & _ & Grant & _).
      split; [exact Allowed|]. intro User.
      exact (argument_permission _ _ _ _ _ _ _ _ Spec (Grant User)).
    + intros act t Step. destruct (After _ _ Step) as (Effect & Kept & _).
      split; [exact Effect|]. split; [exact (keep_return _ _ _ _ Kept)|].
      intros target ->. exact (actual_return _ _ _ _ (Return _ _ Step)).
  - destruct (metadata_safe sy f _ _ _ _ _ _ _ _ hs (symbol spec) code tick pc Attempt) as (op & Decode & Access & After).
    exists op. split; [exact Decode|]. split; [exact Access|].
    intros act t Step. destruct (After _ _ Step) as [Effect Same].
    split; [exact Effect|]. split.
    + intros x Range. rewrite Same. exact (keep_return _ _ _ _ Intact _ Range).
    + intros target ->. exact (actual_return _ _ _ _ (Return _ _ Step)).
Qed.

(** ## Local objects

    The procedure can use a scratch register to reach a
    local object. The object occupies part of the private
    stack, so the same separation proof protects the return
    address for local and heap stores. *)

Lemma local_safe sy f spec code :
  local_safe_entry sy f spec code ->
  contract_safe_entry LocalInputs sy f spec code.
Proof.
  intros Safe w rt hs (Layout & Poll & Handler) tick pc v Seen.
  destruct (Safe _ _ _ Layout Poll Handler _ _ _ Seen) as [Intact Every].
  split; [exact (keep_return _ _ _ _ Intact)|]. intros name suffix os At.
  destruct (Every _ _ _ At) as (op & Decode & Permissions & Step).
  exists op. split; [exact Decode|]. split.
  - intros addr n need Foot p.
    destruct (Permissions _ _ _ Foot) as [Allowed Grant].
    pose proof (operand_positive _ _ _ _ Foot) as Width.
    destruct (in_address_space _ _ _ _ _ Layout Width Allowed) as [Lo Hi].
    split; [exact Width|]. split; [exact Lo|]. split; [exact Hi|]. split.
    + intros ->. exact (allowed_write_return _ _ _ _ Layout Allowed).
    + exact Grant.
  - intros act t Run. destruct (Step _ _ Run) as (Effect & Kept & Return).
    split; [exact Effect|]. split; [exact (keep_return _ _ _ _ Kept)|].
    intros target Stop. exact (actual_return _ _ _ _ (Return _ Stop)).
Qed.

(** ## Procedures that allocate

    The allocator may map new pages. The original return
    address must keep all its bytes, and the fresh object
    must remain disjoint from the caller's stack. *)

Lemma allocation_safe sy f spec code :
  allocation_safe_entry sy f spec code ->
  contract_safe_entry AllocationInputs sy f spec code.
Proof.
  intros Checked w rt hs (Layout & Poll & Runtime) tick pc v Seen.
  destruct (Checked _ _ _ Layout Poll Runtime _ _ _ Seen) as [Safe Each].
  split; [exact (old_return _ _ _ Safe)|]. intros name suffix os At.
  destruct (Each _ _ _ At) as (op & Decode & _ & _ & Permit & Step).
  exists op. split; [exact Decode|]. split.
  - intros addr n need Touch p.
    destruct (Permit _ _ _ Touch) as [Allowed Grants].
    pose proof (operand_positive _ _ _ _ Touch) as Width.
    destruct (extended_operand_bounds _ _ _ _ _ Layout Width Allowed) as (Lo & Hi & Keep).
    split; [exact Width|]. split; [exact Lo|]. split; [exact Hi|]. split; [exact Keep|].
    intro User. destruct (Grants User) as [Original|New]; [now left|].
    right. exact New.
  - intros act t Run. destruct (Step _ _ Run) as (Effect & Kept & Return).
    split; [exact Effect|]. split; [exact (old_return _ _ _ Kept)|].
    intros target Stop. destruct (Return _ Stop) as [_ Word Stack Saved].
    exact (conj Word (conj Stack Saved)).
Qed.

(** ## Every accepted procedure

    The result applies at any item index in the final IR.
    Execution starts at the typed entry in the complete
    assembly file. The contract at the same index tells the
    caller which assumptions to supply. *)

Theorem entry_contract_safe c sy f spec code :
  function_interface sy f = Some spec ->
  entry_safe c sy f spec code -> contract_safe_entry c sy f spec code.
Proof.
  intros Spec Checked. destruct c.
  - exact (register_safe _ _ _ _ Checked).
  - exact (stack_safe _ _ _ _ (pointer_entry_permissions _ _ _ _ Spec Checked)).
  - exact (shadow_safe _ _ _ _ Spec Checked).
  - intros w rt hs (Layout & Poll & storage & Metadata & Stable & Roots).
    exact (inferred_entry_permissions _ _ _ _ Spec Checked
      _ _ _ Layout Poll _ Metadata Stable Roots).
  - intros w rt hs (Layout & storage & Metadata & Runtime) tick pc v Seen.
    destruct (Checked _ _ _ _ Layout Metadata Runtime _ _ _ Seen) as [Intact Every].
    split; [exact (keep_return _ _ _ _ Intact)|]. intros name suffix os At.
    destruct (Every _ _ _ At) as (op & stack & Decode & Permit & _ & Step).
    exists op. split; [exact Decode|]. split.
    + exact (store_operand_sound _ _ _ _ _ _ _ _ _ _ _ Spec Layout Metadata Runtime Permit).
    + intros act t Run. destruct (Step _ _ Run) as (Effect & Kept & Return).
      split; [exact Effect|]. split; [exact (keep_return _ _ _ _ Kept)|].
      intros target Stop. exact (actual_return _ _ _ _ (Return _ Stop)).
  - exact (local_safe _ _ _ _ Checked).
  - exact (allocation_safe _ _ _ _ Checked).
Qed.

Definition contract_guarantee md outputs cs :=
  forall item f, nth_error md item = Some (IFunc f) ->
  exists spec c, nth_error cs item = Some (Some c) /\
    function_interface (module_symbols md) f = Some spec /\
    contract_safe_entry c (module_symbols md) f spec (output_lines outputs).

Theorem contract_program_safety md outputs cs :
  contract_program md outputs cs -> contract_guarantee md outputs cs.
Proof.
  intros Program item f At.
  destruct (contract_entries _ _ _ Program _ _ At)
    as (spec & code & c & Choice & Spec & _ & _ & Safe).
  exists spec,c. exact (conj Choice (conj Spec (entry_contract_safe _ _ _ _ _ Spec Safe))).
Qed.

Theorem compiled_contract_safety rounds mode source md outputs cs :
  (compile_contracts rounds mode source = AcceptedContracts md outputs cs \/
   cc_contracts rounds mode source = AcceptedContracts md outputs cs) ->
  contract_guarantee md outputs cs.
Proof.
  intro Accepted. exact (contract_program_safety _ _ _
    (contract_memory_safety _ _ _ _ _ _ Accepted)).
Qed.

(** ## At the attempted access

    Neither of the next two statements assumes a successful
    step. The caller can ask about an unmapped operand as
    soon as the instruction becomes reachable. *)

Corollary contract_no_return_write c sy f spec code w rt hs tick pc v
    name suffix os op addr n :
  contract_safe_entry c sy f spec code ->
  contract_caller c f (bounds spec) w rt ->
  arrives rt hs (symbol spec) code (initial w) tick pc v ->
  nth_error code pc = Some (Ins name suffix os) ->
  audit_decode (Ins name suffix os) = Some op ->
  touches op = Operand addr n Write ->
  effective_address addr v + n <= sp w \/ sp w + 8 <= effective_address addr v.
Proof.
  intros Safe Caller Seen At Decode Touch.
  destruct (Safe _ _ _ Caller _ _ _ Seen) as [_ Every].
  destruct (Every _ _ _ At) as (actual & Decoded & Before & _).
  rewrite Decode in Decoded. injection Decoded as <-.
  destruct (Before _ _ _ Touch) as (_ & _ & _ & Outside & _). now apply Outside.
Qed.

Corollary contract_payload_permission c sy f spec code w rt hs tick pc v
    name suffix os op addr n need :
  contract_safe_entry c sy f spec code ->
  contract_caller c f (bounds spec) w rt ->
  arrives rt hs (symbol spec) code (initial w) tick pc v ->
  nth_error code pc = Some (Ins name suffix os) ->
  audit_decode (Ins name suffix os) = Some op ->
  touches op = Operand addr n need -> area_of addr = Payload ->
  contract_grant c sy f (bounds spec) w rt hs (symbol spec) code tick pc (effective_address addr v) n need (alignment_of op).
Proof.
  intros Safe Caller Seen At Decode Touch User.
  destruct (Safe _ _ _ Caller _ _ _ Seen) as [_ Every].
  destruct (Every _ _ _ At) as (actual & Decoded & Before & _).
  rewrite Decode in Decoded. injection Decoded as <-.
  destruct (Before _ _ _ Touch) as (_ & _ & _ & _ & Grant). exact (Grant User).
Qed.
