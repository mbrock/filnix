(** We account for the indexed memory operand in a
    pointer lookup. Its address depends on two machine
    registers. We prove that it reads the shadow slot
    of a pointer the function had permission to load
    through a declared argument.

    This guarantee holds as soon as the instruction
    is reached. The machine may still fault on a byte
    it cannot read. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Abi Layout Emit Regs Checks Compile
  Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Asm Amd64Flow
  Amd64Procedure Amd64LoopAttempt Amd64PointerReadAttemptState
  Amd64AuditWorld Amd64AuditDecode Amd64AuditEffect Amd64AuditCheck
  Amd64AuditRun Amd64AuditABIRun Amd64AuditInterface Amd64AuditCompiler
  Amd64AuditSafety Amd64AuditIncoming Amd64AuditPointerRun
  Amd64AuditShadowSpan Amd64AuditShadowLayout Amd64AuditShadowWord
  Amd64AuditShadowAttempt Amd64AuditShadowRun Amd64AuditShadowABI
  Amd64AuditShadowRoots Amd64AuditReadObligations Amd64AuditLoadedRead
  Amd64AuditDerefRun Amd64AuditDerefInfer Amd64AuditDerefGrant.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The slot selected by the instruction

    The primary pointer slot must fit in the
    argument's object. The indexed read uses the
    same offset into that object's shadow array.
    Its value is the one present on entry. *)

Definition indexed_permission sy f a w storage v addr index :=
  let slot := get_reg S64 RAX v in
  let base := get_reg S64 RCX v in
  let p := indexed_target addr index v in
  exists root src,
    parameter_root sy f root /\ base = root_word w root /\ pointer_grant a w root slot /\
    object_region (root_id w root) (m_regions (objects w)) = Some src /\
    base <= slot /\ slot+8 <= r_end src /\ slot mod 8 = 0 /\
    array_base storage base <> 0 /\ p = shadow_slot storage base slot /\
    0 <= p /\ p+8 <= 2^48 /\
    (forall x, p <= x < p+8 -> shadow_byte w storage x) /\
    read_at S64 (bytes v) p = read_at S64 (bytes (initial w)) p.

Lemma indexed_slot sy f spec w storage rt h part l v op addr index :
  function_interface sy f = Some spec -> well_placed (bounds spec) w ->
  metadata_attempt rt h (bounds spec) w storage part l v ->
  audit_decode l = Some op -> touches op = IndexedRead addr index ->
  indexed_permission sy f (bounds spec) w storage v addr index.
Proof.
  intros Spec Layout (Part & -> & Authorized & Lo & Hi & Bytes & Word & _) Decode Read.
  destruct Part as [->| ->].
  - change (Some (IndexedLoad (mkAddress RDX 0) RSI RSI) = Some op) in Decode.
    injection Decode as <-. injection Read as <- <-.
    destruct Authorized as (root & Base & Grant & Array & Slot).
    destruct (pointer_region _ _ _ _ Layout Grant) as (src & Found & Begin & End & Aligned).
    rewrite <- Base in Begin.
    exists root,src. split; [exact (incoming_parameter _ _ _ _ Spec (proj1 Grant))|].
    split; [exact Base|]. split; [exact Grant|]. split; [exact Found|].
    split; [exact Begin|]. split; [exact End|]. split; [exact Aligned|].
    split; [exact Array|].
    assert (Target : indexed_target (mkAddress RDX 0) RSI v = read_operand ArrayPart v).
    { unfold indexed_target, effective_address. cbn [address_base address_displacement].
      now rewrite Z.add_0_r, wrap_add_l. }
    rewrite Target. exact (conj Slot (conj Lo (conj Hi (conj Bytes Word)))).
  - change (Some (Ordinary (ILoad S64 (mkAddress RSI 8) RSI)) = Some op) in Decode.
    injection Decode as <-. discriminate.
Qed.

(** ## Excluding other instructions

    The ordinary procedure rules reject indexed
    reads. The extra rule for an incoming argument
    handles only a fixed displacement from one
    register. Both therefore exclude this case. *)

Lemma ordinary_not_indexed rt h a w l v op addr index :
  safe_attempt rt h a w l v ->
  audit_decode l = Some op -> touches op <> IndexedRead addr index.
Proof.
  intros (actual & stack & Typed & [_ Permit] & _) Decode Read.
  rewrite Decode in Typed. injection Typed as <-. rewrite Read in Permit. exact Permit.
Qed.

Lemma pointer_not_indexed ps args rt h a w l v op addr index :
  pointer_attempt ps args rt h a w l v ->
  audit_decode l = Some op -> touches op <> IndexedRead addr index.
Proof.
  intros [Ordinary|(z & ad & dst & Typed & _)] Decode.
  - exact (ordinary_not_indexed _ _ _ _ _ _ _ _ _ Ordinary Decode).
  - rewrite Decode in Typed. injection Typed as ->. discriminate.
Qed.

Lemma shadow_indexed sy f spec w storage rt h l v op addr index :
  function_interface sy f = Some spec -> well_placed (bounds spec) w ->
  shadow_attempt rt h (bounds spec) w storage l v ->
  audit_decode l = Some op -> touches op = IndexedRead addr index ->
  indexed_permission sy f (bounds spec) w storage v addr index.
Proof.
  intros Spec Layout [Basic|(part & Metadata)] Decode Read.
  - contradiction (ordinary_not_indexed _ _ _ _ _ _ _ _ _ Basic Decode Read).
  - exact (indexed_slot _ _ _ _ _ _ _ _ _ _ _ _ _ Spec Layout Metadata Decode Read).
Qed.

Lemma extra_not_indexed rt hs entry code a w storage cx plan n pc l t op addr index :
  dereference_reason rt hs entry code a w storage cx plan n pc l t ->
  audit_decode l = Some op -> touches op <> IndexedRead addr index.
Proof.
  intros (_ & [[_ [Typed _]]|[_ (id & Eq & Typed & _)]]) Decode;
    rewrite Decode in Typed; injection Typed as ->; discriminate.
Qed.

(** ## All reachable indexed reads

    The result applies at the instruction before
    execution. The caller can therefore use it to
    reason about a missing byte as well as a load
    that reaches its next instruction. *)

Definition at_indexed w rt hs entry code (result : machine -> address -> gpr -> Prop) :=
  forall n pc v, arrives rt hs entry code (initial w) n pc v ->
  forall name suffix os op addr index, nth_error code pc = Some (Ins name suffix os) ->
    audit_decode (Ins name suffix os) = Some op ->
    touches op = IndexedRead addr index -> result v addr index.

Theorem register_indexed_visits a code entry w rt hs :
  procedure_abi a code entry ->
  well_placed a w -> poll_contract a w rt ->
  at_indexed w rt hs entry code (fun _ _ _ => False).
Proof.
  intros Checked Layout Poll n pc v Seen name suffix os op addr index At Decode Read.
  destruct (Checked _ _ _ Layout Poll _ _ _ Seen) as (_ & Every).
  exact (ordinary_not_indexed _ _ _ _ _ _ _ _ _ (proj1 (Every _ _ _ At)) Decode Read).
Qed.

Theorem stacked_indexed_visits ps args a code entry w rt hs :
  procedure_pointers ps args a code entry ->
  pointer_layout ps args a w -> pointer_contract ps args a w rt ->
  at_indexed w rt hs entry code (fun _ _ _ => False).
Proof.
  intros Checked Layout Poll n pc v Seen name suffix os op addr index At Decode Read.
  destruct (Checked _ _ _ Layout Poll _ _ _ Seen) as (_ & _ & Every).
  exact (pointer_not_indexed _ _ _ _ _ _ _ _ _ _ _ (proj1 (Every _ _ _ At)) Decode Read).
Qed.

Theorem shadow_indexed_visits sy f spec code w storage rt hs :
  function_interface sy f = Some spec ->
  shadow_procedure_abi (bounds spec) code (symbol spec) ->
  well_placed (bounds spec) w -> poll_contract (bounds spec) w rt ->
  shadow_layout (bounds spec) w storage -> shadow_poll w storage rt ->
  at_indexed w rt hs (symbol spec) code (indexed_permission sy f (bounds spec) w storage).
Proof.
  intros Spec Checked Layout Poll Metadata Stable n pc v Seen name suffix os op addr index At Decode Read.
  destruct (Checked _ _ _ _ Layout Metadata Poll Stable _ _ _ Seen) as (_ & _ & Every).
  exact (shadow_indexed _ _ _ _ _ _ _ _ _ _ _ _ Spec Layout (proj1 (Every _ _ _ At)) Decode Read).
Qed.

Theorem inferred_indexed_visits sy f spec code w storage rt hs :
  function_interface sy f = Some spec ->
  procedure_inferred (bounds spec) code (symbol spec) (context spec) ->
  well_placed (bounds spec) w -> poll_contract (bounds spec) w rt ->
  shadow_layout (bounds spec) w storage -> shadow_poll w storage rt -> shadow_roots w storage ->
  at_indexed w rt hs (symbol spec) code (indexed_permission sy f (bounds spec) w storage).
Proof.
  intros Spec (plan & _ & Checked) Layout Poll Metadata Stable Roots.
  intros n pc v Seen name suffix os op addr index At Decode Read.
  destruct (Checked _ _ _ hs Layout Metadata Roots Poll Stable) as (_ & _ & _ & Visits).
  destruct (Visits _ _ _ Seen) as (_ & _ & Every).
  destruct (Every _ _ _ At) as [[Attempt|Extra] _].
  - exact (shadow_indexed _ _ _ _ _ _ _ _ _ _ _ _ Spec Layout Attempt Decode Read).
  - contradiction (extra_not_indexed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Extra Decode Read).
Qed.
