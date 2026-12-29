(** We prove memory safety for procedures that follow
    a pointer fetched from a checked slot. A payload
    access must have permission from an argument or
    from the [[capability]] obtained by an earlier
    read through such an argument.

    We locate that earlier read in the very execution
    that reaches the payload instruction. A fault at
    the payload cannot hide the attempted access.
    The procedure also protects the return word and
    restores the caller's saved registers. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Abi Layout Emit Regs Checks Compile
  Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Asm Amd64Checks Amd64Flow
  Amd64Procedure Amd64LoopAttempt Amd64PointerReadAttemptState
  Amd64AuditWorld Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditEffect
  Amd64AuditEffectProof Amd64AuditPermit Amd64AuditAccess Amd64AuditCheck
  Amd64AuditRun Amd64AuditABI Amd64AuditInterface Amd64AuditCompiler
  Amd64AuditSafety Amd64AuditPointerRun Amd64AuditShadowLayout
  Amd64AuditShadowAttempt Amd64AuditShadowRun Amd64AuditShadowRoots
  Amd64AuditReadObligations Amd64AuditLoadedGuard Amd64AuditLoadedRead
  Amd64AuditDerefPlan Amd64AuditDerefRun Amd64AuditDerefInfer Amd64AuditDerefGrant.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Permissions before the step

    We allow a second source of permission for
    payload reads. We first keep the exact earlier
    visit as a witness. We can then state the
    guarantee just in terms of the two objects. *)

Definition dereference_access sy f a w v op (extra : Z -> Z -> rights -> Z -> Prop) :=
  forall addr n need, touches op = Operand addr n need ->
    let p := effective_address addr v in
    0 < n /\ 0 <= p /\ p + n <= size_modulus S64 /\
    (need = Write -> p + n <= sp w \/ sp w + 8 <= p) /\
    (area_of addr = Payload ->
      granted_by_argument sy f a w p n need (alignment_of op) \/
      extra p n need (alignment_of op)).

Definition dereference_operand sy f a w v op :=
  dereference_access sy f a w v op (dereference_grant sy f a w).

Lemma dereference_metadata sy f rt h a w storage part l v extra :
  metadata_attempt rt h a w storage part l v ->
  exists op, audit_decode l = Some op /\ dereference_access sy f a w v op extra.
Proof.
  intros (Part & -> & _ & Begin & End & _).
  destruct Part as [->| ->].
  - exists (IndexedLoad (mkAddress RDX 0) RSI RSI).
    split; [reflexivity|]. intros addr n need Touch. discriminate.
  - exists (Ordinary (ILoad S64 (mkAddress RSI 8) RSI)).
    split; [reflexivity|]. intros addr n need Touch p. unfold p.
    cbn [touches ordinary_footprint] in Touch. injection Touch as <- <- <-.
    split; [reflexivity|]. split; [exact Begin|]. split.
    + change (read_operand BoxPart v + 8 <= 2 ^ 64). lia.
    + split; discriminate.
Qed.

Lemma dereference_header sy f rt h a w l v extra :
  fetched_header rt h w l v ->
  exists op, audit_decode l = Some op /\ dereference_access sy f a w v op extra.
Proof.
  intros (Decoded & _ & id & obj & Eq & _ & Header & Address & _).
  exists (Ordinary (ILoad S64 (mkAddress RCX (-16)) RDX)).
  split; [exact Decoded|]. intros addr n need Touch p. unfold p.
  cbn [touches ordinary_footprint] in Touch. injection Touch as <- <- <-.
  rewrite Address. pose proof (lower_range _ _ _ _ Header).
  change (size_modulus S64) with (2^64). change (operand_size S64) with 8.
  split; [lia|]. split; [lia|]. split; [lia|]. split; discriminate.
Qed.

Lemma dereference_payload sy f spec rt hs w storage code cx plan tick v h l z dst al :
  function_interface sy f = Some spec -> well_placed (bounds spec) w ->
  matches_plan code (symbol spec) cx plan ->
  loaded_pair rt hs (symbol spec) code (bounds spec) w storage (pointer_pc plan) tick v ->
  fetched_payload rt h w l v z dst al ->
  exists op, audit_decode l = Some op /\
    dereference_access sy f (bounds spec) w v op
      (earlier_slot sy f (bounds spec) w storage rt hs (symbol spec) code tick).
Proof.
  intros Spec Layout Plan Pair Payload.
  pose proof (fetched_grant _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Spec Layout Plan Pair Payload) as Earlier.
  destruct Payload as (id & Eq & Decoded & _ & _ & _ & _ & Begin & End & _).
  exists (Ordinary (ILoad z (mkAddress RAX 0) dst)). split; [exact Decoded|].
  intros addr n need Touch p. pose proof (operand_positive _ _ _ _ Touch) as Width.
  unfold p. cbn [touches ordinary_footprint] in Touch. injection Touch as <- <- <-.
  unfold effective_address. cbn [address_base address_displacement].
  rewrite Z.add_0_r, wrap_small by apply get_reg_range.
  split; [exact Width|]. split; [exact Begin|]. split.
  - change (size_modulus S64) with (2^64). lia.
  - split; [discriminate|]. intro User. right. exact Earlier.
Qed.

(** ## Ordinary instructions and additional reads

    Every ordinary instruction uses the original
    permission rules. Each additional instruction
    is a read. It can fault or update a register
    while leaving all memory unchanged. *)

Definition inferred_attempt spec rt hs w storage code plan tick pc l v :=
  shadow_attempt rt (hs tick pc) (bounds spec) w storage l v \/
  dereference_reason rt hs (symbol spec) code (bounds spec) w storage
    (context spec) plan tick pc l v.

Lemma inferred_before sy f spec rt hs w storage code plan tick pc l v :
  function_interface sy f = Some spec -> well_placed (bounds spec) w ->
  matches_plan code (symbol spec) (context spec) plan ->
  inferred_attempt spec rt hs w storage code plan tick pc l v ->
  exists op, audit_decode l = Some op /\
    dereference_access sy f (bounds spec) w v op
      (earlier_slot sy f (bounds spec) w storage rt hs (symbol spec) code tick).
Proof.
  intros Spec Layout Plan [[(op & stack & Decoded & _ & Before & _)|(part & Attempt)]|
                            (Pair & [[_ Header]|[_ Payload]])].
  - exists op. split; [exact Decoded|]. intros addr n need Touch p.
    destruct (Before _ _ _ Touch) as (Allowed & Width & Begin & End & Grant & _).
    split; [exact Width|]. split; [exact Begin|]. split; [exact End|]. split.
    + intros ->. exact (allowed_write_return _ _ _ _ Layout Allowed).
    + intro User. left. exact (argument_permission _ _ _ _ _ _ _ _ Spec (Grant User)).
  - exact (dereference_metadata _ _ _ _ _ _ _ _ _ _ _ Attempt).
  - exact (dereference_header _ _ _ _ _ _ _ _ _ Header).
  - exact (dereference_payload _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
             Spec Layout Plan Pair Payload).
Qed.

Lemma inferred_after spec rt hs w storage code plan tick pc l v act t :
  intact (bounds spec) w v ->
  inferred_attempt spec rt hs w storage code plan tick pc l v ->
  procedure_step rt (hs tick pc) l v = Some (act,t) ->
  intact (bounds spec) w t.
Proof.
  intros Kept [[(op & stack & _ & _ & _ & After)|(part & _ & _ & _ & _ & _ & _ & _ & Read)]|
                (_ & [[_ Header]|[_ Payload]])] Step.
  - exact (proj1 (proj2 (After _ _ Step))).
  - rewrite Read in Step. destruct (accessible _ _ _); [|discriminate].
    injection Step as _ <-. eapply preserves_trans; [exact Kept|].
    apply preserves_same; reflexivity.
  - destruct (fetched_header_continues _ _ _ _ _ _ _ Header Step) as (_ & Bytes & Mapped).
    exact (preserves_trans _ _ _ _ _ Kept (preserves_same _ _ _ _ Mapped Bytes)).
  - destruct (fetched_payload_continues _ _ _ _ _ _ _ _ _ _ Payload Step)
      as (_ & Bytes & Mapped).
    exact (preserves_trans _ _ _ _ _ Kept (preserves_same _ _ _ _ Mapped Bytes)).
Qed.

(** ## All visits in the procedure

    An arrival includes the instruction count and
    the machine about to attempt this instruction.
    If the operand uses a fetched pointer, we give
    the smaller count of the actual slot read. *)

Theorem inferred_visit_permissions sy f spec code :
  function_interface sy f = Some spec ->
  procedure_inferred (bounds spec) code (symbol spec) (context spec) ->
  forall w rt hs, well_placed (bounds spec) w -> poll_contract (bounds spec) w rt ->
  forall storage, shadow_layout (bounds spec) w storage ->
    shadow_poll w storage rt -> shadow_roots w storage ->
  forall tick pc v, arrives rt hs (symbol spec) code (initial w) tick pc v ->
    intact (bounds spec) w v /\
    forall name suffix os, nth_error code pc = Some (Ins name suffix os) ->
    exists op, audit_decode (Ins name suffix os) = Some op /\
      dereference_access sy f (bounds spec) w v op
        (earlier_slot sy f (bounds spec) w storage rt hs (symbol spec) code tick) /\
      forall act t, procedure_step rt (hs tick pc) (Ins name suffix os) v = Some (act,t) ->
        instruction_effect v t op /\ intact (bounds spec) w t /\
        forall target, act = Stop (Returned target) -> pointer_return w target t.
Proof.
  intros Spec (plan & Plan & Safe) w rt hs Layout Poll storage Metadata Stable Roots tick pc v Seen.
  destruct (Safe _ _ rt hs Layout Metadata Roots Poll Stable) as (_ & _ & _ & Visits).
  destruct (Visits _ _ _ Seen) as (Known & _ & Every). split; [exact Known|].
  intros name suffix os At. destruct (Every _ _ _ At) as (Attempt & Exit).
  destruct (inferred_before _ _ _ rt hs _ storage _ _ tick pc _ _ Spec Layout Plan Attempt)
    as (op & Decode & Permissions).
  exists op. split; [exact Decode|]. split; [exact Permissions|].
  intros act t Step. split.
  - rewrite (audit_decode_sound rt (hs tick pc) _ _ _ Decode) in Step.
    exact (audit_effect _ _ _ _ _ _ Step).
  - split.
    + exact (inferred_after spec rt hs w storage code plan tick pc _ _ _ _ Known Attempt Step).
    + intros target ->. destruct (Exit target t Step) as [_ Word Stack Saved].
      exact (conj Word (conj Stack Saved)).
Qed.

Definition dereference_safe_entry sy f spec code :=
  forall w rt hs, well_placed (bounds spec) w -> poll_contract (bounds spec) w rt ->
  forall storage, shadow_layout (bounds spec) w storage ->
    shadow_poll w storage rt -> shadow_roots w storage ->
  forall tick pc v, arrives rt hs (symbol spec) code (initial w) tick pc v ->
    (forall x, sp w <= x < sp w + 8 -> bytes v x = bytes (initial w) x) /\
    forall name suffix os, nth_error code pc = Some (Ins name suffix os) ->
    exists op, audit_decode (Ins name suffix os) = Some op /\
      dereference_operand sy f (bounds spec) w v op /\
      forall act t, procedure_step rt (hs tick pc) (Ins name suffix os) v = Some (act,t) ->
        instruction_effect v t op /\
        (forall x, sp w <= x < sp w + 8 -> bytes t x = bytes (initial w) x) /\
        forall target, act = Stop (Returned target) -> pointer_return w target t.

Theorem inferred_entry_permissions sy f spec code :
  function_interface sy f = Some spec ->
  procedure_inferred (bounds spec) code (symbol spec) (context spec) ->
  dereference_safe_entry sy f spec code.
Proof.
  intros Spec Checked w rt hs Layout Poll storage Metadata Stable Roots tick pc v Seen.
  destruct (inferred_visit_permissions _ _ _ _ Spec Checked _ _ _ Layout Poll
              _ Metadata Stable Roots _ _ _ Seen) as (Intact & Every).
  split; [exact (keep_return _ _ _ _ Intact)|]. intros name suffix os At.
  destruct (Every _ _ _ At) as (op & Decode & Before & After).
  exists op. split; [exact Decode|]. split.
  - intros addr n need Touch p.
    destruct (Before _ _ _ Touch) as (Width & Begin & End & Outside & Grant).
    split; [exact Width|]. split; [exact Begin|]. split; [exact End|]. split; [exact Outside|].
    intro User. destruct (Grant User) as [Argument|Fetched]; [now left|right].
    exact (earlier_grant _ _ _ _ _ _ _ _ _ _ _ _ _ _ Metadata Roots Fetched).
  - intros act t Step. destruct (After _ _ Step) as (Effect & Kept & Return).
    exact (conj Effect (conj (keep_return _ _ _ _ Kept) Return)).
Qed.
