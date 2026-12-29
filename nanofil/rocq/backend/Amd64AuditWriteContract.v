(** We account for every indexed write in an accepted
    assembly file. The instruction must belong to a
    pointer store through an argument. Its shadow slot
    uses the same byte offset as the primary word. The
    source lower word is either zero or the [[lower]]
    word of an incoming pointer. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Abi Layout Emit Regs Checks Compile
  Amd64Compiled Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64LoopAttempt Amd64PointerReadAttemptState
  Amd64AuditWorld Amd64AuditDecode Amd64AuditEffect Amd64AuditCheck
  Amd64AuditRun Amd64AuditABIRun Amd64AuditInterface Amd64AuditCompiler
  Amd64AuditSafety Amd64AuditIncoming Amd64AuditPointerRun
  Amd64AuditShadowLayout Amd64AuditShadowAttempt Amd64AuditShadowRun
  Amd64AuditShadowABI Amd64AuditShadowRoots Amd64AuditLoadedRead
  Amd64AuditDerefRun Amd64AuditDerefInfer Amd64AuditDerefGrant
  Amd64AuditWriteLayout Amd64AuditWritePermission Amd64AuditWriteEffects
  Amd64AuditWriteRun Amd64AuditWritePair Amd64AuditSelected Amd64AuditContracts
  Amd64AuditContractReport Amd64AuditContractSafety Amd64AuditContractIndexed
  Amd64AuditAllocCompiler.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Excluding the other contracts

    Ordinary instructions cannot write through an
    index register. The extra permissions for incoming
    stack arguments and for pointer lookups only permit
    reads. Each proof works before the instruction runs. *)

Lemma ordinary_no_indexed_write rt h a w l v op addr index :
  safe_attempt rt h a w l v ->
  audit_decode l = Some op -> touches op <> IndexedWrite addr index.
Proof.
  intros (actual & stack & Typed & [_ Permit] & _) Decode Write.
  rewrite Decode in Typed. injection Typed as <-. rewrite Write in Permit. exact Permit.
Qed.

Lemma argument_no_indexed_write ps args rt h a w l v op addr index :
  pointer_attempt ps args rt h a w l v ->
  audit_decode l = Some op -> touches op <> IndexedWrite addr index.
Proof.
  intros [Ordinary|(z & ad & dst & Typed & _)] Decode.
  - exact (ordinary_no_indexed_write _ _ _ _ _ _ _ _ _ Ordinary Decode).
  - rewrite Decode in Typed. injection Typed as ->. discriminate.
Qed.

Lemma lookup_no_indexed_write rt h a w storage l v op addr index :
  shadow_attempt rt h a w storage l v ->
  audit_decode l = Some op -> touches op <> IndexedWrite addr index.
Proof.
  intros [Basic|(part & Part & -> & _)] Decode.
  - exact (ordinary_no_indexed_write _ _ _ _ _ _ _ _ _ Basic Decode).
  - destruct Part as [->| ->]; injection Decode as <-; discriminate.
Qed.

Lemma extra_no_indexed_write rt hs entry code a w storage cx plan n pc l t op addr index :
  dereference_reason rt hs entry code a w storage cx plan n pc l t ->
  audit_decode l = Some op -> touches op <> IndexedWrite addr index.
Proof.
  intros (_ & [[_ [Typed _]]|[_ (id & Eq & Typed & _)]]) Decode;
    rewrite Decode in Typed; injection Typed as ->; discriminate.
Qed.

(** ## The two pointer arguments

    We recover the argument that supplied the writable
    object and, when the lower word came from another
    register, the argument that supplied that register.
    The two arguments may name the same object. *)

Definition write_arguments sy f a w storage v :=
  (get_reg S64 RSI v = 0 \/
    exists src, parameter_root sy f src /\ In src (root_registers a) /\
      get_reg S64 RSI v = root_word w src) /\
  exists dst, parameter_root sy f dst /\ store_address a w storage dst v /\
    isolated_slot w storage (root_id w dst) (shadow_destination v).

Lemma write_arguments_sound sy f spec w storage v :
  function_interface sy f = Some spec ->
  shadow_write_attempt (bounds spec) w storage v ->
  write_arguments sy f (bounds spec) w storage v.
Proof.
  intros Spec (Source & _ & _ & _ & dst & Target & Apart).
  split.
  - destruct Source as [Zero|(src & Root & Word)]; [now left|right].
    exists src. exact (conj (incoming_parameter _ _ _ _ Spec Root) (conj Root Word)).
  - exists dst. split; [|exact (conj Target Apart)].
    destruct Target as (_ & [Root _] & _). exact (incoming_parameter _ _ _ _ Spec Root).
Qed.

(** ## The selected entry

    A visit to an indexed write identifies the exact
    opcode and the two destinations. It also describes
    the machine's next two steps. The first store can
    succeed even if the second one faults. *)

Definition indexed_write_contract c sy f spec code :=
  forall w rt hs, contract_caller c f (bounds spec) w rt ->
  forall tick pc v, arrives rt hs (symbol spec) code (initial w) tick pc v ->
  forall name suffix os op addr index, nth_error code pc = Some (Ins name suffix os) ->
    audit_decode (Ins name suffix os) = Some op ->
    touches op = IndexedWrite addr index ->
    c = StoreInputs /\ op = shadow_store /\ addr = mkAddress RDX 0 /\ index = R8 /\
    (exists storage, store_layout (bounds spec) w storage /\
       store_runtime (bounds spec) w storage rt /\
       shadow_write_attempt (bounds spec) w storage v /\
       write_arguments sy f (bounds spec) w storage v) /\
    write_pair rt hs code (symbol spec) (initial w) tick pc (Ins name suffix os) v.

Lemma indexed_write_contract_sound rounds outputs item p c sy :
  selected_control_for (contract_helpers c) outputs item p ->
  function_interface sy (entry_function p) = Some (entry_spec p) ->
  check_contract rounds c p = true ->
  indexed_write_contract c sy (entry_function p) (entry_spec p) (entry_file p).
Proof.
  intros Control Spec Checked w rt hs Caller n pc v Seen name suffix os op addr index At Decode Write.
  pose proof (contract_sound _ _ _ _ _ _ Control Spec Checked) as Entry.
  destruct c.
  - destruct Caller as [Layout Poll]. exfalso.
    pose proof (register_control_abi _ _ _ _ Control Checked) as ABI.
    destruct (ABI _ _ _ Layout Poll _ _ _ Seen) as [_ Every].
    exact (ordinary_no_indexed_write _ _ _ _ _ _ _ _ _ (proj1 (Every _ _ _ At)) Decode Write).
  - destruct Caller as [Layout Poll]. exfalso.
    destruct (Entry _ _ _ Layout Poll _ _ _ Seen) as (_ & _ & Every).
    exact (argument_no_indexed_write _ _ _ _ _ _ _ _ _ _ _ (proj1 (Every _ _ _ At)) Decode Write).
  - destruct Caller as (Layout & Poll & storage & Metadata & Stable). exfalso.
    destruct (Entry _ _ _ _ Layout Metadata Poll Stable _ _ _ Seen) as (_ & _ & Every).
    exact (lookup_no_indexed_write _ _ _ _ _ _ _ _ _ _ (proj1 (Every _ _ _ At)) Decode Write).
  - destruct Caller as (Layout & Poll & storage & Metadata & Stable & Roots). exfalso.
    destruct Entry as (plan & _ & Pass).
    destruct (Pass _ _ _ hs Layout Metadata Roots Poll Stable) as (_ & _ & _ & Visits).
    destruct (Visits _ _ _ Seen) as (_ & _ & Every).
    destruct (Every _ _ _ At) as [[Attempt|Extra] _].
    + exact (lookup_no_indexed_write _ _ _ _ _ _ _ _ _ _ Attempt Decode Write).
    + exact (extra_no_indexed_write _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Extra Decode Write).
  - destruct Caller as (Layout & storage & Metadata & Runtime).
    destruct (write_pair_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Entry Layout Metadata Runtime Seen At Decode Write) as [Attempt Pair].
    destruct (proj2 (Entry _ _ _ _ Layout Metadata Runtime _ _ _ Seen) _ _ _ At)
      as (actual & stack & Typed & _ & Shape & _).
    rewrite Decode in Typed. injection Typed as <-.
    destruct (Shape _ _ Write) as (Store & Base & Reg & _).
    split; [reflexivity|]. split; [exact Store|]. split; [exact Base|]. split; [exact Reg|].
    split; [|exact Pair]. exists storage.
    split; [exact Metadata|]. split; [exact Runtime|]. split; [exact Attempt|].
    exact (write_arguments_sound _ _ _ _ _ _ Spec Attempt).
  - destruct Caller as (Layout & Poll & Handler). exfalso.
    exact (proj2 (local_no_index _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Control Checked Layout Poll Handler Seen At Decode) Write).
  - destruct Caller as (Layout & Poll & Runtime).
    destruct (proj2 (Entry _ _ _ Layout Poll Runtime _ _ _ Seen) _ _ _ At)
      as (actual & Typed & Direct & _).
    rewrite Decode in Typed. injection Typed as <-.
    exfalso. exact (proj2 (Direct addr index) Write).
Qed.

(** ## The compiler report

    An accepted translation unit supplies an entry
    contract at each function's position. The theorem
    uses those same positions in the emitted file. *)

Definition indexed_write_contracts md outputs cs :=
  forall item f, nth_error md item = Some (IFunc f) ->
  exists spec c, nth_error cs item = Some (Some c) /\
    function_interface (module_symbols md) f = Some spec /\
    indexed_write_contract c (module_symbols md) f spec (output_lines outputs).

Theorem audited_indexed_stores rounds md outputs cs :
  audit_contracts rounds md outputs = inl cs ->
  indexed_write_contracts md outputs cs.
Proof.
  intros Checked item f At.
  destruct (audited_contract _ _ _ _ _ _ Checked At)
    as (spec & code & c & Choice & Selected).
  destruct (select_entry_for_sound _ _ _ _ _ _ _ Selected)
    as ((_ & _ & Spec & _) & Control & Good).
  exists spec,c. exact (conj Choice (conj Spec
    (indexed_write_contract_sound _ _ _ _ _ _ Control Spec Good))).
Qed.

Theorem indexed_write_report rounds final result md outputs cs :
  report_contracts rounds final result = AcceptedContracts md outputs cs ->
  indexed_write_contracts md outputs cs.
Proof.
  unfold report_contracts. destruct result as [| |parts]; try discriminate.
  destruct (force_pieces parts) as [pieces|]; [|discriminate].
  destruct (final tt) as [ir|]; [|discriminate].
  destruct (audit_contracts _ _ _) as [found|] eqn:Checked; [|discriminate].
  intro Success. injection Success as <- <- <-. exact (audited_indexed_stores _ _ _ _ Checked).
Qed.

Theorem indexed_write_program md outputs cs :
  contract_program md outputs cs -> indexed_write_contracts md outputs cs.
Proof.
  intro Program.
  destruct (contract_checked _ _ _ Program) as [rounds Checked].
  exact (audited_indexed_stores _ _ _ _ Checked).
Qed.
