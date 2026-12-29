(** We start two compiled functions with the [[capability]] that
    the caller supplied. A pointer addition changes the address but
    keeps the capability. We prove that every attempted payload
    access has permission from that same capability, including the
    second load after the optimizer has removed a bound or a whole
    [[check]]. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Nanofil Require Validate.
From Backend Require Import Asm Layout Regs Checks Compile Amd64Compiled
  Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Asm Amd64Checks
  Amd64Flow Amd64Guarded Amd64Procedure Amd64ProcedureLoop Amd64LoopAttempt
  Amd64NativePolicy Amd64NativeHeader Amd64NativeTransfer Amd64NativeObject
  Amd64ProcedureExamples Amd64ProcedureAgreement Amd64NativeReadBack
  Amd64NativeReuseExample Amd64NativeEntry Amd64NativeReuseExampleEntry
  Amd64NativeReadBackEntry Amd64CompiledExamples Amd64RawAuthorityExamples
  Amd64ReuseAgreement Amd64NativeGuarantee.
Import ListNotations.
Local Open Scope Z_scope.

(** ## The caller's view of an operand

    The caller puts the address in [%rdx] and the lower word in
    [%rcx]. The prologue writes to a few stack slots. An object
    header must miss those slots. A null capability has no header. *)

Definition caller_input (apart : machine -> Prop) s m c :=
  guard_input s m (get_reg S64 RCX s) c /\ (c <> CNone -> apart s).

Definition caller_permission s v m c off n r :=
  let base := get_reg S64 RCX s in
  let p := effective_address (mkAddress RAX 0) v in
  p = get_reg S64 RDX s + off /\
  access_res m p c n r 1 = Some ok /\
  exists i reg ro, addr i = base /\ c = object_cap i ro /\ object_region i (m_regions m) = Some reg /\
    r_life reg = Live /\ (r = Write -> ro = false) /\
    base <= p /\ p + n <= r_end reg.

Theorem argument_permission apart s v m c off n r :
  caller_input apart s m c ->
  0 < n -> argument_access_with apart s v off n r ->
  caller_permission s v m c off n r.
Proof.
  intros [Input Apart] N (_ & Base & Address & Policy & Keep).
  assert (SomeCap : c <> CNone).
  { intros ->. inversion Input as [|b obj ro].
    - destruct Policy as [_ [[NotZero _] _]]. congruence.
    - destruct ro; discriminate. }
  destruct (Keep (Apart SomeCap)) as [Header _].
  pose proof (preserved_reverse _ _ Base Header) as Forward.
  pose proof (preserved_input _ _ _ _ _ Base Forward Input) as Current.
  assert (Operand : effective_address (mkAddress RAX 0) v = get_reg S64 RAX v).
  { unfold effective_address. cbn. rewrite Z.add_0_r. apply wrap_small, get_reg_range. }
  unfold caller_permission. rewrite Operand. split; [exact Address|]. split.
  - now apply (proj1 (native_permission _ _ _ _ _ _ _ N Base Current)).
  - exact (native_live _ _ _ _ _ _ _ N Base Current Policy).
Qed.

(** ## Two compiled functions

    Every payload operand in these functions uses [%rax] as
    its base register. The propositions identify each such
    instruction by its position, width, offset and rights.
    The transfer law also applies when that instruction faults
    and there is no later event in the trace. *)

Definition caller_safe (apart : machine -> Prop) entry code
    (site : nat -> Z -> size -> rights -> Prop) :=
  forall rt hs s m c k pc v l,
    user_mapping s -> caller_input apart s m c ->
    arrives rt hs entry code s k pc v ->
    nth_error code pc = Some l -> through_rax l = true ->
    exists off z r,
      site pc off z r /\
      caller_permission s v m c off (Z.of_nat (size_bytes z)) r /\
      full_transfer rt (hs k pc) l v v z (mkAddress RAX 0) r 1.

Definition read_site pc off z r :=
  ((pc = 25%nat /\ off = 8) \/ (pc = 32%nat /\ off = 0)) /\ z = S64 /\ r = Read.

Definition byte_site pc off z r :=
  (pc = 27%nat /\ off = 0 /\ z = S64 /\ r = Write) \/
  (pc = 31%nat /\ off = 3 /\ z = S8 /\ r = Read).

Lemma caller_reads code :
  read_operands code -> caller_safe separate_read_header read_back_entry code read_site.
Proof.
  intros Reads rt hs s m c k pc v l User Input At Line Use.
  destruct (Reads rt hs s k pc v l User At Line Use)
    as ([[First Access]|[Second [Access _]]] & _ & Transfer).
  - exists 8,S64,Read. split; [unfold read_site; auto|].
    split; [|exact Transfer]. eapply argument_permission; [exact Input|reflexivity|exact Access].
  - exists 0,S64,Read. split; [unfold read_site; auto|].
    split; [|exact Transfer]. eapply argument_permission; [exact Input|reflexivity|exact Access].
Qed.

Lemma caller_byte code :
  argument_operands code -> caller_safe separate_header byte_entry code byte_site.
Proof.
  intros Byte rt hs s m c k pc v l User Input At Line Use.
  destruct (Byte rt hs s k pc v l User At Line Use)
    as [(Store & _ & Access & Transfer)|(Load & _ & Access & Transfer & _)].
  - exists 0,S64,Write. split; [left; auto|].
    split; [|exact Transfer]. eapply argument_permission; [exact Input|reflexivity|exact Access].
  - exists 3,S8,Read. split; [right; auto|].
    split; [|exact Transfer]. eapply argument_permission; [exact Input|reflexivity|exact Access].
Qed.

(** Both results start with the unchecked IR and include the
    compiler's choice of checks. The ordinary compiler guarantees
    apply as well as the stronger caller property. *)

Definition caller_compilation source md apart entry site :=
  exists ps outputs code,
    compile_allocated_checks CMCombined source = Pieces ps /\
    force_pieces ps = Some outputs /\ nth_error outputs O = Some [code] /\
    final_module CMCombined source = Some md /\
    access_guarantees md outputs /\
    caller_safe apart entry code site.

Lemma caller_compiled source md apart entry site ps outputs code :
  compile_allocated_checks CMCombined source = Pieces ps ->
  force_pieces ps = Some outputs -> nth_error outputs O = Some [code] ->
  final_module CMCombined source = Some md ->
  caller_safe apart entry code site ->
  caller_compilation source md apart entry site.
Proof.
  intros Build Forced First Final Safe.
  destruct (compiled_attempts _ _ _ _ (or_introl Build) Forced)
    as (out & Found & _ & Guarantee).
  rewrite Final in Found. injection Found as <-.
  exists ps,outputs,code. exact (conj Build (conj Forced (conj First
    (conj Final (conj Guarantee Safe))))).
Qed.

Theorem compiled_read_capability :
  caller_compilation unchecked_reads reads_module separate_read_header read_back_entry read_site.
Proof.
  destruct compiled_read_arguments as (ps & outputs & Build & Forced & First & Final & _ & _ & Reads).
  exact (caller_compiled _ _ _ _ _ _ _ _ Build Forced First Final (caller_reads _ Reads)).
Qed.

Theorem compiled_byte_capability :
  caller_compilation unchecked_byte byte_module separate_header byte_entry byte_site.
Proof.
  destruct compiled_byte_arguments as (ps & outputs & code & Build & Forced & First & Final & _ & Byte).
  exact (caller_compiled _ _ _ _ _ _ _ _ Build Forced First Final (caller_byte _ Byte)).
Qed.

(** ## Denied permissions

    We do not have to run the procedure to completion to exclude
    an attempt. If the caller lacks permission for a site, no
    prefix can reach its operand, even with arbitrary choices for
    the processor's undefined flags. *)

Theorem denied_at_entry apart entry code site rt hs s m c k pc v l :
  caller_safe apart entry code site ->
  user_mapping s -> caller_input apart s m c ->
  nth_error code pc = Some l -> through_rax l = true ->
  (forall off z r, site pc off z r ->
    access_res m (get_reg S64 RDX s + off) c (Z.of_nat (size_bytes z)) r 1 <> Some ok) ->
  ~ arrives rt hs entry code s k pc v.
Proof.
  intros Safe User Input Line Use Denied At.
  destruct (Safe rt hs s m c k pc v l User Input At Line Use)
    as (off & z & r & Site & [Address [Pass _]] & _).
  apply (Denied off z r Site). now rewrite <- Address.
Qed.

Corollary no_null_attempt apart entry code site rt hs s m k pc v l :
  caller_safe apart entry code site ->
  user_mapping s -> caller_input apart s m CNone ->
  nth_error code pc = Some l -> through_rax l = true ->
  ~ arrives rt hs entry code s k pc v.
Proof.
  intros Safe User Null Line Use.
  exact (denied_at_entry _ _ _ _ _ _ _ _ _ _ _ _ _ Safe User Null Line Use
    ltac:(intros; discriminate)).
Qed.

(** Two objects can have the same address if the allocator reuses it
    after a free. The caller's [[capability]] tells us which object the
    caller tried to access. The address alone cannot tell us that. *)
Corollary no_freed_attempt apart entry code site rt hs s m c id reg k pc v l :
  caller_safe apart entry code site ->
  user_mapping s -> caller_input apart s m c ->
  (c = Obj id \/ c = Ro id) -> object_region id (m_regions m) = Some reg ->
  r_life reg = Freed ->
  nth_error code pc = Some l -> through_rax l = true ->
  ~ arrives rt hs entry code s k pc v.
Proof.
  intros Safe User Input Cap Region Dead Line Use At.
  destruct (Safe rt hs s m c k pc v l User Input At Line Use)
    as (off & z & r & Site & [_ [_ (i & obj & ro & L & C & Found & LiveNow & _)]] & _).
  unfold object_cap in C. destruct ro, Cap; congruence.
Qed.
