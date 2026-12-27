(** A reused access no longer names its [[proof]] in the
    machine code. Two different proofs can name the same
    pointer. We keep the original instruction, proof name and
    operand together while locating the native instruction.
    This lets an earlier guard justify the exact use at the
    requested position. *)

From Stdlib Require Import List ZArith.
From Nanofil Require Import Term Syntax Validate Walk.
From Backend Require Import Text Asm Plan Abi Layout EmitInst Emit Regs Amd64LoopGuard
  Amd64LoopOperand Amd64LoopAttempt Amd64ReusePosition Amd64RawAuthority
  Amd64StaticUses Amd64NativeReuseSetup
  Amd64NativeReuse Amd64NativeReusePlan Amd64NativeReuseSites Amd64NativeReuseTransfer
  Amd64PointerReadAttemptState Amd64PointerReadAttemptEntry Amd64PointerReadAttempt
  Amd64NativeReuseFlight Amd64NativeReusePointer Amd64NativeReuseReadTransfer Amd64ScalarMove.
From Backend Require Fuse.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The operand of the original instruction

    The selected access keeps the signed displacement. For a
    pointer load, the original instruction also fixes the
    access type and the required permission. *)

Lemma reused_access_fields raw q p ac x off need :
  Fuse.proven_access Fuse.Heap raw q (AtValue p) = Some ac ->
  Validate.raw_access raw = Some (q,x,off,need) ->
  access_place ac = AtValue p /\ Fuse.access_offset ac = off /\
  (forall d, ac = ALoadPointer d off load_effects (AtValue p) ->
    x = Validate.XPtr /\ need = Read).
Proof.
  unfold Fuse.proven_access.
  repeat match goal with
  | |- (match ?t with _ => _ end) = _ -> _ => destruct t; try discriminate
  end; intros Found Raw; injection Found as <-; try discriminate;
    injection Raw as _ <- <- <-.
  all: split; [reflexivity|].
  all: split; [reflexivity|].
  all: intros dst Eq; try discriminate; split; reflexivity.
Qed.

(** ## The instructions that can touch memory

    We identify the input moves before considering a visit to
    any memory operand. An integer instruction has one operand.
    A pointer load can read several metadata words before it
    reads the address. *)

Definition reuse_at_operand f pl code b raw q p x off need :=
  exists ac pre em i post,
    let label := b_label b in
    let first := List.length pre in
    Fuse.proven_access Fuse.Heap raw q (AtValue p) = Some ac /\
    access_place ac = AtValue p /\ Fuse.access_offset ac = off /\
    reusable_kind ac /\ (-2147483648 <= off <= 2147483647)%Z /\
    reuse_emission f pl em /\
    code = pre ++ reuse_lines em label i ac ++ post /\
    (forall rt hs entry s z n t,
      scalar_payload ac = Some z ->
      arrives rt hs entry code s n (first + reuse_offset em p ac) t ->
      reuse_attempt rt hs entry code s first em ac p z n t /\
      authorized_reuse rt hs entry code s first em ac p x need raw q z n t) /\
    (forall d, ac = ALoadPointer d off load_effects (AtValue p) ->
      x = Validate.XPtr /\ need = Read /\
      forall rt hs entry s part n v,
        let lo := lookup_first first em p off in
        (read_entry code entry lo part \/
         private_read_labels code entry lo (reuse_context em) label (decimal i)) ->
        arrives rt hs entry code s n (lo + read_offset part) v ->
        reuse_read_attempt rt hs entry code s first em p off part n v /\
        guarded_reuse_read rt hs entry code s first em p off raw q part n v).

(** We use the same lines for an attempted access and its
    transfer theorem. The transfer requires a covering guard
    earlier in the execution. A pointer read also needs the
    root to supply the lower word from that guard. *)
Theorem reuse_at_position sy f pl code b raw q p x off need :
  lower_function sy f = Some pl ->
  (if setjmp_func f then Some (Emit.function_code false pl) else function_code_allocated sy f pl)
    = Some code ->
  Validate.raw_access raw = Some (q,x,off,need) ->
  reuse_plan_at pl b raw q p ->
  reuse_at_operand f pl code b raw q p x off need.
Proof.
  intros Lower Emit Raw (pb & ac & Block & Label & Member & Access).
  destruct (reused_access_fields _ _ _ _ _ _ _ Access Raw) as (Place & Delta & Pointer).
  destruct (planned_reuse _ _ _ _ _ Lower Block Member) as (v & _ & Kind & Range & _).
  destruct (emitted_reuse _ _ _ _ _ _ Lower Emit Block Member)
    as (pre & em & i & post & Use & Code).
  rewrite Label in Code. rewrite Delta in Range.
  exists ac,pre,em,i,post. intros label first.
  split; [exact Access|]. split; [exact Place|]. split; [exact Delta|].
  split; [exact Kind|]. split; [exact Range|]. split; [exact Use|]. split; [exact Code|].
  assert (Lines : placed_at code first (reuse_lines em label i ac)).
  { rewrite Code. apply placed_in_piece. }
  split.
  - intros rt hs entry s z n t Width Seen. split.
    + exact (scalar_attempted_reuse _ _ _ _ _ _ _ _ _ _ _ _ _ _ Place Width Lines Seen).
    + rewrite <- Delta in Raw.
      exact (scalar_reused_transfer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        Place Access Raw Width Lines Seen).
  - intros d Form. destruct (Pointer d Form) as [-> ->]. split; [reflexivity|].
    split; [reflexivity|]. intros rt hs entry s part n t lo Safe Seen.
    rewrite Form in Lines.
    assert (Attempt : reuse_read_attempt rt hs entry code s first em p off part n t).
    { eapply attempted_reuse_read; [exact Lines| |exact Seen].
      destruct Safe as [Checked|Private]; [exact Checked|].
      destruct (reuse_read_lines em label i p d off) as (tail & Setup).
      rewrite Setup in Lines. destruct (placed_split _ _ _ _ Lines) as [_ Body].
      destruct (placed_split _ _ _ _ Body) as [Region _].
      intros _. exact (private_read_entry _ _ _ _ _ _ Region Private). }
    split; [exact Attempt|].
    exact (reused_read_transfer _ _ _ _ _ _ _ _ _ _ _ _ _ _ Raw Attempt).
Qed.

(** ## The live fact at the requested position

    A fact names the pointer and the range that a check
    established. For a wider access the validator may also use
    a hull. The native transfer theorem still asks for evidence
    that covers the entire operand. *)

Definition reused_at_fact md f pl code b k raw q x off need :=
  exists live fa,
    position_facts md f b k = Some (live,None) /\
    fact_of q live = Some fa /\
    (covered_access raw q (f_lo fa) (f_hi fa) (f_r fa) (f_al fa) = true \/
     hull_covered raw q (f_p fa) (f_lo fa) (f_al fa) live (s_once (fn_src md f)) = true) /\
    reuse_at_operand f pl code b raw q (f_p fa) x off need.

Corollary static_reused_attempts sy md f pl code b k raw q x off need :
  lower_function sy f = Some pl ->
  (if setjmp_func f then Some (Emit.function_code false pl) else function_code_allocated sy f pl)
    = Some code ->
  Validate.raw_access raw = Some (q,x,off,need) ->
  static_reuse md f pl code b k raw q ->
  reused_at_fact md f pl code b k raw q x off need.
Proof.
  intros Lower Emit Raw (live & fa & At & Fact & Covers & Plan & _).
  exists live,fa. split; [exact At|]. split; [exact Fact|]. split; [exact Covers|].
  exact (reuse_at_position _ _ _ _ _ _ _ _ _ _ _ Lower Emit Raw Plan).
Qed.
