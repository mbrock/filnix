(** We ask which addresses can reach the last load
    of the compiled two-step dereference. The caller
    chooses an arbitrary word for the pointer address.
    A wrong word cannot borrow the permission of the
    object that contains it.

    We prove that an attempt at the last load requires
    a live target, the right [[lower]] word and the
    exact address of its sole payload word. The proof
    applies before we know whether the load succeeds. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Checks Amd64Flow Amd64Procedure Amd64Access Amd64Guarded
  Amd64NativeHeap Amd64LoopAttempt Amd64AuditWorld Amd64AuditEffect
  Amd64AuditShadowSpan Amd64AuditShadowLayout Amd64AuditShadowRoots
  Amd64AuditPointerSpill Amd64AuditLoadedGuard Amd64AuditLoadedRead
  Amd64AuditReadObligations Amd64AuditDerefPlan Amd64AuditDerefRun
  Amd64AuditDerefExamples Amd64AuditDerefCaller.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The value in the primary slot

    The incoming root grants only a read. No other
    root permits a write into the slot. The pointer
    address therefore retains the bits the caller
    put there, including a deliberately invalid address. *)

Lemma follow_primary form dead address hole v :
  intact follow_bounds (follow_world form dead address hole) v ->
  read_at S64 (bytes v) 8192 = wrap S64 address.
Proof.
  intro Kept.
  assert (Readonly : write_protected follow_bounds (follow_world form dead address hole) (global_id 8192)).
  { intros r [<-|[]]. discriminate. }
  transitivity (read_at S64 (follow_bytes form dead address) 8192).
  - apply read_at_agree. intros i Range.
    apply (keep_unwritable _ _ _ _ Kept (global_id 8192) source_object eq_refl Readonly).
    change (8192 <= 8192+i < 8200). cbn [size_bytes] in Range. lia.
  - unfold follow_bytes. repeat rewrite read_write_at_apart by (cbn [size_bytes]; lia).
    apply read_write_at_same.
Qed.

Lemma follow_input form dead address hole v :
  fetched_lower follow_bounds (follow_world form dead address hole) (follow_storage form) v ->
  get_reg S64 RAX v = 8192 /\ get_reg S64 RSI v = target_lower form.
Proof.
  intros (root & c & Base & Grant & Lower & Root).
  destruct (pointer_region _ _ _ _ (follow_placed _ _ _ _) Grant)
    as (obj & Found & Begin & End & _).
  destruct Grant as [[<-|[]] _].
  change (get_reg S64 RCX v = 8192) in Base.
  change (Some source_object = Some obj) in Found. injection Found as <-.
  change (8192 <= get_reg S64 RAX v) in Begin.
  change (get_reg S64 RAX v + 8 <= 8200) in End.
  assert (Here : get_reg S64 RAX v = 8192) by lia.
  split; [exact Here|]. now rewrite Lower, Base, Here, follow_lower.
Qed.

Local Opaque follow_file follow_entry.

Lemma follow_visits form dead address hole hs :
  exists cx, dereference_visits follow_runtime hs follow_entry follow_file follow_bounds
    (follow_world form dead address hole) (follow_storage form) cx follow_plan.
Proof.
  destruct follow_checked as (cx & _ & Checked).
  destruct (follow_contract form dead address hole) as (Poll & Shadow).
  exists cx. exact (Checked _ _ _ _ (follow_placed _ _ _ _) (follow_shadow _ _ _ _)
                      (follow_roots _ _ _ _) Poll Shadow).
Qed.

Lemma follow_words form dead address hole hs n t :
  let w := follow_world form dead address hole in
  loaded_pair follow_runtime hs follow_entry follow_file follow_bounds w
    (follow_storage form) 42 n t ->
  get_reg S64 RAX t = wrap S64 address /\ get_reg S64 RCX t = target_lower form.
Proof.
  intros w (k & v & Earlier & Start & Loaded & Readable & Address & Lower).
  destruct (follow_visits form dead address hole hs) as (cx & _ & _ & _ & Visits).
  destruct (Visits _ _ _ Start) as (Stable & _).
  destruct (follow_input _ _ _ _ _ Loaded) as (Here & Value).
  split.
  - rewrite Address,Here. exact (follow_primary _ _ _ _ _ Stable).
  - exact (eq_trans Lower Value).
Qed.

(** ## Reaching the final load

    The second check must find a nonzero lower
    word. It must also prove that eight bytes fit
    between the primary address and the end of the
    target. That forces the address to equal the
    start of the target, since it is only eight
    bytes long. *)

Definition last_read := ins "mov" "q" [mem 0 "rax";reg "r10"].

Lemma last_read_position : nth_error follow_file 57 = Some last_read.
Proof. vm_compute. reflexivity. Qed.

Theorem follow_last form dead address hole hs n t :
  let w := follow_world form dead address hole in
  arrives follow_runtime hs follow_entry follow_file (initial w) n 57 t ->
  fetched_payload follow_runtime (hs n 57%nat) w last_read t S64 R10 1 /\
  get_reg S64 RAX t = wrap S64 address /\ get_reg S64 RCX t = target_lower form.
Proof.
  intros w Seen.
  destruct (follow_visits form dead address hole hs) as (cx & _ & _ & Reads & _).
  destruct (Reads n 57%nat t last_read (or_intror (or_introl eq_refl)) Seen last_read_position)
    as (Pair & [[Impossible _]|[_ Payload]]).
  - discriminate.
  - split; [exact Payload|]. exact (follow_words _ _ _ _ _ _ _ Pair).
Qed.

Theorem follow_requires form dead address hole hs n t :
  arrives follow_runtime hs follow_entry follow_file
    (follow_machine form dead address hole) n 57 t ->
  (form = Unboxed \/ form = Boxed) /\ dead = false /\ wrap S64 address = 12288.
Proof.
  intro Seen.
  destruct (follow_last _ _ _ _ _ _ _ Seen) as (Payload & Address & Lower).
  destruct Payload as (id & E & _ & _ & _ & _ & (obj & Found & Live & Begin & End) & _).
  rewrite Lower in E, Begin. rewrite Address in Begin, End.
  destruct (follow_regions _ _ _ Found) as [[Bad _]|[Target ->]].
  - rewrite Bad in E; destruct form; discriminate E.
  - rewrite Target in E. cbn [addr global_id] in E. split; [destruct form; try discriminate; auto|].
    destruct dead; [discriminate|]. split; [reflexivity|].
    change (wrap S64 address + 8 <= 12296) in End. lia.
Qed.

Corollary invalid_never_reaches form dead address hole hs n t :
  (target_lower form = 0 \/ dead = true \/ wrap S64 address <> 12288) ->
  ~ arrives follow_runtime hs follow_entry follow_file
      (follow_machine form dead address hole) n 57 t.
Proof.
  intros Invalid Seen. destruct (follow_requires _ _ _ _ _ _ _ Seen) as ([->| ->] & -> & Eq);
    cbn [target_lower] in Invalid; intuition discriminate.
Qed.

(** ## The word read

    No incoming root can write the target. If a
    machine reaches the final load, its result is
    either the caller's original data or a fault
    caused by a missing byte. *)

Lemma follow_target_word form address hole t :
  intact follow_bounds (follow_world form false address hole) t ->
  read_at S64 (bytes t) 12288 = 91.
Proof.
  intro Kept.
  assert (Readonly : write_protected follow_bounds (follow_world form false address hole) (global_id 12288)).
  { intros r [<-|[]]. discriminate. }
  transitivity (read_at S64 (follow_bytes form false address) 12288).
  - apply read_at_agree. intros i Range.
    apply (keep_unwritable _ _ _ _ Kept (global_id 12288) (target_object false) eq_refl Readonly).
    change (12288 <= 12288+i < 12296). cbn [size_bytes] in Range. lia.
  - reflexivity.
Qed.

Theorem follow_read_result form dead address hole hs n t :
  let s := follow_machine form dead address hole in
  arrives follow_runtime hs follow_entry follow_file s n 57 t ->
  procedure_step follow_runtime (hs n 57%nat) last_read t =
    if accessible S64 12288 s then Some (Continue None,set_reg S64 R10 91 t) else None.
Proof.
  intros s Seen.
  destruct (follow_requires _ _ _ _ _ _ _ Seen) as (_ & -> & Correct).
  destruct (follow_last _ _ _ _ _ _ _ Seen) as (Payload & Address & _).
  destruct Payload as (id & Eq & _ & _ & _ & _ & _ & _ & _ & Step).
  destruct (follow_visits form false address hole hs) as (cx & _ & _ & _ & Visits).
  destruct (Visits _ _ _ Seen) as (Stable & _).
  rewrite Step,Address,Correct, (follow_target_word _ _ _ _ Stable).
  unfold accessible. now rewrite (proj1 (keep_headers _ _ _ _ Stable)).
Qed.
