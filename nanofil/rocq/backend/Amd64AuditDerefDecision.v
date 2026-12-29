(** We take an arbitrary machine word from the
    caller's pointer slot. We prove that the emitted
    [[check]] reaches the last load exactly when the
    target has a live capability and the whole word
    fits inside the target.

    On rejection we locate the branch destination
    in the same assembly file. Both destinations
    retain the exact address and lower word fetched
    from the caller. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Plan Layout EmitInst Amd64Word Amd64Machine
  Amd64Step Amd64Checks Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64Access
  Amd64Guarded Amd64NativeHeap Amd64LoopGuard Amd64LoopAttempt Amd64AuditWorld
  Amd64AuditGuard Amd64AuditGuardArrival Amd64AuditDerefPlan Amd64AuditDerefRun
  Amd64AuditDerefExamples Amd64AuditDerefCaller Amd64AuditDerefAuthority.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The target capability

    The loaded lower word is either zero or the
    address of the target object. The first object
    in the region list owns the pointer slot and
    grants no access through the loaded pointer. *)

Definition target_cap form :=
  match form with Unboxed | Boxed => Obj (Oid 12288 O) | NoArray | Cleared => CNone end.

Lemma follow_root form dead c :
  native_root (follow_objects dead) (fun b => oid_eqb b (Oid 8192 O)) (target_lower form) c ->
  c = target_cap form.
Proof.
  intro Root. inversion Root as [|d reg F]; subst.
  - destruct form; first [reflexivity|discriminate].
  - destruct (follow_regions _ _ _ F) as [[E _]|[E _]]; subst d;
      destruct form; first [reflexivity|discriminate].
Qed.

Definition target_accepts form dead x :=
  (target_lower form =? 12288) && negb dead && (x =? 12288).

Lemma target_range dead x :
  ((12288 <=? x) && (x+8 <=? target_end dead)) =
  (negb dead && (x =? 12288)).
Proof.
  apply Bool.eq_true_iff_eq. rewrite !andb_true_iff, !Z.leb_le, Z.eqb_eq.
  destruct dead; cbn [target_end negb]; intuition discriminate || lia.
Qed.

Lemma target_decision form dead x :
  access_decision (access_res (follow_objects dead) x (target_cap form) 8 Read 1) =
  Some (target_accepts form dead x).
Proof.
  destruct form; try reflexivity.
  all: change (access_decision
    (Some (if (12288 <=? x) && (x+8 <=? target_end dead)
           then aligned_res x 1 else RTrap OutOfBounds)) =
    Some (negb dead && (x =? 12288))).
  all: rewrite target_range; unfold aligned_res; rewrite Z.mod_1_r;
    destruct (negb dead && (x =? 12288)); reflexivity.
Qed.

(** ## The destination in the machine code

    We recover the name on the first conditional
    branch from the placement of the guard. The
    procedure's label lookup tells us where that
    branch resumes execution. *)

Local Open Scope nat_scope.

Lemma target_label :
  nth_error follow_file 49 = Some (ins0 "jz" [sym ".Lfollow..fail.8.0.1"]) /\
  label_pc follow_file ".Lfollow..fail.8.0.1" = Some 67.
Proof. vm_compute. now split. Qed.

Local Opaque follow_file follow_entry.

Lemma target_failure cx :
  placed_at follow_file 48 (guard_lines cx None 8 Read 1) ->
  label_pc follow_file (failure_label_aligned cx 8 Read 1) = Some 67.
Proof.
  intro Placed.
  pose proof (Placed 1 (ins0 "jz" [sym (failure_label_aligned cx 8 Read 1)]) eq_refl) as At.
  change (48+1) with 49 in At.
  rewrite (proj1 target_label) in At.
  remember (failure_label_aligned cx 8 Read 1) as dst in At |- *.
  injection At as <-. exact (proj2 target_label).
Qed.

Lemma target_branch form dead address hole hs n t :
  arrives follow_runtime hs follow_entry follow_file
    (follow_machine form dead address hole) n 48 t ->
  get_reg S64 RAX t = wrap S64 address /\
  get_reg S64 RCX t = target_lower form /\
  exists cx,
    placed_at follow_file 48 (guard_lines cx None 8 Read 1) /\
    decides (guard_lines cx None 8 Read 1) t
      (failure_label_aligned cx 8 Read 1)
      (target_accepts form dead (wrap S64 address)).
Proof.
  intro Seen.
  destruct follow_checked as (cx & Plan & Checked).
  destruct (follow_contract form dead address hole) as (Poll & Shadow).
  destruct (Checked _ _ _ hs (follow_placed _ _ _ _) (follow_shadow _ _ _ _)
              (follow_roots _ _ _ _) Poll Shadow) as (_ & Decision & _).
  destruct (Decision n t Seen) as (Pair & c & pass & Root & Answer & Tests).
  destruct (follow_words _ _ _ _ _ _ _ Pair) as (Address & Lower).
  split; [exact Address|]. split; [exact Lower|]. exists cx. split.
  - exact (second_placed _ _ _ _ Plan).
  - rewrite Lower in Root. rewrite (follow_root _ _ _ Root),Address in Answer.
    change (access_decision (access_res (follow_objects dead) (wrap S64 address)
             (target_cap form) 8 Read 1) = Some pass) in Answer.
    rewrite target_decision in Answer. injection Answer as <-. exact Tests.
Qed.

(** ## Following the branch

    The successful path executes nine instructions.
    The rejecting path jumps as soon as a test fails.
    The reporter therefore sees the two words that
    determined the result of the check. *)

Theorem follow_branch form dead address hole hs n t :
  let s := follow_machine form dead address hole in
  let pass := target_accepts form dead (wrap S64 address) in
  arrives follow_runtime hs follow_entry follow_file s n 48 t ->
  exists k v,
    (if pass then k = n+9 else n < k <= n+9) /\
    arrives follow_runtime hs follow_entry follow_file s k (if pass then 57 else 67) v /\
    check_keeps t v /\
    get_reg S64 RAX v = wrap S64 address /\ get_reg S64 RCX v = target_lower form.
Proof.
  intros s pass Seen.
  destruct (target_branch _ _ _ _ _ _ _ Seen) as (Address & Lower & cx & Placed & Tests).
  destruct (guard_arrives _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              Seen Placed Tests (target_failure _ Placed)) as (k & v & Kept & Count & Last).
  exists k,v. split; [exact Count|]. split; [exact Last|]. split; [exact Kept|].
  destruct Kept as (_ & _ & Regs).
  unfold get_reg. rewrite !Regs by discriminate. now split.
Qed.

Theorem follow_iff form dead address hole hs n t :
  let s := follow_machine form dead address hole in
  arrives follow_runtime hs follow_entry follow_file s n 48 t ->
  ((exists k v, arrives follow_runtime hs follow_entry follow_file s k 57 v) <->
    (form = Unboxed \/ form = Boxed) /\ dead = false /\ wrap S64 address = 12288%Z).
Proof.
  intros s Seen. split.
  - intros (k & v & At). exact (follow_requires _ _ _ _ _ _ _ At).
  - intros (Form & Live & Address).
    destruct (follow_branch _ _ _ _ _ _ _ Seen) as (k & v & Count & At & Kept & _).
    assert (Pass : target_accepts form dead (wrap S64 address) = true).
    { rewrite Live,Address. destruct Form as [->| ->]; reflexivity. }
    rewrite Pass in At. exists k,v. exact At.
Qed.
