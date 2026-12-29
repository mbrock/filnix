(** We run the function that reads between two checked
    ranges. Both stores succeed. The machine then attempts
    to read four bytes at address 8200. We remove one
    byte from the mapping to make this last operation
    fail without changing its permission. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Checks Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64LoopTrace Amd64LoopGuard Amd64LoopAttempt Amd64ProcedureExamples
  Amd64HalfReachExamples Amd64RawAuthorityExamples Amd64ReuseAgreement
  Amd64NativeHeap Amd64NativeLoopHeapExamples Amd64AuditWorld Amd64AuditCheck
  Amd64AuditCount Amd64AuditBlocked Amd64SequenceFault Amd64CursorLocation
  Amd64CursorHull Amd64CursorVisitExamples.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition hull_machine (hole : bool) :=
  let s := read_back_machine 8192 2048 in
  if hole then mkMachine (regs s) (flags s) (bytes s)
    (fun p => mapped s p && negb (p =? 8201))
  else s.

Definition hull_world hole := count_world (hull_machine hole).
Definition hull_bounds := CallBounds 72 [RCX].

Lemma hull_layout hole : well_placed hull_bounds (hull_world hole).
Proof.
  destruct (load_case_placed false) as [Stack Top Thread Apart Frames Threads Regions Small _ Roots].
  destruct hole; constructor; try assumption.
  all: intros base obj Here; destruct (example_region _ _ Here) as [-> ->];
    constructor; try reflexivity; try discriminate; cbn [Values.addr Values.global_id]; lia.
Qed.

Lemma hull_poll hole : poll_contract hull_bounds (hull_world hole) byte_linkage.
Proof. intros v t _; discriminate. Qed.

(** ## The visit to the payload instruction

    We count instructions in the trace and skip the
    labels. We execute the address calculation after
    observing its input state. *)

Definition hull_trace hole hs :=
  observe_at 45 byte_linkage hs hull_code 0 5 (hull_machine hole).

Definition before_hull_address hole hs :=
  at_event (hull_machine hole) (hull_trace hole hs) 37.

Definition before_hull_read hole hs :=
  let v := before_hull_address hole hs in
  set_reg S64 RAX (effective_address (mkAddress R10 (-4)) v) v.

Lemma hull_arrives hole hs :
  arrives byte_linkage hs hull_entry hull_code (hull_machine hole)
    38 44 (before_hull_read hole hs).
Proof.
  assert (Path : loop_trace byte_linkage hs hull_entry hull_code (hull_machine hole)
    (hull_trace hole hs)).
  { exists 5%nat. split; [vm_compute; reflexivity|]. unfold hull_trace.
    exact (observe_at_path 45 byte_linkage hs hull_code 0 5 (hull_machine hole)). }
  assert (Event : option_map fst (nth_error (hull_trace hole hs) 37) = Some 43).
  { destruct hole; vm_compute; reflexivity. }
  destruct (nth_error (hull_trace hole hs) 37) as [[pc out]|] eqn:Here; [|discriminate].
  injection Event as Index. cbn [fst] in Index. subst pc.
  refine (ArriveNext _ _ _ _ _ 37 43 (before_hull_address hole hs) "lea" (Some "q")
    [mem (-4) "r10";reg "rax"] None _ _ _ _ _ eq_refl).
  - exact (visit_arrives _ _ _ _ _ _ 37 43 out Path Here).
  - vm_compute. reflexivity.
  - reflexivity.
Qed.

(** ## The faulting instruction

    The stores at 8192 and 8204 have both executed.
    The missing byte is in neither store. We obtain
    permission from the proof for the attempted read
    before asking the machine whether the read succeeds. *)

Definition hull_read := ins "mov" "l" [mem 0 "rax";reg "r10d"].

Theorem hull_attempt hole hs :
  let w := hull_world hole in
  let v := before_hull_read hole hs in
  well_placed hull_bounds w /\ poll_contract hull_bounds w byte_linkage /\
  arrives byte_linkage hs hull_entry hull_code (initial w) 38 44 v /\
  read_at S8 (bytes v) 8192 = 17 /\ read_at S8 (bytes v) 8204 = 18 /\
  effective_address (mkAddress RAX 0) v = 8200 /\
  access_res (objects w) 8200 (authority w RCX) 4 Read 1 = Some ok /\
  cursor_payload hull_bounds w byte_linkage (hs 38%nat 44%nat) hull_read v
    RCX S32 (mkAddress RAX 0) Read 1.
Proof.
  intros w v. pose proof (hull_arrives hole hs) as Seen.
  destruct (hull_address w byte_linkage hs (hull_layout hole) (hull_poll hole)
    38%nat v Seen) as (Address & Grant & l & Line & Permit).
  split; [apply hull_layout|]. split; [apply hull_poll|]. split; [exact Seen|].
  split; [destruct hole; vm_compute; reflexivity|].
  split; [destruct hole; vm_compute; reflexivity|].
  assert (At : effective_address (mkAddress RAX 0) v = 8200).
  { rewrite Address. destruct hole; reflexivity. }
  split; [exact At|]. split; [now rewrite <- At|].
  assert (Instruction : nth_error hull_code 44 = Some hull_read) by (vm_compute; reflexivity).
  rewrite Instruction in Line. injection Line as <-. exact Permit.
Qed.

Example through_both_guards hs :
  match procedure_step byte_linkage (hs 38%nat 44%nat) hull_read (before_hull_read false hs) with
  | Some (Continue None,t) => get_reg S64 R10 t = 95
  | _ => False
  end.
Proof. vm_compute. reflexivity. Qed.

Example hole_between_stores hs :
  mapped (before_hull_read true hs) 8201 = false /\
  procedure_step byte_linkage (hs 38%nat 44%nat) hull_read (before_hull_read true hs) = None /\
  forall fuel, run_loop fuel byte_linkage hs hull_entry hull_code (hull_machine true) = None.
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  refine (proj2 (first_blocked_sound 45 byte_linkage hs hull_entry hull_code
    (hull_machine true) 38 44 _)). vm_compute. reflexivity.
Qed.
