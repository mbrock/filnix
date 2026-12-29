(** Permission and mapping are separate. We run the emitted
    byte load on a mapped object. To make the same load
    fault, we leave one byte unmapped and narrow the earlier
    store so that it does not already touch that byte.
    Both runs reach the interior of the checked sequence. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Checks Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64LoopTrace Amd64LoopGuard Amd64LoopAttempt Amd64ProcedureExamples
  Amd64HalfReachExamples Amd64RawAuthorityExamples Amd64ReuseAgreement
  Amd64NativeReuseExample Amd64NativeHeap Amd64NativeLoopHeapExamples
  Amd64AuditWorld Amd64AuditClaims Amd64AuditDecode Amd64AuditAccess
  Amd64AuditPermit Amd64AuditEffect Amd64AuditCheck Amd64AuditRun
  Amd64AuditCount Amd64AuditExamples Amd64AuditBlocked
  Amd64SequencePath Amd64SequenceByte Amd64SequenceCheck Amd64SequenceExamples.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## A caller for both runs

    The object starts at 8192. Its header and the first
    byte remain mapped in both runs. The caller supplies
    the same lower bound and stack frame. *)

Definition load_case_code (hole : bool) :=
  if hole then at_line emitted_byte_code 27 (ins "mov" "b" [imm 18;mem 0 "rax"])
  else emitted_byte_code.

Definition load_case_machine (hole : bool) :=
  let s := read_back_machine 8192 2048 in
  if hole then mkMachine (regs s) (flags s) (bytes s)
    (fun p => mapped s p && negb (p =? 8195))
  else s.

Definition load_case_world hole := count_world (load_case_machine hole).

Lemma load_case_checked hole : check_byte (load_case_code hole) 3 None = true.
Proof. destruct hole; [vm_compute; reflexivity|exact emitted_pair]. Qed.

Lemma load_case_placed hole : well_placed one_root (load_case_world hole).
Proof.
  assert (SP : sp (load_case_world hole) = 4104) by (destruct hole; reflexivity).
  assert (TP : thread (load_case_world hole) = 6144) by (destruct hole; reflexivity).
  constructor.
  - rewrite SP. change (8 <= 72 <= 4104). lia.
  - rewrite SP. vm_compute. discriminate.
  - rewrite TP. vm_compute. discriminate.
  - rewrite SP,TP. right. cbn [addr global_id]; lia.
  - intros b r Here. destruct (example_region _ _ Here) as [-> ->]. rewrite SP. right. cbn [addr global_id]; lia.
  - intros b r Here. destruct (example_region _ _ Here) as [-> ->]. rewrite TP. right. cbn [addr global_id]; lia.
  - exact (objects_apart _ _ (count_layout (read_back_machine 8192 2048)
      eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl)).
  - intros b r Here. destruct (example_region _ _ Here) as [-> ->]. vm_compute. discriminate.
  - intros b r Here. destruct (example_region _ _ Here) as [-> ->].
    destruct hole; constructor; try reflexivity; try discriminate; cbn [addr global_id]; lia.
  - intros r [<-|[]]. destruct hole;
      exact (RegionRoot half_memory writable_objects (global_id 8192) (mkRegion (global_id 8192) 8208 Heap Live) eq_refl).
Qed.

Lemma load_case_poll hole : poll_contract one_root (load_case_world hole) byte_linkage.
Proof. apply identity_contract. intros v t Call. discriminate Call. Qed.

(** ## The last state before the attempt

    We observe execution through the address calculation.
    Counting instructions skips the labels, so line 30
    has index 23 in this trace. We take one real step
    from that instruction to the load at line 31. *)

Definition load_case_trace hole hs :=
  observe_at 26 byte_linkage hs (load_case_code hole) 0 5 (load_case_machine hole).

Definition before_byte_address hole hs := at_event (load_case_machine hole) (load_case_trace hole hs) 23.
Definition before_byte_load hole hs :=
  let v := before_byte_address hole hs in
  set_reg S64 RAX (effective_address (mkAddress R10 3) v) v.

Lemma byte_address_arrives hole hs :
  arrives byte_linkage hs byte_entry (load_case_code hole) (load_case_machine hole)
    23 30 (before_byte_address hole hs).
Proof.
  assert (Path : loop_trace byte_linkage hs byte_entry (load_case_code hole) (load_case_machine hole)
    (load_case_trace hole hs)).
  { exists 5%nat. split; [destruct hole; vm_compute; reflexivity|apply observe_at_path]. }
  assert (Event : option_map fst (nth_error (load_case_trace hole hs) 23) = Some 30).
  { destruct hole; vm_compute; reflexivity. }
  destruct (nth_error (load_case_trace hole hs) 23) as [[pc out]|] eqn:Found; [|discriminate].
  injection Event as Index. cbn [fst] in Index. subst pc.
  exact (visit_arrives _ _ _ _ _ _ 23 30 out Path Found).
Qed.

Lemma load_case_arrives hole hs :
  arrives byte_linkage hs byte_entry (load_case_code hole) (load_case_machine hole)
    24 31 (before_byte_load hole hs).
Proof.
  refine (ArriveNext _ _ _ _ _ 23 30 (before_byte_address hole hs) "lea" (Some "q")
    [mem 3 "r10";reg "rax"] None _ _ (byte_address_arrives _ _) _ _ eq_refl).
  - destruct hole; vm_compute; reflexivity.
  - reflexivity.
Qed.

Lemma load_case_attempt hole hs :
  safe_attempt byte_linkage (hs 24%nat 31%nat) one_root (load_case_world hole)
    byte_read (before_byte_load hole hs).
Proof.
  pose proof (audit_byte_sequence_safe _ _ _ _ _ _ _ _ (load_case_checked hole)) as Safe.
  destruct (Safe _ _ hs (load_case_placed hole) (load_case_poll hole) _ _ _ (load_case_arrives hole hs))
    as [_ Attempt].
  apply (Attempt "movzb" (Some "l") [mem 0 "rax";reg "r10d"]).
  destruct hole; vm_compute; reflexivity.
Qed.

(** ## The fault still requires permission

    Both machines attempt to read address 8195. We obtain
    permission from the proof at the interior instruction.
    On the caller with a hole, the same proof says that
    this instruction has no successful machine step. *)

Lemma load_case_address hole hs :
  effective_address (mkAddress RAX 0) (before_byte_load hole hs) = 8195.
Proof. destruct hole; vm_compute; reflexivity. Qed.

Theorem load_case_permission hole hs :
  admitted_payload one_root (load_case_world hole) 8195 1 Read 1 /\
  (mapped (before_byte_load hole hs) 8195 = false ->
    procedure_step byte_linkage (hs 24%nat 31%nat) byte_read (before_byte_load hole hs) = None).
Proof.
  destruct (load_case_attempt hole hs) as (op & stack & Decode & _ & Permission & _).
  change (Some (Ordinary (ILoadExt false S8 S32 (mkAddress RAX 0) R10)) = Some op) in Decode.
  injection Decode as <-.
  specialize (Permission (mkAddress RAX 0) 1 Read eq_refl).
  cbv zeta in Permission. rewrite load_case_address in Permission.
  destruct Permission as (_ & _ & _ & _ & PayloadOk & Fault).
  split; [exact (PayloadOk eq_refl)|].
  intro Hole. apply Fault. change (mapped (before_byte_load hole hs) 8195 && true = false).
  now rewrite Hole.
Qed.

Example byte_mapped_caller hs :
  well_placed one_root (load_case_world false) /\
  poll_contract one_root (load_case_world false) byte_linkage /\
  arrives byte_linkage hs byte_entry (load_case_code false) (initial (load_case_world false))
    24 31 (before_byte_load false hs) /\
  admitted_payload one_root (load_case_world false) 8195 1 Read 1 /\
  match procedure_step byte_linkage (hs 24%nat 31%nat) byte_read (before_byte_load false hs) with
  | Some (Continue None,t) => get_reg S64 R10 t = 18
  | _ => False
  end.
Proof.
  split; [apply load_case_placed|]. split; [apply load_case_poll|].
  split; [exact (load_case_arrives false hs)|]. split; [exact (proj1 (load_case_permission false hs))|].
  vm_compute. reflexivity.
Qed.

Theorem byte_unmapped_caller hs :
  well_placed one_root (load_case_world true) /\
  poll_contract one_root (load_case_world true) byte_linkage /\
  arrives byte_linkage hs byte_entry (load_case_code true) (initial (load_case_world true))
    24 31 (before_byte_load true hs) /\
  admitted_payload one_root (load_case_world true) 8195 1 Read 1 /\
  mapped (before_byte_load true hs) 8195 = false /\
  procedure_step byte_linkage (hs 24%nat 31%nat) byte_read (before_byte_load true hs) = None /\
  forall fuel, run_loop fuel byte_linkage hs byte_entry (load_case_code true)
    (initial (load_case_world true)) = None.
Proof.
  split; [apply load_case_placed|]. split; [apply load_case_poll|]. split; [apply load_case_arrives|].
  destruct (load_case_permission true hs) as [Ok Fault].
  assert (Hole : mapped (before_byte_load true hs) 8195 = false) by (vm_compute; reflexivity).
  split; [exact Ok|]. split; [exact Hole|]. split; [exact (Fault Hole)|].
  refine (proj2 (first_blocked_sound 27 byte_linkage hs byte_entry (load_case_code true)
    (initial (load_case_world true)) 24 31 _)). vm_compute. reflexivity.
Qed.

(** Both observations therefore have a witness for the
    calculation that supplied the load's operand. We can
    recover it even for the run with no completed trace. *)
Theorem byte_address_witness hole hs :
  exists pre tick u,
    byte_covered pre 3 = true /\
    arrives byte_linkage hs byte_entry (load_case_code hole) (initial (load_case_world hole)) tick 30 u /\
    holds_all one_root (load_case_world hole) pre u /\
    prefix byte_linkage hs (load_case_code hole) 30 2 tick u 24 31 (before_byte_load hole hs).
Proof.
  exact (audit_byte_prefix _ _ _ _ _ _ _ _ _ _ _ _ _ _ (load_case_checked hole)
    (load_case_placed hole) (load_case_poll hole) (load_case_arrives hole hs)
    (conj (Nat.lt_succ_diag_r 30) (Nat.lt_succ_diag_r 31))).
Qed.
