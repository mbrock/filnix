(** The caller owns two writable objects. We swap only
    the address words, leaving each [[capability]] with
    its original argument. Both addresses are still
    aligned and in mapped memory.

    We prove that the typed entry to [reuse_extended]
    cannot reach a single payload instruction on this
    input. We also run a second case where the first
    pointer is valid and the second copies its address. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64LoopAttempt Amd64ProcedureExtended
  Amd64ProcedureExtendedIR Amd64NativeHeap Amd64Checks Amd64AuditWorld
  Amd64AuditDecode Amd64AuditEffect Amd64AuditPermit Amd64AuditCheck
  Amd64AuditModuleExamples Amd64AuditTwoRoots.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The two grants

    Each object holds a ten-byte word at offset eight.
    The regions and headers are those of the successful
    copy. Changing the addresses alone preserves every
    assumption about the caller's memory. *)

Definition two_machine p q :=
  set_reg S64 R8 q (set_reg S64 RDX p (extended_machine extended_source false 8210 12306)).

Definition two_objects := extended_memory 8210 12306.

Definition two_grants reg :=
  match reg with RCX => Obj (global_id 8192) | R9 => Obj (global_id 12288) | _ => CNone end.

Definition two_world p q := World (two_machine p q) two_objects (fun _ => false) two_grants.

Local Lemma two_regions b reg :
  object_region b (m_regions two_objects) = Some reg ->
  (b = global_id 8192 /\ reg = mkRegion (global_id 8192) 8210 Heap Live) \/
  (b = global_id 12288 /\ reg = mkRegion (global_id 12288) 12306 Heap Live).
Proof.
  cbn [m_regions two_objects extended_memory object_region r_id].
  destruct (oid_eqb (global_id 8192) b) eqn:First.
  - apply oid_eqb_eq in First. intro Found. injection Found as <-. auto.
  - destruct (oid_eqb (global_id 12288) b) eqn:Second; [|discriminate].
    apply oid_eqb_eq in Second. intro Found. injection Found as <-. auto.
Qed.

Lemma two_placed p q : well_placed reuse_bounds (two_world p q).
Proof.
  assert (SP : sp (two_world p q) = 4104) by reflexivity.
  assert (TP : thread (two_world p q) = 6144) by reflexivity.
  constructor.
  - rewrite SP. change (8 <= 88 <= 4104). lia.
  - rewrite SP. vm_compute. discriminate.
  - rewrite TP. vm_compute. discriminate.
  - rewrite SP,TP. right. lia.
  - intros b reg Region. destruct (two_regions _ _ Region) as [[-> ->]|[-> ->]];
      rewrite SP; right; cbn [addr global_id r_end]; lia.
  - intros b reg Region. destruct (two_regions _ _ Region) as [[-> ->]|[-> ->]];
      rewrite TP; right; cbn [addr global_id r_end]; lia.
  - intros b reg d obj Region Other Apart.
    destruct (two_regions _ _ Region) as [[-> ->]|[-> ->]];
      destruct (two_regions _ _ Other) as [[-> ->]|[-> ->]]; cbn [r_end]; cbn [addr global_id r_end]; try congruence; lia.
  - intros b reg Region. destruct (two_regions _ _ Region) as [[-> ->]|[-> ->]];
      vm_compute; discriminate.
  - intros b reg Region. destruct (two_regions _ _ Region) as [[-> ->]|[-> ->]];
      constructor; try reflexivity; try discriminate; cbn [addr global_id r_end]; lia.
  - intros r [<-|[<-|[]]].
    + exact (RegionRoot two_objects (fun _ => false) (global_id 8192)
        (mkRegion (global_id 8192) 8210 Heap Live) eq_refl).
    + exact (RegionRoot two_objects (fun _ => false) (global_id 12288)
        (mkRegion (global_id 12288) 12306 Heap Live) eq_refl).
Qed.

Example both_writable :
  access_res two_objects 8200 (two_grants RCX) 10 Write 8 = Some ok /\
  access_res two_objects 12296 (two_grants R9) 10 Write 8 = Some ok /\
  access_res two_objects 12296 (two_grants RCX) 10 Write 8 = Some (RTrap OutOfBounds) /\
  access_res two_objects 8200 (two_grants R9) 10 Write 8 = Some (RTrap OutOfBounds).
Proof. vm_compute. repeat split. Qed.

(** ## No transfer through the wrong argument

    The wrong address passes the bounds and alignment tests
    for the other object. The theorem about the two argument
    pairs rules out every arrival at a transfer that would
    need this other object's grant. *)

Theorem swapped_unreachable site rt hs tick v :
  poll_contract reuse_bounds (two_world 12296 8200) rt ->
  ~ arrives rt hs (extended_entry true) extended_lines (two_machine 12296 8200)
      tick (long_pc site) v.
Proof.
  intro Contract. destruct site.
  - apply (cannot_borrow SourceStore _ rt hs tick v R9 (two_placed _ _) Contract).
    + right. now left.
    + discriminate.
    + reflexivity.
  - apply (cannot_borrow SourceReload _ rt hs tick v R9 (two_placed _ _) Contract).
    + right. now left.
    + discriminate.
    + reflexivity.
  - apply (cannot_borrow TargetStore _ rt hs tick v RCX (two_placed _ _) Contract).
    + now left.
    + discriminate.
    + reflexivity.
Qed.

Theorem swapped_no_payload rt hs tick pc v l op addr width need :
  poll_contract reuse_bounds (two_world 12296 8200) rt ->
  nth_error extended_lines pc = Some l -> audit_decode l = Some op ->
  touches op = Operand addr width need -> area_of addr = Payload ->
  ~ arrives rt hs (extended_entry true) extended_lines (two_machine 12296 8200) tick pc v.
Proof.
  intros Contract At Decoded Touch Area Visit.
  destruct (payload_site _ _ _ _ _ _ _ _ _ _ _ Visit At Decoded Touch Area) as (site & ->).
  exact (swapped_unreachable _ _ _ _ _ Contract Visit).
Qed.

(** ## The address seen by the reporter

    When the caller swaps the two addresses, the first
    store fails. When the caller repeats the first address,
    the first store and reload succeed. The destination
    store then fails with the second lower bound. *)

Example swapped_denied hs :
  let s := two_machine 12296 8200 in
  match run_loop 100 extended_linkage hs (extended_entry true) extended_lines s with
  | Some (AccessFailure,t,trace) =>
      extended_events extended_lines s trace = [] /\
      extended_contents (bytes t) extended_source extended_target /\
      extended_report t 12296 8192 49216 49152 /\ x87 t = []
  | _ => False
  end.
Proof.
  destruct third_procedure as (_ & _ & _ & Runs).
  cbv zeta. rewrite Runs. vm_compute. repeat split.
Qed.

Example repeated_address_denied hs :
  let s := two_machine 8200 8200 in
  match run_loop 100 extended_linkage hs (extended_entry true) extended_lines s with
  | Some (AccessFailure,t,trace) =>
      extended_events extended_lines s trace = extended_first /\
      extended_contents (bytes t) extended_literal extended_target /\
      extended_report t 8200 12288 49216 49152 /\ x87 t = []
  | _ => False
  end.
Proof.
  destruct third_procedure as (_ & _ & _ & Runs).
  cbv zeta. rewrite Runs. vm_compute. repeat split.
Qed.
