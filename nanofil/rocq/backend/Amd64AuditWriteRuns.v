(** We run the two audited pointer stores with a caller
    that satisfies their memory and runtime contracts.
    The second destination slot exercises a nonzero index.
    We also remove a byte from each destination word to
    distinguish a failed shadow store from a failed address
    store. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopAttempt Amd64AuditDecode
  Amd64AuditDecodeProof Amd64AuditBlocked Amd64AuditWorld Amd64AuditInterface
  Amd64AuditEffect Amd64AuditWriteLayout Amd64AuditWritePermission Amd64AuditWriteEffects
  Amd64AuditWriteRun Amd64AuditWriteExamples Amd64AuditWriteCaller.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The proved caller

    The same interface supplies the bounds for the
    checker and the proof of the caller's layout.
    Both apply before the machine takes its first step. *)

Theorem example_write_safe clear :
  write_safe (write_bounds clear) (write_code clear) (write_entry_name clear).
Proof.
  pose proof (checked_write clear) as Checked.
  pose proof (matched_write_interface clear) as Matched.
  unfold accepted_write in Checked.
  destruct (write_interface clear) as [spec|]; [|discriminate].
  injection Matched as Entry Bounds. rewrite <- Entry, <- Bounds.
  exact (write_audit_safe _ _ _ _ _ Checked).
Qed.

Lemma write_visits clear dst src mark hole hs n pc v :
  let w := write_world dst src mark hole in
  arrives write_linkage hs (write_entry_name clear) (write_code clear) (initial w) n pc v ->
  intact (write_bounds clear) w v /\
  forall name suffix args, nth_error (write_code clear) pc = Some (Ins name suffix args) ->
    write_attempt (write_bounds clear) w write_storage write_linkage (write_code clear) pc
      (hs n pc) (Ins name suffix args) v.
Proof.
  intro w. exact (example_write_safe clear w write_storage write_linkage hs
    (write_placed _ _ _ _ _) (write_layout _ _ _ _ _) (write_runtime _ _ _ _ _) n pc v).
Qed.

(** ## Updating both words

    With marking enabled the assignment calls the
    clobbering barrier. A null store skips that call.
    Every normal return restores the address of the
    caller's frame in the thread record. *)

Definition write_outcome hs clear mark :=
  let s := write_machine 8200 12293 mark 0 in
  match run_loop 100 write_linkage hs (write_entry_name clear) (write_code clear) s with
  | Some (Returned target,t,trace) =>
      let b := bytes t in
      Some (target,read_at S64 b 6160,read_at S64 b 8192,read_at S64 b 8200,
        read_at S64 b 16384,read_at S64 b 16392,
        existsb (fun event => fst event =? (if clear then 53 else 56)) trace)
  | _ => None
  end.

Example clear_return hs :
  write_outcome hs true 1 = Some (24576,4624,37,0,0,0,false).
Proof. vm_compute. reflexivity. Qed.

Example put_return hs :
  write_outcome hs false 0 = Some (24576,4624,37,12293,0,12288,false) /\
  write_outcome hs false 1 = Some (24576,4624,37,12293,0,12288,true).
Proof. vm_compute. now split. Qed.

(** ## Refusals and missing bytes

    A rejected primary address goes to the access
    reporter. Removing one byte from the marking word,
    the shadow slot or the primary slot instead blocks
    the corresponding machine instruction. *)

Example rejected_write hs :
  match run_loop 100 write_linkage hs (write_entry_name false) (write_code false)
          (write_machine 8208 12293 1 0) with
  | Some (AccessFailure,t,trace) =>
      get_reg S64 RDI t = 8208 /\ get_reg S64 RSI t = 8192 /\
      read_at S64 (bytes t) 8200 = 8192 /\ read_at S64 (bytes t) 16392 = 8192
  | _ => False
  end.
Proof. vm_compute. repeat split. Qed.

Definition store_blocked hs hole :=
  first_blocked 100 write_linkage hs (write_entry_name false) (write_code false)
    (write_machine 8200 12293 1 hole).

Lemma missing_mark hs : store_blocked hs 28675 = Some (42%nat,53%nat).
Proof. vm_compute. reflexivity. Qed.

Lemma missing_shadow hs : store_blocked hs 16399 = Some (53%nat,65%nat).
Proof. vm_compute. reflexivity. Qed.

Lemma missing_payload hs : store_blocked hs 8207 = Some (54%nat,66%nat).
Proof. vm_compute. reflexivity. Qed.

Lemma blocked_write_safe a code entry w storage rt hs fuel n pc :
  write_safe a code entry -> well_placed a w -> store_layout a w storage ->
  store_runtime a w storage rt ->
  first_blocked fuel rt hs entry code (initial w) = Some (n,pc) ->
  (exists v op suffix args,
     arrives rt hs entry code (initial w) n pc v /\
     nth_error code pc = Some (Ins op suffix args) /\
     write_attempt a w storage rt code pc (hs n pc) (Ins op suffix args) v /\
     procedure_step rt (hs n pc) (Ins op suffix args) v = None) /\
  forall budget, run_loop budget rt hs entry code (initial w) = None.
Proof.
  intros Safety Layout Metadata Runtime Found.
  destruct (first_blocked_sound _ _ _ _ _ _ _ _ Found)
    as ((v & op & suffix & args & Seen & Line & Step) & Never).
  split; [|exact Never]. exists v,op,suffix,args.
  split; [exact Seen|]. split; [exact Line|]. split; [|exact Step].
  exact (proj2 (Safety _ _ _ _ Layout Metadata Runtime n pc v Seen) _ _ _ Line).
Qed.

Lemma blocked_store hs hole n pc :
  let s := write_machine 8200 12293 1 hole in
  store_blocked hs hole = Some (n,pc) ->
  (exists v op suffix args,
     arrives write_linkage hs (write_entry_name false) (write_code false) s n pc v /\
     nth_error (write_code false) pc = Some (Ins op suffix args) /\
     write_attempt (write_bounds false) (write_world 8200 12293 1 hole) write_storage
       write_linkage (write_code false) pc (hs n pc) (Ins op suffix args) v /\
     procedure_step write_linkage (hs n pc) (Ins op suffix args) v = None) /\
  forall fuel, run_loop fuel write_linkage hs (write_entry_name false) (write_code false) s = None.
Proof.
  intro s. unfold store_blocked.
  exact (blocked_write_safe _ _ _ (write_world 8200 12293 1 hole) write_storage write_linkage
    hs 100 n pc (example_write_safe false) (write_placed _ _ _ _ _)
    (write_layout _ _ _ _ _) (write_runtime _ _ _ _ _)).
Qed.
