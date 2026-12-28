(** A setter changes the word that its caller reads.
    We start from a file of C characters and follow the
    ordinary compiler through two entry points. We use
    the postcondition of the setter to predict what the
    caller returns.

    The proof concerns the emitted assembly. It covers
    different arguments and different initial values
    without assuming an interpreter for C. *)

From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Plan Abi Layout Emit Regs Checks Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Procedure Amd64AuditWorld Amd64FipModel
  Amd64FipProfiles Amd64FipStack Amd64FipPairs Amd64FipStoreCases
  Amd64CursorExamples Amd64FipCheck Amd64FipRun.
From Opt Require Import Opt.
From Frontend Require Import CLowerState CAudit CAuditCalls CAuditExamples.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition setter_source :=
  "void set_value(long *p) { *p = 1234; }
long read_after(long *p) { set_value(p); return *p; }
".

Definition compile_setter level :=
  calls_chars default_lower_opts level 8 CMCombined false "read_after.c"
    (list_ascii_of_string setter_source).

Definition checked_pair :=
  match compile_pair read_after_ir with
  | Some (md,outputs,file) => CallsAudited md outputs file
  | None => CallsUnconfirmed
  end.

Example same_setter : compile_setter (fun _ => None) = checked_pair.
Proof. vm_compute. reflexivity. Qed.

Example same_optimized_setter : compile_setter optimize_c = checked_pair.
Proof. vm_compute. reflexivity. Qed.

(** ## The value in the return register

    We prove that the caller can actually return from
    the emitted code. We also obtain a result for every
    returning execution that meets the entry contract.
    The second part uses the checker at the call site
    and the final write on each return path. *)

Lemma setter_safe levels md outputs file :
  compile_setter levels = CallsAudited md outputs file ->
  call_guarantee md outputs file.
Proof.
  unfold compile_setter. intro Success.
  exact (proj2 (checked_source _ _ _ _ _ _ _ _ _ _ Success)).
Qed.

Theorem source_read_after :
  exists md outputs file,
    compile_setter (fun _ => None) = CallsAudited md outputs file /\
    compile_setter optimize_c = CallsAudited md outputs file /\
    call_guarantee md outputs file /\
    exact_read_after md file /\
    exists t,
      execution (image file) pair_rt pair_link 2 read_after_name cursor_machine 16384 t /\
      get_reg S64 RDX t = 1234%Z /\ get_reg S64 RSP t = 4112%Z.
Proof.
  destruct four_pairs_return as (_ & _ & Witness & _).
  destruct Witness as (md & outputs & file & p & t & Build & _ & _ & _ & _ &
    Done & _ & Value & Stack & _).
  exists md,outputs,file.
  assert (Same : checked_pair = CallsAudited md outputs file).
  { unfold checked_pair. now rewrite Build. }
  split; [exact (eq_trans same_setter Same)|].
  pose proof (eq_trans same_optimized_setter Same) as Compiled.
  split; [exact Compiled|].
  split; [exact (setter_safe _ _ _ _ Compiled)|].
  split; [exact (read_certificate_sound _ _ _ _ Build checked_read_after)|].
  exists t. exact (conj Done (conj Value Stack)).
Qed.
