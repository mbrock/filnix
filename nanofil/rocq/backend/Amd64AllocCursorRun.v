(** We run [widths] in the ordinary output of the
    compiler. The allocation checker accepts this
    procedure and refuses a later one. The reported
    instruction positions count the lines occupied
    by an earlier function and its data. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Abi Layout Regs Checks Compile Amd64Compiled Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Checks Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64LoopTrace Amd64LoopGuard Amd64LoopAttempt Amd64AuditWorld
  Amd64AuditInterface Amd64AuditCompiler Amd64AuditContracts Amd64AuditContractReport
  Amd64AuditAlloc Amd64AuditAllocCall Amd64AllocCursorSite Amd64AllocCursorSites
  Amd64AllocCursorCompiler Amd64AllocCursorExamples Amd64AllocCursorDetails
  Amd64AllocCursorDetailExamples Amd64AllocCursorCaller.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition compiled_lines result :=
  match result with
  | Pieces ps =>
      match force_pieces ps with Some outputs => output_lines outputs | _ => [] end
  | _ => []
  end.

Definition shifted_file := compiled_lines (compile_allocated_checks CMCombined shifted_source).

Definition shifted_trace upper hs :=
  observe_at 72 widths_runtime hs shifted_file 0 147 (widths_input upper).

Definition upper_state upper hs := at_event (widths_input upper) (shifted_trace upper hs) 69.

Definition widths_return upper hs :=
  match run_loop 120 widths_runtime hs widths_entry shifted_file (widths_input upper) with
  | Some (Returned target,t,trace) =>
      Some (target,get_reg S64 RSP t,get_reg S64 RDX t,read_at S64 (bytes t) 8200)
  | _ => None
  end.

Lemma shifted_event upper hs :
  arrives widths_runtime hs widths_entry shifted_file (widths_input upper)
    69 217 (upper_state upper hs).
Proof.
  assert (Path : loop_trace widths_runtime hs widths_entry shifted_file (widths_input upper)
    (shifted_trace upper hs)).
  { exists 147%nat. split; [vm_compute; reflexivity|]. unfold shifted_trace.
    exact (observe_at_path 72 widths_runtime hs shifted_file 0 147 (widths_input upper)). }
  assert (Event : option_map fst (nth_error (shifted_trace upper hs) 69) = Some 217).
  { destruct upper; vm_compute; reflexivity. }
  destruct (nth_error (shifted_trace upper hs) 69) as [[pc out]|] eqn:Here; [|discriminate].
  injection Event as Index. cbn [fst] in Index. subst pc.
  exact (visit_arrives _ _ _ _ _ _ 69 217 out Path Here).
Qed.

(** The upper word contains the last byte stored at
    offset fifteen. The other branch returns the sign
    extension of the byte stored at the base. *)

Definition upper_word := 255 * 2 ^ 56 + 305419896.

Theorem shifted_return upper hs :
  widths_return upper hs =
    Some (16384,4112,(if upper then upper_word else wrap S64 (-2)),
          upper_word).
Proof. destruct upper; vm_compute; reflexivity. Qed.

(** ## The reported instruction

    The interpreter reached the second load. We now
    recover its permission from the explanation for
    the rejected file. The interface tells us which
    stack and argument conditions the caller must meet. *)

Definition reported_interface final (s : allocation_site) :=
  match final with
  | Some md =>
      match nth_error md (site_item s) with
      | Some (IFunc f) => option_map bounds (function_interface (module_symbols md) f)
      | _ => None
      end
  | None => None
  end.

Lemma reported_visit rounds mode source s a :
  reported_interface (final_module mode source) s = Some a ->
  In s (snd (compile_alloc_details rounds mode source)) ->
  let file := compiled_lines (compile_allocated_checks mode source) in
  site_shape file (site_pc s) s /\
  site_visits a (site_entry s) file (site_pc s) s.
Proof.
  intros Selected. destruct (compile_alloc_details _ _ _) as [[answer marks] sites] eqn:Report.
  cbn [snd]. intro Member. unfold compile_alloc_details in Report.
  destruct (certified_detail rounds _ _ _ _ answer marks sites s
    (StandaloneBuild mode source) Report Member) as (_ & md & outputs & _ & Final &
    Build & Forced & _ & _ & _ & f & spec & pc & Fn & Interface & _ & _ & _ & Shape & Visits).
  change (final_module mode source = Some md) in Final. unfold reported_interface in Selected.
  rewrite Final, Fn, Interface in Selected. injection Selected as <-.
  unfold compiled_lines. rewrite Build,Forced. exact (conj Shape Visits).
Qed.

Definition upper_site := AllocationSite 2 0 10 widths_entry 217 RAX 8 8 Read 1.

Lemma shifted_proven :
  site_shape shifted_file 217 upper_site /\
  site_visits widths_bounds widths_entry shifted_file 217 upper_site.
Proof.
  refine (reported_visit 3 CMCombined shifted_source upper_site widths_bounds _ _).
  - vm_compute. reflexivity.
  - vm_compute. right. left. reflexivity.
Qed.

Theorem shifted_attempt upper hs :
  let v := upper_state upper hs in
  mapped (widths_input upper) 8200 = false /\
  arrives widths_runtime hs widths_entry shifted_file (widths_input upper) 69 217 v /\
  site_event widths_runtime hs widths_entry shifted_file widths_bounds
    (widths_world upper) 69 v upper_site /\
  effective_address (site_address upper_site) v = 8200 /\
  read_at S64 (bytes v) 8200 = upper_word.
Proof.
  intro v. pose proof (shifted_event upper hs) as Seen.
  split; [reflexivity|]. split; [exact Seen|]. split.
  - exact (proj2 shifted_proven _ _ _ (widths_placed upper)
      (widths_poll _ _) (widths_contract upper) _ _ Seen).
  - unfold v. destruct upper; vm_compute; now split.
Qed.
