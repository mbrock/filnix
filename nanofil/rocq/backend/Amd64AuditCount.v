(** We apply the whole procedure checker to the counting
    loop and construct a caller that meets its hypotheses.
    The input is the same unchecked loop whose stores we
    compare with the final IR.

    The caller passes a pointer to a sixteen-byte object.
    Its address can be any machine word, including one
    inside the stack. The lower bound in RCX still names
    the original object. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Abi Layout Checks Compile Amd64Word
  Amd64Memory Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64HalfReachExamples Amd64ProcedureExamples Amd64ProcedureLoopExamples
  Amd64ProcedureLoopCount Amd64ProcedureLoopIR Amd64ProcedureLoopPoll
  Amd64NativeHeap Amd64NativeLoopHeap Amd64NativeLoopHeapExamples
  Amd64Poll Amd64AuditWorld Amd64AuditCheck Amd64AuditRun Amd64AuditBytes
  Amd64AuditABI Amd64AuditABIRun Amd64AuditX87 Amd64AuditInterface Amd64AuditCompiler.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The compiler's choice of interface

    The generated frame takes sixty-four bytes. The audit
    adds eight for the old frame pointer and sixteen for
    scratch space. Only RCX carries a lower bound. *)

Definition count_bounds := CallBounds 88 [RCX].

Lemma count_accepted :
  match compile_audited 2 CMCombined unchecked_repeat with
  | Some (md,outputs) => md = repeat_module /\ nth_error outputs O = Some [repeat_code]
  | None => False
  end.
Proof. vm_compute. now split. Qed.

Lemma count_interface spec :
  function_interface (module_symbols repeat_module) checked_repeat = Some spec ->
  bounds spec = count_bounds /\ symbol spec = repeat_entry.
Proof.
  intro Found. vm_compute in Found. injection Found as <-. now split.
Qed.

Local Opaque repeat_code compile_audited.

Theorem audited_count :
  (exists outputs, compile_audited 2 CMCombined unchecked_repeat = Some (repeat_module,outputs) /\
    nth_error outputs O = Some [repeat_code] /\ audited_program repeat_module outputs) /\
  procedure_abi count_bounds repeat_code repeat_entry /\
  procedure_x87 1 [poll_helper] repeat_code repeat_entry.
Proof.
  pose proof count_accepted as Accepted.
  destruct (compile_audited 2 CMCombined unchecked_repeat) as [[md outputs]|] eqn:Build;
    [|contradiction].
  destruct Accepted as [-> Piece].
  destruct (compile_audited_sound _ _ _ _ _ Build) as (_ & _ & _ & Program).
  destruct (procedure_proofs _ _ Program O checked_repeat eq_refl)
    as (spec & code & InterfaceOf & First & _ & _ & ABI & FP).
  rewrite Piece in First.
  assert (Same : repeat_code = code).
  { exact (f_equal (fun part : option (list (list line)) =>
      match part with Some (first :: _) => first | _ => [] end) First). }
  subst code.
  destruct (count_interface _ InterfaceOf) as [Bounds Symbol].
  rewrite Bounds,Symbol in ABI. rewrite Symbol in FP.
  split; [|exact (conj ABI FP)]. exists outputs. exact (conj eq_refl (conj Piece Program)).
Qed.

(** ## A concrete memory layout

    The stack pointer is 4104 and the thread starts at
    6144. The writable object occupies the bytes from
    8192 through 8207. We use its existing header and the
    same IR memory as the proof about individual stores. *)

Definition count_world s :=
  World s half_memory writable_objects (fun r => match r with RCX => Obj (global_id 8192) | _ => CNone end).

Lemma count_layout s :
  get_reg S64 RSP s = 4104 -> get_reg S64 RDI s = 6144 -> get_reg S64 RCX s = 8192 ->
  read_at S64 (bytes s) 8176 = 8208 -> read_at S8 (bytes s) 8190 = 0 ->
  Z.land (read_at S64 (bytes s) 8184) EmitInst.special_type_mask = 0 ->
  mapped s = read_back_mapped ->
  well_placed count_bounds (count_world s).
Proof.
  intros Stack Thread Base End Flags Tag Map.
  assert (Input : count_input count_linkage s half_memory writable_objects (Obj (global_id 8192))).
  { apply example_input; try assumption.
    - unfold Amd64NativeEntry.entry_bp. rewrite Stack. reflexivity.
    - split; [apply Amd64NativeLoopEntryExamples.ordinary_count_poll|].
      intros u t Call. discriminate Call. }
  destruct Input as [_ Apart Headers Root _].
  assert (SP : sp (count_world s) = 4104) by exact Stack.
  assert (TP : thread (count_world s) = 6144) by exact Thread.
  constructor.
  - rewrite SP. change (8 <= 88 <= 4104). lia.
  - rewrite SP. vm_compute. discriminate.
  - rewrite TP. vm_compute. discriminate.
  - rewrite SP,TP. right. lia.
  - intros b reg Region. destruct (example_region _ _ Region) as [-> ->].
    rewrite SP. right. cbn [addr global_id]; lia.
  - intros b reg Region. destruct (example_region _ _ Region) as [-> ->].
    rewrite TP. right. cbn [addr global_id]; lia.
  - exact Apart.
  - intros b reg Region. destruct (example_region _ _ Region) as [-> ->].
    vm_compute. discriminate.
  - exact Headers.
  - intros r [<-|[]]. exact Root.
Qed.

Lemma count_placed n : well_placed count_bounds (count_world (repeat_machine n)).
Proof. apply count_layout; reflexivity. Qed.

Lemma count_requested_placed n : well_placed count_bounds (count_world (requested n)).
Proof. apply count_layout; reflexivity. Qed.

Lemma count_address_placed n p :
  well_placed count_bounds (count_world (supply_address (repeat_machine n) p)).
Proof. apply count_layout; reflexivity. Qed.

(** ## A returning poll

    The earlier trace uses a clear poll byte and never calls
    a helper. To exercise the call itself we give the
    requested trace a helper that returns its input state. *)

Definition returning_poll :=
  mkLinkage (symbol_address count_linkage)
    (fun name s => if String.eqb name poll_helper then Some s else None) no_stops.

Definition poll_identity rt :=
  forall v t, call_helper rt poll_helper v = Some t -> t = v.

Lemma clear_identity : poll_identity count_linkage.
Proof. intros v t Call. discriminate Call. Qed.

Lemma returning_identity : poll_identity returning_poll.
Proof. intros v t Call. now injection Call. Qed.

Lemma identity_contract a w rt :
  poll_identity rt -> poll_contract a w rt.
Proof.
  intros Identity v t Thread Call. rewrite (Identity _ _ Call).
  split; [intros r Other; reflexivity|]. split; [apply preserves_same; reflexivity|].
  intros p Bounds. reflexivity.
Qed.

Lemma identity_x87 rt : poll_identity rt -> x87_contract [poll_helper] rt.
Proof.
  intros Identity name v t [<-|[]] Call. now rewrite (Identity _ _ Call).
Qed.

Lemma identity_outside w rt x : poll_identity rt -> outside_poll w rt x.
Proof. intros Identity v t Thread Call. now rewrite (Identity _ _ Call). Qed.
