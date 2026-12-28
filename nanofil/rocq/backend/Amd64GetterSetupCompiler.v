(** We prove memory safety for a selected compiled
    entry with a cold or warm [[getter]] cache. We
    use the same certificate for both. The compiler
    supplies the complete getter, including both
    runtime calls and the path that skips the
    second one.

    A caller needs to justify the external helpers
    when a cold path is possible. In particular,
    callbacks must respect the protected memory
    and tracked slots of the suspended caller. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Abi Layout Emit Regs Checks Compile Amd64Labels
  Amd64Compiled Amd64AuditCompiler Amd64AuditModule Amd64AuditInterface
  Amd64AuditOptimized Amd64AuditWorld Amd64AuditTransfer Amd64AuditRegisters
  Amd64AuditABI Amd64FipStack Amd64FipCheck Amd64FipModel Amd64FipCatalogue
  Amd64FipCompiler Amd64Machine Amd64Memory Amd64Word Amd64NativeHeap
  Amd64GetterLayout Amd64GetterWorld Amd64GetterCheck Amd64GetterCompiler
  Amd64GetterCold Amd64GetterColdResume Amd64GetterExecution Amd64GetterSetup.
Import ListNotations.
Local Open Scope nat_scope.

(** ## The complete callee

    The fast path alone needs just the first few
    instructions. For an empty cache we recover
    both branch targets from the same emitted
    declaration and the unique labels in the file. *)

Lemma setup_local_entry md outputs data_index caller_index program :
  getter_origin md outputs data_index caller_index program ->
  exists start, local_entry (getter_file program) (getter_data program) start.
Proof.
  intros [_ Plain _ Output File Unique _ _ _].
  eapply compiled_local; [exact Plain|now apply unique_labels_spec|].
  rewrite File. exact (output_slice _ _ _ Output).
Qed.

Lemma setup_certificate optimized rounds mode source data_index caller_index program :
  getter_compile optimized rounds mode source data_index caller_index = Some program ->
  exists cx, getter_check rounds (getter_file program) (getter_proc program)
                           cx (getter_data program) = true.
Proof.
  unfold getter_compile.
  destruct (allocate_ir _ _ _) as [| |parts]; try discriminate.
  destruct (force_pieces parts) as [outputs|]; [|discriminate].
  destruct (final_ir _ _ _) as [md|]; [|discriminate]. unfold getter_select.
  destruct (nth_error md data_index) as [it|]; [|discriminate].
  destruct (nth_error md caller_index) as [[f| | |]|]; try discriminate.
  destruct (local_definition it) as [d|]; [|discriminate].
  destruct (function_interface _ _) as [spec|]; [|discriminate].
  destruct (_ && _) eqn:Test; [|discriminate].
  intro Result. injection Result as <-. exists (context spec).
  exact (proj2 (proj1 (andb_true_iff _ _) Test)).
Qed.

(** ## The outer return

    We state the result using the caller's actual
    entry machine. The payload of a read-only
    object stays unchanged across an arbitrary
    number of calls. *)

Definition setup_restored area w d rt gp base target t :=
  target = read_at S64 (bytes (initial w)) (sp w) /\
  get_reg S64 RSP t = wrap S64 (sp w + 8) /\
  kept_regs (initial w) t (RSP :: caller_saved) /\
  older area w t /\ same_headers (objects w) (initial w) t /\
  coherent_cache d rt gp base t /\
  (local_readonly d = true -> forall x, (base <= x < base + local_extent d)%Z ->
    bytes t x = bytes (initial w) x).

Lemma setup_restoration area depth n w d rt gp base target t :
  setup_environment area depth n w d rt gp base ->
  rooted_result area (getter_bounds depth) (getter_world d base w) target t ->
  coherent_cache d rt gp base t ->
  setup_restored area w d rt gp base target t.
Proof.
  intros Env [[Memory Target Stack Registers] Older] Cache.
  split; [exact Target|]. split; [exact Stack|]. split.
  - intros r Saved. rewrite (Registers _ Saved). unfold getter_world. cbn [initial].
    rewrite get_set_reg_other; [reflexivity|]. intro Eq. apply Saved. subst. right. now left.
  - split; [exact Older|]. split; [exact (keep_headers _ _ _ _ Memory)|].
    split; [exact Cache|]. intros ReadOnly x Span.
    exact (keep_unwritable _ _ _ _ Memory _ _
      (setup_region _ _ _ _ _ _ _ _ Env) (getter_read_only ReadOnly) x Span).
Qed.

Definition setup_guarantee rounds file proc d :=
  exists cx, getter_check rounds file proc cx d = true /\
    forall area n w rt gp base link height,
      setup_environment area (depth proc) n w d rt gp base ->
      setup_runtime area (getter_bounds (depth proc)) (getter_world d base w)
        file (getter_table rounds file proc cx d) d rt gp base link ->
      (forall target t, execution file rt link height (entry proc) (initial w) target t ->
         setup_restored area w d rt gp base target t) /\
      forall inside s pc v, reached file rt link height (entry proc) (initial w) inside s pc v ->
        setup_covered area file proc d w rt link gp base inside s pc v.

Theorem compiled_initialization optimized rounds mode source data_index caller_index program :
  getter_compile optimized rounds mode source data_index caller_index = Some program ->
  setup_guarantee rounds (getter_file program) (getter_proc program) (getter_data program).
Proof.
  intro Compiled. destruct (getter_compile_sound _ _ _ _ _ _ _ Compiled)
    as (md & outputs & _ & _ & _ & Origin).
  destruct (setup_local_entry _ _ _ _ _ Origin) as [start Found].
  destruct (setup_certificate _ _ _ _ _ _ _ Compiled) as [cx Test].
  destruct (getter_checked _ _ _ _ _ Test) as (_ & _ & Checked).
  exists cx. split; [exact Test|]. intros area n w rt gp base link height Env Helpers.
  split.
  - intros target t Done.
    destruct (setup_return Checked Found Env Helpers _ _ _ Done) as [Result Cache].
    exact (setup_restoration _ _ _ _ _ _ _ _ _ _ Env Result Cache).
  - intros inside s pc v Seen.
    exact (setup_reached _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Checked Found Env Helpers Seen).
Qed.
