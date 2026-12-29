(** We discharge the initialization contract for
    the range fixture. We start with the actual
    zero cache and use the same two helper models
    as the concrete executions. The caller does
    not have to supply a published pointer.

    The logical heap describes the global payload
    and its [[capability]]. The cache lives outside
    that heap, in the native machine's own memory. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import IrText Checks Compile Amd64GetterCompiler Amd64GetterSetup Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Checks Amd64Flow Amd64Procedure Amd64NativeHeap Amd64AuditState
  Amd64AuditWorld Amd64AuditClaims Amd64AuditBytes Amd64FipStack Amd64FipPush
  Amd64FipFacts Amd64FipCheck Amd64FipModel Amd64GetterLayout Amd64GetterCache
  Amd64GetterWorld Amd64GetterExamples Amd64GetterCaller Amd64GetterCold
  Amd64GetterColdPath Amd64GetterColdABI Amd64GetterColdRun Amd64GetterColdMemory
  Amd64GetterColdResume Amd64GetterExecution Amd64GetterSetupCompiler.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(** ## The stack and the heap

    The cache has a new value at the same linked
    address. The object table and mapped regions
    are unchanged. We check the header and the
    empty words directly. *)

Definition empty_world off old :=
  let w := range_caller off old in
  World (range_machine off old 0 0) (objects w) (read_only w) (authority w).

Definition empty_root off old := getter_world range_global 8192 (empty_world off old).

Lemma empty_layout off old :
  rooted_stack range_stack (getter_bounds 88) 2 (empty_root off old).
Proof.
  pose proof (getter_reserved (range_ready off old)) as [Stack Fit].
  assert (Headers : represents_headers (objects (empty_root off old))
    (read_only (empty_root off old)) (initial (empty_root off old))).
  { intros b obj Found. destruct (range_object off old _ _ Found) as [-> ->].
    constructor; try reflexivity; try discriminate; cbv [addr global_id]; lia. }
  destruct Stack as [Scalar Space Size Align Entry Low High Thread Heap].
  destruct Fit as [Extent Top ThreadTop Distinct Frames Threads Apart Small _ Roots].
  split.
  - constructor; try assumption. constructor; try assumption. intros r [].
  - constructor; assumption.
Qed.

Lemma empty_setup publish off old :
  setup_environment range_stack 88 2 (empty_world off old)
                    range_global (cold_runtime publish) 12288 8192.
Proof.
  constructor.
  - exact (empty_layout off old).
  - reflexivity.
  - constructor; reflexivity.
  - left. constructor; try reflexivity; change (size_modulus S64) with (2^64); lia.
  - right. vm_compute. discriminate.
  - intros v t Thread Done. discriminate.
  - intros x Span. split; [|intros v t Thread Done; discriminate].
    apply caller_byte_outside; [exact (proj2 (empty_layout off old))|].
    split; [right; change (4104 <= x); lia|]. split.
    + right. change (6144 + 24 <= x). lia.
    + intros r obj [<-|[]] Grant Found.
      destruct (range_object off old _ _ Found) as [_ ->].
      right. change (8200 <= x). lia.
Qed.

(** ## Publication

    The models can only write the two cache words.
    They sit above the entire stack and the one
    object in this fixture. We check that the
    checked slots and protected bytes survive. *)

Lemma publish_apart v x :
  x < 12288 -> bytes (publish_words v) x = bytes v x.
Proof.
  intro Before. unfold publish_words. cbn [bytes set_bytes]. unfold write_at.
  rewrite write_bytes_outside by (left; lia). apply write_bytes_outside. left. lia.
Qed.

Lemma publish_effect off old k v :
  slots_inside 88 (words k) ->
  caller_effect range_stack (getter_bounds 88) (empty_root off old) k v (publish_words v).
Proof.
  intro Inside. split.
  - constructor.
    + split; [reflexivity|]. intros b obj Found x Span.
      destruct (range_object off old _ _ Found) as [-> ->]. apply publish_apart. cbv [addr global_id] in *; lia.
    + intros x Span. apply publish_apart. change (4104 <= x < 4104+8) in Span. lia.
    + intros b obj Found Protected x Span.
      destruct (range_object off old _ _ Found) as [-> ->].
      change (8192 <= x < 8200) in Span. apply publish_apart. lia.
  - intros x Need. apply publish_apart.
    destruct Need as [Older|(d & o & i & Slot & Byte & ->)].
    + change (4104 <= x < 4112) in Older. lia.
    + specialize (Inside d o (proj1 (live_slot _ _ _ _ Slot))).
      change (4104 + d + i < 12288). lia.
Qed.

Lemma published_warm rt s :
  cold_cache range_global rt 12288 8192 s ->
  warm_cache range_global rt 12288 8192 (publish_words s).
Proof.
  intros [Cache Object Space Size First Last _ _].
  constructor; try assumption; reflexivity.
Qed.

Lemma begin_stable publish v t :
  call_helper (cold_runtime publish) begin_name v = Some t ->
  mapped t = mapped v /\ bytes t = bytes v.
Proof.
  cbn [cold_runtime call_helper]. destruct (_ && _); [|discriminate].
  injection 1 as <-. now split.
Qed.

Lemma end_publishes publish v t :
  call_helper (cold_runtime publish) end_name v = Some t ->
  t = publish_words v.
Proof.
  cbn [cold_runtime call_helper].
  change ((if (get_reg S64 RDI v =? 6144) && (get_reg S64 RSP v + 16 <=? 12288)
            then Some (publish_words v) else None) = Some t -> t = publish_words v).
  destruct (_ && _); congruence.
Qed.

Lemma began_cold publish s t :
  cold_cache range_global (cold_runtime publish) 12288 8192 s ->
  push_at s + 8 <= 12288 ->
  began (cold_runtime publish) 12288 8192 s t ->
  cold_cache range_global (cold_runtime publish) 12288 8192 t.
Proof.
  intros [G O R B M N L U] Space [_ [h Step]].
  destruct (begin_stable _ _ _ Step) as [Map Bytes].
  assert (Kept : forall x, 12288 <= x -> bytes t x = bytes s x).
  { intros x Here. rewrite Bytes. exact (push_outside s (get_reg S64 RBX s) x ltac:(lia)). }
  constructor; try assumption.
  - unfold accessible. rewrite Map. exact M.
  - unfold accessible. rewrite Map. exact N.
  - rewrite <- L. apply read_at_agree. intros i Range. apply Kept. lia.
  - rewrite <- U. apply read_at_agree. intros i Range. apply Kept. lia.
Qed.

Lemma empty_runtime publish off old file tab link :
  setup_runtime range_stack (getter_bounds 88) (empty_root off old) file tab
    range_global (cold_runtime publish) 12288 8192 link.
Proof.
  intros pc k v Entry Site Facts Test Cold.
  pose proof (empty_layout off old) as Layout.
  pose proof (rooted_ready_call_sound _ _ _ _ _ _ Layout Facts Test) as Ready.
  pose proof (push_cold _ _ _ _ _ _ _ _ _ (link pc) Layout Ready
    (setup_apart _ _ _ _ _ _ _ _ (empty_setup publish off old)) Cold) as Empty.
  assert (Space : push_at (pushed v (link pc)) + 8 <= 12288).
  { pose proof (active_stack _ _ _ Ready) as Stack.
    change (get_reg S64 RSP v = 4104 + (16 - 88)) in Stack.
    destruct (scratch_words _ _ _ _ _ (link pc) Layout Ready) as (_ & _ & SP & _). lia. }
  split; [apply cold_model_helpers|]. split.
  - split.
    + intros h t Step. destruct (begin_stable _ _ _ Step).
      apply effect_same; assumption.
    + intros t h u First Test' Step. rewrite (end_publishes _ _ _ Step).
      exact (publish_effect _ _ _ _ (proj1 (proj2 (proj2 (proj1 Facts))))).
  - intros u Init. destruct Init as [t h First Test'|u (t & h & First & Test' & End)].
    + left. destruct (began_cold _ _ _ Empty Space First). now constructor.
    + right. rewrite (end_publishes _ _ _ End). apply published_warm.
      destruct (began_cold _ _ _ Empty Space First). now constructor.
Qed.

(** ## The compiled entry

    The same accepted program runs with each
    helper model. We instantiate its setup theorem
    for arbitrary offsets, incoming values in RAX
    and continuation addresses. *)

Local Opaque read_module getter_compile.

Lemma setup_entry text data_index caller_index proc d :
  let built := check_source text data_index caller_index in
  compiled_entry built = Some (proc,d) ->
  setup_guarantee 5 (compiled_file built) proc d.
Proof.
  unfold check_source. destruct (read_module _) as [src|]; [|discriminate].
  destruct (getter_compile _ _ _ _ _ _) as [program|] eqn:Compiled; [|discriminate].
  intro Entry. injection Entry as <- <-.
  exact (compiled_initialization _ _ _ _ _ _ _ Compiled).
Qed.

Theorem initially_empty_entry publish off old link height :
  let w := empty_world off old in
  let rt := cold_runtime publish in
  (forall target t, execution (range_file 2) rt link height (entry narrow) (initial w) target t ->
     setup_restored range_stack w range_global rt 12288 8192 target t) /\
  forall inside s pc v, reached (range_file 2) rt link height (entry narrow)
                               (initial w) inside s pc v ->
    setup_covered range_stack (range_file 2) narrow range_global w rt link
                  12288 8192 inside s pc v.
Proof.
  destruct (setup_entry range_text 0 2 _ _ (proj2 range_checked)) as (cx & _ & Guarantee).
  exact (Guarantee range_stack 2%nat _ _ _ _ link height (empty_setup publish off old)
                    (empty_runtime publish off old _ _ link)).
Qed.
