(** We run the range fixture with a concrete linked
    object and a warm cache. We choose distinct
    addresses for the stack, thread, header, payload
    and cache. The input offset and the original
    contents of RAX can be arbitrary.

    The cache starts empty in the emitted BSS. This
    example starts after the runtime has populated
    it. We check the contract against the actual words
    that the machine will read. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Checks
  Amd64Flow Amd64Procedure Amd64NativeHeap Amd64AuditWorld Amd64FipStack
  Amd64FipCheck Amd64FipModel Amd64FipRun Amd64GetterLayout Amd64GetterCache
  Amd64GetterWorld Amd64GetterSafety Amd64GetterCompiler Amd64GetterExamples.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The loaded words

    We store 123 at the linked address of the
    payload. The two words before it record the
    upper bound and the flags. Each cache word
    points to that same payload address. *)

Definition range_stack := StackArea 3072 4112 88.

Definition range_mapped x :=
  ((3072 <=? x) && (x <? 4112)) || ((6144 <=? x) && (x <? 6168)) ||
  ((8176 <=? x) && (x <? 8200)) || ((12288 <=? x) && (x <? 12304)).

Definition range_bytes left right :=
  let b := write_at S64 (fun _ => 0) 4104 20480 in
  let b := write_at S64 b 6144 3072 in
  let b := write_at S64 b 8176 8200 in
  let b := write_at S64 b 8184 (2 ^ 48) in
  let b := write_at S64 b 8192 123 in
  write_at S64 (write_at S64 b 12288 left) 12296 right.

Definition range_machine offset old left right :=
  mkMachine (fun r =>
    match r with
    | RSP => 4104 | RBP => 4400 | RDI => 6144 | RDX => offset | RAX => old
    | RBX => 17 | R12 => 18 | R13 => 19 | R14 => 20 | R15 => 21
    | _ => 0
    end) (fun _ => false) (range_bytes left right) range_mapped.

Definition range_caller offset old :=
  World (range_machine offset old 8192 8192)
    (mkMem (range_bytes 8192 8192) [local_region range_global 8192] (fun _ => CNone) (fun _ => None))
    (fun _ => false) (fun _ => CNone).

Definition range_symbol name :=
  if String.eqb name (local_cache range_global) then Some 12288
  else if String.eqb name (local_object range_global) then Some 8176
  else if String.eqb name ".Lwide..origin_c" then Some 16384
  else if String.eqb name ".Lnarrow..origin_c" then Some 16448
  else if String.eqb name ".Lwide..chk.2147483647.0.1" then Some 16512
  else if String.eqb name ".Lnarrow..chk.8.0.1" then Some 16576
  else None.

Definition range_runtime := mkLinkage range_symbol (fun _ _ => None) no_stops.
Definition range_link pc := 24576 + Z.of_nat pc.

Lemma range_object offset old b obj :
  object_region b (m_regions (objects (range_caller offset old))) = Some obj ->
  b = global_id 8192 /\ obj = local_region range_global 8192.
Proof.
  cbn [range_caller objects m_regions object_region].
  destruct (oid_eqb (r_id _) b) eqn:Base; [|discriminate].
  apply oid_eqb_eq in Base. injection 1 as <-. split; [symmetry; exact Base|reflexivity].
Qed.

Lemma range_reserved offset old :
  reserved range_stack 88 2 (range_caller offset old).
Proof.
  constructor.
  - constructor.
    + change (8 <= 88 <= 4104). lia.
    + vm_compute. discriminate.
    + vm_compute. discriminate.
    + right. change (4104 + 8 <= 6144). lia.
    + intros b obj Found. destruct (range_object _ _ _ _ Found) as [-> ->].
      right. vm_compute. discriminate.
    + intros b obj Found. destruct (range_object _ _ _ _ Found) as [-> ->].
      right. vm_compute. discriminate.
    + intros b obj c reg Found Other.
      destruct (range_object _ _ _ _ Found) as [-> ->].
      destruct (range_object _ _ _ _ Other) as [-> ->]. contradiction.
    + intros b obj Found. destruct (range_object _ _ _ _ Found) as [-> ->].
      vm_compute. discriminate.
    + intros b obj Found. destruct (range_object _ _ _ _ Found) as [-> ->].
      constructor; try reflexivity; try discriminate; cbv [addr global_id]; lia.
    + intros r [].
  - split; vm_compute; discriminate.
  - change (24 <= 88 <= 88). lia.
  - reflexivity.
  - reflexivity.
  - vm_compute. discriminate.
  - change (4104 + 8 <= 4112). lia.
  - right. vm_compute. discriminate.
  - intros b obj Found. destruct (range_object _ _ _ _ Found) as [-> ->].
    right. vm_compute. discriminate.
Qed.

Theorem range_ready offset old :
  getter_input range_stack 88 2 (range_caller offset old)
               range_global range_runtime 12288 8192.
Proof.
  constructor.
  - apply range_reserved.
  - reflexivity.
  - constructor; reflexivity.
  - apply warm_test_spec. reflexivity.
  - right. vm_compute. discriminate.
  - right. vm_compute. discriminate.
  - intros b obj Found. destruct (range_object _ _ _ _ Found) as [-> ->].
    right. vm_compute. discriminate.
  - intros x Bound s t Thread Done. discriminate.
  - intros v t Thread Done. discriminate.
Qed.

(** ## Checking actual states

    A missing symbol, a cold cache or a pair with
    a stale word all fail the input test. We also
    withhold just the final cache byte to exercise
    the mapping requirement. *)

Definition range_warm rt s := warm_test range_global rt 12288 8192 s.

Definition missing_byte :=
  let v := range_machine 0 123 8192 8192 in
  mkMachine (regs v) (flags v) (bytes v)
    (fun x => negb (x =? 12303) && mapped v x).

Example cache_controls :
  [range_warm range_runtime (range_machine 0 123 8192 8192);
   range_warm no_helpers (range_machine 0 123 8192 8192);
   range_warm range_runtime (range_machine 0 8192 0 0);
   range_warm range_runtime (range_machine 0 8192 8192 0);
   range_warm range_runtime (range_machine 0 8192 8192 8200);
   range_warm range_runtime (range_machine 0 8192 8200 8192);
   range_warm range_runtime missing_byte] =
  [true;false;false;false;false;false;false].
Proof. vm_compute. reflexivity. Qed.

(** ## A complete return

    We start the narrow entry with offset zero and
    an unrelated value in RAX. The call reaches
    the getter, the caller reads the payload and the
    outer return pops the caller's original address. *)

Definition range_run index proc off old :=
  run_file 100 (range_file index) range_runtime range_link (fun _ => false) 2
    (entry proc) (initial (range_caller off old)).

Definition range_observation index proc off old :=
  option_map (fun result => (fst result, get_reg S64 RDX (snd result),
                            get_reg S64 RSP (snd result)))
             (range_run index proc off old).

Example narrow_result : range_observation 2 narrow 0 37 = Some (20480,123,4112).
Proof. vm_compute. reflexivity. Qed.

Local Opaque range_file.

Theorem narrow_execution :
  let w := range_caller 0 37 in
  exists t, execution (range_file 2) range_runtime range_link 2
                      (entry narrow) (initial w) 20480 t /\
    get_reg S64 RDX t = 123 /\ get_reg S64 RSP t = 4112 /\
    getter_restored range_stack w range_global range_runtime 12288 8192 20480 t.
Proof.
  intro w. pose proof narrow_result as Result.
  unfold range_observation, range_run in Result.
  destruct (run_file _ _ _ _ _ _ _ _) as [[target t]|] eqn:Run; [|discriminate].
  injection Result as -> Value Stack.
  pose proof (run_file_sound _ _ _ _ _ _ _ _ _ _ Run) as Done.
  exists t. split; [exact Done|]. split; [exact Value|]. split; [exact Stack|].
  exact (proj1 (proj2 range_safe range_stack 2%nat w _ _ _ range_link 2%nat (range_ready 0 37))
          _ _ Done).
Qed.
