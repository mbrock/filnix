(** This caller passes an arbitrary address and the lower
    bound of a sixteen-byte object. We run the emitted
    procedure with a valid address and again with the
    address of the caller's return word. The first call
    returns the written value. The second reports a failed
    check before either payload instruction.

    We exercise both the split and the entirely stacked
    pointer. The actual scratch registers contain the
    address of the return word, so they disagree with the
    input table's names for the lower bound. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Checks Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopAttempt
  Amd64HalfReachExamples Amd64NativeHeap Amd64NativeLoopHeapExamples
  Amd64AuditWorld Amd64AuditBytes Amd64AuditIncoming Amd64AuditPointerArguments
  Amd64AuditPointerView Amd64AuditPointerRun Amd64AuditPointerExamples.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The caller's memory

    The arguments follow the return address at 4104. The
    thread starts at 6144 and the object starts at 8192.
    The input address has no range restriction. *)

Definition pointer_bytes (split : bool) p :=
  let b := write_at S64 (fun _ => 0) 4104 16384 in
  let b := if split then write_at S64 b 4112 8192
           else write_at S64 (write_at S64 b 4112 p) 4120 8192 in
  let b := write_at S64 b 6144 2048 in
  let b := write_at S64 b 6160 4624 in
  write_at S64 b 8176 8208.

Definition pointer_mapping x :=
  ((4000 <=? x) && (x <? 4128)) ||
  ((6144 <=? x) && (x <? 6168)) ||
  ((8176 <=? x) && (x <? 8208)).

Definition pointer_machine (split : bool) p :=
  mkMachine (fun r => match r with
    | RSP => 4104 | RBP => 4608 | RDI => 6144
    | R9 => if split then p else 0
    | RAX | RSI | R10 | R11 => 4104
    | _ => 0
    end) (fun _ => false) (pointer_bytes split p) pointer_mapping.

Definition pointer_world split p :=
  World (pointer_machine split p) half_memory writable_objects
    (fun r => if gpr_eqb r (root_for split) then Obj (global_id 8192) else CNone).

Definition pointer_linkage := mkLinkage (fun _ => Some 49152) (fun _ _ => None) no_stops.
Definition pointer_flags : nat -> nat -> havoc := fun _ _ _ => false.

Lemma actual_arguments split p :
  let w := pointer_world split p in
  (if split then get_reg S64 R9 (initial w)
   else read_at S64 (bytes (initial w)) (sp w + 8)) = wrap S64 p /\
  read_at S64 (bytes (initial w)) (sp w + lower_for split) = 8192 /\
  get_reg S64 (root_for split) (initial w) = 4104.
Proof.
  destruct split; cbv zeta; split; try reflexivity.
  - now split.
  - change (read_at S64 (pointer_bytes false p) 4112 = wrap S64 p).
    unfold pointer_bytes. rewrite !read_write_at_apart by (cbn [size_bytes]; lia).
    apply read_write_at_same.
  - now split.
Qed.

Lemma pointer_base_layout split p :
  well_placed (bounds_for split) (pointer_world split p).
Proof.
  assert (SP : sp (pointer_world split p) = 4104) by reflexivity.
  assert (TP : thread (pointer_world split p) = 6144) by reflexivity.
  constructor.
  - rewrite SP. destruct split; cbn [bounds_for stack_depth]; lia.
  - rewrite SP. vm_compute. discriminate.
  - rewrite TP. vm_compute. discriminate.
  - rewrite SP,TP. right. lia.
  - intros b reg Region. destruct (example_region _ _ Region) as [-> ->].
    rewrite SP. right. cbn [addr global_id]; lia.
  - intros b reg Region. destruct (example_region _ _ Region) as [-> ->].
    rewrite TP. right. cbn [addr global_id]; lia.
  - intros b reg d obj Region Other Apart.
    destruct (example_region _ _ Region) as [-> ->].
    destruct (example_region _ _ Other) as [-> ->]. contradiction.
  - intros b reg Region. destruct (example_region _ _ Region) as [-> ->].
    vm_compute. discriminate.
  - intros b reg Region. destruct (example_region _ _ Region) as [-> ->].
    constructor; try reflexivity.
    + cbn [addr global_id]; lia.
    + now destruct split.
    + now destruct split.
    + discriminate.
    + destruct split; discriminate.
  - intros r [].
Qed.

Lemma pointer_lower_valid split p :
  stack_authority (slots_for split) (pointer_world split p).
Proof.
  intros r d Name.
  assert (Pair : r = root_for split /\ d = lower_for split).
  { destruct split,r; cbn [slots_for split_pair full_pair named_slot nth_error] in Name;
      try discriminate; injection Name as <-; now split. }
  destruct Pair as [-> ->]. rewrite (proj1 (proj2 (actual_arguments split p))).
  destruct split; exact (RegionRoot half_memory writable_objects (global_id 8192)
    (mkRegion (global_id 8192) 8208 Heap Live) eq_refl).
Qed.

Lemma pointer_caller_layout split p :
  pointer_layout (slots_for split) [] (bounds_for split) (pointer_world split p).
Proof.
  assert (Placed : well_placed (pointer_bounds (slots_for split) (bounds_for split))
    (pointer_view (slots_for split) (pointer_world split p))).
  { apply pointer_view_layout; [intros r []|].
    exact (conj (pointer_base_layout _ _) (pointer_lower_valid _ _)). }
  assert (Ranges : forall d, In d (pointer_inputs (slots_for split) []) -> 8 <= d <= 16).
  { intros d Slot. destruct split; cbn in Slot; intuition lia. }
  constructor; [exact Placed| |].
  - intros base Here. destruct (Ranges _ Here) as [Low High].
    split; [exact Low|]. change (4104 + base + 8 <= 2 ^ 64). lia.
  - intros base Here i Range. apply (caller_byte_outside _ _ _ Placed).
    pose proof (Ranges _ Here) as Offset. split.
    + right. lia.
    + split.
      * left. change (4104 + base + i < 6144 + 16). lia.
      * intros root obj Member _ Region.
        destruct (example_region _ _ Region) as [Base _]. pose proof (root_address _ _ _ Placed Member) as E. rewrite Base in E. rewrite <- E.
        left. change (4104 + base + i < 8192). lia.
Qed.

Lemma pointer_caller_contract split p :
  pointer_contract (slots_for split) [] (bounds_for split) (pointer_world split p) pointer_linkage.
Proof.
  constructor.
  - intros v t Thread Call. discriminate Call.
  - intros base Member i Span v t Thread Call. discriminate Call.
Qed.

(** ## Arbitrary addresses

    Even a caller that passes the return slot as a pointer
    cannot reach a payload instruction with that address.
    This holds for every possible choice of undefined flags. *)

Theorem pointer_access_range split p need hs tick v :
  arrives pointer_linkage hs (entry_for split) (pointer_code split)
    (pointer_machine split p) tick (access_pc split need) v ->
  8192 <= get_reg S64 RAX v <= 8200.
Proof.
  intro Seen. destruct (stack_word_authorized split need _ _ _ _ _
    (pointer_caller_layout split p) (pointer_caller_contract split p) Seen)
    as (obj & EqId & Region & Begin & End & _).
  destruct (example_region _ _ Region) as [Base ->]. rewrite Base in EqId. cbn [addr global_id] in EqId.
  cbn [r_end] in End. lia.
Qed.

Corollary no_return_slot_access split p need hs tick v :
  arrives pointer_linkage hs (entry_for split) (pointer_code split)
    (pointer_machine split p) tick (access_pc split need) v ->
  get_reg S64 RAX v <> 4104.
Proof.
  intro Seen. pose proof (pointer_access_range _ _ _ _ _ _ Seen). lia.
Qed.

(** ## Running the procedure

    We pass the last valid address and then the address one
    byte beyond it. We also try the return word and a value
    whose addition by eight would wrap. *)

Definition pointer_run split p :=
  run_loop 100 pointer_linkage pointer_flags (entry_for split)
    (pointer_code split) (pointer_machine split p).

Definition access_sites split :=
  [Z.of_nat (access_pc split Write); Z.of_nat (access_pc split Read)].

Definition visited_accesses split (tr : procedure_trace) :=
  filter (fun pc => existsb (Z.eqb pc) (access_sites split)) (map fst tr).

Definition pointer_observation split p (P : procedure_exit -> machine -> procedure_trace -> Prop) :=
  match pointer_run split p with
  | Some (why,t,tr) => P why t tr
  | None => False
  end.

Definition returned_word split why t tr :=
  why = Returned 16384 /\ visited_accesses split tr = access_sites split /\
  get_reg S64 RDX t = 305419896 /\ read_at S64 (bytes t) 8200 = 305419896.

Definition rejected_word split why t tr :=
  why = AccessFailure /\ visited_accesses split tr = [] /\
  read_at S64 (bytes t) 8192 = 0 /\ read_at S64 (bytes t) 8200 = 0.

Lemma pointer_observations split :
  pointer_observation split 8200 (returned_word split) /\
  pointer_observation split 8201 (rejected_word split) /\
  pointer_observation split 4104 (rejected_word split) /\
  pointer_observation split (-8) (rejected_word split).
Proof. destruct split; vm_compute; repeat split. Qed.

(** We apply the checker to the same trace that exhibits
    the observed result. The contract protects both words
    of a stacked pointer on failure as well as on success. *)

Definition pointer_execution split p why t tr :=
  let w := pointer_world split p in
  pointer_run split p = Some (why,t,tr) /\
  intact (pointer_bounds (slots_for split) (bounds_for split))
    (pointer_view (slots_for split) w) t /\
  arguments_preserved (pointer_inputs (slots_for split) []) w t /\
  forall target, why = Returned target -> pointer_return w target t.

Lemma observed_execution split p P :
  pointer_observation split p P ->
  exists why t tr, pointer_execution split p why t tr /\ P why t tr.
Proof.
  unfold pointer_observation. destruct (pointer_run split p) as [[[why t] tr]|] eqn:Run;
    [|contradiction].
  intro Result. exists why,t,tr. split; [|exact Result]. split; [exact Run|].
  exact (pointers_exit _ _ _ _ _ _ _ _ _ _ _ _ (stack_word_checked split)
    (pointer_caller_layout split p) (pointer_caller_contract split p) Run).
Qed.

Theorem last_word_succeeds split :
  exists t tr, pointer_execution split 8200 (Returned 16384) t tr /\
    visited_accesses split tr = access_sites split /\
    get_reg S64 RDX t = 305419896 /\ read_at S64 (bytes t) 8200 = 305419896.
Proof.
  destruct (observed_execution _ _ _ (proj1 (pointer_observations split)))
    as (why & t & tr & Run & -> & Values).
  exists t,tr. exact (conj Run Values).
Qed.

Theorem invalid_addresses_fail split p :
  In p [8201;4104;-8] ->
  exists t tr, pointer_execution split p AccessFailure t tr /\
    visited_accesses split tr = [] /\
    read_at S64 (bytes t) 8192 = 0 /\ read_at S64 (bytes t) 8200 = 0.
Proof.
  intro Invalid.
  assert (Observed : pointer_observation split p (rejected_word split)).
  { destruct (pointer_observations split) as (_ & Cross & Return & Wrap).
    destruct Invalid as [<-|[<-|[<-|[]]]]; assumption. }
  destruct (observed_execution _ _ _ Observed) as (why & t & tr & Run & -> & Values).
  exists t,tr. exact (conj Run Values).
Qed.
