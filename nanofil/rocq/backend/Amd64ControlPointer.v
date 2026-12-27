(** The procedure's branch count protects every load or store
    of a pointer. A load that reuses a [[check]] first recovers
    its operands. We take that setup into account when finding
    the first instruction of the shadow lookup.

    When a store calls the runtime, the count only establishes
    how execution reached the reload. The runtime still has
    to preserve the destination pointer. *)

From Stdlib Require Import String List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax.
From Nanofil Require Validate.
From Backend Require Import Text Asm Plan Abi Layout EmitInst Regs Amd64Machine
  Amd64Procedure Amd64LoopGuard Amd64LoopAttempt Amd64LoopOperand Amd64LoopPointerEntry
  Amd64LoopPointerLoad Amd64LoopPointerTransfer Amd64LoopPointerReload
  Amd64NativePolicy Amd64NativeCompilation Amd64NativeReuseSetup Amd64NativeReuseFlight
  Amd64PointerReadAttemptState Amd64PointerReadAttemptEntry Amd64PointerReadAttempt
  Amd64PointerStoreAttemptEntry Amd64PointerStoreAttemptWrite Amd64PointerStoreAttemptReload
  Amd64PointerStoreAttempt Amd64NativeReuse Amd64NativeReusePointer
  Amd64ControlTargets Amd64ControlEntry.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Reusing a check

    The lookup begins after the instructions that load the
    pointer and add the offset. We recover that exact position
    in the selected code for either emitter. *)

Lemma checked_reuse_lookup code entry first em b i p d delta part :
  let ac := ALoadPointer d delta load_effects (AtValue p) in
  checked_targets code entry = true ->
  placed_at code first (reuse_lines em b i ac) ->
  read_entry code entry (lookup_first first em p delta) part.
Proof.
  intros ac Checked Here _. destruct (reuse_read_lines em b i p d delta) as (rest & Lines).
  unfold ac in Here. rewrite Lines in Here.
  pose proof (proj2 (placed_split _ _ _ _ Here)) as Body.
  exact (checked_read_entry _ _ _ _ _ _ Checked (proj1 (placed_split _ _ _ _ Body))).
Qed.

Theorem checked_reuse_read rt hs entry code s first em b i p d delta part n v :
  let ac := ALoadPointer d delta load_effects (AtValue p) in
  let lo := lookup_first first em p delta in
  checked_targets code entry = true ->
  placed_at code first (reuse_lines em b i ac) ->
  arrives rt hs entry code s n (lo + read_offset part) v ->
  reuse_read_attempt rt hs entry code s first em p delta part n v.
Proof.
  intros ac lo Checked Here Seen.
  eapply attempted_reuse_read; [exact Here| |exact Seen].
  exact (checked_reuse_lookup _ _ _ _ _ _ _ _ _ _ Checked Here).
Qed.

(** ## Extending the region

    After a load resolves the lower bound, it reads the
    address and saves the pointer. After a store returns
    from its helpers, it reloads the destination and writes
    both words. Neither suffix introduces a new label. *)

Lemma protected_straight_tail prefix tail :
  protected_region prefix -> Forall instruction_only tail ->
  protected_region (prefix ++ tail).
Proof.
  intros ((op & size & args & Head) & Labels) Straight. split.
  - exists op,size,args. rewrite nth_error_app1; [exact Head|].
    apply nth_error_Some. now rewrite Head.
  - intros name Here. apply in_app_or in Here as [Here|Here].
    + destruct (Labels _ Here) as (bound & Limit & Full). exists bound.
      split; [exact Limit|]. rewrite references_app. lia.
    + rewrite Forall_forall in Straight. exact (False_rect _ (Straight _ Here)).
Qed.

Local Lemma path_instructions r body dst :
  address_path r body dst -> Forall instruction_only body.
Proof. intro Path. induction Path; constructor; auto. exact I. Qed.

Local Lemma straight_slot_load cx k r :
  Forall instruction_only (slot_load cx k r).
Proof. unfold slot_load, with_slot. destruct (slot cx k); repeat constructor. Qed.

Local Lemma straight_slot_store cx r k :
  Forall instruction_only (slot_store cx r k).
Proof. unfold slot_store, with_slot. destruct (slot cx k); repeat constructor. Qed.

Lemma store_region em b index p v :
  protected_region (store_lines em b index p v).
Proof.
  unfold store_lines. apply protected_straight_tail; [apply prepare_protected|].
  unfold write_reload. rewrite !Forall_app. repeat split.
  - eapply path_instructions. apply reload_frame.
  - apply straight_slot_load.
  - repeat constructor.
  - pose proof (store_path em v false RAX (or_introl eq_refl)) as Path.
    unfold before_store in Path. rewrite app_nil_r in Path.
    exact (path_instructions _ _ _ Path).
  - repeat constructor.
Qed.

Lemma load_region em b i d off place :
  protected_region (reuse_body em b i (ALoadPointer d off load_effects place)).
Proof.
  destruct em as [rc|cx].
  - change (protected_region (shadow_prefix (rc_cx rc) b (decimal i) ++
      pointer_load_effect (rc_cx rc) b (decimal i) AddressRead ++ rflight_store rc d)).
    apply protected_straight_tail; [apply shadow_protected|].
    unfold rflight_store, rstore_key. rewrite !Forall_app. repeat split.
    + repeat constructor.
    + destruct (nm_find d (rc_reg rc)); [repeat constructor|apply straight_slot_store].
    + apply straight_slot_store.
  - change (protected_region (shadow_prefix cx b (decimal i) ++
      pointer_load_effect cx b (decimal i) AddressRead ++ flight_store cx d)).
    apply protected_straight_tail; [apply shadow_protected|].
    unfold flight_store. rewrite !Forall_app. repeat split;
      first [apply straight_slot_store|repeat constructor].
Qed.

Theorem checked_pointer_load code entry first em b i d off place :
  let body := reuse_body em b i (ALoadPointer d off load_effects place) in
  checked_targets code entry = true ->
  placed_at code first body ->
  single_entry code entry first (first + List.length body) = true /\
  forall part, read_entry code entry first part.
Proof.
  intros body Checked Here. split.
  - eapply checked_region_entry; [exact Checked|exact Here|apply load_region|lia].
  - intros part _. apply (checked_read_entry _ _ _ (reuse_context em) b (decimal i) Checked).
    destruct em as [rc|cx].
    + exact (region_prefix code first (rc_cx rc) b (decimal i)
        (ins "mov" "q" [reg "rsi"; reg "rcx"] :: rflight_store rc d) Here).
    + exact (region_prefix code first cx b (decimal i)
        (ins "mov" "q" [reg "rsi"; reg "rcx"] :: flight_store cx d) Here).
Qed.

Theorem checked_pointer_store code entry first em b i p v off :
  let body := reuse_body em b i (AStorePointer off v (AtValue p) Validate.store_effects) in
  checked_targets code entry = true ->
  placed_at code first body ->
  single_entry code entry first (first + List.length body) = true /\
  single_entry code entry first (S (reload_position first em b (decimal i) p v)) = true.
Proof.
  intros body Checked Here.
  assert (Lines : body = store_lines em b (decimal i) p v)
    by exact (store_emission em b (decimal i) p v off).
  rewrite Lines in *. split.
  - eapply checked_region_entry; [exact Checked|exact Here|apply store_region|lia].
  - exact (checked_store_lines _ _ _ _ _ _ _ _ Checked Here).
Qed.

(** ## A visit to either write

    At the shadow write or the address write, we find the
    visit that ran the original check. If the destination
    survived the intervening helper calls, we recover the
    address that this check authorized. *)

Theorem checked_store_attempt rt hs entry code s first side em b index p v primary n t :
  let start := reload_position first em b index p v in
  let pos := first + store_position em b index p v primary in
  let l := transfer_line (write_kind primary) in
  checked_targets code entry = true ->
  placed_at code first (store_lines em b index p v) ->
  tested_entry rt hs entry code s first side Validate.XPtr Write ->
  arrives rt hs entry code s n pos t ->
  nth_error code pos = Some l /\
  procedure_step rt (hs n pos) l t = pointer_store_step primary t /\
  exists k w j u,
    n = j + List.length (write_reload em p) + List.length (before_store em v primary) /\
    arrives rt hs entry code s j start u /\ reloaded_words rt em p u t /\
    k <= j /\ arrives rt hs entry code s k first w /\
    native_policy w side 8 Write 8 /\
    (destination_kept rt (during_visit rt hs entry code s k j) em p w ->
     checked_write side primary rt (hs n pos) w t).
Proof.
  intros start pos l Checked Here Tested Seen.
  destruct (inspect_store _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Here Tested Seen)
    as (Line & Step & j & u & Count & At & Loaded & Entry).
  destruct (Entry (checked_store_lines _ _ _ _ _ _ _ _ Checked Here))
    as (k & w & Earlier & Before & Policy & Transfer).
  split; [exact Line|]. split; [exact Step|]. exists k,w,j,u.
  split; [exact Count|]. split; [exact At|]. split; [exact Loaded|].
  split; [exact Earlier|]. split; [exact Before|]. now split.
Qed.
