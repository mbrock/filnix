(** We prove how the machine carries both words of a
    freshly loaded pointer into the next [[check]].
    The address can pass through an allocated register
    while the [[lower]] word goes to a frame slot.

    We make no assumption about the old contents of
    that slot. The store and reload must use the same
    address and the intervening register move must
    preserve the frame pointer. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Procedure Amd64LoopAttempt Amd64AuditDecode Amd64AuditDecodedRange.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The address and lower word

    The lookup has already placed the lower word in
    [%rsi]. The machine reads the address into [%rax]
    and copies the lower word into [%rcx]. *)

Definition finish_pointer :=
  [Ordinary (ILoad S64 (mkAddress RAX 0) RAX);
   Ordinary (IMov S64 (SReg RSI) RCX)].

Definition transferred_pointer v t :=
  let p := get_reg S64 RAX v in
  accessible S64 p v = true /\
  get_reg S64 RAX t = read_at S64 (bytes v) p /\
  get_reg S64 RCX t = get_reg S64 RSI v.

Lemma moved_reg rt h src dst s t :
  audit_step rt h (Ordinary (IMov S64 (SReg src) dst)) s = Some (Continue None,t) ->
  t = set_reg S64 dst (get_reg S64 src s) s.
Proof. intro Step. now injection Step. Qed.

Lemma loaded_reg rt h addr dst s t :
  let p := effective_address addr s in
  audit_step rt h (Ordinary (ILoad S64 addr dst)) s = Some (Continue None,t) ->
  accessible S64 p s = true /\ t = set_reg S64 dst (read_at S64 (bytes s) p) s.
Proof.
  intros p. cbn [audit_step step]. fold p.
  destruct (accessible S64 p s); [|discriminate].
  intro Step. injection Step as <-. now split.
Qed.

Lemma stored_reg rt h src addr s t :
  let p := effective_address addr s in
  audit_step rt h (Ordinary (IStore S64 src addr)) s = Some (Continue None,t) ->
  accessible S64 p s = true /\ t = set_bytes (write_at S64 (bytes s) p (get_reg S64 src s)) s.
Proof.
  intros p. cbn [audit_step step]. fold p.
  destruct (accessible S64 p s); [|discriminate].
  intro Step. injection Step as <-. now split.
Qed.

Lemma finish_pointer_sound rt v t :
  continued rt finish_pointer v t ->
  transferred_pointer v t /\ bytes t = bytes v /\ mapped t = mapped v /\
  get_reg S64 RBP t = get_reg S64 RBP v.
Proof.
  intros (h & u & Load & h' & w & Move & ->).
  destruct (loaded_reg _ _ _ _ _ _ Load) as (Readable & ->).
  rewrite (moved_reg _ _ _ _ _ _ Move).
  unfold effective_address in *. cbn [address_base address_displacement] in *.
  rewrite Z.add_0_r, wrap_small in Readable |- * by apply get_reg_range.
  split.
  - split; [exact Readable|]. split.
    + rewrite get_set_reg_other by discriminate.
      rewrite get_set_reg_same by reflexivity. apply wrap_small, read_at_range.
    + rewrite get_set_reg_same by reflexivity. rewrite wrap_small by apply get_reg_range.
      now apply get_set_reg_other.
  - split; [reflexivity|]. split; [reflexivity|].
    now rewrite !get_set_reg_other by discriminate.
Qed.

(** ## Moving the pair through its homes

    The register allocator can choose the address
    register and the frame displacement. Only two
    registers are excluded as address homes here.
    We still need the old lower word in [%rcx] and
    the frame pointer in [%rbp]. *)

Definition spill_pair home d :=
  [Ordinary (IMov S64 (SReg RAX) home);
   Ordinary (IStore S64 RCX (mkAddress RBP d));
   Ordinary (IMov S64 (SReg home) RAX);
   Ordinary (ILoad S64 (mkAddress RBP d) RCX)].

Definition spilled_pair d v t :=
  let p := effective_address (mkAddress RBP d) v in
  accessible S64 p v = true /\
  bytes t = write_at S64 (bytes v) p (get_reg S64 RCX v) /\
  mapped t = mapped v /\
  get_reg S64 RAX t = get_reg S64 RAX v /\
  get_reg S64 RCX t = get_reg S64 RCX v /\
  get_reg S64 RBP t = get_reg S64 RBP v.

Theorem spill_pair_sound rt home d v t :
  home <> RCX -> home <> RBP ->
  continued rt (spill_pair home d) v t -> spilled_pair d v t.
Proof.
  intros Distinct Frame
    (h & u & Save & h' & w & Store & h'' & x & Restore & h''' & y & Load & ->).
  rewrite (moved_reg _ _ _ _ _ _ Save) in Store.
  destruct (stored_reg _ _ _ _ _ _ Store) as (Writable & Stored).
  assert (Kept : RBP <> home) by congruence.
  assert (Other : RCX <> home) by congruence.
  unfold effective_address in Stored, Writable.
  cbn [address_base address_displacement] in Stored, Writable.
  rewrite !get_set_reg_other in Stored by assumption.
  rewrite get_set_reg_other in Writable by assumption.
  rewrite (moved_reg _ _ _ _ _ _ Restore) in Load.
  destruct (loaded_reg _ _ _ _ _ _ Load) as (_ & Loaded).
  rewrite Loaded, Stored. unfold spilled_pair, effective_address.
  cbn [address_base address_displacement].
  rewrite get_set_reg_other by discriminate.
  rewrite !get_reg_set_bytes.
  rewrite (get_set_reg_other _ _ home RBP _ _ Kept).
  rewrite (get_set_reg_same _ _ home _ _) by reflexivity.
  rewrite (wrap_small S64 (get_reg S64 RAX v)) by apply get_reg_range.
  rewrite !bytes_set_reg, bytes_set_bytes, read_write_at_same.
  rewrite (wrap_small S64 (get_reg S64 RCX v)) by apply get_reg_range.
  split; [exact Writable|]. split; [reflexivity|]. split; [reflexivity|].
  split.
  - rewrite get_set_reg_other by discriminate.
    rewrite get_set_reg_same by reflexivity. apply wrap_small, get_reg_range.
  - split.
    + rewrite get_set_reg_same by reflexivity. apply wrap_small, get_reg_range.
    + rewrite !get_set_reg_other by discriminate.
      rewrite get_reg_set_bytes. now apply get_set_reg_other.
Qed.

(** ## Arriving at the next check

    An arrival at the end of either sequence gives
    a particular earlier visit to the primary read.
    The number of completed instructions connects
    the two visits even if the procedure has a loop. *)

Definition spilled_pointer home d := finish_pointer ++ spill_pair home d.

Lemma spilled_pointer_sound rt home d v t :
  home <> RCX -> home <> RBP ->
  continued rt (spilled_pointer home d) v t ->
  transferred_pointer v t.
Proof.
  intros Distinct Frame (h & u & Load & h' & w & Move & Rest).
  assert (Finish : continued rt finish_pointer v w).
  { exists h,u. split; [exact Load|]. exists h',w. now split. }
  destruct (finish_pointer_sound _ _ _ Finish) as ((Ok & Address & Lower) & _).
  destruct (spill_pair_sound _ home d _ _ Distinct Frame Rest)
    as (_ & _ & _ & First & Second & _).
  split; [exact Ok|]. now rewrite First, Second.
Qed.

Local Open Scope nat_scope.

Theorem finish_pointer_arrival rt hs entry code s pc n t :
  decoded_range code pc finish_pointer ->
  arrives rt hs entry code s n (pc+2) t ->
  exists k v, n = k+2 /\ arrives rt hs entry code s k pc v /\ transferred_pointer v t.
Proof.
  intros Block Seen.
  destruct (decoded_arrival _ _ _ _ _ _ _ _ _ (decoded_range_at _ _ _ Block) Seen)
    as (k & v & Earlier & Start & Path).
  exists k,v. exact (conj Earlier (conj Start (proj1 (finish_pointer_sound _ _ _ Path)))).
Qed.

Theorem spilled_pointer_arrival rt hs entry code s pc home d n t :
  home <> RCX -> home <> RBP ->
  decoded_range code pc (spilled_pointer home d) ->
  arrives rt hs entry code s n (pc+6) t ->
  exists k v, n = k+6 /\ arrives rt hs entry code s k pc v /\ transferred_pointer v t.
Proof.
  intros Distinct Frame Block Seen.
  destruct (decoded_arrival _ _ _ _ _ _ _ _ _ (decoded_range_at _ _ _ Block) Seen)
    as (k & v & Earlier & Start & Path).
  exists k,v. split; [exact Earlier|]. split; [exact Start|].
  exact (spilled_pointer_sound _ _ _ _ _ Distinct Frame Path).
Qed.
