(** A pointer store writes two words in order. The
    indexed instruction writes a [[lower]] word and
    the next instruction writes the address. We prove
    exactly which words each successful step changes.
    A fault on the second step can leave the first
    update visible. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopAttempt Amd64AuditWorld
  Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditEffect Amd64AuditShadowLayout
  Amd64AuditWriteLayout Amd64AuditWritePermission Amd64AuditWriteEffects
  Amd64AuditWriteRun.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The two destinations

    The shadow slot lies outside every primary object.
    Both writes use the registers from the moment just
    before the indexed store. The first write leaves
    the primary word alone and the second leaves the
    shadow word alone. *)

Definition after_shadow v :=
  set_bytes (write_at S64 (bytes v) (shadow_destination v) (get_reg S64 RSI v)) v.

Definition after_pair v :=
  set_bytes (write_at S64 (bytes (after_shadow v)) (get_reg S64 RAX v)
               (get_reg S64 R9 v)) (after_shadow v).

Definition apart_words x y := x+8 <= y \/ y+8 <= x.

Lemma apart_destinations a w storage v :
  well_placed a w -> shadow_write_attempt a w storage v ->
  apart_words (shadow_destination v) (get_reg S64 RAX v).
Proof.
  intros Layout (_ & _ & _ & Zone & root & Target & _).
  destruct Target as (_ & Grant & _).
  destruct (write_region _ _ _ _ Layout Grant) as (obj & Found & Start & End & _).
  destruct Zone as (_ & _ & _ & _ & _ & Apart).
  specialize (Apart _ _ Found). pose proof (root_address _ _ _ Layout (proj1 Grant)). unfold apart_words. lia.
Qed.

Lemma shadow_contents v :
  apart_words (shadow_destination v) (get_reg S64 RAX v) ->
  read_at S64 (bytes (after_shadow v)) (shadow_destination v) = get_reg S64 RSI v /\
  read_at S64 (bytes (after_shadow v)) (get_reg S64 RAX v) =
    read_at S64 (bytes v) (get_reg S64 RAX v).
Proof.
  intros [Left|Right]; unfold after_shadow; rewrite bytes_set_bytes, read_write_at_same;
    split; try apply wrap_small, get_reg_range.
  - apply read_write_at_apart. now right.
  - apply read_write_at_apart. now left.
Qed.

Lemma pair_contents v :
  apart_words (shadow_destination v) (get_reg S64 RAX v) ->
  read_at S64 (bytes (after_pair v)) (shadow_destination v) = get_reg S64 RSI v /\
  read_at S64 (bytes (after_pair v)) (get_reg S64 RAX v) = get_reg S64 R9 v.
Proof.
  intro Apart. unfold after_pair. rewrite bytes_set_bytes, read_write_at_same.
  split; [|apply wrap_small, get_reg_range].
  rewrite read_write_at_apart by exact Apart. exact (proj1 (shadow_contents _ Apart)).
Qed.

Lemma primary_outcome rt h v :
  procedure_step rt h primary_store (after_shadow v) =
    if accessible S64 (get_reg S64 RAX v) v then Some (Continue None,after_pair v) else None.
Proof.
  assert (Typed : audit_decode primary_store = Some (Ordinary (IStore S64 R9 (mkAddress RAX 0))))
    by reflexivity.
  rewrite (audit_decode_sound _ _ _ _ _ Typed). cbn [audit_step step].
  unfold effective_address. cbn [address_base address_displacement].
  rewrite Z.add_0_r, wrap_small by apply get_reg_range.
  change (accessible S64 _ (after_shadow v)) with (accessible S64 (get_reg S64 RAX v) v).
  destruct (accessible S64 _ _); reflexivity.
Qed.

(** ## Two machine steps or a fault

    We start at an arbitrary visit to an indexed write.
    If the shadow write succeeds, the machine reaches the
    primary store at the following position and tick. A
    missing byte then prevents the second transition. *)

Definition write_pair rt hs code entry s n pc l v :=
  let shadow := shadow_destination v in
  let address := get_reg S64 RAX v in
  let u := after_shadow v in
  let t := after_pair v in
  paired_store code pc /\
  (accessible S64 shadow v = false -> procedure_step rt (hs n pc) l v = None) /\
  (accessible S64 shadow v = true ->
    procedure_step rt (hs n pc) l v = Some (Continue None,u) /\
    arrives rt hs entry code s (S n) (S pc) u /\
    read_at S64 (bytes u) shadow = get_reg S64 RSI v /\
    read_at S64 (bytes u) address = read_at S64 (bytes v) address /\
    (accessible S64 address v = false -> procedure_step rt (hs (S n) (S pc)) primary_store u = None) /\
    (accessible S64 address v = true ->
      procedure_step rt (hs (S n) (S pc)) primary_store u = Some (Continue None,t) /\
      arrives rt hs entry code s (S (S n)) (S (S pc)) t /\
      read_at S64 (bytes t) shadow = get_reg S64 RSI v /\
      read_at S64 (bytes t) address = get_reg S64 R9 v)).

Theorem write_pair_at a code entry w storage rt hs n pc v name suffix args op addr index :
  let l := Ins name suffix args in
  write_safe a code entry ->
  well_placed a w -> store_layout a w storage -> store_runtime a w storage rt ->
  arrives rt hs entry code (initial w) n pc v ->
  nth_error code pc = Some l -> audit_decode l = Some op ->
  touches op = IndexedWrite addr index ->
  shadow_write_attempt a w storage v /\
  write_pair rt hs code entry (initial w) n pc l v.
Proof.
  intros l Safety Layout Metadata Runtime Seen Line Decode Mode.
  destruct (proj2 (Safety _ _ _ _ Layout Metadata Runtime n pc v Seen) _ _ _ Line)
    as (op' & stack & Typed & _ & Attempt & _).
  change (audit_decode l = Some op') in Typed. rewrite Decode in Typed. injection Typed as <-.
  destruct (Attempt _ _ Mode) as (-> & _ & _ & Pair & Shadow).
  pose proof (apart_destinations _ _ _ _ Layout Shadow) as Apart.
  destruct (shadow_contents _ Apart) as [Lower Address].
  destruct (shadow_write_result rt (hs n pc) v) as [Fault Success].
  split; [exact Shadow|]. split; [exact Pair|].
  split; [rewrite (audit_decode_sound rt _ _ _ _ Decode); exact Fault|].
  intro Mapped.
  assert (Write : procedure_step rt (hs n pc) l v = Some (Continue None,after_shadow v)).
  { rewrite (audit_decode_sound rt _ _ _ _ Decode). exact (proj1 (Success Mapped)). }
  assert (Middle : arrives rt hs entry code (initial w) (S n) (S pc) (after_shadow v)).
  { exact (ArriveNext _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seen Line Write eq_refl). }
  split; [exact Write|]. split; [exact Middle|]. split; [exact Lower|]. split; [exact Address|].
  split; [intro Missing; now rewrite primary_outcome, Missing|].
  intro Data.
  assert (WriteData : procedure_step rt (hs (S n) (S pc)) primary_store (after_shadow v) =
            Some (Continue None,after_pair v)).
  { now rewrite primary_outcome, Data. }
  split; [exact WriteData|]. split; [|exact (pair_contents _ Apart)].
  exact (ArriveNext _ _ _ _ _ _ _ _ _ _ _ _ _ _ Middle Pair WriteData eq_refl).
Qed.

(** A later observation may start at the primary
    instruction itself. Since the preceding line is an
    instruction, the arrival must have passed through the
    shadow write. In particular that first write succeeded. *)

Theorem primary_after_shadow a code entry w storage rt hs n pc u name suffix args op addr index :
  let l := Ins name suffix args in
  write_safe a code entry ->
  well_placed a w -> store_layout a w storage -> store_runtime a w storage rt ->
  arrives rt hs entry code (initial w) n (S pc) u ->
  nth_error code pc = Some l -> audit_decode l = Some op ->
  touches op = IndexedWrite addr index ->
  exists k v,
    n = S k /\ arrives rt hs entry code (initial w) k pc v /\
    shadow_write_attempt a w storage v /\
    write_pair rt hs code entry (initial w) k pc l v /\
    accessible S64 (shadow_destination v) v = true /\ u = after_shadow v.
Proof.
  intros l Safety Layout Metadata Runtime Seen Line Decode Mode.
  destruct (arrives_predecessor _ _ _ _ _ _ _ _ _ _ _ Seen Line) as (k & v & -> & Before & Step).
  destruct (write_pair_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Safety Layout Metadata Runtime Before Line Decode Mode) as [Allowed Paired].
  exists k,v. split; [reflexivity|]. split; [exact Before|].
  split; [exact Allowed|]. split; [exact Paired|].
  destruct Paired as (_ & Fault & Success).
  destruct (accessible S64 (shadow_destination v) v) eqn:Mapped.
  - split; [reflexivity|]. specialize (Success eq_refl).
    rewrite (proj1 Success) in Step. now injection Step.
  - specialize (Fault eq_refl). congruence.
Qed.
