(** A pointer load can reuse an earlier [[check]] even when
    its byte offset is nonzero. We follow the address and the
    [[lower]] word from their homes to each attempted read.
    The offset moves the address and leaves the lower word in
    place, so the lookup uses the original object's [[aux]]. *)

From Stdlib Require Import String List ZArith Lia.
From Nanofil Require Import Term Syntax Memory.
From Backend Require Import Text Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Flow Amd64Procedure Amd64LoopGuard Amd64LoopAttempt
  Amd64LoopPointerLoad Amd64PointerReadAttemptState Amd64PointerReadAttemptEntry
  Amd64PointerReadAttempt Amd64Reused Amd64NativeReuseSetup Amd64NativeReuseFlight
  Amd64NativeReuse.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The instructions of the lookup

    Both emitters prepare the input before reading the header.
    They use the same code to find a shadow entry and to follow
    it to a [[box]] when necessary. *)

Lemma reuse_read_lines em b i p d delta :
  let ac := ALoadPointer d delta load_effects (AtValue p) in
  exists rest,
    reuse_lines em b i ac =
      pointer_reuse_setup em p delta ++ read_region (reuse_context em) b (decimal i) ++ rest.
Proof.
  intros ac. destruct em as [rc|cx].
  - exists (ins "mov" "q" [reg "rsi"; reg "rcx"] :: rflight_store rc d).
    unfold ac. cbn [reuse_lines reinst_lines rpinst_lines access_place].
    unfold pointer_reuse_setup, rflight_load. now rewrite <- !app_assoc.
  - exists (ins "mov" "q" [reg "rsi"; reg "rcx"] :: flight_store cx d).
    unfold ac. cbn [reuse_lines inst_lines access_place].
    unfold pointer_reuse_setup, flight_load. now rewrite <- !app_assoc.
Qed.

Definition lookup_first first em p delta :=
  first + List.length (pointer_reuse_setup em p delta).

(** Each read uses the metadata found by the previous steps.
    The header, array and box precede the internal labels.
    The address read also needs the entry check on those labels. *)
Definition reuse_read_attempt rt hs entry code s first em p delta part n v :=
  let steps := List.length (pointer_reuse_setup em p delta) in
  let lo := lookup_first first em p delta in
  let pos := lo + read_offset part in
  let l := read_instruction part in
  nth_error code pos = Some l /\
  exists k u a w,
    k + steps <= n /\
    arrives rt hs entry code s k first u /\
    arrives rt hs entry code s (k + steps) lo w /\
    reuse_word rt em p u = Some a /\
    get_reg S64 RAX w = raw_address a delta /\
    reuse_root (reuse_context em) p u = Some (get_reg S64 RCX w) /\
    bytes w = bytes u /\ mapped w = mapped u /\
    load_input v = load_input w /\
    read_path part w v /\ read_operand part v = read_target part w /\
    procedure_step rt (hs n pos) l v = pointer_word_step part v (read_target part w).

Theorem attempted_reuse_read rt hs entry code s first em b i p d delta part n v :
  let ac := ALoadPointer d delta load_effects (AtValue p) in
  let lo := lookup_first first em p delta in
  placed_at code first (reuse_lines em b i ac) ->
  read_entry code entry lo part ->
  arrives rt hs entry code s n (lo + read_offset part) v ->
  reuse_read_attempt rt hs entry code s first em p delta part n v.
Proof.
  intros ac lo Here Safe Seen.
  destruct (reuse_read_lines em b i p d delta) as (rest & Lines).
  unfold ac in Here. rewrite Lines in Here.
  destruct (placed_split _ _ _ _ Here) as (Setup & Body).
  destruct (placed_split _ _ _ _ Body) as (Region & _).
  destruct (part_arrival _ _ _ _ _ _ _ _ _ _ _ _ Region Safe Seen)
    as (j & w & Earlier & Start & Input & Path & Target).
  destruct (arrival_reuse_pointer _ _ _ _ _ _ _ _ _ _ _ Setup Start)
    as (k & u & a & Time & Before & Word & Address & Root & Bytes & Map).
  subst j. split; [apply Region; destruct part; reflexivity|].
  exists k,u,a,w. split; [exact Earlier|]. split; [exact Before|]. split; [exact Start|].
  split; [exact Word|]. split; [exact Address|]. split; [exact Root|].
  split; [exact Bytes|]. split; [exact Map|]. split; [exact Input|].
  split; [exact Path|]. split; [exact Target|]. now rewrite read_instruction_step, Target.
Qed.
