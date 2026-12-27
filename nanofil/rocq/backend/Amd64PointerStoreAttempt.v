(** The [[check]] before a pointer store inspects its destination.
    The code can call two runtime helpers before writing either
    word. It then reloads the destination from its home and
    [[root]] and the shadow array from a separate frame slot.

    We locate both attempted writes, even when either faults.
    If the helpers preserve the destination, the primary write
    uses the checked address. The shadow write uses the same
    offset from the saved array. The runtime must still supply
    an array of the right size for this object. *)

From Stdlib Require Import String List ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory.
From Nanofil Require Validate.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Flow Amd64Frame Amd64Flight Amd64Procedure
  Amd64LoopGuard Amd64LoopAttempt Amd64LoopPointerEntry Amd64LoopPointerPath
  Amd64LoopPointerTransfer Amd64LoopPointerInvariant Amd64LoopPointerReload
  Amd64NativePolicy Amd64NativeHeader Amd64NativeCompilation Amd64StackAtomic
  Amd64LoopOperand Amd64NativeTransfer Amd64NativeOperand
  Amd64NativeReuseSetup Amd64NativeReuseFlight Amd64PointerStoreAttemptEntry
  Amd64PointerStoreAttemptReload Amd64PointerStoreAttemptWrite.
From Backend Require Fuse.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The destination between the check and the reload

    A temporary can occupy a register or a spill. The stack
    emitter uses the same layout with an empty register map.
    A constant uses no slot and has a zero lower word. *)

Definition store_context em :=
  match em with ReuseAllocated rc => rc | ReuseStack cx => stack_context cx end.

Lemma store_homes rt em p a base u :
  slots_laid_out (reuse_context em) ->
  rooted (store_context em) p a base u ->
  reuse_word rt em (Tmp p) u = Some a /\
  reuse_root (reuse_context em) (Tmp p) u = Some base.
Proof.
  intros Layout (Frame & Word & root & Slot & Value).
  assert (Cx : rc_cx (store_context em) = reuse_context em) by (destruct em; reflexivity).
  rewrite Cx in Frame, Slot. split.
  - pose proof (reuse_allocated_word rt (store_context em) p u a) as Home.
    rewrite Cx in Home. specialize (Home Layout Frame Word).
    destruct em as [rc|cx]; [exact Home|].
    cbn [reuse_word reuse_reg store_context stack_context rc_reg] in Home.
    now rewrite nm_find_empty in Home.
  - rewrite (reuse_root_slot _ _ _ _ Layout Frame Slot). now rewrite Value.
Qed.

Definition destination_kept rt active em p w :=
  let cx := reuse_context em in
  let rc := store_context em in
  let a := get_reg S64 RAX w in
  let base := get_reg S64 RCX w in
  match p with
  | Tmp name =>
      slots_laid_out cx /\ frame_encodable cx /\ away_from_flight cx name KAux /\
      rooted rc name a base w /\ keeps_destination rt active rc name a base
  | Const n => a = wrap S64 n /\ base = 0%Z
  | Global _ => True
  end.

Lemma checked_destination rt active em b index p v w u t :
  (forall P, Forall (carries rt active P) (prepare_store em b index p v) -> P w -> P u) ->
  destination_kept rt active em p w ->
  reloaded_words rt em p u t ->
  get_reg S64 RAX t = get_reg S64 RAX w /\ get_reg S64 RCX t = get_reg S64 RCX w.
Proof.
  intros Carry Kept (Word & Root & _).
  destruct p as [name|n|g].
  - destruct Kept as (Layout & Fits & Apart & Ready & Helpers).
    pose proof (prepare_preserves rt active (store_context em) b index v name
      (get_reg S64 RAX w) (get_reg S64 RCX w)) as Before.
    assert (Cx : rc_cx (store_context em) = reuse_context em) by (destruct em; reflexivity).
    cbn zeta in Before. rewrite Cx in Before.
    pose proof (Carry _ (Before Layout Fits Apart Helpers) Ready) as Loaded.
    destruct (store_homes rt _ _ _ _ _ Layout Loaded) as [A B]. split; congruence.
  - destruct Kept as [A B]. cbn [reuse_word reuse_root] in Word, Root. split; congruence.
  - discriminate Root.
Qed.

(** The reload begins with a move into the accumulator.
    A jump cannot originate there, even when the emitter
    had to leave a placeholder for a missing slot. *)
Lemma reload_head em p :
  exists l rest, write_reload em p = l :: rest /\ no_jump l.
Proof.
  unfold write_reload, pointer_reuse_setup.
  destruct em, p; cbn [reuse_load rload load class_half load_const_reg].
  all: unfold with_slot; repeat match goal with
    | |- context [match nm_find ?x ?m with _ => _ end] => destruct (nm_find x m)
    | |- context [match slot ?cx ?k with _ => _ end] => destruct (slot cx k)
    | |- context [if ?c then _ else _] => destruct c
    end.
  all: eexists _, _; split; [reflexivity|intros rt flags initial action final Step; first [reflexivity|discriminate]].
Qed.

(** ## The destination at a write

    The processor writes shadow storage first. We compute its
    address from the array saved in the frame and the offset
    of the checked pointer. For the primary write we recover
    full bounds if the header still describes the same object. *)

Definition checked_write (side : option bound) primary rt h w t :=
  let a := get_reg S64 RAX w in
  let base := get_reg S64 RCX w in
  get_reg S64 RAX t = a /\ get_reg S64 RCX t = base /\
  store_operand primary t =
    (if primary then a else wrap S64 (get_reg S64 RDX t + (a - base))) /\
  (primary = true -> side = None ->
    (16 <= base)%Z -> header_preserved w t ->
    full_transfer rt h (transfer_line WriteAddress) t t S64 (mkAddress RAX 0) Write 8).

Lemma write_after_reload side primary rt h w t em p u :
  native_policy w side 8 Write 8 ->
  reloaded_words rt em p u t ->
  get_reg S64 RAX t = get_reg S64 RAX w ->
  get_reg S64 RCX t = get_reg S64 RCX w ->
  checked_write side primary rt h w t.
Proof.
  intros Tests (_ & _ & _ & Delta) Address Lower. unfold checked_write. cbv zeta.
  split; [exact Address|]. split; [exact Lower|]. split.
  - destruct primary; [exact Address|]. unfold store_operand, shadow_word.
    now rewrite Delta, wrap_add_r, Address, Lower.
  - intros -> -> Limit Keep. apply full_transfer_decoded.
    + reflexivity.
    + discriminate.
    + unfold effective_address. cbn [address_base address_displacement].
      rewrite Z.add_0_r. apply wrap_small, get_reg_range.
    + reflexivity.
    + reflexivity.
    + exact (reload_policy _ _ _ _ _ _ Limit Keep Address Lower Tests).
Qed.

Definition examined_store rt hs entry code s first side em b index p v primary n t :=
  let start := reload_position first em b index p v in
  let pos := first + store_position em b index p v primary in
  let l := transfer_line (write_kind primary) in
  nth_error code pos = Some l /\
  procedure_step rt (hs n pos) l t = pointer_store_step primary t /\
  exists j u,
    n = j + List.length (write_reload em p) + List.length (before_store em v primary) /\
    arrives rt hs entry code s j start u /\ reloaded_words rt em p u t /\
    (single_entry code entry first (S start) = true ->
     exists k w, k <= j /\ arrives rt hs entry code s k first w /\
       native_policy w side 8 Write 8 /\
       (destination_kept rt (during_visit rt hs entry code s k j) em p w ->
        checked_write side primary rt (hs n pos) w t)).

Lemma inspect_store rt hs entry code s first side em b index p v primary n t :
  placed_at code first (store_lines em b index p v) ->
  tested_entry rt hs entry code s first side Validate.XPtr Write ->
  arrives rt hs entry code s n (first + store_position em b index p v primary) t ->
  examined_store rt hs entry code s first side em b index p v primary n t.
Proof.
  intros Body Entry Seen.
  destruct (store_arrival _ _ _ _ _ _ _ _ _ _ _ _ _ _ Body Seen)
    as (Line & Step & j & u & Count & At & Loaded).
  split; [exact Line|]. split; [exact Step|]. exists j,u.
  split; [exact Count|]. split; [exact At|]. split; [exact Loaded|].
  intro Single. destruct (reload_head em p) as (l & rest & Reload & Straight).
  assert (Prefix : placed_at code first (prepare_store em b index p v ++ [l])).
  { unfold store_lines in Body. rewrite Reload in Body.
    rewrite app_assoc in Body.
    pose proof (proj1 (placed_split _ _ _ _ Body)) as Short.
    replace (l :: rest) with ([l] ++ rest) in Short by reflexivity.
    rewrite app_assoc in Short. exact (proj1 (placed_split _ _ _ _ Short)). }
  destruct (visit_prefix _ _ _ _ _ _ _ _ _ _ _ Prefix Straight Single At)
    as (k & w & Earlier & Start & Carry); [unfold reload_position; lia|].
  exists k,w. split; [exact Earlier|]. split; [exact Start|].
  pose proof (Entry _ _ Start) as Tests. split; [exact Tests|].
  intro Kept.
  destruct (checked_destination _ _ _ b index _ v _ _ _ Carry Kept Loaded) as [A B].
  eapply write_after_reload; [exact Tests|exact Loaded|exact A|exact B].
Qed.

(** ## Ordinary pointer stores in both emitters

    The fused instruction identifies the destination. The
    validator fixes the width, alignment and write permission.
    We use those facts at the start of the helper sequence. *)

Definition tested_pointer_stores rt hs entry code s first side em b index ac :=
  forall p v off,
    ac = AStorePointer off v (AtValue p) Validate.store_effects ->
    forall primary n t,
      arrives rt hs entry code s n (first + store_position em b index p v primary) t ->
      examined_store rt hs entry code s first side em b index p v primary n t.

Lemma pointer_store_kind raw q v p src off x need :
  Fuse.proven_access Fuse.Heap raw q (AtValue v) =
    Some (AStorePointer off src (AtValue p) Validate.store_effects) ->
  Validate.raw_access raw = Some (q,x,0%Z,need) ->
  x = Validate.XPtr /\ need = Write.
Proof.
  unfold Fuse.proven_access.
  repeat match goal with
  | |- (match ?t with _ => _ end) = _ -> _ => destruct t; try discriminate
  end; intros Found Raw; try discriminate; injection Raw as _ <- _ <-; auto.
Qed.

Theorem pointer_store_attempts rt hs entry code s first side x need rc b index ac raw q v :
  Fuse.proven_access Fuse.Heap raw q (AtValue v) = Some ac ->
  Validate.raw_access raw = Some (q,x,0%Z,need) ->
  placed_at code first (rraw_access rc b index ac) ->
  tested_entry rt hs entry code s first side x need ->
  tested_pointer_stores rt hs entry code s first side (ReuseAllocated rc) b index ac.
Proof.
  intros Selected Raw Body Entry p src off -> primary n t Seen.
  destruct (pointer_store_kind _ _ _ _ _ _ _ _ Selected Raw) as [-> ->].
  eapply inspect_store; [|exact Entry|exact Seen].
  rewrite <- (store_emission _ _ _ _ _ off). exact Body.
Qed.

Theorem stack_pointer_store_attempts rt hs entry code s first side x need cx b index ac raw q v :
  Fuse.proven_access Fuse.Heap raw q (AtValue v) = Some ac ->
  Validate.raw_access raw = Some (q,x,0%Z,need) ->
  placed_at code first (EmitInst.raw_access cx b index ac) ->
  tested_entry rt hs entry code s first side x need ->
  tested_pointer_stores rt hs entry code s first side (ReuseStack cx) b index ac.
Proof.
  intros Selected Raw Body Entry p src off -> primary n t Seen.
  destruct (pointer_store_kind _ _ _ _ _ _ _ _ Selected Raw) as [-> ->].
  eapply inspect_store; [|exact Entry|exact Seen].
  rewrite <- (store_emission _ _ _ _ _ off). exact Body.
Qed.
