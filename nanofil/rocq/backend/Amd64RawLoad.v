(** After a [[check]] succeeds, a [[raw-access|raw load]] reads the
    object at the address in `%rax`. The next instruction saves the
    result in the destination temporary's slot. We follow both moves
    to show how the load changes the frame and which bytes it leaves
    alone. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Nanofil Require Import Term Syntax Maps Values Memory.
From Nanofil Require Ops.
From Backend Require Import Asm Plan Layout EmitOps EmitInst Amd64Word
  Amd64Memory Amd64Machine Amd64Step Amd64Asm Amd64Frame Amd64Checks.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** A plain move reads a full register or its low word. Writing
    the word clears the high bits, so signed and unsigned word
    loads agree at word class. *)
Definition integer_load (t : load_type) (k : class) : option size :=
  match t, k with
  | LdL, L => Some S64
  | LdNarrow (Sw | Uw), W | LdNarrow Uw, L => Some S32
  | _, _ => None
  end.

(** Once the load has put a value in `%rax`, the emitter saves
    all eight bytes, including any leading zeroes, to the slot. *)
Lemma save_rax cx d off s hs :
  slots_laid_out cx -> frame_encodable cx -> slot cx (KTmp d) = Some off ->
  frame_placed cx s ->
  run_check hs (slot_store cx "rax" (KTmp d)) s =
    Some (None, set_bytes
      (write_at S64 (bytes s) (slot_address off s) (get_reg S64 RAX s)) s).
Proof.
  intros Layout Enc Slot Frame.
  unfold slot_store, with_slot. rewrite Slot.
  assert (I : decode_line (ins "mov" "q" [reg "rax"; mem (-off) "rbp"]) =
              Some (IStore S64 RAX (slot_operand off))).
  { change (decode_move S64 (reg "rax") (mem (-off) "rbp") =
            Some (IStore S64 RAX (slot_operand off))).
    unfold decode_move. rewrite (slot_operand_decodes cx _ _ Layout Enc Slot).
    reflexivity. }
  cbn [run_check check_step ins]. rewrite I.
  cbn [step].
  rewrite (slot_effective_address cx _ _ _ Layout Frame Slot),
          (slot_accessible cx _ _ S64 s Layout Frame Slot).
  reflexivity.
Qed.

(** The first move uses the old value of `%rax` as its address
    and then replaces that register with the bytes it has read. *)
Lemma load_rax cx d t k z s hs :
  integer_load t k = Some z ->
  accessible z (get_reg S64 RAX s) s = true ->
  let v := read_at z (bytes s) (get_reg S64 RAX s) in
  run_check hs (raw_load cx t k d) s =
    run_check (fun i => hs (S i)) (slot_store cx "rax" (KTmp d))
      (set_reg z RAX v s).
Proof.
  intros Width Access v.
  assert (Read : step (hs O) (ILoad z (mkAddress RAX 0) RAX) s =
                 Next (set_reg z RAX v s)).
  { cbn [step]. unfold effective_address. cbn [address_base address_displacement].
    rewrite Z.add_0_r, wrap_small by apply get_reg_range.
    rewrite Access. reflexivity. }
  assert (Move : exists l,
    raw_load cx t k d = l :: slot_store cx "rax" (KTmp d) /\
    check_step (hs O) l s =
      match step (hs O) (ILoad z (mkAddress RAX 0) RAX) s with
      | Next u => Some (None, u)
      | Fault _ => None
      end).
  { destruct t as [| | | |[]], k; cbn [integer_load] in Width;
      try discriminate; injection Width as <-; eexists; split; reflexivity. }
  destruct Move as [l [Code First]].
  rewrite Code. cbn [run_check]. rewrite First, Read. reflexivity.
Qed.

(** The new environment binds the destination to the integer read
    from the object. Any live temporary in a different slot keeps
    its value. Only `%rax` and the destination slot can change. *)
Theorem raw_load_correct cx live e d off t k z s hs :
  integer_load t k = Some z ->
  slots_laid_out cx -> frame_encodable cx -> slot cx (KTmp d) = Some off ->
  frame_placed cx s -> represents cx live e s ->
  accessible z (get_reg S64 RAX s) s = true ->
  let v := read_at z (bytes s) (get_reg S64 RAX s) in
  exists u,
    run_check hs (raw_load cx t k d) s = Some (None, u) /\
    represents cx (live_after cx live d) (put d (Values.WInt v) e) u /\
    bytes u = write_at S64 (bytes s) (slot_address off s) v /\
    mapped u = mapped s /\ regs u RAX = v /\
    (forall r, r <> RAX -> regs u r = regs s r).
Proof.
  intros Width Layout Enc Slot Frame Rep Access v.
  set (u := set_reg z RAX v s).
  assert (Range : 0 <= v < size_modulus z) by apply read_at_range.
  assert (Wide : z = S32 \/ z = S64).
  { destruct t as [| | | |[]], k; cbn [integer_load] in Width;
      try discriminate; injection Width as <-; auto. }
  assert (Rax : regs u RAX = v).
  { unfold u. destruct Wide as [-> | ->];
      rewrite ?regs_set_reg_32, ?regs_set_reg_64; apply wrap_small, Range. }
  assert (Full : get_reg S64 RAX u = v).
  { unfold get_reg. rewrite Rax. apply wrap_small.
    destruct Wide as [-> | ->]; cbv [size_modulus size_bits] in Range |- *; lia. }
  assert (Placed : frame_placed cx u).
  { eapply frame_placed_preserved; [exact Frame|reflexivity|reflexivity]. }
  exists (set_bytes (write_at S64 (bytes u) (slot_address off u) v) u).
  split.
  - rewrite (load_rax cx d t k z s hs Width Access). fold v u.
    rewrite (save_rax cx d off u _ Layout Enc Slot Placed), Full. reflexivity.
  - split.
    + apply represents_store; [exact Layout|exact Slot|].
      eapply represents_same_frame with (s := s); try assumption; intros; reflexivity.
    + split; [reflexivity|]. split; [reflexivity|]. split; [exact Rax|].
      intros r H. apply regs_set_reg_other, H.
Qed.

(** ## Reading the same integer in the IR

    The IR checks the access before it reads any bytes. On success
    the IR also extends narrow results, so we must show that the
    extension agrees with the processor's move. *)

(** If the access traps, the IR returns the same reason without
    consulting the contents of the object. *)
Lemma integer_load_trap t k z m a c why :
  integer_load t k = Some z ->
  access_res m a c (Z.of_nat (size_bytes z)) Read 1 = Some (RTrap why) ->
  Ops.int_load_res t k m a c = Some (RTrap why).
Proof.
  intros Width Trap.
  destruct t as [| | | |[]], k; cbn [integer_load] in Width;
    try discriminate; injection Width as <-;
    cbn in Trap;
    unfold Ops.int_load_res; cbn [narrow_type fst]; rewrite Trap; reflexivity.
Qed.

(** A signed word load at word class discards the extra sign bits.
    An unsigned word fits either width without changing its value. *)
Lemma integer_load_ok t k z m a c :
  integer_load t k = Some z ->
  access_res m a c (Z.of_nat (size_bytes z)) Read 1 = Some ok ->
  0 <= load_bytes m a (Z.of_nat (size_bytes z)) < size_modulus z ->
  Ops.int_load_res t k m a c =
    Some (RVal (WInt (load_bytes m a (Z.of_nat (size_bytes z))))).
Proof.
  intros Width Success Range.
  destruct t as [| | | |[]], k; cbn [integer_load] in Width;
    try discriminate; injection Width as <-;
    cbn in Success, Range |- *;
    unfold Ops.int_load_res; cbn [narrow_type fst]; rewrite Success.
  - reflexivity.
  - change (Some (RVal (WInt (wrap S32 (signed_at S32 (load_bytes m a 4))))) =
            Some (RVal (WInt (load_bytes m a 4)))).
    rewrite wrap_signed_at, wrap_small by exact Range. reflexivity.
  - change (Some (RVal (WInt (wrap S32 (wrap S32 (load_bytes m a 4))))) =
            Some (RVal (WInt (load_bytes m a 4)))).
    rewrite wrap_wrap, wrap_small by exact Range. reflexivity.
  - change (Some (RVal (WInt (wrap S64 (wrap S32 (load_bytes m a 4))))) =
            Some (RVal (WInt (load_bytes m a 4)))).
    rewrite wrap_wider by (cbv [size_bits]; lia).
    rewrite wrap_small by exact Range. reflexivity.
Qed.
