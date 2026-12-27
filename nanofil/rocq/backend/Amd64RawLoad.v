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

(** The load type determines the number of bytes read from the
    object. A narrow load may deliver either a 32-bit or a 64-bit
    result, independently of the size of the memory operand. *)
Definition integer_load (t : load_type) (k : class) : option size :=
  match t, k with
  | LdL, L => Some S64
  | LdNarrow (Sw | Uw), (W | L) => Some S32
  | LdNarrow (Sh | Uh), (W | L) => Some S16
  | LdNarrow (Sb | Ub), (W | L) => Some S8
  | _, _ => None
  end.

(** The IR extends the bytes according to their signedness and
    keeps the bits that fit the destination class. *)
Definition loaded_integer (t : load_type) (k : class) (x : Z) :=
  match t with
  | LdNarrow n => wrap (if class_eqb k W then S32 else S64) (Ops.extension n x)
  | _ => x
  end.

(** The processor clears the top 32 bits whenever it writes `%eax`.
    Thus even an unsigned load at 64-bit class can use `%eax`. *)
Definition load_target (t : load_type) (k : class) :=
  match t, k with
  | LdL, L | LdNarrow (Sb | Sh | Sw), L => S64
  | _, _ => S32
  end.

(** A signed load needs a sign extension only if it reads fewer
    bytes than the destination register holds. *)
Definition load_source (t : load_type) (k : class) (z : size) (x : Z) :=
  match t, k with
  | LdNarrow (Sb | Sh), _ | LdNarrow Sw, L => signed_at z x
  | _, _ => x
  end.

(** The low bits left by the processor agree with the IR result.
    For a signed 32-bit load into a 32-bit temporary, the processor
    copies the bits directly and the IR discards the extra sign bits. *)
Lemma load_result t k z x :
  integer_load t k = Some z -> 0 <= x < size_modulus z ->
  wrap (load_target t k) (load_source t k z x) = loaded_integer t k x.
Proof.
  intros Width Range.
  destruct t as [| | | |[]], k; cbn [integer_load] in Width;
    try discriminate; injection Width as <-; try reflexivity.
  { apply wrap_small, Range. }
  { change (wrap S32 x = wrap S32 (signed_at S32 x)).
    now rewrite wrap_signed_at. }
  all: cbv [loaded_integer load_source load_target Ops.extension class_eqb];
       unfold wrap, size_modulus, size_bits;
       cbv [size_modulus size_bits] in Range;
       repeat rewrite (Z.mod_small x) by lia; reflexivity.
Qed.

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
    and then replaces that register with the extended value. *)
Lemma load_rax cx d t k z s hs :
  integer_load t k = Some z ->
  accessible z (get_reg S64 RAX s) s = true ->
  let v := read_at z (bytes s) (get_reg S64 RAX s) in
  run_check hs (raw_load cx t k d) s =
    run_check (fun i => hs (S i)) (slot_store cx "rax" (KTmp d))
      (set_reg (load_target t k) RAX (load_source t k z v) s).
Proof.
  intros Width Access v.
  set (a := effective_address (mkAddress RAX 0) s).
  assert (Addr : a = get_reg S64 RAX s).
  { unfold a, effective_address. cbn [address_base address_displacement].
    rewrite Z.add_0_r. apply wrap_small, get_reg_range. }
  assert (Move : exists l,
    raw_load cx t k d = l :: slot_store cx "rax" (KTmp d) /\
    check_step (hs O) l s =
      match (if accessible z a s then
               Next (set_reg (load_target t k) RAX
                 (load_source t k z (read_at z (bytes s) a)) s)
             else Fault MemoryFault) with
      | Next u => Some (None, u)
      | Fault _ => None
      end).
  { destruct t as [| | | |[]], k; cbn [integer_load] in Width;
      try discriminate; injection Width as <-; eexists; split; reflexivity. }
  destruct Move as [l [Code First]].
  rewrite Code. cbn [run_check]. rewrite First, Addr, Access. reflexivity.
Qed.

(** The new environment binds the destination to the integer read
    from the object. Any live temporary in a different slot keeps
    its value. Only `%rax` and the destination slot can change. *)
Theorem raw_load_correct cx live e d off t k z s hs :
  integer_load t k = Some z ->
  slots_laid_out cx -> frame_encodable cx -> slot cx (KTmp d) = Some off ->
  frame_placed cx s -> represents cx live e s ->
  accessible z (get_reg S64 RAX s) s = true ->
  let v := loaded_integer t k (read_at z (bytes s) (get_reg S64 RAX s)) in
  exists u,
    run_check hs (raw_load cx t k d) s = Some (None, u) /\
    represents cx (live_after cx live d) (put d (Values.WInt v) e) u /\
    bytes u = write_at S64 (bytes s) (slot_address off s) v /\
    mapped u = mapped s /\ regs u RAX = v /\
    (forall r, r <> RAX -> regs u r = regs s r).
Proof.
  intros Width Layout Enc Slot Frame Rep Access v.
  set (x := read_at z (bytes s) (get_reg S64 RAX s)).
  set (u := set_reg (load_target t k) RAX (load_source t k z x) s).
  assert (Result : wrap (load_target t k) (load_source t k z x) = v).
  { apply load_result; [exact Width | apply read_at_range]. }
  assert (Wide : load_target t k = S32 \/ load_target t k = S64).
  { destruct t as [| | | |[]], k; cbn [load_target]; auto. }
  assert (Rax : regs u RAX = v).
  { unfold u. rewrite <- Result.
    destruct Wide as [-> | ->]; [apply regs_set_reg_32 | apply regs_set_reg_64]. }
  assert (Full : get_reg S64 RAX u = v).
  { unfold get_reg. rewrite Rax, <- Result. apply wrap_wider.
    destruct Wide as [-> | ->]; cbv [size_bits]; lia. }
  assert (Placed : frame_placed cx u).
  { eapply frame_placed_preserved; [exact Frame|reflexivity|reflexivity]. }
  exists (set_bytes (write_at S64 (bytes u) (slot_address off u) v) u).
  split.
  - rewrite (load_rax cx d t k z s hs Width Access). fold x u.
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

(** An IR load that passes its check returns the same integer
    that the processor leaves in the register. *)
Lemma integer_load_ok t k z m a c :
  integer_load t k = Some z ->
  access_res m a c (Z.of_nat (size_bytes z)) Read 1 = Some ok ->
  Ops.int_load_res t k m a c =
    Some (RVal (WInt (loaded_integer t k (load_bytes m a (Z.of_nat (size_bytes z)))))).
Proof.
  intros Width Success.
  destruct t as [| | | |[]], k; cbn [integer_load] in Width;
    try discriminate; injection Width as <-;
    cbn in Success |- *;
    unfold Ops.int_load_res; cbn [narrow_type fst]; rewrite Success; reflexivity.
Qed.
