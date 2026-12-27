(** A pointer store can call the runtime before it writes either
    half of the new pointer. The call can clobber the registers
    holding the destination and the value. The backend reloads both
    from their frame slots and recovers the [[aux]] pointer it saved
    before the barrier.

    We start after the last possible call. The frame tells us what
    the store will write and where it will write it. The incoming
    scratch registers can hold any values. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Nanofil Require Import Term Syntax.
From Backend Require Import Asm Plan Layout EmitInst Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Frame Amd64Checks Amd64Flight.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The value to store

    The [[lower]] bound of a temporary lives in a [[root]] slot.
    A constant pointer has a zero lower bound, even if its address
    is nonzero. The emitter has no instruction for loading the lower
    bound of a global here. *)

Definition stored_pointer (cx : ctx) (s : machine) (v : value) (addr lower : Z) :=
  match v with
  | Tmp p => pointer_slot cx s p addr lower
  | Const n => addr = wrap S64 n /\ lower = 0
  | Global _ => False
  end.

(** Both parts of a pointer fit their destination registers. *)
Lemma stored_pointer_range cx s v addr lower :
  stored_pointer cx s v addr lower ->
  0 <= addr < size_modulus S64 /\ 0 <= lower < size_modulus S64.
Proof.
  destruct v; cbn [stored_pointer].
  - intros [off [root [_ [_ [<- <-]]]]]. split; apply read_at_range.
  - intros [-> ->]. split; [apply wrap_range|]. change (0 <= 0 < 18446744073709551616). lia.
  - contradiction.
Qed.

(** An atomic store passes the lower bound in a different register
    from the write barrier. Both moves read the same root. *)
Lemma stored_lower_load_to cx s v addr lower hs r g :
  sized_register S64 (reg r) = Some g ->
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  stored_pointer cx s v addr lower ->
  run_check hs (lower_load cx v r) s = Some (None, set_reg S64 g lower s).
Proof.
  intros R L E F. destruct v; cbn [stored_pointer].
  - intros [off [root [_ [Q [_ <-]]]]].
    unfold lower_load, slot_load, with_slot. rewrite Q. cbn [run_check].
    rewrite (load_pointer_word _ _ _ _ r g _ L E F Q R). reflexivity.
  - intros [_ ->].
    assert (D : decode_line (ins "mov" "q" [imm 0; reg r]) = Some (IMov S64 (SImm 0) g)).
    { change (decode_move S64 (imm 0) (reg r) = Some (IMov S64 (SImm 0) g)).
      unfold decode_move. rewrite R. reflexivity. }
    cbn [lower_load run_check check_step ins]. rewrite D. reflexivity.
  - contradiction.
Qed.

(** The barrier and the final reload use the same move to put the
    lower bound in `%rsi`. Neither needs the old value of that register. *)
Lemma stored_lower_load cx s v addr lower hs :
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  stored_pointer cx s v addr lower ->
  run_check hs (lower_load cx v "rsi") s = Some (None, set_reg S64 RSI lower s).
Proof. apply (stored_lower_load_to _ _ _ _ _ _ "rsi" RSI eq_refl). Qed.

(** The emitter prints an immediate as a signed number. Reading the
    immediate back recovers the low 64 bits of the original constant. *)
Lemma constant_address cx n s hs r g :
  sized_register S64 (reg (reg64 r)) = Some g ->
  run_check hs (load cx (Const n) L r) s =
    Some (None, set_reg S64 g (wrap S64 n) s).
Proof.
  intro R.
  assert (I : (if n mod two64 >=? two63 then n mod two64 - two64 else n mod two64)
               = signed_at S64 n).
  { unfold signed_at, sign_bit. rewrite Z.geb_leb. reflexivity. }
  assert (F : wide_immediate_fits (signed_at S64 n) = true).
  { unfold wide_immediate_fits. rewrite andb_true_iff, Z.leb_le, Z.ltb_lt.
    pose proof (signed_at_range S64 n) as H.
    change (-9223372036854775808 <= signed_at S64 n < 9223372036854775808) in H.
    change (-9223372036854775808 <= signed_at S64 n < 18446744073709551616). lia. }
  cbn [load class_half]. rewrite I.
  assert (D : decode_line (ins "movabs" "q" [imm (signed_at S64 n); reg (reg64 r)]) =
               Some (IMov S64 (SImm (signed_at S64 n)) g)).
  { change (decode_wide_move S64 (imm (signed_at S64 n)) (reg (reg64 r)) =
            Some (IMov S64 (SImm (signed_at S64 n)) g)).
    unfold decode_wide_move, imm. rewrite R, F. reflexivity. }
  cbn [run_check check_step ins]. rewrite D.
  cbn [step source_value]. now rewrite wrap_signed_at.
Qed.

(** The address of a temporary comes from its ordinary frame slot.
    Its root is needed only for the lower bound. *)
Lemma stored_address_load_to cx s v addr lower hs r g :
  sized_register S64 (reg (reg64 r)) = Some g ->
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  stored_pointer cx s v addr lower ->
  run_check hs (load cx v L r) s = Some (None, set_reg S64 g addr s).
Proof.
  intros R Layout E F. destruct v; cbn [stored_pointer].
  - intros [off [root [P [_ [<- _]]]]].
    unfold load, with_slot. rewrite P. cbn [class_half class_suffix reg_name run_check].
    rewrite (load_pointer_word _ _ _ _ (reg64 r) g _ Layout E F P R).
    reflexivity.
  - intros [-> _]. apply constant_address, R.
  - contradiction.
Qed.

(** The non-atomic store reloads the address into `%r9`. *)
Lemma stored_address_load cx s v addr lower hs :
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  stored_pointer cx s v addr lower ->
  run_check hs (load cx v L "r9") s = Some (None, set_reg S64 R9 addr s).
Proof. apply (stored_address_load_to _ _ _ _ _ _ "r9" R9 eq_refl). Qed.

(** Changes to scratch registers leave both parts of the stored
    pointer available at their original offsets. *)
Lemma stored_pointer_preserved cx s t v addr lower :
  regs t RBP = regs s RBP -> bytes t = bytes s ->
  stored_pointer cx s v addr lower -> stored_pointer cx t v addr lower.
Proof.
  intros BP B. destruct v; try exact (fun H => H).
  unfold stored_pointer, pointer_slot, slot_address. now rewrite BP, B.
Qed.

(** ## Restoring the destination

    The destination address and its lower bound determine a byte offset.
    The code uses that same offset in the auxiliary storage, so it
    reloads the start of that storage as well. *)

(** The code saves this pointer in its own frame slot before running
    the write barrier. *)
Definition saved_aux (cx : ctx) (s : machine) (aux : Z) :=
  exists off, slot cx KAux = Some off /\ read_at S64 (bytes s) (slot_address off s) = aux.

(** The auxiliary pointer is a full machine word. Loading it into
    `%rdx` leaves the destination pair untouched. *)
Lemma saved_aux_load cx s aux hs :
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  saved_aux cx s aux ->
  run_check hs (slot_load cx KAux "rdx") s = Some (None, set_reg S64 RDX aux s).
Proof.
  intros L E F [off [P <-]].
  unfold slot_load, with_slot. rewrite P. cbn [run_check].
  rewrite (load_pointer_word _ _ _ _ "rdx" RDX _ L E F P eq_refl). reflexivity.
Qed.

(** The subtraction wraps as a 64-bit machine operation. A caller
    with a checked destination can use the lower bound to show
    that the difference is nonnegative. *)
Local Lemma reload_offset s a base hs :
  get_reg S64 RAX s = a -> get_reg S64 RCX s = base ->
  exists t, run_check hs [ins "mov" "q" [reg "rax"; reg "r8"];
                          ins "sub" "q" [reg "rcx"; reg "r8"]] s = Some (None, t) /\
    get_reg S64 R8 t = wrap S64 (a - base) /\ only_register R8 s t.
Proof.
  intros A B.
  set (u := set_reg S64 R8 (get_reg S64 RAX s) s).
  set (x := get_reg S64 R8 u). set (y := get_reg S64 RCX u).
  exists (set_flags (hs 1%nat) (binary_flags BSub S64 x y)
            (set_reg S64 R8 (wrap S64 (x - y)) u)).
  split; [reflexivity|]. split.
  - rewrite get_reg_set_flags, get_set_reg_same by reflexivity.
    unfold x, y, u.
    rewrite get_set_reg_same by reflexivity.
    rewrite get_set_reg_other by discriminate.
    now rewrite wrap_wrap, wrap_sub_l, A, B.
  - split; [|split; reflexivity]. intros r R.
    unfold u. rewrite regs_set_flags, !regs_set_reg_other by assumption. reflexivity.
Qed.

(** Once the destination is ready, two moves put the value's lower
    bound in `%rsi` and its address in `%r9`. *)
Local Lemma reload_value cx s v addr lower hs :
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  stored_pointer cx s v addr lower ->
  run_check hs (lower_load cx v "rsi" ++ load cx v L "r9") s =
    Some (None, set_reg S64 R9 addr (set_reg S64 RSI lower s)).
Proof.
  intros Layout E F P.
  set (u := set_reg S64 RSI lower s).
  pose proof (frame_placed_preserved cx s u F eq_refl eq_refl) as U.
  pose proof (stored_pointer_preserved cx s u v addr lower eq_refl eq_refl P) as V.
  rewrite run_check_app, (stored_lower_load _ _ _ _ _ _ Layout E F P).
  apply (stored_address_load _ _ _ _ _ _ Layout E U V).
Qed.

(** Both emitters use the same six registers for the writes.
    The destination occupies two registers, the shadow address uses
    two more, and the remaining pair holds the value to store. *)
Definition reload_result s t a base aux addr lower :=
    get_reg S64 RAX t = a /\ get_reg S64 RCX t = base /\ get_reg S64 RDX t = aux /\
    get_reg S64 R8 t = wrap S64 (a - base) /\
    get_reg S64 RSI t = lower /\ get_reg S64 R9 t = addr /\
    bytes t = bytes s /\ mapped t = mapped s /\
    (forall r, r <> RAX -> r <> RCX -> r <> RDX -> r <> R8 -> r <> RSI -> r <> R9 ->
       regs t r = regs s r).

(** The two emitters differ in how they fetch the destination and
    the source. Between those loads they recover the saved array
    address and compute the offset with the same instructions. *)
Lemma rooted_reload_after_load cx s a base aux addr lower hs destination source :
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  saved_aux cx s aux ->
  0 <= addr < size_modulus S64 /\ 0 <= lower < size_modulus S64 ->
  (exists u, run_check hs destination s = Some (None, u) /\
    get_reg S64 RAX u = a /\ get_reg S64 RCX u = base /\
    bytes u = bytes s /\ mapped u = mapped s /\
    (forall r, r <> RAX -> r <> RCX -> regs u r = regs s r)) ->
  (forall y h, frame_placed cx y -> bytes y = bytes s ->
    (forall r, r <> RAX -> r <> RCX -> r <> RDX -> r <> R8 -> regs y r = regs s r) ->
    run_check h source y = Some (None, set_reg S64 R9 addr (set_reg S64 RSI lower y))) ->
  exists t, run_check hs (destination ++ slot_load cx KAux "rdx" ++
      [ins "mov" "q" [reg "rax"; reg "r8"]; ins "sub" "q" [reg "rcx"; reg "r8"]] ++
      source) s = Some (None, t) /\ reload_result s t a base aux addr lower.
Proof.
  intros L E F Aux [Addr Lower] [u [Run [A [B [Bytes [Map Reg]]]]]] Source.
  assert (BP : regs u RBP = regs s RBP) by (apply Reg; discriminate).
  pose proof (frame_placed_preserved cx s u F BP Map) as U.
  assert (D : saved_aux cx u aux).
  { unfold saved_aux, slot_address. now rewrite BP, Bytes. }
  assert (Range : 0 <= aux < size_modulus S64).
  { destruct D as [off [_ <-]]. apply read_at_range. }
  set (w := set_reg S64 RDX aux u).
  assert (Aw : get_reg S64 RAX w = a) by exact A.
  assert (Bw : get_reg S64 RCX w = base) by exact B.
  rewrite run_check_app, Run, run_check_app.
  rewrite (saved_aux_load _ _ _ _ L E U D). fold w.
  rewrite run_check_app.
  match goal with
  | |- context [run_check ?h [ins "mov" "q" _; _] w] =>
      destruct (reload_offset w a base h Aw Bw)
        as [y [Offset [Diff [Keep [Mem M]]]]]
  end.
  rewrite Offset.
  assert (Kept : forall r, r <> RAX -> r <> RCX -> r <> RDX -> r <> R8 ->
                    regs y r = regs s r).
  { intros r X C D' R. rewrite Keep by assumption.
    unfold w. rewrite regs_set_reg_other by assumption. now apply Reg. }
  assert (Y : regs y RBP = regs s RBP) by (apply Kept; discriminate).
  assert (Ym : bytes y = bytes s) by (rewrite Mem; exact Bytes).
  assert (Yp : mapped y = mapped s) by (rewrite M; exact Map).
  pose proof (frame_placed_preserved cx s y F Y Yp) as Fy.
  rewrite (Source y _ Fy Ym Kept).
  eexists. split; [reflexivity|]. repeat split.
  - rewrite !get_set_reg_other by discriminate.
    unfold get_reg. rewrite Keep by discriminate. exact A.
  - rewrite !get_set_reg_other by discriminate.
    unfold get_reg. rewrite Keep by discriminate. exact B.
  - rewrite !get_set_reg_other by discriminate.
    unfold get_reg. rewrite Keep by discriminate.
    unfold w. rewrite regs_set_reg_64, wrap_wrap. apply wrap_small, Range.
  - exact Diff.
  - rewrite get_set_reg_other by discriminate.
    rewrite get_set_reg_same by reflexivity. apply wrap_small, Lower.
  - rewrite get_set_reg_same by reflexivity. apply wrap_small, Addr.
  - exact Ym.
  - exact Yp.
  - intros r X C D' R I N. rewrite !regs_set_reg_other by assumption. now apply Kept.
Qed.

(** The reload starts with the post-call frame. All six registers
    needed by the two writes come from that frame or the constant.
    No memory changes during this sequence. *)
Theorem rooted_reload_correct cx b index s p a base aux v addr lower hs :
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  pointer_slot cx s p a base -> saved_aux cx s aux ->
  stored_pointer cx s v addr lower ->
  exists t,
    run_check hs (pointer_store_effect cx b index v (Tmp p) RootedReload) s =
      Some (None, t) /\
    get_reg S64 RAX t = a /\ get_reg S64 RCX t = base /\ get_reg S64 RDX t = aux /\
    get_reg S64 R8 t = wrap S64 (a - base) /\
    get_reg S64 RSI t = lower /\ get_reg S64 R9 t = addr /\
    bytes t = bytes s /\ mapped t = mapped s /\
    (forall r, r <> RAX -> r <> RCX -> r <> RDX -> r <> R8 -> r <> RSI -> r <> R9 ->
       regs t r = regs s r).
Proof.
  intros Layout E F P Aux V.
  apply (rooted_reload_after_load cx s a base aux addr lower hs
           (flight_load cx (Tmp p)) (lower_load cx v "rsi" ++ load cx v L "r9")
           Layout E F Aux (stored_pointer_range _ _ _ _ _ V)).
  - now apply flight_load_correct.
  - intros y h Fy B G. apply reload_value; try assumption.
    eapply stored_pointer_preserved; [apply G; discriminate|exact B|exact V].
Qed.

(** ## Saving the auxiliary pointer

    The earlier store into the auxiliary slot must preserve both
    pointers that the reload will need. A slot can be reused for a
    dead temporary, so the proofs check that the auxiliary slot
    differs from the slots of these live pointers. *)

(** Reading the saved word recovers all 64 bits of the auxiliary
    pointer, even if other registers have changed since the store. *)
Lemma save_aux_correct cx s t off aux :
  slot cx KAux = Some off -> regs t RBP = regs s RBP ->
  bytes t = write_at S64 (bytes s) (slot_address off s) aux ->
  0 <= aux < size_modulus S64 -> saved_aux cx t aux.
Proof.
  intros P R B Range. exists off. split; [exact P|].
  rewrite B. unfold slot_address. rewrite R, read_write_at_same.
  apply wrap_small, Range.
Qed.

(** The address and lower bound survive when neither of their slots
    coincides with the auxiliary slot. *)
Lemma pointer_slot_after_aux cx s t off aux p a base :
  slots_laid_out cx -> slot cx KAux = Some off -> regs t RBP = regs s RBP ->
  bytes t = write_at S64 (bytes s) (slot_address off s) aux ->
  away_from_flight cx p KAux ->
  pointer_slot cx s p a base -> pointer_slot cx t p a base.
Proof.
  intros L P R B [N M] [i [j [I [J [A D]]]]].
  exists i, j. split; [exact I|]. split; [exact J|].
  assert (T : forall x, slot_address x t = slot_address x s).
  { intro x. unfold slot_address. now rewrite R. }
  rewrite B, !T.
  rewrite (read_other_slot cx s _ _ off i _ _ L P I) by congruence.
  rewrite (read_other_slot cx s _ _ off j _ _ L P J) by congruence.
  auto.
Qed.

(** Only a temporary needs slots for the source pointer. *)
Definition source_away_from_aux (cx : ctx) (v : value) :=
  match v with Tmp p => away_from_flight cx p KAux | _ => True end.

(** Saving the auxiliary pointer also preserves the value that the
    store will write, whether it comes from a temporary or a constant. *)
Lemma stored_pointer_after_aux cx s t off aux v addr lower :
  slots_laid_out cx -> slot cx KAux = Some off -> regs t RBP = regs s RBP ->
  bytes t = write_at S64 (bytes s) (slot_address off s) aux ->
  source_away_from_aux cx v ->
  stored_pointer cx s v addr lower -> stored_pointer cx t v addr lower.
Proof.
  intros L P R B V. destruct v; try exact (fun H => H).
  apply (pointer_slot_after_aux cx s t off aux _ _ _ L P R B V).
Qed.

(** ## The thread argument

    Several runtime helpers take the current thread as their first
    argument. The function saves this pointer in its own slot so
    the backend can reload it before each helper call. *)

Definition thread_slot cx s thread :=
  exists off, slot cx KThread = Some off /\
    read_at S64 (bytes s) (slot_address off s) = thread.

(** Reloading the thread pointer into `%rdi` leaves the other
    argument registers intact. *)
Lemma thread_load cx s thread hs :
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  thread_slot cx s thread ->
  run_check hs (slot_load cx KThread "rdi") s = Some (None, set_reg S64 RDI thread s).
Proof.
  intros L E F [off [P <-]].
  unfold slot_load, with_slot. rewrite P. cbn [run_check].
  rewrite (load_pointer_word _ _ _ _ "rdi" RDI _ L E F P eq_refl). reflexivity.
Qed.
