(** A non-atomic pointer store first writes the [[lower]] bound to
    the [[aux]] array and then writes the address to the object.
    Both writes use the same byte offset within their respective
    arrays. We follow the emitted instructions from the reload after
    the barrier through both stores, including the indexed address
    calculation on the first write. *)

From Stdlib Require Import String ZArith List.
From Nanofil Require Import Term Syntax.
From Backend Require Import Asm Plan Layout EmitInst Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Frame Amd64Checks Amd64Flight Amd64Reload Amd64Flow.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** The subtraction that produced the offset can wrap. The final
    indexed address is exact whenever the sum fits in a machine word. *)
Lemma lower_write_index s aux delta :
  get_reg S64 RDX s = aux -> get_reg S64 R8 s = wrap S64 delta ->
  0 <= aux + delta < size_modulus S64 ->
  indexed_address (LInt 0) "rdx" "r8" s = Some (aux + delta).
Proof.
  intros D I Range.
  change (Some (wrap S64 (wrap S64 (get_reg S64 RDX s + 0) + get_reg S64 R8 s)) =
          Some (aux + delta)).
  now rewrite Z.add_0_r, D, I, wrap_add_l, wrap_add_r, wrap_small by assumption.
Qed.

(** The indexed move writes the eight bytes of the lower bound.
    It cannot change the registers for the second move. *)
Lemma lower_write_step rt h s aux delta lower :
  get_reg S64 RDX s = aux -> get_reg S64 R8 s = wrap S64 delta ->
  get_reg S64 RSI s = lower -> accessible S64 (aux + delta) s = true ->
  0 <= aux + delta < size_modulus S64 ->
  flow_step rt h (ins "mov" "q" [reg "rsi"; mem_index 0 "rdx" "r8"]) s =
    Some (None, set_bytes (write_at S64 (bytes s) (aux + delta) lower) s, []).
Proof.
  intros D I L M Range.
  change (indexed_move true (LInt 0) "rdx" "r8" "rsi" s =
          Some (None, set_bytes (write_at S64 (bytes s) (aux + delta) lower) s, [])).
  unfold indexed_move. rewrite (lower_write_index s aux delta D I Range), M, <- L.
  reflexivity.
Qed.

(** The second move writes the address into the object itself.
    It uses the checked destination that the reload put back in `%rax`. *)
Lemma address_write_step rt h s a addr :
  get_reg S64 RAX s = a -> get_reg S64 R9 s = addr -> accessible S64 a s = true ->
  flow_step rt h (ins "mov" "q" [reg "r9"; mem 0 "rax"]) s =
    Some (None, set_bytes (write_at S64 (bytes s) a addr) s, []).
Proof.
  intros A V M.
  assert (E : effective_address (mkAddress RAX 0) s = a).
  { unfold effective_address. rewrite Z.add_0_r. unfold get_reg. rewrite wrap_wrap. exact A. }
  assert (S : step h (IStore S64 R9 (mkAddress RAX 0)) s =
    Next (set_bytes (write_at S64 (bytes s) a addr) s)).
  { cbn [step]. now rewrite E, M, V. }
  unfold flow_step.
  assert (C : check_step h (ins "mov" "q" [reg "r9"; mem 0 "rax"]) s =
    match step h (IStore S64 R9 (mkAddress RAX 0)) s with
    | Next t => Some (None, t) | Fault _ => None end) by reflexivity.
  now rewrite C, S.
Qed.

(** Once the six registers are ready, the two moves are independent
    of the locations from which the code reloaded the operands. *)
Lemma publish_after_reload rt hs reload s a base aux addr lower :
  (exists u, run_check hs reload s = Some (None, u) /\
    reload_result s u a base aux addr lower) ->
  accessible S64 a s = true -> accessible S64 (aux + (a - base)) s = true ->
  0 <= aux + (a - base) < size_modulus S64 ->
  exists t,
    run_flow rt hs (reload ++ [ins "mov" "q" [reg "rsi"; mem_index 0 "rdx" "r8"];
                               ins "mov" "q" [reg "r9"; mem 0 "rax"]]) s = Some (None, t, []) /\
    bytes t = write_at S64 (write_at S64 (bytes s) (aux + (a - base)) lower) a addr /\
    mapped t = mapped s /\
    (forall r, r <> RAX -> r <> RCX -> r <> RDX -> r <> R8 -> r <> RSI -> r <> R9 ->
       regs t r = regs s r).
Proof.
  intros [u [Run [A [_ [D [I [L [X [B [M Keep]]]]]]]]]] Data Shadow Range.
  assert (U : accessible S64 (aux + (a - base)) u = true).
  { unfold accessible. now rewrite M. }
  set (w := set_bytes (write_at S64 (bytes u) (aux + (a - base)) lower) u).
  assert (W : accessible S64 a w = true).
  { unfold accessible, w. now rewrite mapped_set_bytes, M. }
  rewrite run_flow_app, (checked_flow rt _ _ _ _ Run), record_empty.
  cbn [forward].
  rewrite (lower_write_step rt _ _ _ _ _ D I L U Range), record_empty. fold w.
  rewrite (address_write_step rt _ w a addr A X W).
  eexists. split; [reflexivity|]. split.
  - unfold w. now rewrite !bytes_set_bytes, B.
  - split; [exact M|exact Keep].
Qed.

(** Once the barrier has returned, the remaining instructions need no
    further runtime calls. The resulting byte map records both writes
    in program order even if the caller has yet to prove that the two
    destinations are separate. *)
Theorem publish_correct rt cx b index s p a base aux v addr lower hs :
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  pointer_slot cx s p a base -> saved_aux cx s aux ->
  stored_pointer cx s v addr lower ->
  accessible S64 a s = true -> accessible S64 (aux + (a - base)) s = true ->
  0 <= aux + (a - base) < size_modulus S64 ->
  exists t,
    run_flow rt hs (flat_map (pointer_store_effect cx b index v (Tmp p))
                      [RootedReload; LowerWrite; AddressWrite]) s = Some (None, t, []) /\
    bytes t = write_at S64 (write_at S64 (bytes s) (aux + (a - base)) lower) a addr /\
    mapped t = mapped s /\
    (forall r, r <> RAX -> r <> RCX -> r <> RDX -> r <> R8 -> r <> RSI -> r <> R9 ->
       regs t r = regs s r).
Proof.
  intros Layout E F P Aux V.
  exact (publish_after_reload rt hs _ s a base aux addr lower
           (rooted_reload_correct cx b index s p a base aux v addr lower hs Layout E F P Aux V)).
Qed.

(** When the two words occupy separate bytes, the second store leaves
    the first one intact. The machine can read both pointer components
    back from their respective arrays. *)
Lemma publish_readback b a shadow addr lower :
  (a + 8 <= shadow \/ shadow + 8 <= a) ->
  0 <= addr < size_modulus S64 -> 0 <= lower < size_modulus S64 ->
  let b' := write_at S64 (write_at S64 b shadow lower) a addr in
  read_at S64 b' a = addr /\ read_at S64 b' shadow = lower.
Proof.
  intros Apart A L b'. unfold b'. split.
  - rewrite read_write_at_same. now apply wrap_small.
  - rewrite read_write_at_apart by (apply or_comm; exact Apart).
    rewrite read_write_at_same. now apply wrap_small.
Qed.
