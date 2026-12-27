(** A pointer load looks for a shadow entry at the same offset
    as the checked word. We follow the emitted branches to see
    how the processor gets its [[lower]] bound, including the case
    where the entry is a tagged pointer to a box. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Nanofil Require Import Term Syntax Values Memory.
From Backend Require Import Asm Plan Layout EmitInst Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Checks Amd64Flow Amd64Aux Amd64Shadow.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Reading the shadow entry

    The index is the distance from the lower bound to the address.
    The code uses it as a byte offset, with no scaling. The load
    overwrites the register that held the offset. *)

Definition shadow_keeps (s t : machine) :=
  bytes t = bytes s /\ mapped t = mapped s /\
  forall g, g <> RDX -> g <> RSI -> regs t g = regs s g.

Lemma shadow_trans s t u :
  shadow_keeps s t -> shadow_keeps t u -> shadow_keeps s u.
Proof.
  intros [B [M G]] [C [N H]]. split; [now rewrite C|].
  split; [now rewrite N|]. intros g D I. now rewrite H, G by assumption.
Qed.

Lemma shadow_index rt h s aux delta :
  get_reg S64 RDX s = aux -> get_reg S64 RSI s = wrap S64 delta ->
  0 <= aux + delta < size_modulus S64 ->
  accessible S64 (aux + delta) s = true ->
  flow_step rt h (ins "mov" "q" [mem_index 0 "rdx" "rsi"; reg "rsi"]) s =
    Some (None, set_reg S64 RSI (read_at S64 (bytes s) (aux + delta)) s, []).
Proof.
  intros D I Range M.
  assert (Index : indexed_address (LInt 0) "rdx" "rsi" s = Some (aux + delta)).
  { change (Some (wrap S64 (wrap S64 (get_reg S64 RDX s + 0) + get_reg S64 RSI s)) =
            Some (aux + delta)).
    now rewrite Z.add_0_r, D, I, wrap_add_l, wrap_add_r, wrap_small by assumption. }
  change (indexed_move false (LInt 0) "rdx" "rsi" "rsi" s =
          Some (None, set_reg S64 RSI (read_at S64 (bytes s) (aux + delta)) s, [])).
  unfold indexed_move. now rewrite Index, M.
Qed.

(** The subtraction sets flags that the next test will overwrite.
    We keep the subtraction in the execution even though none of
    those flags determines a branch. *)
Lemma offset_load rt hs s a base aux :
  get_reg S64 RAX s = a -> get_reg S64 RCX s = base -> get_reg S64 RDX s = aux ->
  0 <= aux + (a - base) < size_modulus S64 ->
  accessible S64 (aux + (a - base)) s = true ->
  exists t,
    run_flow rt hs [ins "mov" "q" [reg "rax"; reg "rsi"];
                    ins "sub" "q" [reg "rcx"; reg "rsi"];
                    ins "mov" "q" [mem_index 0 "rdx" "rsi"; reg "rsi"]] s =
      Some (None,t,[]) /\
    get_reg S64 RSI t = read_at S64 (bytes s) (aux + (a - base)) /\ shadow_keeps s t.
Proof.
  intros A C D R M.
  set (u := set_reg S64 RSI (get_reg S64 RAX s) s).
  set (x := get_reg S64 RSI u). set (y := get_reg S64 RCX u).
  set (v := set_flags (hs 1%nat) (binary_flags BSub S64 x y)
              (set_reg S64 RSI (wrap S64 (x - y)) u)).
  assert (X : x = a).
  { unfold x,u. rewrite get_set_reg_same by reflexivity.
    rewrite wrap_small by apply get_reg_range. exact A. }
  assert (Y : y = base) by exact C.
  assert (I : get_reg S64 RSI v = wrap S64 (a - base)).
  { unfold v. rewrite get_reg_set_flags, get_set_reg_same by reflexivity.
    now rewrite wrap_wrap, X, Y. }
  exists (set_reg S64 RSI (read_at S64 (bytes v) (aux + (a - base))) v).
  split.
  - change (record_calls [] (record_calls [] (run_flow rt (fun i => hs (S (S i)))
                [ins "mov" "q" [mem_index 0 "rdx" "rsi"; reg "rsi"]] v)) =
          Some (None, set_reg S64 RSI (read_at S64 (bytes v) (aux + (a - base))) v, [])).
    rewrite !record_empty. unfold run_flow. cbn [forward].
    rewrite (shadow_index rt _ v aux (a - base) D I R M). reflexivity.
  - split.
    + rewrite get_set_reg_same by reflexivity. apply wrap_small, read_at_range.
    + split; [reflexivity|]. split; [reflexivity|]. intros g _ N.
      unfold v, u. rewrite regs_set_reg_other, regs_set_flags, !regs_set_reg_other
        by assumption. reflexivity.
Qed.

(** A missing array sends control directly to the code that clears
    the lower. Otherwise the offset load supplies the entry that
    the next branch must decode. *)
Lemma read_entry rt hs cx b index s a base lower :
  get_reg S64 RAX s = a -> get_reg S64 RCX s = base -> 16 <= base < 2 ^ 48 ->
  shadow_at s base a lower ->
  exists u, shadow_keeps s u /\
    let run := run_flow rt hs (pointer_load_effect cx b index AuxRead) s in
    if aux_address (bytes s) base =? 0 then
      run = Some (Some (local_label cx b index "nolower"),u,[]) /\ lower = 0
    else
      run = Some (None,u,[]) /\ entry_lower u (get_reg S64 RSI u) lower.
Proof.
  intros A C Range [Header Entry].
  destruct (aux_of_lower_correct rt hs s base C Range Header)
    as [t [Read [D [Z Keep]]]].
  set (aux := aux_address (bytes s) base).
  change (flags t ZF = (aux =? 0)) in Z.
  set (dst := local_label cx b index "nolower").
  assert (Jump : flow_step rt (advance hs aux_of_lower O) (ins0 "jz" [sym dst]) t =
    Some ((if flags t ZF then Some dst else None),t,[])) by reflexivity.
  cbn [pointer_load_effect]. fold dst.
  rewrite run_flow_app, Read, record_empty. cbn [app forward]. rewrite Jump, Z, record_empty.
  fold aux in Entry. destruct (aux =? 0).
  - exists t. exact (conj Keep (conj eq_refl Entry)).
  - destruct Entry as [R [Access E]].
    destruct Keep as [B [M G]].
    assert (At : get_reg S64 RAX t = a).
    { unfold get_reg. rewrite G by discriminate. exact A. }
    assert (Ct : get_reg S64 RCX t = base).
    { unfold get_reg. rewrite G by discriminate. exact C. }
    assert (Mt : accessible S64 (aux + (a - base)) t = true).
    { unfold accessible. now rewrite M. }
    destruct (offset_load rt (fun i => advance hs aux_of_lower (S i)) t a base aux
      At Ct D R Mt) as [u [Run [I Keep]]].
    exists u. split.
    + eapply shadow_trans; [|exact Keep]. exact (conj B (conj M G)).
    + split; [exact Run|]. destruct Keep as [B' [M' _]].
      unfold entry_lower, accessible. now rewrite I, B', M', B, M.
Qed.

(** ## Decoding the entry

    A direct entry already holds the lower bound. The other path
    clears the tag and loads the second word of the box. Both paths
    jump over the instruction that handles a missing array. *)

Lemma missing_lower rt hs cx b index s :
  exists t,
    forward rt hs (pointer_load_effect cx b index LowerResolve)
      (Some (local_label cx b index "nolower")) s = Some (None,t,[]) /\
    get_reg S64 RSI t = 0 /\ shadow_keeps s t.
Proof.
  set (x := get_reg S32 RSI s).
  exists (set_flags (hs 6%nat) (binary_flags BXor S32 x x)
    (set_reg S32 RSI (Z.lxor x x) s)).
  split.
  - cbn [pointer_load_effect forward seek label ins0 ins]. rewrite String.eqb_refl.
    reflexivity.
  - split.
    + rewrite Z.lxor_nilpotent. reflexivity.
    + split; [reflexivity|]. split; [reflexivity|]. intros g _ N.
      now rewrite regs_set_flags, regs_set_reg_other by assumption.
Qed.

Lemma unbox rt h s word :
  get_reg S64 RSI s = wrap S64 (word - 1) ->
  0 <= word - 1 + 8 < size_modulus S64 ->
  accessible S64 (word - 1 + 8) s = true ->
  flow_step rt h (ins "mov" "q" [mem 8 "rsi"; reg "rsi"]) s =
    Some (None,set_reg S64 RSI (read_at S64 (bytes s) (word - 1 + 8)) s,[]).
Proof.
  intros I R M.
  assert (W : effective_address (mkAddress RSI 8) s = word - 1 + 8).
  { unfold effective_address. cbn [address_base address_displacement].
    now rewrite I, wrap_add_l, wrap_small. }
  assert (Load : check_step h (ins "mov" "q" [mem 8 "rsi"; reg "rsi"]) s =
      Some (None,set_reg S64 RSI (read_at S64 (bytes s) (word - 1 + 8)) s)).
  { change (match step h (ILoad S64 (mkAddress RSI 8) RSI) s with
            | Next t => Some (@None string,t) | _ => None end =
            Some (None,set_reg S64 RSI (read_at S64 (bytes s) (word - 1 + 8)) s)).
    cbn [step]. now rewrite W, M. }
  unfold flow_step. now rewrite Load.
Qed.

Lemma decode_entry rt hs cx b index s lower :
  entry_lower s (get_reg S64 RSI s) lower ->
  exists t,
    run_flow rt hs (pointer_load_effect cx b index LowerResolve) s = Some (None,t,[]) /\
    get_reg S64 RSI t = lower /\ shadow_keeps s t.
Proof.
  set (word := get_reg S64 RSI s).
  set (v := set_flags (hs O) (binary_flags BTest S8 (get_reg S8 RSI s) 1) s).
  set (have := local_label cx b index "have").
  assert (Test : flow_step rt (hs O) (ins "test" "b" [imm 1; reg "sil"]) s =
      Some (None,v,[])) by reflexivity.
  assert (Tag : flags v ZF = (word mod 2 =? 0)) by exact (test_tag s word eq_refl).
  assert (Jump : flow_step rt (hs 1%nat) (ins0 "jz" [sym have]) v =
      Some ((if flags v ZF then Some have else None),v,[])) by reflexivity.
  unfold run_flow, entry_lower. cbn [pointer_load_effect forward]. fold have.
  rewrite Test, Jump, Tag, !record_empty.
  assert (Skip : String.eqb (local_label cx b index "nolower") have = false).
  { unfold have. rewrite local_label_eqb. reflexivity. }
  destruct (word mod 2 =? 0) eqn:Parity.
  - intros ->. exists v. split.
    + cbn [forward seek label ins ins0]. rewrite Skip, String.eqb_refl. reflexivity.
    + repeat split.
  - intros [Range [M L]].
    set (u := set_flags (hs 2%nat) (binary_flags BAnd S64 word (wrap S64 (-2)))
        (set_reg S64 RSI (Z.land word (wrap S64 (-2))) v)).
    assert (Mask : flow_step rt (hs 2%nat) (ins "and" "q" [imm (-2); reg "rsi"]) v =
        Some (None,u,[])) by reflexivity.
    assert (I : get_reg S64 RSI u = wrap S64 (word - 1)).
    { unfold u. rewrite get_reg_set_flags, get_set_reg_same by reflexivity.
      now rewrite clear_tag by (assumption || apply get_reg_range). }
    exists (set_reg S64 RSI (read_at S64 (bytes u) (word - 1 + 8)) u).
    split.
    + rewrite Mask, (unbox rt _ u word I Range M), !record_empty.
      assert (J : forall w, flow_step rt (hs 4%nat) (ins0 "jmp" [sym have]) w =
          Some (Some have,w,[])) by reflexivity.
      rewrite J, record_empty. cbn [seek label ins].
      rewrite Skip, String.eqb_refl. reflexivity.
    + split.
      * rewrite get_set_reg_same by reflexivity. rewrite wrap_small by apply read_at_range.
        exact (eq_sym L).
      * split; [reflexivity|]. split; [reflexivity|]. intros g _ N.
        unfold u, v. now rewrite regs_set_reg_other, regs_set_flags, regs_set_reg_other,
          regs_set_flags by assumption.
Qed.

(** Both paths reach the next effect with the same interpretation
    of the lower. The address register survives the whole lookup. *)
Theorem shadow_read_correct rt hs cx b index s a base lower :
  get_reg S64 RAX s = a -> get_reg S64 RCX s = base -> 16 <= base < 2 ^ 48 ->
  shadow_at s base a lower ->
  exists t,
    run_flow rt hs (pointer_load_effect cx b index AuxRead ++
                    pointer_load_effect cx b index LowerResolve) s = Some (None,t,[]) /\
    get_reg S64 RSI t = lower /\ shadow_keeps s t.
Proof.
  intros A C Range Shadow.
  destruct (read_entry rt hs cx b index s a base lower A C Range Shadow)
    as [u [Keep Read]].
  rewrite run_flow_app. set (hs' := advance hs (pointer_load_effect cx b index AuxRead)).
  destruct (aux_address (bytes s) base =? 0); destruct Read as [Read E];
    rewrite Read, record_empty.
  - destruct (missing_lower rt hs' cx b index u) as [t [Run [I K]]].
    exists t. split; [exact Run|]. rewrite E. split; [exact I|].
    exact (shadow_trans _ _ _ Keep K).
  - destruct (decode_entry rt hs' cx b index u lower E) as [t [Run [I K]]].
    exists t. split; [exact Run|]. split; [exact I|].
    exact (shadow_trans _ _ _ Keep K).
Qed.
