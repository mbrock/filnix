(** Fil-C tests a pointer before the processor reads or writes the
    object. The test can jump to a failure block before it reaches
    the instruction that uses the pointer. To compare the emitted
    test with the IR's [[access]] rule, we need to follow that jump
    and check which machine state reaches the next instruction.

    The proof starts with the address in `%rax` and the [[lower]]
    bound in `%rcx`. It assumes that the header of the object
    represents the IR region throughout the check. It stops at the
    first jump out of the sequence or at the end of the sequence. *)

From Stdlib Require Import Ascii String ZArith List Bool Lia.
From Nanofil Require Import Syntax Values Memory.
From Nanofil Require Ops Runtime Identity Validate Renew.
From Backend Require Import Asm Layout EmitInst Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Leaving a check

    The instructions in a check can only jump out of it. Recording
    the target of the first taken branch lets us check the failure
    label without assigning addresses to the surrounding function. *)

(** The emitter uses two names for the zero flag and its negation.
    The other branches use the same condition suffixes as `setcc`. *)
Definition jump_condition (op : string) : option condition :=
  match op with
  | "jz" => Some CondE
  | "jnz" => Some CondNE
  | String "j"%char cc => condition_named cc
  | _ => None
  end.

(** Most lines already have an interpretation in [step]. A byte test
    on a memory operand reads the byte and sets the same flags as a
    register test. A branch reads the flags without changing them.
    A fault or an unknown instruction leaves no successful result. *)
Definition check_step (h : havoc) (l : line) (s : machine)
    : option (option string * machine) :=
  match l with
  | Ins op None [OSym (ELit (LSym target))] =>
      match jump_condition op with
      | Some cc => Some ((if condition_holds cc (flags s) then Some target else None), s)
      | None => None
      end
  | Ins "test" (Some "b") [OImm (ELit (LInt n)); OMem d b] =>
      match memory_operand (OMem d b) with
      | Some a =>
          let p := effective_address a s in
          if immediate_fits S8 n && accessible S8 p s then
            Some (None, set_flags h (binary_flags BTest S8 (read_at S8 (bytes s) p)
                                       (wrap S8 n)) s)
          else None
      | None => None
      end
  | _ =>
      match decode_line l with
      | None => None
      | Some i =>
          match step h i s with
          | Next t => Some (None, t)
          | Fault _ => None
          end
      end
  end.

(** Execution continues only when the current line falls through.
    Each instruction can choose its own values for undefined flags. *)
Fixpoint run_check (hs : nat -> havoc) (ls : list line) (s : machine)
    : option (option string * machine) :=
  match ls with
  | [] => Some (None, s)
  | l :: rest =>
      match check_step (hs O) l s with
      | Some (None, t) => run_check (fun i => hs (S i)) rest t
      | other => other
      end
  end.

(** A check may use `%rdx` as scratch space. It must preserve the
    address, its [[capability]], the other registers and all memory. *)
Definition check_keeps (s t : machine) : Prop :=
  bytes t = bytes s /\ mapped t = mapped s /\
  forall r, r <> RDX -> regs t r = regs s r.

(** The result [pass] predicts whether control reaches the next
    instruction. On failure it predicts a jump to exactly [target]. *)
Definition decides (ls : list line) (s : machine) (target : string) (pass : bool) : Prop :=
  forall hs, exists t,
    run_check hs ls s = Some ((if pass then None else Some target), t) /\ check_keeps s t.

(** Appending code affects only executions that reach the end of
    the first fragment. *)
Lemma run_check_app hs xs ys s :
  run_check hs (xs ++ ys) s =
  match run_check hs xs s with
  | Some (None, t) => run_check (fun i => hs (List.length xs + i)%nat) ys t
  | other => other
  end.
Proof.
  revert hs s. induction xs as [|x xs IH]; intros hs s; cbn [app run_check].
  - reflexivity.
  - destruct (check_step (hs O) x s) as [[[label|] t]|]; try reflexivity.
    apply IH.
Qed.

(** Two consecutive tests accept exactly when both conditions hold.
    The second can rely on every register that the first preserves. *)
Lemma decides_app xs ys s target a b :
  decides xs s target a ->
  (a = true -> forall t, check_keeps s t -> decides ys t target b) ->
  decides (xs ++ ys) s target (a && b).
Proof.
  intros X Y hs. destruct (X hs) as [t [E K]]. rewrite run_check_app, E.
  destruct a; [|exists t; auto].
  destruct (Y eq_refl t K (fun i => hs (List.length xs + i)%nat)) as [u [F L]].
  exists u. split; [exact F|].
  destruct K as [B [M R]], L as [B' [M' R']].
  split; [congruence|]. split; [congruence|]. intros r Hr. rewrite R', R; auto.
Qed.

(** ## Comparisons

    The upper bound uses an unsigned subtraction. A [[half_check]]
    of the lower bound instead uses a signed comparison so that an
    address just below zero cannot look like a large positive address. *)

Local Lemma xorb_true_iff a b : xorb a b = true <-> (a = true /\ b = false) \/ (a = false /\ b = true).
Proof. destruct a,b; simpl; intuition discriminate. Qed.

(** The processor combines the sign flag and the overflow flag to
    recover the sign of the exact signed difference. *)
Lemma signed_below (x y : Z) :
  xorb (sign_bit S64 (wrap S64 (x - y)))
       (negb (fits_signed S64 (signed_at S64 x - signed_at S64 y))) =
  (signed_at S64 x <? signed_at S64 y).
Proof.
  assert (W : wrap S64 (x - y) = wrap S64 (signed_at S64 x - signed_at S64 y)).
  { rewrite <- (wrap_sub_l S64 (signed_at S64 x)), wrap_signed_at, wrap_sub_l,
            <- (wrap_sub_r S64 x (signed_at S64 y)), wrap_signed_at, wrap_sub_r.
    reflexivity. }
  rewrite W. pose proof (signed_at_range S64 x). pose proof (signed_at_range S64 y).
  remember (signed_at S64 x) as a. remember (signed_at S64 y) as b.
  unfold sign_bit, fits_signed. rewrite wrap_wrap.
  pose proof (size_modulus_half S64).
  destruct (Z_lt_ge_dec (a - b) 0).
  - replace (wrap S64 (a - b)) with (a - b + size_modulus S64).
    2: { rewrite <- (wrap_add_modulus S64 (a-b) 1), Z.mul_1_l, wrap_small by lia. reflexivity. }
    apply eq_true_iff_eq. rewrite xorb_true_iff. rewrite negb_true_iff, negb_false_iff.
    rewrite andb_true_iff, andb_false_iff. repeat rewrite Z.leb_le. repeat rewrite Z.leb_gt.
    repeat rewrite Z.ltb_lt. repeat rewrite Z.ltb_ge. lia.
  - rewrite wrap_small by lia. apply eq_true_iff_eq.
    rewrite xorb_true_iff, negb_true_iff, negb_false_iff, andb_true_iff, andb_false_iff.
    repeat rewrite Z.leb_le. repeat rewrite Z.leb_gt.
    repeat rewrite Z.ltb_lt. repeat rewrite Z.ltb_ge. lia.
Qed.

(** An unsigned comparison sets the carry flag below the other
    operand and the zero flag at equality. *)
Lemma unsigned_above (x y : Z) :
  0 <= x < size_modulus S64 -> 0 <= y < size_modulus S64 ->
  negb ((x <? y) || (wrap S64 (x - y) =? 0)) = negb (x <=? y).
Proof.
  intros X Y. destruct (x <? y) eqn:E.
  - apply Z.ltb_lt in E. rewrite (proj2 (Z.leb_le x y) (ltac:(lia))). reflexivity.
  - apply Z.ltb_ge in E. rewrite wrap_zero_small by lia.
    cbn [orb]. f_equal. apply eq_true_iff_eq. rewrite Z.eqb_eq, Z.leb_le. lia.
Qed.

(** The low byte contains all the bits needed to test an alignment
    of two, four or eight bytes. *)
Lemma alignment_mask (s : machine) (al : Z) :
  al = 2 \/ al = 4 \/ al = 8 ->
  Z.land (get_reg S8 RAX s) (wrap S8 (al - 1)) = get_reg S64 RAX s mod al.
Proof.
  intros [-> | [-> | ->]].
  - change (Z.land (get_reg S8 RAX s) (Z.ones 1) = get_reg S64 RAX s mod 2).
    rewrite Z.land_ones by lia. unfold get_reg, wrap.
    rewrite !Z.mod_mod_divide by (apply Z.mod_divide; [lia|reflexivity]). reflexivity.
  - change (Z.land (get_reg S8 RAX s) (Z.ones 2) = get_reg S64 RAX s mod 4).
    rewrite Z.land_ones by lia. unfold get_reg, wrap.
    rewrite !Z.mod_mod_divide by (apply Z.mod_divide; [lia|reflexivity]). reflexivity.
  - change (Z.land (get_reg S8 RAX s) (Z.ones 3) = get_reg S64 RAX s mod 8).
    rewrite Z.land_ones by lia. unfold get_reg, wrap.
    rewrite !Z.mod_mod_divide by (apply Z.mod_divide; [lia|reflexivity]). reflexivity.
Qed.

(** ## The fragments of a check

    The backend emits separate fragments for alignment, object flags
    and bounds. Each fragment decides one condition and preserves the
    inputs to the remaining fragments. *)

(** The alignment test reads only the low byte of the pointer.
    An access with byte alignment needs no instructions. *)
Lemma alignment_decides (s : machine) al target :
  al = 1 \/ al = 2 \/ al = 4 \/ al = 8 ->
  decides (align_check al target) s target (get_reg S64 RAX s mod al =? 0).
Proof.
  intros [-> | H] hs.
  - rewrite Z.mod_1_r. exists s. split; [reflexivity|]. repeat split; auto.
  - rewrite <- (alignment_mask s al H).
    set (t := set_flags (hs O)
       (binary_flags BTest S8 (get_reg S8 RAX s) (wrap S8 (al-1))) s).
    exists t. split; [|unfold t; repeat split; auto].
    set (pass := Z.land _ _ =? 0).
    transitivity (match (if negb pass then Some target else None) with
                  | None => Some (None,t) | Some l => Some (Some l,t) end).
    + unfold t, pass. destruct H as [-> | [-> | ->]]; reflexivity.
    + destruct pass; reflexivity.
Qed.

(** The object header holds the free and read-only flags two bytes
    below the lower bound. Testing the mask must leave both pointer
    registers unchanged even when the branch is taken. *)
Lemma flags_decide_at (s : machine) mask target :
  mask = 4 \/ mask = 6 ->
  let p := effective_address (mkAddress RCX (-2)) s in
  accessible S8 p s = true ->
  decides [ins "test" "b" [imm mask; mem (-2) "rcx"]; ins0 "jnz" [sym target]]
    s target (Z.land (read_at S8 (bytes s) p) mask =? 0).
Proof.
  intros H p M hs.
  assert (F : immediate_fits S8 mask = true) by (destruct H as [-> | ->]; reflexivity).
  assert (V : wrap S8 mask = mask) by (destruct H as [-> | ->]; reflexivity).
  set (t := set_flags (hs O) (binary_flags BTest S8 (read_at S8 (bytes s) p) mask) s).
  exists t. split; [|unfold t; repeat split; auto].
  assert (T : check_step (hs O) (ins "test" "b" [imm mask; mem (-2) "rcx"]) s = Some (None,t)).
  { change ((if immediate_fits S8 mask && accessible S8 (effective_address (mkAddress RCX (-2)) s) s
             then Some (@None string, set_flags (hs O) (binary_flags BTest S8
                 (read_at S8 (bytes s) (effective_address (mkAddress RCX (-2)) s))
                 (wrap S8 mask)) s) else None) = Some (None,t)).
    fold p. rewrite F, M, V. reflexivity. }
  cbn [run_check]. rewrite T.
  set (pass := Z.land _ _ =? 0).
  transitivity (match (if negb pass then Some target else None) with
                | None => Some (None,t) | Some l => Some (Some l,t) end).
  - reflexivity.
  - destruct pass; reflexivity.
Qed.

(** If the lower bound is large enough, the processor reaches the
    header by ordinary subtraction without wrapping the address. *)
Lemma header_displacement s n :
  0 <= n <= get_reg S64 RCX s ->
  effective_address (mkAddress RCX (-n)) s = get_reg S64 RCX s - n.
Proof.
  intro B. unfold effective_address. cbn [address_base address_displacement].
  rewrite wrap_small; [ring|]. pose proof (get_reg_range S64 RCX s). lia.
Qed.

Lemma flags_decide (s : machine) mask target :
  mask = 4 \/ mask = 6 ->
  let p := get_reg S64 RCX s - 2 in
  2 <= get_reg S64 RCX s -> accessible S8 p s = true ->
  decides [ins "test" "b" [imm mask; mem (-2) "rcx"]; ins0 "jnz" [sym target]]
    s target (Z.land (read_at S8 (bytes s) p) mask =? 0).
Proof.
  intros H p B. pose proof (flags_decide_at s mask target H) as Test.
  assert (Addr : effective_address (mkAddress RCX (-2)) s = p).
  { apply (header_displacement s 2). lia. }
  cbn zeta in Test. now rewrite Addr in Test.
Qed.

(** A signed branch rejects a wrapped negative offset even when its
    unsigned address exceeds the lower bound. *)
Lemma lower_decides (s : machine) target :
  decides [ins "cmp" "q" [reg "rcx"; reg "rax"]; ins0 "jl" [sym target]]
    s target (signed_at S64 (get_reg S64 RCX s) <=? signed_at S64 (get_reg S64 RAX s)).
Proof.
  intros hs. set (x := get_reg S64 RAX s). set (y := get_reg S64 RCX s).
  set (t := set_flags (hs O) (binary_flags BCmp S64 x y) s).
  exists t. split; [|unfold t; repeat split; auto].
  transitivity (match (if xorb (sign_bit S64 (wrap S64 (x-y)))
            (negb (fits_signed S64 (signed_at S64 x - signed_at S64 y)))
            then Some target else None) with
            | None => Some (None,t) | Some l => Some (Some l,t) end).
  - reflexivity.
  - rewrite signed_below, Z.ltb_antisym. destruct (_ <=? _); reflexivity.
Qed.

(** A full check rejects a null capability before it tries to
    read a header. Otherwise it compares the two unsigned addresses. *)
Lemma base_decides (s : machine) target :
  decides [ins "test" "q" [reg "rcx"; reg "rcx"]; ins0 "jz" [sym target];
           ins "cmp" "q" [reg "rcx"; reg "rax"]; ins0 "jb" [sym target]]
    s target (negb (get_reg S64 RCX s =? 0) && (get_reg S64 RCX s <=? get_reg S64 RAX s)).
Proof.
  intros hs. set (x := get_reg S64 RAX s). set (y := get_reg S64 RCX s).
  set (t := set_flags (hs O) (binary_flags BTest S64 y y) s).
  set (u := set_flags (hs 2%nat) (binary_flags BCmp S64 x y) t).
  assert (E : run_check hs
    [ins "test" "q" [reg "rcx"; reg "rcx"]; ins0 "jz" [sym target];
     ins "cmp" "q" [reg "rcx"; reg "rax"]; ins0 "jb" [sym target]] s =
    match (if Z.land y y =? 0 then Some target else None) with
    | Some l => Some (Some l,t)
    | None => match (if x <? y then Some target else None) with
              | Some l => Some (Some l,u) | None => Some (None,u) end
    end) by reflexivity.
  rewrite E, Z.land_diag, Z.ltb_antisym.
  destruct (y =? 0).
  - exists t. unfold t. repeat split; auto.
  - exists u. destruct (y <=? x); unfold u, t; repeat split; auto.
Qed.

(** The upper test branches on borrow before comparing the pointer
    with the last legal starting address. That first branch prevents
    a small upper bound from wrapping into a large one. *)
Lemma end_decides_at (s : machine) target n :
  let p := effective_address (mkAddress RCX (-16)) s in
  let stop := read_at S64 (bytes s) p in
  accessible S64 p s = true -> 0 < n < 2 ^ 31 ->
  decides [ins "mov" "q" [mem (-16) "rcx"; reg "rdx"];
           ins "sub" "q" [imm n; reg "rdx"]; ins0 "jb" [sym target];
           ins "cmp" "q" [reg "rdx"; reg "rax"]; ins0 "ja" [sym target]]
    s target (get_reg S64 RAX s + n <=? stop).
Proof.
  intros p stop M N hs.
  assert (F : immediate_fits S64 n = true).
  { change (fits_signed S32 n = true). rewrite fits_signed_iff.
    change (-2147483648 <= n < 2147483648). lia. }
  set (x := get_reg S64 RAX s).
  set (t := set_reg S64 RDX stop s).
  assert (L : check_step (hs O) (ins "mov" "q" [mem (-16) "rcx"; reg "rdx"]) s
                = Some (None, t)).
  { change (match step (hs O) (ILoad S64 (mkAddress RCX (-16)) RDX) s with
            | Next t' => Some (@None string,t') | _ => None end = Some (None,t)).
    cbn [step]. fold p. rewrite M. reflexivity. }
  pose proof (read_at_range S64 (bytes s) p) as R. fold stop in R.
  set (u := set_flags (hs 1%nat) (binary_flags BSub S64 stop n)
             (set_reg S64 RDX (wrap S64 (stop - n)) t)).
  assert (D : check_step (hs 1%nat) (ins "sub" "q" [imm n; reg "rdx"]) t =
              Some (None,u)).
  { assert (I : decode_line (ins "sub" "q" [imm n; reg "rdx"]) =
                Some (IBinary BSub S64 (SImm n) RDX)).
    { change (match (if immediate_fits S64 n then Some (SImm n) else None) with
              | Some a => Some (IBinary BSub S64 a RDX) | None => None end = Some (IBinary BSub S64 (SImm n) RDX)).
      now rewrite F. }
    change (match decode_line (ins "sub" "q" [imm n; reg "rdx"]) with
            | Some i => match step (hs 1%nat) i t with
                        | Next t' => Some (@None string,t') | _ => None end
            | _ => None end = Some (None,u)).
    rewrite I. cbn [step source_value binary_writes].
    assert (T : get_reg S64 RDX t = stop).
    { unfold get_reg, t. rewrite regs_set_reg_64, wrap_wrap, wrap_small by exact R. reflexivity. }
    rewrite T, (wrap_small S64 n) by (change (0 <= n < 18446744073709551616); lia).
    reflexivity. }
  assert (K : check_keeps s u).
  { unfold u,t. split; [reflexivity|]. split; [reflexivity|].
    intros r Hr. cbn [set_flags regs set_reg]. now rewrite gpr_eqb_neq by exact Hr. }
  cbn [run_check]. rewrite L, D.
  set (y := get_reg S64 RDX u).
  set (v := set_flags (hs 3%nat) (binary_flags BCmp S64 x y) u).
  change (exists w, (match (if stop <? n then Some target else None) with
     | Some l => Some (Some l,u)
     | None => match (if negb ((x <? y) || (wrap S64 (x-y) =? 0)) then Some target else None)
               with Some l => Some (Some l,v) | None => Some (None,v) end end)
      = Some ((if x + n <=? stop then None else Some target), w) /\ check_keeps s w).
  destruct (stop <? n) eqn:E.
  - apply Z.ltb_lt in E. exists u. split; [|exact K].
    pose proof (get_reg_range S64 RAX s). fold x in H.
    rewrite (proj2 (Z.leb_gt (x+n) stop) (ltac:(lia))). reflexivity.
  - apply Z.ltb_ge in E. exists v. split; [|exact K].
    rewrite unsigned_above by apply get_reg_range.
    assert (Y : y = stop - n).
    { unfold y, get_reg, u. cbn [set_flags regs]. rewrite regs_set_reg_64, !wrap_wrap.
      apply wrap_small. lia. }
    assert (C : (x <=? y) = (x + n <=? stop)).
    { apply eq_true_iff_eq. rewrite !Z.leb_le. lia. }
    rewrite C. destruct (x+n <=? stop); reflexivity.
Qed.

(** The IR gives the end word an address sixteen bytes below
    the lower bound. We use that address once the object layout
    rules out wraparound in the header displacement. *)
Lemma end_decides (s : machine) target n :
  let base := get_reg S64 RCX s in
  let p := base - 16 in
  let stop := read_at S64 (bytes s) p in
  16 <= base -> accessible S64 p s = true -> 0 < n < 2 ^ 31 ->
  decides [ins "mov" "q" [mem (-16) "rcx"; reg "rdx"];
           ins "sub" "q" [imm n; reg "rdx"]; ins0 "jb" [sym target];
           ins "cmp" "q" [reg "rdx"; reg "rax"]; ins0 "ja" [sym target]]
    s target (get_reg S64 RAX s + n <=? stop).
Proof.
  intros base p stop B. pose proof (end_decides_at s target n) as Test.
  assert (Addr : effective_address (mkAddress RCX (-16)) s = p).
  { apply (header_displacement s 16). unfold base in B. lia. }
  cbn zeta in Test. now rewrite Addr in Test.
Qed.

(** ## Relating an object header to an IR region

    A [[capability]] supplies the address of the first byte of an
    object. The preceding sixteen bytes hold its upper bound and the
    word containing its flags. Freeing the object sets its upper
    bound to its base and sets the free flag. *)

(** The lower half check distinguishes a live object from one that
    has already been freed. *)
Definition live_bit (r : region) : bool :=
  match r_life r with Live => true | Freed => false end.

(** The header must be readable, and the two words must describe
    the same region as the IR. The lower bound fits in a positive
    signed register because the runtime places objects below 2^48. *)
Record header_at (s : machine) (base : Z) (r : region) (ro : bool) : Prop := {
  lower_reg : get_reg S64 RCX s = base;
  lower_range : 16 <= base < 2 ^ 48;
  end_mapped : accessible S64 (base - 16) s = true;
  end_word : read_at S64 (bytes s) (base - 16) = r_end r;
  flags_mapped : accessible S8 (base - 2) s = true;
  free_flag : Z.testbit (read_at S8 (bytes s) (base - 2)) 2 = negb (live_bit r);
  readonly_flag : Z.testbit (read_at S8 (bytes s) (base - 2)) 1 = ro;
  freed_end : r_life r = Freed -> r_end r = base;
  (** The runtime aligns every object. A shadow slot uses an odd word
      to mark a tagged box, so a direct [[lower]] must be even. This
      strengthens both [ready] for the caller's objects and [honest]
      for the headers that runtime calls supply. *)
  lower_even : base mod 2 = 0;
  (** A function object can look like an empty read-only data object.
      Its type occupies bits 55 through 58 of the [[aux]] word, so
      the flag byte alone cannot distinguish the two. *)
  aux_mapped : accessible S64 (base - 8) s = true;
  data_tag : Z.land (read_at S64 (bytes s) (base - 8)) special_type_mask <> function_bits
}.

(** The runtime can replace the low six bytes with an array address.
    Only the remaining two bytes contribute to the type. *)
Lemma type_bits low high : 0 <= low < 2^48 ->
  Z.land (low + 2^48 * high) special_type_mask = Z.land (2^48 * high) special_type_mask.
Proof.
  intro Range.
  change special_type_mask with (Z.land (Z.lnot (Z.ones 48)) special_type_mask).
  rewrite !Z.land_assoc, <- !Z.ldiff_land, !Z.ldiff_ones_r, !Z.shiftr_div_pow2 by lia.
  rewrite (Z.mul_comm _ high), Z.div_add, Z.div_small, Z.div_mul by lia.
  now rewrite Z.add_0_l.
Qed.

(** Testing a one-bit mask for zero tells us whether that bit
    is clear, regardless of every other bit in the flags byte. *)
Lemma mask_clear x n :
  0 <= n -> (Z.land x (2 ^ n) =? 0) = negb (Z.testbit x n).
Proof.
  intro N. apply eq_true_iff_eq. rewrite Z.eqb_eq, negb_true_iff. split.
  - intro E. apply (f_equal (fun v => Z.testbit v n)) in E. cbn beta in E.
    now rewrite Z.land_spec, Z.pow2_bits_true, andb_true_r, Z.bits_0 in E by exact N.
  - intro E. apply Z.bits_inj. intro i. rewrite Z.land_spec, Z.pow2_bits_eqb, Z.bits_0 by exact N.
    destruct (n =? i) eqn:B; [apply Z.eqb_eq in B; subst; now rewrite E|apply andb_false_r].
Qed.

(** Mask four selects the free flag alone. *)
Lemma free_mask s base r ro (H : header_at s base r ro) :
  (Z.land (read_at S8 (bytes s) (base - 2)) 4 =? 0) = live_bit r.
Proof.
  rewrite (mask_clear _ 2) by lia. rewrite (free_flag _ _ _ _ H). apply negb_involutive.
Qed.

(** Mask six rejects both a dead object and a live read-only object. *)
Lemma write_mask s base r ro (H : header_at s base r ro) :
  (Z.land (read_at S8 (bytes s) (base - 2)) 6 =? 0) = (live_bit r && negb ro).
Proof.
  change 6 with (Z.lor 4 2). rewrite Z.land_lor_distr_r.
  apply eq_true_iff_eq. rewrite Z.eqb_eq, Z.lor_eq_0_iff, andb_true_iff.
  rewrite <- !Z.eqb_eq, (free_mask _ _ _ _ H).
  rewrite (mask_clear _ 1) by lia. now rewrite (readonly_flag _ _ _ _ H).
Qed.

(** Checks do not change the header or the register that locates it. *)
Lemma header_kept s t base r ro :
  check_keeps s t -> header_at s base r ro -> header_at t base r ro.
Proof.
  intros [B [M R]] H. destruct H. constructor; try assumption.
  - unfold get_reg. now rewrite R by discriminate.
  - unfold accessible in *. now rewrite M.
  - now rewrite B.
  - unfold accessible in *. now rewrite M.
  - now rewrite B.
  - now rewrite B.
  - unfold accessible in *. now rewrite M.
  - now rewrite B.
Qed.

(** The comparison with the upper bound rules out a freed object
    whenever the address is at or above the base and the size is positive.
    A write also has to test the read-only flag. *)
Lemma upper_decides s base r ro k target :
  header_at s base r ro ->
  base <= get_reg S64 RAX s -> 0 < ck_size k < 2 ^ 31 ->
  decides (upper_check k target) s target
    ((get_reg S64 RAX s + ck_size k <=? r_end r) && negb (ck_write k && ro)).
Proof.
  intros H B N. unfold upper_check. apply decides_app.
  - pose proof (end_decides s target (ck_size k)) as D.
    cbn zeta in D. rewrite (lower_reg _ _ _ _ H), (end_word _ _ _ _ H) in D.
    apply D; [apply (lower_range _ _ _ _ H)|apply (end_mapped _ _ _ _ H)|exact N].
  - intros E t K. pose proof (header_kept _ _ _ _ _ K H) as T.
    destruct (ck_write k).
    + pose proof (flags_decide t 6 target (or_intror eq_refl)) as F.
      cbn zeta in F. rewrite (lower_reg _ _ _ _ T), (write_mask _ _ _ _ T) in F.
      assert (L : live_bit r = true).
      { unfold live_bit. destruct (r_life r) eqn:J; [reflexivity|].
        apply Z.leb_le in E. rewrite (freed_end _ _ _ _ T J) in E. lia. }
      rewrite L in F. apply F; [pose proof (lower_range _ _ _ _ H); lia|apply (flags_mapped _ _ _ _ T)].
    + intro hs. exists t. repeat split; auto.
Qed.

(** A lower half check has no upper comparison that could catch a
    freed object. It tests the free flag even on a read. *)
Lemma lower_flags_decide s base r ro (write : bool) target :
  header_at s base r ro ->
  decides [ins "test" "b" [imm (if write then 6 else 4); mem (-2) "rcx"];
           ins0 "jnz" [sym target]] s target (live_bit r && negb (write && ro)).
Proof.
  intros H. destruct write.
  - pose proof (flags_decide s 6 target (or_intror eq_refl)) as F.
    cbn zeta in F. rewrite (lower_reg _ _ _ _ H), (write_mask _ _ _ _ H) in F.
    apply F; [pose proof (lower_range _ _ _ _ H); lia|apply (flags_mapped _ _ _ _ H)].
  - pose proof (flags_decide s 4 target (or_introl eq_refl)) as F.
    cbn zeta in F. rewrite (lower_reg _ _ _ _ H), (free_mask _ _ _ _ H) in F.
    cbn [andb negb]. rewrite andb_true_r.
    apply F; [pose proof (lower_range _ _ _ _ H); lia|apply (flags_mapped _ _ _ _ H)].
Qed.

(** A check ends with the alignment test if every earlier condition
    passed. The address register still contains the original pointer. *)
Lemma finish_check s ls target pass al :
  al = 1 \/ al = 2 \/ al = 4 \/ al = 8 ->
  decides ls s target pass ->
  decides (ls ++ align_check al target) s target (pass && (get_reg S64 RAX s mod al =? 0)).
Proof.
  intros A D. apply decides_app; [exact D|].
  intros _ t [_ [_ R]]. unfold get_reg. rewrite <- (R RAX) by discriminate.
  apply alignment_decides, A.
Qed.

(** ## Agreement with the IR

    The IR reports the cause of a [[trap]]. The machine code shares
    a failure block across causes, so these results distinguish a
    successful check from a jump to that block. They leave the
    diagnosis inside the failure block to a separate proof. *)

(** A check uses a positive byte count that fits the immediate field
    of a 64-bit subtraction and an alignment that the emitter supports. *)
Definition supported_check (n al : Z) :=
  0 < n < 2 ^ 31 /\ (al = 1 \/ al = 2 \/ al = 4 \/ al = 8).

(** A null lower bound must branch before any header load. The
    proof requires no mapped memory at all. *)
Theorem null_check_fails cx k s :
  get_reg S64 RCX s = 0 ->
  decides (access_check cx k) s (check_fail_label cx k) false.
Proof.
  intro H. unfold access_check.
  apply (decides_app _ _ _ _ false true); [|discriminate].
  pose proof (base_decides s (check_fail_label cx k)) as D.
  rewrite H in D. exact D.
Qed.

(** An object capability names its region by its base address.
    A read-only capability uses the same address with fewer [[rights]]. *)
Definition object_cap (base : Z) (ro : bool) := if ro then Ro base else Obj base.

(** A successful check returns the unit value. A trap takes the
    failure branch. Any other result lies outside this correspondence. *)
Definition access_decision (answer : option (res unit)) : option bool :=
  match answer with
  | Some (RVal _) => Some true
  | Some (RTrap _) => Some false
  | _ => None
  end.

(** The full check takes exactly the branch predicted by [access_res].
    It reads the header of the region that the IR finds by its base
    address and preserves the address for the following access. *)
Theorem access_check_correct cx s m base r ro n rights al :
  let k := mkKind n (rights_write rights) al in
  let a := get_reg S64 RAX s in
  header_at s base r ro -> object_region base (m_regions m) = Some r ->
  supported_check n al ->
  exists pass,
    access_decision (access_res m a (object_cap base ro) n rights al) = Some pass /\
    decides (access_check cx k) s (check_fail_label cx k) pass.
Proof.
  intros k a H R [N A].
  exists ((base <=? a) && (a + n <=? r_end r) &&
          negb (rights_write rights && ro) && (a mod al =? 0)).
  split.
  - destruct ro, rights; unfold access_res, object_cap, cap_access_res; rewrite R;
      destruct ((base <=? a) && (a + n <=? r_end r)); unfold readonly_access_res, aligned_res;
      destruct (a mod al =? 0); reflexivity.
  - unfold access_check. rewrite app_assoc. apply finish_check; [exact A|].
    rewrite <- andb_assoc. apply decides_app.
    + pose proof (base_decides s (check_fail_label cx k)) as D.
      assert (B : (base =? 0) = false) by (apply Z.eqb_neq; pose proof (lower_range _ _ _ _ H); lia).
      rewrite (lower_reg _ _ _ _ H), B in D. exact D.
    + intros E t K. apply Z.leb_le in E.
      assert (P : a = get_reg S64 RAX t) by
        (unfold a, get_reg; rewrite (proj2 (proj2 K)) by discriminate; reflexivity).
      rewrite P in E |- *. apply (upper_decides t base r ro k); [|assumption|assumption].
      eapply header_kept; eassumption.
Qed.

(** The signed comparison reads the lower bound as a positive number
    and the address as a signed 64-bit offset from zero. *)
Lemma lower_reading s base r ro :
  header_at s base r ro ->
  let a := get_reg S64 RAX s in
  signed_at S64 (get_reg S64 RCX s) = base /\
  signed_at S64 a = (if 2 ^ 63 <=? a then a - 2 ^ 64 else a).
Proof.
  intros H a. rewrite (lower_reg _ _ _ _ H).
  pose proof (lower_range _ _ _ _ H) as R.
  split.
  - rewrite <- (signed_at_wrap S64 base). apply signed_at_of_fits.
    rewrite fits_signed_iff. change (-9223372036854775808 <= base < 9223372036854775808). lia.
  - unfold signed_at, sign_bit. rewrite wrap_small by apply get_reg_range. reflexivity.
Qed.

(** The validator establishes the bound that a half check omits.
    For the upper half we use the earlier lower bound to rule out
    a write below the base of a freed object. The lower half tests
    the free flag itself and needs no such assumption. *)
Theorem half_check_correct cx s m base r ro side n rights al :
  let k := mkKind n (rights_write rights) al in
  let a := get_reg S64 RAX s in
  header_at s base r ro -> object_region base (m_regions m) = Some r ->
  supported_check n al -> (side = Upper -> base <= a) ->
  exists pass,
    Ops.half_passes side m a n (object_cap base ro) rights al = Some (Some pass) /\
    decides (heap_check cx (HalfCheck side 0 n rights al) k) s (check_fail_label cx k) pass.
Proof.
  intros k a H R [N A] B.
  exists (Ops.half_bound side a n base (r_end r) (r_life r)
          && negb (rights_write rights && ro) && (a mod al =? 0)).
  split.
  - destruct ro, rights; unfold Ops.half_passes, object_cap; rewrite R; reflexivity.
  - unfold heap_check. apply finish_check; [exact A|].
    destruct side.
    + apply (upper_decides s base r ro k); auto.
    + destruct (lower_reading _ _ _ _ H) as [L P]. fold a in P.
      assert (E : Ops.half_bound Lower a n base (r_end r) (r_life r) =
                  ((signed_at S64 (get_reg S64 RCX s) <=? signed_at S64 a) && live_bit r)).
      { rewrite L, P. unfold Ops.half_bound, live_bit.
        destruct (r_life r); [rewrite andb_true_r|rewrite andb_false_r]; reflexivity. }
      rewrite E, <- andb_assoc.
      apply (decides_app [ins "cmp" "q" [reg "rcx"; reg "rax"];
                          ins0 "jl" [sym (check_fail_label cx k)]]
                         [ins "test" "b" [imm (if ck_write k then 6 else 4); mem (-2) "rcx"];
                          ins0 "jnz" [sym (check_fail_label cx k)]]).
      * apply lower_decides.
      * intros _ t K. apply (lower_flags_decide t base r ro (ck_write k)).
        eapply header_kept; eassumption.
Qed.

(** ## Reusing an earlier access

    The earlier access may have succeeded before a call to `free`.
    The IR proof [Renew.half_access] allows the object to have died
    since then. We use its conclusion to compare the emitted half
    check directly with a full check in the current memory. *)

(** The validator limits the distance between the two addresses.
    An upper half check moves forward by less than the distance
    from a user address to the end of the machine address space. *)
Lemma known_lower m base ro old span prior align a n delta :
  access_res m (raw_address old 0) (object_cap base ro) span prior align = Some ok ->
  Runtime.objects_fit (m_regions m) ->
  a mod 2 ^ 64 = (old + delta) mod 2 ^ 64 ->
  0 < span -> Validate.half_known Upper 0 n delta 0 span = true ->
  base <= raw_address a 0.
Proof.
  intros P Fit D S K.
  rewrite (Renew.half_address _ _ _ 0 0 D).
  unfold Validate.half_known, Validate.near_offset in K. cbv zeta in K.
  repeat rewrite andb_true_iff in K.
  destruct K as [[[[ _ E] _] _] B]. apply Z.leb_le in E, B.
  unfold access_res, object_cap, cap_access_res in P.
  destruct ro; destruct (object_region base (m_regions m)) as [reg|] eqn:R;
    try discriminate P;
    destruct ((base <=? raw_address old 0) && (raw_address old 0 + span <=? r_end reg)) eqn:L;
    try discriminate P;
    apply andb_true_iff in L as [L U]; apply Z.leb_le in L,U;
    destruct (Fit _ _ R); rewrite Z.mod_small; lia.
Qed.

(** Once an earlier access covers the omitted bound, the emitted
    half check and a full IR check make the same decision. They may
    both fail even though the earlier check succeeded. *)
Theorem half_check_matches_access cx s before m base r ro side n rights al
    old span prior align delta :
  let k := mkKind n (rights_write rights) al in
  let a := get_reg S64 RAX s in
  let c := object_cap base ro in
  header_at s base r ro -> object_region base (m_regions m) = Some r ->
  supported_check n al ->
  access_res before (raw_address old 0) c span prior align = Some ok ->
  Runtime.objects_fit (m_regions before) -> Identity.persists before m ->
  Runtime.freed_empty (m_regions m) ->
  a mod 2 ^ 64 = (old + delta) mod 2 ^ 64 ->
  0 < span -> Validate.half_known side 0 n delta 0 span = true ->
  exists pass,
    access_decision (access_res m a c n rights al) = Some pass /\
    decides (heap_check cx (HalfCheck side 0 n rights al) k) s (check_fail_label cx k) pass.
Proof.
  intros k a c H R N P Fit Stay Empty D S K.
  assert (W : raw_address a 0 = a).
  { unfold raw_address. rewrite Z.add_0_r. apply Z.mod_small. apply get_reg_range. }
  assert (B : side = Upper -> base <= a).
  { intros ->. rewrite <- W. exact (known_lower _ _ _ _ _ _ _ _ _ _ P Fit D S K). }
  destruct (half_check_correct cx s m base r ro side n rights al H R N B)
    as [pass [T Run]].
  exists pass. split; [|exact Run].
  pose proof (Renew.half_access before m c old a 0 span prior align tt side 0 n rights
              al delta (mkPtr a c)) as A.
  rewrite !Z.sub_0_r, W in A.
  destruct (A P Fit Stay Empty D S (proj1 (proj1 N)) K) as [chk [b [C [F Good]]]].
  fold a c in T. rewrite T in F. injection F as <-. rewrite C.
  specialize (Good Half). destruct chk, pass; try reflexivity; contradiction.
Qed.
