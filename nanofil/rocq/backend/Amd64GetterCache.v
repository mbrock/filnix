(** We check the two words a [[getter]] reads on
    its fast path. The linker resolves the cache and
    the object separately. Each cached word must point
    just past the linked header, even if the current
    return registers hold unrelated values.

    A pair of zero words requires initialization. We
    restrict this proof to caches that the runtime
    has already filled. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Checks Amd64Flow Amd64Procedure Amd64GetterLayout.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(** ## Cache contents

    The loaded address and lower bound use distinct
    words. We require both mappings and both values
    so a partially published cache cannot supply a
    [[capability]]. *)

Record warm_cache d rt gp base s : Prop := {
  cache_resolved : symbol_address rt (local_cache d) = Some gp;
  object_resolved : symbol_address rt (local_object d) = Some (base-16);
  cache_range : 0 <= gp /\ gp+16 <= size_modulus S64;
  object_range : 16 <= base < 2 ^ 48;
  cache_left_mapped : accessible S64 gp s = true;
  cache_right_mapped : accessible S64 (gp+8) s = true;
  cache_left : read_at S64 (bytes s) gp = base;
  cache_right : read_at S64 (bytes s) (gp+8) = base
}.

Definition warm_test d rt gp base s :=
  match symbol_address rt (local_cache d), symbol_address rt (local_object d) with
  | Some cache, Some obj =>
      (cache =? gp) && (obj =? base-16) &&
      (0 <=? gp) && (gp+16 <=? size_modulus S64) &&
      (16 <=? base) && (base <? 2 ^ 48) &&
      accessible S64 gp s && accessible S64 (gp+8) s &&
      (read_at S64 (bytes s) gp =? base) &&
      (read_at S64 (bytes s) (gp+8) =? base)
  | _, _ => false
  end.

Theorem warm_test_spec d rt gp base s :
  warm_test d rt gp base s = true <-> warm_cache d rt gp base s.
Proof.
  unfold warm_test. split.
  - destruct (symbol_address rt (local_cache d)) eqn:Cache; [|discriminate].
    destruct (symbol_address rt (local_object d)) eqn:Obj; [|discriminate].
    rewrite !andb_true_iff, !Z.eqb_eq, !Z.leb_le, Z.ltb_lt.
    intros [[[[[[[[[-> ->] G] G'] B] B'] M] N] L] R]. now constructor.
  - intros [Cache Obj [G G'] [B B'] M N L R]. rewrite Cache, Obj.
    rewrite !andb_true_iff, !Z.eqb_eq, !Z.leb_le, Z.ltb_lt. tauto.
Qed.

Lemma warm_value d rt gp base s :
  warm_cache d rt gp base s -> wrap S64 base = base /\ base <> 0.
Proof.
  intro Warm. pose proof (object_range _ _ _ _ _ Warm).
  split; [apply wrap_small; change (size_modulus S64) with (2 ^ 64)|]; lia.
Qed.

Lemma warm_stable d rt gp base s t :
  warm_cache d rt gp base s -> mapped t = mapped s ->
  (forall x, gp <= x < gp + 16 -> bytes t x = bytes s x) ->
  warm_cache d rt gp base t.
Proof.
  intros [G O R B M N L U] Map Keep.
  constructor; try assumption.
  - unfold accessible. now rewrite Map.
  - unfold accessible. now rewrite Map.
  - rewrite <- L. apply read_at_agree. cbn. intros. apply Keep. lia.
  - rewrite <- U. apply read_at_agree. cbn. intros. apply Keep. lia.
Qed.

(** ## Executing the two loads

    The machine resolves the RIP-relative operands
    and checks each mapping when it executes the
    corresponding move. We can now compute the
    results of both moves for any initial registers. *)

Lemma cache_address_step d rt gp base s h :
  warm_cache d rt gp base s ->
  procedure_step rt h (ins "mov" "q" [rip (local_cache d);reg "rax"]) s =
    Some (Continue None, set_reg S64 RAX base s).
Proof.
  intros [G _ [A B] _ M _ L _].
  assert (Range : (0 <=? gp) && (0 <=? 0) && (gp+0+8 <=? size_modulus S64) = true)
    by (rewrite !andb_true_iff, !Z.leb_le; lia).
  cbn [ins rip reg procedure_step rip_word]. unfold linked_word.
  now rewrite G, Range, Z.add_0_r, M, L.
Qed.

Lemma cache_lower_step d rt gp base s h :
  warm_cache d rt gp base s ->
  procedure_step rt h (ins "mov" "q" [rip_plus (local_cache d) 8;reg "rdx"]) s =
    Some (Continue None, set_reg S64 RDX base s).
Proof.
  intros [G _ [A B] _ _ M _ L].
  assert (Range : (0 <=? gp) && (0 <=? 8) && (gp+8+8 <=? size_modulus S64) = true)
    by (rewrite !andb_true_iff, !Z.leb_le; lia).
  cbn [ins rip_plus reg procedure_step rip_word]. unfold linked_word.
  now rewrite G, Range, M, L.
Qed.

Definition cache_pair base s := set_reg S64 RDX base (set_reg S64 RAX base s).

Definition cache_test base s h := set_flags h (binary_flags BTest S64 base base) s.

Lemma cache_test_address d rt gp base s h :
  warm_cache d rt gp base s ->
  let v := cache_pair base s in
  procedure_step rt h (ins "test" "q" [reg "rax";reg "rax"]) v =
    Some (Continue None, cache_test base v h).
Proof.
  intros Warm v. pose proof (warm_value _ _ _ _ _ Warm) as [W _].
  assert (Value : get_reg S64 RAX v = base).
  { unfold v, cache_pair. rewrite get_set_reg_other by discriminate.
    now rewrite get_set_reg_same by reflexivity. }
  change (Some (Continue None, cache_test (get_reg S64 RAX v) v h) = Some (Continue None, cache_test base v h)).
  now rewrite Value.
Qed.

Lemma cache_test_lower d rt gp base s h first :
  warm_cache d rt gp base s ->
  let v := cache_test base (cache_pair base s) first in
  procedure_step rt h (ins "test" "q" [reg "rdx";reg "rdx"]) v =
    Some (Continue None, cache_test base v h).
Proof.
  intros Warm v. pose proof (warm_value _ _ _ _ _ Warm) as [W _].
  assert (Value : get_reg S64 RDX v = base).
  { unfold v, cache_test, cache_pair. rewrite get_reg_set_flags.
    now rewrite get_set_reg_same by reflexivity. }
  change (Some (Continue None, cache_test (get_reg S64 RDX v) v h) = Some (Continue None, cache_test base v h)).
  now rewrite Value.
Qed.

Lemma cache_nonzero rt base s h first name :
  base <> 0 ->
  let v := cache_test base s first in
  procedure_step rt h (ins0 "jz" [sym name]) v = Some (Continue None,v).
Proof.
  intros Nonzero v.
  change (Some (Continue (if Z.land base base =? 0 then Some name else None),v) = Some (Continue None,v)).
  rewrite Z.land_diag, (proj2 (Z.eqb_neq _ _) Nonzero). reflexivity.
Qed.
