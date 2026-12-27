(** A fused access stands for two instructions in the IR. The
    first binds a checked pointer or stops with a [[trap]]. Only
    the successful path executes the [[raw-access|raw access]].
    We follow the evaluator through both instructions, including
    the binding that the machine code can omit. *)

From Stdlib Require Import ZArith List Bool Lia.
From Nanofil Require Import Term Syntax Maps Values Memory Ops Semantics.
From Nanofil Require Renew Validate.
From Backend Require Import Amd64Word Amd64Flight Amd64Reload Amd64Access.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Evaluating the check

    A [[half_check|half check]] takes a second pointer as evidence.
    The two addresses may differ. The earlier pointer must carry
    the same capability, and the earlier access must justify the
    comparison that the half check omits. *)

Definition test_inputs (e : env) p earlier (side : option bound) a c :=
  lookup p e = Some (WPtr (mkPtr a c)) /\
  match side with
  | Some _ => exists old, lookup earlier e = Some (WPtr (mkPtr old c))
  | None => True
  end.

Lemma slot_address_exact cx s p a base :
  pointer_slot cx s p a base -> raw_address a 0 = a.
Proof.
  intro P. unfold raw_address. rewrite Z.add_0_r. apply Z.mod_small.
  exact (proj1 (stored_pointer_range cx s (Tmp p) a base P)).
Qed.

Lemma operand_prior cx s m a n base c side :
  heap_operand cx s m a n base c side -> prior_access side m a c n.
Proof. intros H. destruct H; [exact I|assumption]. Qed.

(** The earlier access rules out both forms of disagreement. The
    check cannot silently accept an invalid access, and it cannot
    reject a valid one. *)
Lemma half_check_result m a c n rights al side result :
  raw_address a 0 = a -> 0 < n -> prior_access (Some side) m a c n ->
  access_res m a c n rights al = Some result ->
  exists pass, half_passes side m a n c rights al = Some (Some pass) /\
    half_res result pass (WPtr (mkPtr a c)) = checked_res result (WPtr (mkPtr a c)).
Proof.
  intros W N [before [old [span [prior [align [delta [A [F [S [E [D [L K]]]]]]]]]]]] H.
  pose proof (Renew.half_access before m c old a 0 span prior align tt side 0 n rights
              al delta (mkPtr a c)) as Prior.
  rewrite !Z.sub_0_r, W in Prior.
  destruct (Prior A F S E D L N K) as [chk [pass [Access [Test Good]]]].
  rewrite H in Access. injection Access as <-. exists pass. split; [exact Test|].
  specialize (Good Half). destruct result, pass; try reflexivity; contradiction.
Qed.

Lemma test_instruction ge fr m p q earlier side a c n rights al result :
  test_inputs (fr_env fr) p earlier side a c ->
  raw_address a 0 = a -> 0 < n -> prior_access side m a c n ->
  access_res m a c n rights al = Some result ->
  inst_step ge fr m (aligned_test p q earlier side n rights al) =
    Some (bind_res q (checked_res result (WPtr (mkPtr a c))) (fr_env fr) (fr_locals fr) m).
Proof.
  intros [P E] W N Prior Access.
  destruct side as [bd|].
  - destruct E as [old E].
    destruct (half_check_result m a c n rights al bd result W N Prior Access)
      as [pass [Test Agrees]].
    cbn [aligned_test aligned_check inst_step op_arg_classes map2_option value_x].
    rewrite E, P. cbn [word_at_class op_res op_res_int ptr_addr ptr_cap].
    now rewrite Renew.cap_eqb_refl, Z.sub_0_r, W, Access, Test, Agrees.
  - cbn [aligned_test aligned_check inst_step op_arg_classes map2_option value_x].
    rewrite P. cbn [word_at_class op_res op_res_int ptr_addr ptr_cap].
    now rewrite Z.sub_0_r, W, Access.
Qed.

(** ## Two steps of the evaluator

    We start inside a basic block with no deferred fault. Instructions
    in the block keep the function, local allocations, callers and
    fuel of the surrounding configuration. *)

Definition at_code (cfg : config) b ins j e m :=
  mkConfig (mkFrame (fr_fn (c_frame cfg)) e (fr_locals (c_frame cfg))
                    None (Exec b ins j)) (c_callers cfg) m (c_fuel cfg).

(** The first step either binds q or ends the execution. A trap
    prevents the raw instruction from consuming that binding. *)
Lemma test_step ge cfg b rest j e m p q earlier side a c n rights al result :
  test_inputs e p earlier side a c ->
  raw_address a 0 = a -> 0 < n -> prior_access side m a c n ->
  access_res m a c n rights al = Some result ->
  step ge (at_code cfg b (aligned_test p q earlier side n rights al :: rest) j e m) =
    match result with
    | RVal _ => Next (at_code cfg b rest j (put q (WPtr (mkPtr a c)) e) m)
    | RTrap why => Done (Trap why)
    | RUnchecked why => Done (Unchecked why)
    end.
Proof.
  intros P W N Prior Access.
  cbn [step at_code c_frame c_mem fr_at fr_doomed].
  rewrite (test_instruction ge _ m p q earlier side a c n rights al result)
    by (assumption || exact P).
  destruct result, side; reflexivity.
Qed.

Definition two_steps ge start :=
  match step ge start with
  | Next middle => step ge middle
  | result => result
  end.

(** On success the raw instruction sees exactly the pointer that
    was checked. On failure its operands need not exist. *)
Lemma checked_steps ge cfg b rest j e m p q earlier side a c n rights al result raw :
  test_inputs e p earlier side a c ->
  raw_address a 0 = a -> 0 < n -> prior_access side m a c n ->
  access_res m a c n rights al = Some result ->
  two_steps ge (at_code cfg b (aligned_test p q earlier side n rights al :: raw :: rest) j e m) =
    match result with
    | RVal _ => step ge (at_code cfg b (raw :: rest) j (put q (WPtr (mkPtr a c)) e) m)
    | RTrap why => Done (Trap why)
    | RUnchecked why => Done (Unchecked why)
    end.
Proof.
  intros P W N Prior Access. unfold two_steps.
  rewrite (test_step ge cfg b (raw :: rest) j e m p q earlier side a c n rights al result
             P W N Prior Access).
  destruct result; reflexivity.
Qed.

(** ## The raw pointer operations

    The ordinary and atomic protocols have the same IR result in
    the single-threaded evaluator. The native code has to implement
    that result through different sequences of instructions. *)

Lemma load_pointer_step ge cfg b rest j e m q a c d es x :
  raw_address a 0 = a ->
  access_res m a c 8 Read 8 = Some ok ->
  pointer_load_effects m a es = Some x ->
  let e' := put q (WPtr (mkPtr a c)) e in
  step ge (at_code cfg b (Let d P (RawLoadPointer 0 es) [Tmp q] :: rest) j e' m) =
    Next (at_code cfg b rest j (put d (WPtr x) e') m).
Proof.
  intros W A Load e'. unfold e'.
  cbn [step at_code c_frame c_mem fr_at fr_doomed inst_step fr_env fr_locals
       op_arg_classes map2_option value_x].
  rewrite lookup_put_name, term_eqb_refl.
  cbn [word_at_class op_res op_res_int ptr_addr ptr_cap].
  now rewrite W, A, Load.
Qed.

Lemma store_pointer_step ge cfg b rest j e m q a c v es x m' :
  raw_address a 0 = a ->
  access_res m a c 8 Write 8 = Some ok ->
  pointer_store_effects a x m es = Some m' ->
  let e' := put q (WPtr (mkPtr a c)) e in
  value_x ge e' P v = Some (WPtr x) ->
  step ge (at_code cfg b (RawStorePointer 0 v (Tmp q) es :: rest) j e' m) =
    Next (at_code cfg b rest j e' m').
Proof.
  intros W A Store e' V.
  cbn [step at_code c_frame c_mem fr_at fr_doomed inst_step fr_env fr_locals].
  rewrite V. unfold e'. cbn [value_x]. rewrite lookup_put_name, term_eqb_refl.
  cbn [word_at_class ptr_addr ptr_cap]. now rewrite W, A, Store.
Qed.
