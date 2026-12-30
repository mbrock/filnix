(** At any call to the end helper the start helper must have acquired
    the lock. We follow all local steps from the getter entry, including
    both cache branches and all choices of undefined flags. *)
From Stdlib Require Import List Bool String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRep SelectRuntime SelectCrossEdge
  Amd64GetterCache Amd64GetterCold Amd64AuditRegisters Amd64AuditTransfer SelectCold SelectReturn
  FunctionImage ViewFiles ViewCold LockHeap LockPublish LockHelpers.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Definition at_line p := nth p (listing dst) (ins0 "ud2" []).
Definition guard v := bytes v 40 = 1 /\ word_at v 16 = 0 /\ word_at v 24 = 0 /\ 80 <= stack v.
Inductive path : nat -> machine -> Prop :=
| label p v name : nth_error (listing dst) p = Some (Label (LSym name)) -> path (S p) v -> path p v
| instruction p v : (forall name, at_line p = Label (LSym name) -> False) ->
    (at_line p = ins0 "call" [plt end_name] -> guard v) ->
    (forall h k t, file_step (layout dst) h p (at_line p) v = Some (Go k,t) -> path k t) -> path p v.
Local Ltac line := apply instruction; [discriminate|discriminate|intros h k t Step].
Local Ltac advance_to pc v := match goal with E : _ = Some (Go ?q,?u) |- _ =>
  change (Some (Go pc,v) = Some (Go q,u)) in E; injection E as <- <- end.
Lemma leave p v : at_line p = ins0 "ret" [] -> word_at v (stack v) = 50184 -> path p v.
Proof.
  intros At Ret. apply instruction; rewrite At; try discriminate. intros h k t Step.
  destruct (accessible S64 (stack v) v) eqn:M.
  - change (caller_pc v = 50184) in Ret. rewrite (pop_address _ _ _ _ M),Ret in Step. discriminate.
  - unfold file_step in Step. cbn [ins0 local_call helper_form is_ret extra_decode procedure_step] in Step.
    unfold stack in M. rewrite M in Step. discriminate.
Qed.
Lemma restore v : word_at v (wrap S64 (stack v+8)) = 50184 -> path 170 v.
Proof.
  intro Ret. eapply label; [reflexivity|]. line.
  change ((if accessible S64 (stack v) v then Some (Go 172,popped v) else None) = Some (Go k,t)) in Step.
  destruct (accessible _ _ _); [|discriminate]. injection Step as <- <-. clear h.
  line. advance_to 173%nat (set_reg S64 RAX 64 (popped v)). clear h.
  line. advance_to 174%nat (SelectCold.answer v 64). apply leave; [reflexivity|].
  unfold stack,SelectCold.answer,popped. rewrite !get_set_reg_other by discriminate. rewrite get_set_reg_same by reflexivity.
  exact Ret.
Qed.

Lemma release v : guard v -> reg64_at v RDI = 128 -> word_at v (wrap S64 (stack v+8)) = 50184 ->
  stack v+8 < size_modulus S64 -> path 169 v.
Proof.
  intros Guard R Ret B. apply instruction; [discriminate|auto|]. intros h k t Step.
  change (at_line 169) with (ins0 "call" [plt end_name]) in Step.
  rewrite external_plt in Step by (reflexivity || discriminate).
  change (helper_result (rt dst) 169 end_name v = Some (Go k,t)) in Step.
  unfold helper_result,rt in Step. cbn [call_helper] in Step. rewrite R in Step. injection Step as <- <-.
  apply restore. change (word_at (finish v) (wrap S64 (stack v+8)) = 50184).
  destruct Guard as (_ & _ & _ & Low). rewrite wrap_small in Ret |- * by lia.
  now rewrite (proj1 (word _ _ (finishes v) (stack v+8) ltac:(lia))).
Qed.
Lemma acquire v : reg64_at v RBX = reg64_at v RDI -> word_at v (wrap S64 (stack v+8)) = 50184 -> path 165 v.
Proof.
  intros BX Ret. line.
  change (at_line 165) with (ins0 "call" [plt begin_name]) in Step.
  rewrite external_plt in Step by (reflexivity || discriminate).
  change (helper_result (rt dst) 165 begin_name v = Some (Go k,t)) in Step.
  unfold helper_result in Step. change (call_helper (rt dst) begin_name v) with (if allowed v then Some (start v) else None) in Step.
  destruct (allowed v) eqn:A; [|discriminate]. injection Step as <- <-. clear h.
  destruct (allowed_facts _ A) as (R & _ & X & Y & _ & Low & _).
  assert (B : stack v+8 < size_modulus S64) by (unfold allowed in A; rewrite !andb_true_iff,Z.ltb_lt in A; tauto).
  line. advance_to 167%nat (init_test h (start v)). rename h into first.
  line. advance_to 168%nat (init_test first (start v)). clear h.
  line. advance_to 169%nat (pass_thread (init_test first (start v))).
  eapply release.
  - split; [reflexivity|]. split; [exact X|]. split; [exact Y|exact Low].
  - rewrite restore_thread. exact (eq_trans BX R).
  - change (word_at (start v) (wrap S64 (stack v+8)) = 50184). rewrite wrap_small in Ret |- * by lia.
    now rewrite (proj1 (word _ _ (starts v) (stack v+8) ltac:(lia))).
  - exact B.
Qed.

Lemma save v : word_at v (stack v) = 50184 -> path 161 v.
Proof.
  intro Ret. line. set (p := wrap S64 (stack v-8)). set (x := push_address v (reg64_at v RBX)).
  change ((if accessible S64 p v then Some (Go 162,x) else None) = Some (Go k,t)) in Step.
  destruct (accessible _ _ _); [|discriminate]. injection Step as <- <-. clear h.
  line. set (y := set_reg S64 RBX (reg64_at v RDI) x). advance_to 163%nat y. clear h.
  line. advance_to 164%nat (set_reg S64 RDX 16 y). clear h.
  line. advance_to 165%nat (begin_args pair v). apply acquire.
  - unfold begin_args,reg64_at,push_address. rewrite !get_set_reg_other by discriminate.
    rewrite get_set_reg_same by reflexivity. apply wrap_small,get_reg_range.
  - unfold stack,begin_args,push_address. rewrite !get_set_reg_other by discriminate.
    rewrite get_set_reg_same by reflexivity. rewrite wrap_wrap,wrap_add_l,Z.sub_add,(wrap_small S64 (stack v)) by apply get_reg_range.
    change (read_at S64 (write_at S64 (bytes v) p (reg64_at v RBX)) (stack v) = 50184).
    rewrite read_write_at_apart; [exact Ret|]. change (stack v+8 <= p \/ p+8 <= stack v).
    pose proof (get_reg_range S64 RSP v) as Bound. fold (stack v) in Bound.
    unfold p. destruct (Z_le_dec 8 (stack v)).
    + right. rewrite wrap_small by lia. lia.
    + left. rewrite <- (wrap_add_modulus S64 _ 1). assert (Big : 16 < size_modulus S64) by (vm_compute; easy).
      rewrite wrap_small by lia. lia.
Qed.
Lemma enter v : word_at v (stack v) = 50184 -> path 153 v.
Proof.
  intro Ret. line. set (x := set_reg S64 RAX (word_at v 16) v).
  change ((if accessible S64 16 v then Some (Go 154,x) else None) = Some (Go k,t)) in Step.
  destruct (accessible _ _ _); [|discriminate]. injection Step as <- <-. clear h.
  line. set (y := set_reg S64 RDX (word_at x 24) x).
  change ((if accessible S64 24 x then Some (Go 155,y) else None) = Some (Go k,t)) in Step.
  destruct (accessible _ _ _); [|discriminate]. injection Step as <- <-. clear h.
  line. set (z := cache_test (get_reg S64 RAX y) y h). advance_to 156%nat z. rename h into first.
  line. set (a := get_reg S64 RAX y).
  change (option_map (fun j => (Go j,z)) (next_pc (listing dst) 156 (if Z.land a a =? 0 then Some ".Lpizlonated_g..slow" else None)) = Some (Go k,t)) in Step.
  destruct (Z.land a a =? 0); [advance_to 161%nat z; now apply save|advance_to 157%nat z]. clear h.
  line. set (u := cache_test (get_reg S64 RDX z) z h). advance_to 158%nat u. rename h into second.
  line. set (b := get_reg S64 RDX z).
  change (option_map (fun j => (Go j,u)) (next_pc (listing dst) 158 (if Z.land b b =? 0 then Some ".Lpizlonated_g..slow" else None)) = Some (Go k,t)) in Step.
  destruct (Z.land b b =? 0); [advance_to 161%nat u; now apply save|advance_to 159%nat u].
  apply leave; [reflexivity|exact Ret].
Qed.
