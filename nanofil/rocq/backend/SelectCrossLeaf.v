(** The fast entry of the leaf either stops at the stack check or
    returns through the address the caller pushed. We check every
    possible choice of the undefined flags, so the generic adapter
    cannot introduce another runtime call on this path. *)

From Stdlib Require Import List String ZArith Bool Lia.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AuditDecodeProof Amd64File
  Gimso SelectTerms SelectRep SelectRuntime SelectCrossRun.
From Backend Require SelectGetterExample.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Local Abbreviation path := (SelectGetterExample.follows target (fun p => (p <= 16)%nat) 16 20).

Lemma instruction k n pc v op suf args : (pc < 16)%nat -> nth_error listing pc = Some (Ins op suf args) ->
  (forall h, match file_step target h pc (Ins op suf args) v with
    | Some (Go j,t) => path k n j t | Some (Halt (Escaped _),_) => False | _ => True end) -> path k (S n) pc v.
Proof.
  intros I At Step. split; [lia|]. rewrite (proj2 (Nat.eqb_neq pc 16) ltac:(lia)),
    (proj2 (Nat.eqb_neq pc 20) ltac:(lia)), At. exact Step.
Qed.

Local Ltac run :=
  eapply instruction; [lia|reflexivity|];
  let h := fresh "h" in intro h;
  lazymatch goal with |- context [file_step target h ?pc ?l ?u] =>
    let decoded := eval vm_compute in (audit_decode l) in
    lazymatch decoded with Some ?op =>
      unfold file_step; cbn [local_call extra_decode helper_form is_ret];
      rewrite (audit_decode_sound callee_rt h l op u eq_refl);
      cbn [audit_step Amd64Step.step source_value binary_writes binary_value compare_size];
      try match goal with |- context [if accessible ?z ?a ?s then _ else _] =>
        destruct (accessible z a s) eqn:Access; [clear Access|first [exact I |
          unfold procedure_failure; change (audit_decode l) with (Some op);
          cbn [Amd64Step.step]; rewrite Access; exact I]] end;
      cbn [advance_file next_pc resume_pc option_map]
    end
  end.

Lemma below p d : 8 <= p < size_modulus S64 -> 8 <= d <= 24 ->
  p + 8 <= wrap S64 (p-d) \/ wrap S64 (p-d) + 8 <= p.
Proof.
  intros Range D. destruct (Z_le_dec d p).
  - right. rewrite wrap_small by lia. lia.
  - left. unfold wrap. rewrite Z.mod_eq by discriminate.
    assert ((p-d) / size_modulus S64 = -1) by (symmetry; apply Z.div_unique with (r:=size_modulus S64+p-d);
      change (size_modulus S64) with 18446744073709551616 in *; lia).
    rewrite H. change (size_modulus S64) with 18446744073709551616 in *. lia.
Qed.

Lemma label k v : path k 4 13 v -> path k 5 12 v.
Proof. intro Rest. split; [lia|exact Rest]. Qed.

Lemma leaf_all s : 8 <= stack s -> path (word_at s (stack s)) 12 5 s.
Proof.
  intro Low. assert (Range : 8 <= stack s < size_modulus S64) by (split; [exact Low|apply get_reg_range]).
  do 4 run. run. match goal with |- context [condition_holds ?cc ?fs] => destruct (condition_holds cc fs); [exact I|] end.
  do 2 run. apply label. do 3 run.
  split; [lia|]. cbn [Nat.eqb]. unfold word_at, stack in *.
  unfold effective_address. cbn [bytes mapped set_bytes set_flags set_reg address_base address_displacement].
  repeat first [rewrite get_set_reg_other by congruence | rewrite get_reg_set_flags |
    rewrite get_reg_set_bytes | rewrite get_set_reg_same by easy | rewrite wrap_wrap].
  rewrite (wrap_small S64 (get_reg S64 RSP s - 8)) by lia.
  replace (get_reg S64 RSP s - 8 + 8) with (get_reg S64 RSP s) by lia.
  rewrite (wrap_small S64 (get_reg S64 RSP s)) by apply get_reg_range.
  repeat rewrite read_write_at_apart; try reflexivity; change (Z.of_nat (size_bytes S64)) with 8.
  all: first [lia | replace (get_reg S64 RSP s - 8 + -8) with (get_reg S64 RSP s - 16) by lia; apply below; lia
                  | replace (get_reg S64 RSP s - 8 + -16) with (get_reg S64 RSP s - 24) by lia; apply below; lia].
Qed.

Lemma no_helper c pc l name v : call_label c = SelectStubExample.impl -> 8 <= stack (call_machine c) ->
  returns_outside target c -> amd64_reaches target c pc v -> nth_error listing pc = Some l ->
  helper_form l <> ins0 "call" [plt name].
Proof.
  intros Name Low Outside Reach Here Form.
  assert (Inside : (pc <= 16)%nat).
  { refine (SelectGetterExample.getter_only target (fun p => (p <= 16)%nat) 16 20 c 12 pc v
      _ eq_refl eq_refl (leaf_all _ Low) Outside Reach). now rewrite Name. }
  assert (NoneHere : forallb (fun i => match nth_error listing i with
    | Some line => match helper_form line with Ins "call" None [OPlt _] => false | _ => true end
    | None => false end) (seq 0 17) = true) by (vm_compute; reflexivity).
  apply forallb_forall with (x:=pc) in NoneHere; [rewrite Here,Form in NoneHere; discriminate|rewrite in_seq; lia].
Qed.

Lemma any_sites w c : call_label c = SelectStubExample.impl -> 8 <= stack (call_machine c) -> sites_for w dst c target.
Proof.
  intros Name Low pc l name v m _ _ Outside Reach Here [[_ Form]|(p & _ & _ & _ & Bad)]; [|discriminate].
  exfalso. exact (no_helper c pc l name v Name Low Outside Reach Here Form).
Qed.
