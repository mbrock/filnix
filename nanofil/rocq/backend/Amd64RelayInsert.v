(** We prove exactly which checks the compiler inserts
    into the loop. The load and each store get a fresh
    name. The branch also gains a poll on its edge
    back to the loop header. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg Semantics Validate.
From Backend Require Import PizlonateEvidenceProof Pizlonate Amd64Patch Amd64Overlay
  Amd64CopyLoop Amd64Relay Amd64RelayValid.
From Backend Require PizlonateProof Nfb IrTerm.
From Nanofil Require Transport.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition relay_terms d ws := map PizlonateProof.enc_uinst (relay_input d ws).

Definition relay_items d ws := [PizlonateProof.enc_ufunc (relay_function d ws)].

Lemma relay_unchecked d ws :
  Pizlonate.module_checked (relay_items d ws) = false.
Proof. induction ws as [|[] ws IH]; [reflexivity|exact IH|exact IH]. Qed.

Lemma relay_names d ws :
  defined_chks (TList [TApp "param" [TAtom "p"; tmp (TAtom "p")];
                      TApp "param" [TAtom "l"; tmp (TAtom "count")]])
    (map PizlonateProof.enc_ublock (ufn_blocks (relay_function d ws))) = [].
Proof. induction ws as [|[] ws IH]; [reflexivity|exact IH|exact IH]. Qed.

Lemma relay_locations d ws :
  filter (fun t => negb (is_loc t)) (relay_terms d ws) = relay_terms d ws.
Proof.
  unfold relay_terms, relay_input.
  cbn [map filter is_loc PizlonateProof.enc_uinst relay_store derive negb IrTerm.enc_inst].
  f_equal. f_equal. f_equal. induction ws as [|to ws IH]; [reflexivity|].
  cbn [map app filter is_loc PizlonateProof.enc_uinst relay_store negb]. now f_equal.
Qed.

Lemma relay_each ws i acc :
  fold_left (inst_step [] 0) (map PizlonateProof.enc_uinst (map relay_store ws))
    (i,acc) =
  (i + Z.of_nat (List.length ws), rev (map IrTerm.enc_inst (relay_checks i ws)) ++ acc).
Proof.
  revert i acc. induction ws as [|to ws IH]; intros i acc.
  - now rewrite Z.add_0_r.
  - cbn [map fold_left relay_checks List.length rev].
    replace (inst_step [] 0 (i,acc) (PizlonateProof.enc_uinst (relay_store to)))
      with (i+1, IrTerm.enc_inst (relay_use (numbered i)) ::
        IrTerm.enc_inst (relay_check i to) :: acc) by now destruct to.
    rewrite IH, Nat2Z.inj_succ.
    replace (i + 1 + Z.of_nat (List.length ws)) with
      (i + Z.succ (Z.of_nat (List.length ws))) by lia.
    rewrite <- !app_assoc. reflexivity.
Qed.

(** ## The whole function

    The inserter walks a list of terms and accumulates
    output in reverse order. We show that it leaves
    the counter operations after all the checks. *)

Definition relay_checked d ws :=
  (relay_load d ++ relay_checks 1 (Derived :: ws)) ++ copy_count.

Lemma relay_reversed d ws :
  fold_left (inst_step [] 0) (relay_terms d ws) (0,[]) =
  (1 + Z.of_nat (List.length (Derived :: ws)),
   rev (map IrTerm.enc_inst (relay_checked d ws))).
Proof.
  change (fold_left (inst_step [] 0)
     (map PizlonateProof.enc_uinst (map relay_store (Derived :: ws) ++ map UCore copy_count))
     (1, rev (map IrTerm.enc_inst (relay_load d))) =
    (1 + Z.of_nat (List.length (Derived :: ws)),
     rev (map IrTerm.enc_inst (relay_checked d ws)))).
  rewrite map_app, fold_left_app, relay_each.
  unfold relay_checked. rewrite !map_app, !rev_app_distr. reflexivity.
Qed.

Lemma relay_insert d ws :
  pizlonate_module (relay_source d ws) = Some (Nfb.enc_module (relay_inserted d ws)).
Proof.
  change (relay_source d ws) with (TApp "module" [TList (relay_items d ws)]).
  unfold pizlonate_module. rewrite relay_unchecked.
  change (Pizlonate.module_filc (relay_items d ws)) with true.
  cbn [relay_items PizlonateProof.enc_ufunc filter negb is_context
       map_option String.eqb Ascii.eqb Bool.eqb andb].
  unfold pizlonated_item, PizlonateProof.enc_ufunc.
  cbn [relay_function ufn_name ufn_linkage ufn_params ufn_blocks map fst snd].
  unfold PizlonateProof.enc_ublock.
  cbn [ub_label ub_insts ub_phis ub_jump map IrTerm.enc_phi].
  fold (relay_terms d ws).
  cbn [String.eqb Ascii.eqb Bool.eqb andb pizlonated_func label_index].
  match goal with
  | |- context[defined_chks ?ps ?bs] =>
    replace (defined_chks ps bs) with (@nil string) by (symmetry; exact (relay_names d ws))
  end.
  cbn [pizlonated_blocks filter fold_left String.eqb Ascii.eqb Bool.eqb andb List.length].
  rewrite relay_locations, relay_reversed.
  unfold rev'. rewrite <- !rev_alt, rev_involutive. reflexivity.
Qed.

Lemma relay_read i ws :
  let ins := relay_checks i ws ++ copy_count in
  map_option Transport.dinst (map IrTerm.enc_inst ins) = Some ins.
Proof.
  revert i. induction ws as [|[] ws IH]; intro i; [reflexivity| |].
  all: cbn [relay_checks app map map_option]; rewrite IH; reflexivity.
Qed.

Lemma relay_inserted_decode d ws :
  Transport.decode_module (Nfb.enc_module (relay_inserted d ws)) = Some (relay_inserted d ws).
Proof.
  unfold relay_inserted, relay_loop, relay_trip.
  cbn [Nfb.enc_module Nfb.enc_item Nfb.enc_func Nfb.enc_block map fn_blocks b_insts
       Transport.decode_module Transport.ditem map_option].
  unfold Transport.dfunc.
  cbn [Transport.dlist map_option Transport.dblock Nfb.enc_block b_insts map relay_load app].
  rewrite relay_read. reflexivity.
Qed.

Theorem relay_inserted_valid d ws : valid (relay_inserted d ws) = Some true.
Proof.
  destruct (PizlonateProof.pizlonate_module_valid _ _ (relay_valid d ws)
              (relay_insert d ws)) as (md & Dec & Valid).
  rewrite relay_inserted_decode in Dec. now injection Dec as <-.
Qed.
