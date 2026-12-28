(** We run [[pizlonate|pizlonation]] on an arbitrary number
    of ordinary stores. No variable in the input has a
    check name. The first store can therefore take the name
    that the compiler tries first, and each later store
    can take the next number. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg Semantics Validate.
From Backend Require Import PizlonateEvidenceProof Pizlonate Amd64Patch Amd64Overlay Amd64OverlayValid.
From Backend Require PizlonateProof Nfb IrTerm.
From Nanofil Require Transport.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition store_terms es :=
  map PizlonateProof.enc_uinst (map ordinary_store es).

Definition ordinary_terms x d es :=
  map PizlonateProof.enc_uinst (ordinary_stores x d es).

Definition ordinary_items x d es :=
  [PizlonateProof.enc_ufunc (ordinary_function x d es)].

Lemma ordinary_unchecked x d es :
  Pizlonate.module_checked (ordinary_items x d es) = false.
Proof.
  change (existsb checked_inst_term (store_terms es) || false || false || false = false).
  induction es as [|[[] [] y] es IH].
  { reflexivity. }
  all: exact IH.
Qed.

Lemma no_check_names x d es :
  defined_chks (TList [TApp "param" [TAtom "p"; tmp (TAtom "p")]])
    [TApp "block" [TAtom "entry"; TList []; TList (ordinary_terms x d es);
                   IrTerm.enc_jump JRetVoid]] = [].
Proof.
  induction es as [|e es IH]; [reflexivity|exact IH].
Qed.

Lemma no_locations x d es :
  filter (fun t => negb (is_loc t)) (ordinary_terms x d es) = ordinary_terms x d es.
Proof.
  unfold ordinary_terms, ordinary_stores. cbn [map filter is_loc PizlonateProof.enc_uinst ordinary_store derive negb IrTerm.enc_inst].
  f_equal. f_equal.
  induction es as [|e es IH]; [reflexivity|].
  cbn [map filter is_loc PizlonateProof.enc_uinst ordinary_store derive negb IrTerm.enc_inst]. f_equal. exact IH.
Qed.

Lemma numbered_store e i acc :
  inst_step [] 0 (i,acc) (PizlonateProof.enc_uinst (ordinary_store e)) =
  (i+1, IrTerm.enc_inst (store_use i e) :: IrTerm.enc_inst (store_check i e) :: acc).
Proof. destruct e as [[] [] y]; reflexivity. Qed.

Lemma insert_each es i acc :
  fold_left (inst_step [] 0) (store_terms es) (i,acc) =
  (i + Z.of_nat (List.length es), rev (map IrTerm.enc_inst (inserted i es)) ++ acc).
Proof.
  revert i acc. induction es as [|[to w y] es IH]; intros i acc.
  - now rewrite Z.add_0_r.
  - cbn [store_terms map fold_left inserted List.length rev]. unfold store_terms in IH.
    rewrite numbered_store, IH, Nat2Z.inj_succ.
    replace (i + 1 + Z.of_nat (List.length es)) with
      (i + Z.succ (Z.of_nat (List.length es))) by lia.
    rewrite <- !app_assoc. reflexivity.
Qed.


(** ## The whole function

    The pass builds a reversed list as it allocates names.
    Reversing once at block exit puts each check immediately
    before its store. We also check that the ordinary IR
    decoder reads that exact sequence. *)

Lemma ordinary_reversed x d es :
  fold_left (inst_step [] 0) (ordinary_terms x d es) (0,[]) =
  (1 + Z.of_nat (List.length es), rev (map IrTerm.enc_inst (checked_stores x d es))).
Proof.
  change (fold_left (inst_step [] 0) (store_terms es)
    (1, rev (map IrTerm.enc_inst (checked_stores x d []))) =
    (1 + Z.of_nat (List.length es), rev (map IrTerm.enc_inst (checked_stores x d es)))).
  rewrite insert_each.
  replace (checked_stores x d es) with (checked_stores x d [] ++ inserted 1 es)
    by reflexivity.
  now rewrite map_app, rev_app_distr.
Qed.

Lemma ordinary_insert x d es :
  pizlonate_module (ordinary_source x d es) = Some (Nfb.enc_module (inserted_module x d es)).
Proof.
  change (ordinary_source x d es) with (TApp "module" [TList (ordinary_items x d es)]).
  unfold pizlonate_module. rewrite ordinary_unchecked.
  change (Pizlonate.module_filc (ordinary_items x d es)) with true.
  cbn [ordinary_items PizlonateProof.enc_ufunc filter negb is_context
       map_option String.eqb Ascii.eqb Bool.eqb andb].
  unfold pizlonated_item, PizlonateProof.enc_ufunc.
  cbn [ordinary_function ufn_name ufn_linkage ufn_params ufn_blocks map fst snd].
  unfold PizlonateProof.enc_ublock.
  cbn [ub_label ub_insts ub_phis ub_jump map IrTerm.enc_phi].
  fold (ordinary_terms x d es).
  cbn [String.eqb Ascii.eqb Bool.eqb andb pizlonated_func label_index].
  rewrite no_check_names.
  cbn [pizlonated_blocks String.eqb Ascii.eqb Bool.eqb andb List.length].
  rewrite no_locations, ordinary_reversed.
  unfold rev'. rewrite <- rev_alt, rev_involutive. reflexivity.
Qed.


Lemma inserted_read i es :
  map_option Transport.dinst (map IrTerm.enc_inst (inserted i es)) = Some (inserted i es).
Proof.
  revert i. induction es as [|[[] [] y] es IH]; intro i.
  { reflexivity. }
  all: cbn [inserted map map_option]; rewrite IH; reflexivity.
Qed.

Lemma inserted_decode x d es :
  Transport.decode_module (Nfb.enc_module (inserted_module x d es)) =
    Some (inserted_module x d es).
Proof.
  unfold inserted_module, inserted_function, checked_stores.
  cbn [Nfb.enc_module Nfb.enc_item Nfb.enc_func Nfb.enc_block map fn_blocks b_insts
       app Transport.decode_module Transport.ditem map_option].
  unfold Transport.dfunc.
  cbn [Transport.dlist map_option Transport.dblock Nfb.enc_block b_insts map app].
  rewrite inserted_read. reflexivity.
Qed.


Theorem inserted_valid x d es : valid (inserted_module x d es) = Some true.
Proof.
  destruct (PizlonateProof.pizlonate_module_valid _ _ (ordinary_valid x d es)
              (ordinary_insert x d es)) as (md & Dec & Valid).
  rewrite inserted_decode in Dec. now injection Dec as <-.
Qed.
