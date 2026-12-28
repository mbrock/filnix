(** The unchecked validator checks the types and definitions
    that a store uses. A store can name either the parameter
    or a pointer that the function defines earlier. It needs
    no facts about memory at this stage. In particular, we
    do not need a bound on the displacement. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg Semantics Validate.
From Backend Require Import PizlonateEvidenceProof Amd64Patch Amd64Overlay.
From Backend Require PizlonateProof Pizlonate.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Lemma mapped_empty {A B C : Type} (f : A -> B) (g : B -> list C) es :
  (forall e, g (f e) = []) -> flat_map g (map f es) = [].
Proof.
  intro Empty. induction es as [|e es IH]; [reflexivity|].
  cbn [map flat_map]. now rewrite Empty,IH.
Qed.

Lemma mapped_keeps {A B C : Type} (f : A -> B) (g : C * Z -> B -> C * Z) es a j :
  (forall e k, fst (g (a,k) (f e)) = a) ->
  fst (fold_left g (map f es) (a,j)) = a.
Proof.
  intro Keep. revert j. induction es as [|e es IH]; [reflexivity|].
  intro j. cbn [map fold_left].
  specialize (Keep e j). destruct (g _ _) as [b i]. cbn in Keep. now subst b.
Qed.

Lemma ordinary_defs x d es :
  utemp_defs (ordinary_function x d es) = [(TAtom "p",P);(TAtom "a",P)].
Proof.
  unfold utemp_defs.
  cbn [ordinary_function ordinary_stores ufn_params ufn_blocks map flat_map
       ub_insts ub_phis app uinst_temp_defs derive inst_temp_defs].
  rewrite mapped_empty; reflexivity.
Qed.

Lemma ordinary_skeleton x d es :
  uskel_func (ordinary_function x d es) = uskel_func (ordinary_function 0 d []).
Proof.
  unfold uskel_func, uskel_block.
  cbn [ordinary_function ordinary_stores ufn_blocks map flat_map ub_insts].
  rewrite mapped_empty; reflexivity.
Qed.

Lemma ordinary_sites x d es :
  utemp_sites (ordinary_function x d es) = utemp_sites (ordinary_function 0 0 []).
Proof.
  unfold utemp_sites.
  cbn [ordinary_function ordinary_stores ufn_params ufn_blocks fold_left ub_insts ub_phis].
  apply mapped_keeps. reflexivity.
Qed.

Lemma ordinary_locals x d es : uvalid_locals (ordinary_function x d es) = true.
Proof.
  unfold uvalid_locals, ulocal_objects.
  cbn [ordinary_function ordinary_stores ufn_blocks ub_insts flat_map fold_left derive app].
  rewrite mapped_empty by reflexivity.
  cbn [forallb ordinary_stores ub_insts fold_left]. rewrite !mapped_keeps by reflexivity. reflexivity.
Qed.

Lemma ordinary_dominance x d es doms :
  udefinitions_dominate (ordinary_function x d es) doms = true.
Proof.
  unfold udefinitions_dominate. rewrite ordinary_sites.
  cbn [ordinary_function ordinary_stores ufn_blocks ub_insts ub_label ub_phis ub_jump forallb].
  rewrite !andb_true_r. destruct (is_reachable doms (TAtom "entry")); [|reflexivity].
  cbn [negb].
  rewrite !andb_true_iff. split; [reflexivity|]. split; [reflexivity|].
  match goal with
  | |- ?walk (map ordinary_store es) ?at_ = true =>
    enough (Every : forall j, 1 < j -> walk (map ordinary_store es) j = true)
      by (apply Every; lia)
  end.
  induction es as [|[[] w y] es IH]; intros j Pos; [reflexivity| |].
  all: cbn [map]; rewrite andb_true_iff; split; [|apply IH; lia].
  - reflexivity.
  - change (((1 <? j) || false) && true = true). rewrite andb_true_r, orb_false_r. now apply Z.ltb_lt.
Qed.


(** ## Validating the source term

    The decoder reads the two pointer definitions and the
    stores back from the term that the compiler takes as
    input. A width determines how many bytes the operation
    will write. It places no restriction on the literal at
    this point. *)

Lemma ordinary_typed x d es :
  uvalid_func true (ordinary_module x d es) (ordinary_function x d es) = true.
Proof.
  unfold uvalid_func. rewrite ordinary_skeleton, ordinary_defs.
  change (fn_blocks (uskel_func (ordinary_function 0 d [])))
    with ([mkBlock (TAtom "entry") [] [derive d] JRetVoid]).
  cbn beta iota zeta.
  change (block_intervals [mkBlock (TAtom "entry") [] [derive d] JRetVoid])
    with (Some (nm_add (TAtom "entry") (0,0) nm_empty)).
  cbn beta iota zeta.
  rewrite ordinary_dominance, ordinary_locals.
  assert (Typed : forallb (uvalid_inst true (ordinary_module x d es)
                        [(TAtom "p",P);(TAtom "a",P)]) (map ordinary_store es) = true).
  { apply forallb_forall. intros u InU. apply in_map_iff in InU.
    destruct InU as ([[] [] y] & <- & InE); reflexivity. }
  unfold uvalid_block.
  cbn [ordinary_function ufn_blocks forallb ub_phis ub_insts ordinary_stores].
  rewrite Typed. reflexivity.
Qed.

Lemma ordinary_decode_stores es :
  map_option duinst (map PizlonateProof.enc_uinst (map ordinary_store es)) =
    Some (map ordinary_store es).
Proof.
  induction es as [|[[] [] y] es IH].
  { reflexivity. }
  all: cbn [map map_option]; rewrite IH; reflexivity.
Qed.

Lemma ordinary_decode x d es :
  decode_umodule (ordinary_source x d es) = Some (ordinary_module x d es).
Proof.
  unfold ordinary_source, ordinary_module, ordinary_function, ordinary_stores.
  cbn [PizlonateProof.enc_umodule PizlonateProof.enc_uitem PizlonateProof.enc_ufunc
       PizlonateProof.enc_ublock map ufn_blocks ub_insts decode_umodule duitem dufunc
       dublock map_option].
  unfold dufunc. cbn [Transport.dlist map_option dublock PizlonateProof.enc_ublock ub_insts map].
  rewrite ordinary_decode_stores. reflexivity.
Qed.

Theorem ordinary_valid x d es : valid_unchecked_module (ordinary_source x d es).
Proof.
  exists [PizlonateProof.enc_ufunc (ordinary_function x d es)], (ordinary_module x d es).
  split; [reflexivity|]. split; [apply ordinary_decode|].
  split; [reflexivity|]. constructor; [apply ordinary_typed|constructor].
Qed.
