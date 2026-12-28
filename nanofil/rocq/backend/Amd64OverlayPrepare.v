(** Promotion and copy propagation run before the compiler
    inserts its checks. The stores use neither local objects
    nor copies. We show that both passes return the original
    term, including the addition that derives a pointer. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg Semantics Validate.
From Backend Require Import PizlonateEvidenceProof Pizlonate TermCfg Amd64Patch Amd64Overlay
  Amd64OverlayValid Amd64OverlayInsert.
From Backend Require PizlonateProof IrTerm Promote Copy.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition ordinary_block x d es :=
  mkTBlock (TAtom "entry") [] (ordinary_terms x d es) (IrTerm.enc_jump JRetVoid).

Definition ordinary_parameters := [TApp "param" [TAtom "p"; tmp (TAtom "p")]].

Lemma ordinary_pass pass x d es :
  pass true ordinary_parameters [ordinary_block x d es] = Some [ordinary_block x d es] ->
  pass_module pass (ordinary_source x d es) = Some (ordinary_source x d es).
Proof.
  intro Same.
  change (ordinary_source x d es) with (TApp "module" [TList (ordinary_items x d es)]).
  unfold pass_module.
  cbn [String.eqb Ascii.eqb Bool.eqb andb negb].
  match goal with
  | |- (if ?b then _ else _) = _ => destruct b; [reflexivity|]
  end.
  change (module_filc (ordinary_items x d es)) with true.
  cbn [ordinary_items PizlonateProof.enc_ufunc ordinary_function ufn_blocks
       map filter negb is_context map_option String.eqb Ascii.eqb Bool.eqb andb
       PizlonateProof.enc_ublock ub_insts ub_phis ub_label ub_jump term_block
       tb_label tb_phis tb_insts tb_jump].
  fold (ordinary_terms x d es). rewrite no_locations.
  match goal with
  | |- context[pass true ?ps ?bs] =>
      change ps with ordinary_parameters; change bs with ([ordinary_block x d es])
  end.
  rewrite Same. reflexivity.
Qed.

Lemma ordinary_promoted x d es :
  Promote.promote_module (ordinary_source x d es) = Some (ordinary_source x d es).
Proof.
  apply ordinary_pass.
  unfold Promote.promote_blocks. destruct (calls_setjmp _); [reflexivity|].
  match goal with
  | |- (if negb ?test then _ else _) = _ =>
      enough (NoAlloc : test = false) by (rewrite NoAlloc; reflexivity)
  end.
  cbn [ordinary_block flat_map tb_insts ordinary_terms ordinary_stores map app].
  induction es as [|e es IH]; [reflexivity|exact IH].
Qed.


(** ## Substituting names

    Copy propagation may return early or try to replace
    names in the block. When it tries, it finds no copy
    and no phi. Both substitutions use the empty map. *)

Lemma ordinary_reps x d es :
  Copy.reps_block nm_empty (ordinary_block x d es) = Some (ordinary_block x d es).
Proof.
  unfold Copy.reps_block.
  assert (Stores : map_option (Copy.inst_reps nm_empty)
    (filter (fun i => negb (Copy.replaced nm_empty i)) (store_terms es)) =
    Some (store_terms es)).
  { unfold store_terms. induction es as [|[[] [] y] es IH].
    { reflexivity. }
    all: cbn [map filter Copy.replaced negb PizlonateProof.enc_uinst
              ordinary_store String.eqb Ascii.eqb Bool.eqb andb map_option];
         rewrite IH; reflexivity. }
  cbn [ordinary_block tb_insts ordinary_terms ordinary_stores map filter
       Copy.replaced negb PizlonateProof.enc_uinst derive IrTerm.enc_inst
       String.eqb Ascii.eqb Bool.eqb andb is_atom IrTerm.enc_op map_option].
  unfold store_terms in Stores. rewrite Stores. reflexivity.
Qed.

Lemma no_phis classes reach x d es :
  Copy.trivial_phis classes reach [ordinary_block x d es] = Some [ordinary_block x d es].
Proof.
  unfold Copy.trivial_phis.
  cbn [flat_map ordinary_block tb_phis tb_label].
  destruct (nm_mem (TAtom "entry") reach).
  all: change (map_option (Copy.reps_block nm_empty) [ordinary_block x d es] =
               Some [ordinary_block x d es]).
  all: cbn [map_option]; rewrite ordinary_reps; reflexivity.
Qed.

Theorem ordinary_copied x d es :
  Copy.copy_module (ordinary_source x d es) = Some (ordinary_source x d es).
Proof.
  apply ordinary_pass.
  unfold Copy.copy_blocks. destruct (calls_setjmp _); [reflexivity|].
  change (term_cfg [ordinary_block x d es]) with (term_cfg [ordinary_block 0 0 []]).
  destruct (term_cfg [ordinary_block 0 0 []]) as [g|] eqn:G; [|discriminate].
  destruct (cfg_idoms g) as [idom|] eqn:Dom.
  2: { injection G as <-. discriminate. }
  cbn beta iota zeta.
  destruct (negb (strict_ssa _ _ _ _ _)); [reflexivity|].
  match goal with
  | |- context[Copy.chain_reps ?copies] =>
    assert (NoCopies : copies = [])
  end.
  { cbn [flat_map ordinary_block tb_label tb_insts].
    destruct (nm_mem _ _); [|reflexivity].
    unfold ordinary_terms, ordinary_stores.
    cbn [map flat_map PizlonateProof.enc_uinst derive IrTerm.enc_inst].
    rewrite map_map, mapped_empty by reflexivity. reflexivity. }
  rewrite NoCopies.
  change (Copy.chain_reps []) with (Some (@nm_empty term)).
  cbn [map_option]. rewrite ordinary_reps. apply no_phis.
Qed.
