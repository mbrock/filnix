(** Promotion and copy propagation return the loop
    unchanged. The loop has no local objects and the
    two inputs to the counter [[phi]] are distinct.
    We show both facts on the terms that the compiler
    processes before it inserts checks. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg Semantics Validate.
From Backend Require Import PizlonateEvidenceProof Pizlonate TermCfg Amd64Patch Amd64Overlay
  Regs Checks Compile Amd64Compiled Amd64OverlayValid Amd64OverlayPipeline
  Amd64CopyLoop Amd64Relay Amd64RelayValid Amd64RelayInsert.
From Backend Require PizlonateProof IrTerm Promote Copy.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition relay_parameters :=
  [TApp "param" [TAtom "p"; tmp (TAtom "p")]; TApp "param" [TAtom "l"; tmp (TAtom "count")]].

Definition relay_block d ws :=
  mkTBlock (TAtom "loop") (map IrTerm.enc_phi (b_phis (relay_trip []))) (relay_terms d ws)
    (IrTerm.enc_jump (JBranch (Tmp (TAtom "more")) (To (TAtom "loop")) (To (TAtom "exit")))).

Definition relay_blocks d ws :=
  [mkTBlock (TAtom "entry") [] [] (IrTerm.enc_jump (JGoto (To (TAtom "loop"))));
   relay_block d ws;
   mkTBlock (TAtom "exit") [] [] (IrTerm.enc_jump JRetVoid)].

Lemma relay_pass pass d ws :
  pass true relay_parameters (relay_blocks d ws) = Some (relay_blocks d ws) ->
  pass_module pass (relay_source d ws) = Some (relay_source d ws).
Proof.
  intro Same.
  change (relay_source d ws) with (TApp "module" [TList (relay_items d ws)]).
  unfold pass_module. cbn [String.eqb Ascii.eqb Bool.eqb andb negb].
  match goal with
  | |- (if ?b then _ else _) = _ => destruct b; [reflexivity|]
  end.
  change (module_filc (relay_items d ws)) with true.
  cbn [relay_items PizlonateProof.enc_ufunc relay_function ufn_blocks
       map filter negb is_context map_option String.eqb Ascii.eqb Bool.eqb andb
       PizlonateProof.enc_ublock ub_insts ub_phis ub_label ub_jump term_block
       tb_label tb_phis tb_insts tb_jump].
  fold (relay_terms d ws). rewrite relay_locations.
  match goal with
  | |- context[pass true ?ps ?bs] =>
      change ps with relay_parameters; change bs with (relay_blocks d ws)
  end.
  rewrite Same. reflexivity.
Qed.

Lemma relay_promoted d ws :
  Promote.promote_module (relay_source d ws) = Some (relay_source d ws).
Proof.
  apply relay_pass.
  unfold Promote.promote_blocks. destruct (calls_setjmp _); [reflexivity|].
  match goal with
  | |- (if negb ?test then _ else _) = _ =>
      enough (NoAlloc : test = false) by (rewrite NoAlloc; reflexivity)
  end.
  cbn [relay_blocks relay_block flat_map tb_insts relay_terms relay_input map app].
  induction ws as [|[] ws IH]; [reflexivity|exact IH|exact IH].
Qed.

(** ## The counter survives copy propagation

    A store defines no temporary. The class map
    therefore stays the same when we extend the list
    of stores. Copy propagation sees both incoming
    values of the counter as distinct long integers. *)

Lemma relay_reps d ws :
  Copy.reps_block nm_empty (relay_block d ws) = Some (relay_block d ws).
Proof.
  unfold Copy.reps_block.
  set (terms := fun xs => map PizlonateProof.enc_uinst
    (map relay_store xs ++ map UCore copy_count)).
  assert (Stores : map_option (Copy.inst_reps nm_empty)
    (filter (fun i => negb (Copy.replaced nm_empty i)) (terms ws)) = Some (terms ws)).
  { unfold terms. induction ws as [|[] ws IH]; [reflexivity| |].
    all: cbn [map app filter Copy.replaced negb PizlonateProof.enc_uinst
              relay_store String.eqb Ascii.eqb Bool.eqb andb map_option];
         rewrite IH; reflexivity. }
  cbn [relay_block tb_insts relay_terms relay_input map filter
       Copy.replaced negb PizlonateProof.enc_uinst derive IrTerm.enc_inst relay_store
       String.eqb Ascii.eqb Bool.eqb andb is_atom IrTerm.enc_op map_option].
  unfold terms in Stores. rewrite Stores. reflexivity.
Qed.

Lemma relay_classes d ws :
  Copy.temp_classes relay_parameters (relay_blocks d ws) =
    Copy.temp_classes relay_parameters (relay_blocks 0 []).
Proof.
  unfold Copy.temp_classes.
  cbn [relay_blocks flat_map relay_block tb_insts relay_terms relay_input map].
  rewrite map_app, flat_map_app, map_map, mapped_empty; reflexivity.
Qed.

Lemma relay_identity d ws :
  map_option (Copy.reps_block nm_empty) (relay_blocks d ws) = Some (relay_blocks d ws).
Proof.
  cbn [relay_blocks map_option]. rewrite relay_reps. reflexivity.
Qed.

Lemma keep_counter reach d ws :
  Copy.trivial_phis (Copy.temp_classes relay_parameters (relay_blocks d ws)) reach
    (relay_blocks d ws) = Some (relay_blocks d ws).
Proof.
  rewrite relay_classes. unfold Copy.trivial_phis.
  cbn [flat_map relay_blocks relay_block tb_phis tb_label].
  destruct (nm_mem (TAtom "entry") reach), (nm_mem (TAtom "loop") reach),
    (nm_mem (TAtom "exit") reach).
  all: exact (relay_identity d ws).
Qed.

Lemma relay_graph d ws :
  term_cfg (relay_blocks d ws) = term_cfg (relay_blocks 0 []).
Proof.
  unfold term_cfg. cbn [relay_blocks relay_block map_option tb_label tb_jump map].
  reflexivity.
Qed.

Lemma relay_idoms :
  match term_cfg (relay_blocks 0 []) with
  | Some g => match cfg_idoms g with Some _ => true | None => false end
  | None => false
  end = true.
Proof. vm_compute. reflexivity. Qed.

Theorem relay_copied d ws :
  Copy.copy_module (relay_source d ws) = Some (relay_source d ws).
Proof.
  apply relay_pass.
  unfold Copy.copy_blocks. destruct (calls_setjmp _); [reflexivity|].
  rewrite relay_graph. pose proof relay_idoms as Graph.
  destruct (term_cfg (relay_blocks 0 [])) as [g|]; [|discriminate].
  destruct (cfg_idoms g) as [idom|]; [|discriminate].
  cbn beta iota zeta.
  destruct (negb (strict_ssa _ _ _ _ _)); [reflexivity|].
  match goal with
  | |- context[Copy.chain_reps ?copies] => assert (NoCopies : copies = [])
  end.
  { cbn [flat_map relay_blocks relay_block tb_label tb_insts].
    destruct (nm_mem (TAtom "entry") _), (nm_mem (TAtom "loop") _),
      (nm_mem (TAtom "exit") _); try reflexivity.
    all: unfold relay_terms, relay_input;
      cbn [map flat_map PizlonateProof.enc_uinst derive IrTerm.enc_inst];
      rewrite map_app, flat_map_app, map_map, mapped_empty by reflexivity; reflexivity. }
  rewrite NoCopies.
  change (Copy.chain_reps []) with (Some (@nm_empty term)).
  cbn beta iota zeta. rewrite relay_identity. apply keep_counter.
Qed.

(** ## All check modes

    These passes feed the same unchecked module to
    check insertion. Each optimizer then returns a
    valid module. We keep its exact output available
    to the next part of the proof. *)

Definition relay_optimized mode d ws := checks_module mode (relay_inserted d ws).

Theorem relay_pipeline mode d ws :
  let src := relay_source d ws in
  let md := relay_optimized mode d ws in
  final_module mode src = Some md /\
  valid md = Some true /\
  compile_allocated_checks mode src = Pieces (module_code_allocated md).
Proof.
  intros src md. unfold src, md, relay_optimized.
  split.
  - unfold final_module. rewrite relay_promoted, relay_copied.
    unfold checked_final. rewrite relay_insert, relay_inserted_decode. reflexivity.
  - change (compile_allocated_checks mode (relay_source d ws))
      with (promoted_code mode module_code_allocated (relay_source d ws)).
    unfold promoted_code. rewrite relay_promoted, relay_copied.
    exact (optimized_pieces mode module_code_allocated _ _ _
      (relay_valid d ws) (relay_insert d ws) (relay_inserted_decode d ws)).
Qed.
