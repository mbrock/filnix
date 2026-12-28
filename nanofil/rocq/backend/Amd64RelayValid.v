(** We prove that the unchecked validator accepts the
    loop for every displacement and list of stores.
    Each store uses two values defined earlier in the
    same block. Adding stores changes the positions
    of the decrement and its test on the backedge. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg Semantics Validate.
From Backend Require Import PizlonateEvidenceProof Amd64Patch Amd64Overlay Amd64OverlayValid
  Amd64CopyLoop Amd64Relay.
From Backend Require PizlonateProof Pizlonate.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma mapped_count {A B C : Type} (f : A -> B) (g : C * Z -> B -> C * Z) es a j :
  (forall e k, g (a,k) (f e) = (a,k+1)) ->
  fold_left g (map f es) (a,j) = (a,j + Z.of_nat (List.length es)).
Proof.
  intro Keep. revert j. induction es as [|e es IH]; intro j.
  - cbn [map fold_left List.length]. f_equal. lia.
  - cbn [map fold_left]. rewrite Keep, IH. cbn [List.length]. f_equal. lia.
Qed.

Definition relay_defs := [(TAtom "p",P);(TAtom "count",L);(TAtom "i",L);
  (TAtom "y",L);(TAtom "a",P);(TAtom "next",L);(TAtom "more",W)].

Lemma relay_definitions d ws :
  utemp_defs (relay_function d ws) = relay_defs.
Proof.
  unfold utemp_defs.
  cbn [relay_function relay_input ufn_params ufn_blocks map flat_map
       ub_insts ub_phis app uinst_temp_defs derive inst_temp_defs].
  rewrite flat_map_app, mapped_empty; reflexivity.
Qed.

Lemma relay_skeleton d ws :
  uskel_func (relay_function d ws) = uskel_func (relay_function d []).
Proof.
  unfold uskel_func, uskel_block.
  cbn [relay_function relay_input ufn_blocks map flat_map ub_insts].
  rewrite flat_map_app, mapped_empty; reflexivity.
Qed.

Definition relay_end (ws : list destination) := 3 + Z.of_nat (List.length ws).

Lemma relay_sites d ws doms :
  let sites := utemp_sites (relay_function d ws) in
  let used := fun j x => dominated_use sites doms (TAtom "loop") j (TAtom x) = true in
  dominated_use sites doms (TAtom "entry") 0 (TAtom "count") = true /\
  (forall j, used j "p") /\
  (forall j, 0 <= j -> used j "i") /\
  (forall j, 0 < j -> used j "y") /\
  (forall j, 1 < j -> used j "a") /\
  (forall j, relay_end ws < j -> used j "next") /\
  (forall j, relay_end ws + 1 < j -> used j "more").
Proof.
  unfold utemp_sites.
  cbn [relay_function relay_input ufn_params ufn_blocks fold_left ub_insts ub_phis].
  rewrite fold_left_app, mapped_count by reflexivity.
  fold (relay_end ws).
  repeat split.
  - intros j Time. change (((-1 <? j) || false) = true). rewrite orb_false_r. apply Z.ltb_lt. lia.
  - intros j Time. change (((0 <? j) || false) = true). rewrite orb_false_r. now apply Z.ltb_lt.
  - intros j Time. change (((1 <? j) || false) = true). rewrite orb_false_r. now apply Z.ltb_lt.
  - intros j Time. change (((relay_end ws <? j) || false) = true).
    rewrite orb_false_r. now apply Z.ltb_lt.
  - intros j Time. change (((relay_end ws + 1 <? j) || false) = true).
    rewrite orb_false_r. now apply Z.ltb_lt.
Qed.

(** ## The loop body and the backedge

    The incoming count belongs to the entry edge.
    The [[phi]] on the other edge reads the decremented
    count from the end of the body. We count the stores
    to locate that definition. *)

Lemma relay_dominance d ws doms :
  udefinitions_dominate (relay_function d ws) doms = true.
Proof.
  destruct (relay_sites d ws doms) as (Count & Ptr & Phi & Value & Addr & Next & More).
  unfold udefinitions_dominate. set (sites := utemp_sites _).
  cbn [relay_function relay_input relay_trip ufn_blocks ub_insts ub_label ub_phis ub_jump
       b_phis forallb map app derive relay_store operand uinst_uses inst_uses value_temps
       jump_uses flat_map fst snd].
  assert (Exit : (if negb (is_reachable doms (TAtom "exit")) then true else true) = true)
    by now destruct (negb _).
  cbn [andb]. rewrite Exit. destruct (is_reachable doms (TAtom "loop")); cbn [andb negb].
  2: now destruct (is_reachable doms (TAtom "entry")).
  change (nm_find (TAtom "entry") (nm_of_list _)) with (Some 0).
  change (nm_find (TAtom "loop") (nm_of_list _))
    with (Some (Z.of_nat (List.length (relay_input d ws)))).
  replace (Z.of_nat (List.length (relay_input d ws))) with (relay_end ws + 2).
  2: { unfold relay_input, relay_end. cbn [List.length].
       rewrite length_app, !length_map. change (List.length copy_count) with 2%nat. lia. }
  cbn beta iota zeta.
  fold sites in Count, Ptr, Phi, Value, Addr, Next, More.
  set (j := relay_end ws) in *.
  rewrite !andb_true_r, Count, !Ptr, Value, Addr, Next by lia.
  match goal with
  | |- context[?walk (map relay_store ws ++ map UCore copy_count) ?pos] =>
    assert (Tail : forall idx, 1 < idx -> j = idx + Z.of_nat (List.length ws) ->
        walk (map relay_store ws ++ map UCore copy_count) idx = true)
  end.
  { clearbody sites j. induction ws as [|[] ws IH]; intros idx Later Len.
    - cbn [map List.length app copy_count uinst_uses inst_uses value_temps flat_map forallb] in *.
      rewrite Phi, Next, More by lia. reflexivity.
    - cbn [map app relay_store operand uinst_uses value_temps forallb flat_map].
      rewrite Value, Ptr, IH by (cbn [List.length] in Len; lia). reflexivity.
    - cbn [map app relay_store operand uinst_uses value_temps forallb flat_map].
      rewrite Value, Addr, IH by (cbn [List.length] in Len; lia). reflexivity. }
  rewrite Tail by (unfold j, relay_end; lia).
  now destruct (is_reachable doms (TAtom "entry")).
Qed.

Lemma relay_locals d ws : uvalid_locals (relay_function d ws) = true.
Proof.
  unfold uvalid_locals, ulocal_objects.
  cbn [relay_function relay_input ufn_blocks ub_insts flat_map fold_left derive app].
  rewrite flat_map_app, mapped_empty by reflexivity.
  cbn [forallb relay_function relay_input ub_insts fold_left].
  rewrite fold_left_app, mapped_count by reflexivity. reflexivity.
Qed.

Lemma relay_typed d ws :
  uvalid_func true [UIFunc (relay_function d ws)] (relay_function d ws) = true.
Proof.
  unfold uvalid_func. rewrite relay_skeleton, relay_definitions.
  cbn [uskel_func relay_function fn_blocks ufn_blocks map].
  match goal with
  | |- context [block_intervals ?bs] =>
    replace (block_intervals bs) with
      (block_intervals (fn_blocks (uskel_func (relay_function 0 [])))) by reflexivity
  end.
  destruct (block_intervals _) as [doms|] eqn:Tree; [|vm_compute in Tree; discriminate].
  rewrite relay_dominance, relay_locals.
  assert (Typed : forallb (uvalid_inst true [UIFunc (relay_function d ws)]
                          relay_defs) (map relay_store ws) = true).
  { apply forallb_forall. intros u InU. apply in_map_iff in InU.
    destruct InU as ([] & <- & InE); reflexivity. }
  unfold uvalid_block.
  cbn [relay_function ufn_blocks forallb ub_phis ub_insts relay_input].
  rewrite forallb_app, Typed. reflexivity.
Qed.

(** ## Decoding the input

    The compiler receives a list of terms. Each
    decodes to the same loop that we just validated.
    The input needs no size annotation on p. *)

Lemma relay_decode_stores ws :
  let ins := map relay_store ws ++ map UCore copy_count in
  map_option duinst (map PizlonateProof.enc_uinst ins) = Some ins.
Proof.
  induction ws as [|[] ws IH]; [reflexivity| |].
  all: cbn [map app map_option]; rewrite IH; reflexivity.
Qed.

Lemma relay_decode d ws :
  decode_umodule (relay_source d ws) = Some [UIFunc (relay_function d ws)].
Proof.
  unfold relay_source, relay_function, relay_input.
  cbn [PizlonateProof.enc_umodule PizlonateProof.enc_uitem PizlonateProof.enc_ufunc
       PizlonateProof.enc_ublock map ufn_blocks ub_insts decode_umodule duitem dufunc
       dublock map_option].
  unfold dufunc. cbn [Transport.dlist map_option dublock PizlonateProof.enc_ublock ub_insts map].
  rewrite relay_decode_stores. reflexivity.
Qed.

Theorem relay_valid d ws : valid_unchecked_module (relay_source d ws).
Proof.
  exists [PizlonateProof.enc_ufunc (relay_function d ws)], [UIFunc (relay_function d ws)].
  split; [reflexivity|]. split; [apply relay_decode|].
  split; [reflexivity|]. constructor; [apply relay_typed|constructor].
Qed.
