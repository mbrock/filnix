(** A loop counter has two definitions to account for.
    The [[phi]] reads the initial argument on the
    incoming edge and the result of the subtraction
    on the backedge. We use the insertion proof's
    description of definition sites to check both
    edges for any number of intervening moves. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Nanofil Require Import IRNotation.
From Backend Require Import PizlonateEvidenceProof Amd64Patch Amd64WordMoves Amd64CopyLoop.
From Backend Require PizlonateProof.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma use_at_site f doms l i n p :
  PizlonateProof.located b_label b_phis b_insts inst_temp_defs
    (fn_params f) (fn_blocks f) n p ->
  site_dominates doms l i p = true ->
  dominated_use (temp_sites f) doms l i n = true.
Proof.
  intros Located Earlier. apply PizlonateProof.site_members in Located.
  change (PizlonateProof.has_site n p (temp_sites f)) in Located.
  destruct Located as (ss & Lookup & Member).
  unfold dominated_use. rewrite Lookup. apply existsb_exists. now exists p.
Qed.

Lemma use_parameter f doms l i n k :
  In (k,n) (fn_params f) ->
  dominated_use (temp_sites f) doms l i n = true.
Proof.
  intro Param. apply use_at_site with (p := SParam); [|reflexivity].
  left. split; [reflexivity|now exists k].
Qed.

Lemma use_phi_here f doms b i n k pairs :
  In b (fn_blocks f) -> In (Phi n k pairs) (b_phis b) -> 0 <= i ->
  dominated_use (temp_sites f) doms (b_label b) i n = true.
Proof.
  intros Member Def Time. apply use_at_site with (p := SAt (b_label b) (-1)).
  - right. exists b. split; [exact Member|]. left. split; [reflexivity|now exists k,pairs].
  - cbn [site_dominates]. rewrite name_eqb_refl. apply Z.ltb_lt. lia.
Qed.

Lemma use_after f doms b i n k pre ins rest :
  In b (fn_blocks f) -> b_insts b = pre ++ ins :: rest ->
  In (n,k) (inst_temp_defs ins) -> Z.of_nat (List.length pre) < i ->
  dominated_use (temp_sites f) doms (b_label b) i n = true.
Proof.
  intros Member Code Def Time.
  apply use_at_site with (p := SAt (b_label b) (Z.of_nat (List.length pre))).
  - right. exists b. split; [exact Member|]. right. now exists pre, ins, rest, k.
  - cbn [site_dominates]. now rewrite name_eqb_refl, Z.ltb_lt.
Qed.


(** ## The body and the backedge

    The first load defines the word temporary before
    any store can read it. Extra loads can define the
    same temporary again. The loop counter and its
    comparison come after the entire list of moves. *)

Definition count_position (ms : list move) := (4 + Z.of_nat (List.length ms))%Z.

Lemma before_count n s d ms :
  Z.of_nat (List.length (move_insts n s d ms)) = count_position ms.
Proof.
  unfold move_insts, moves, count_position.
  rewrite length_app, length_map. cbn [List.length]. lia.
Qed.

Lemma loop_dominates doms n s d ms :
  let sites := temp_sites (copy_loop n s d ms) in
  let used := fun j x => dominated_use sites doms (TAtom "loop") j (TAtom x) = true in
  (forall j, used j "p") /\
  (forall j, 0 <= j -> used j "i") /\
  (forall j, 0 < j -> used j "span") /\
  (forall j, 2 < j -> used j "y") /\
  (forall j, count_position ms < j -> used j "next") /\
  (forall j, count_position ms + 1 < j -> used j "more").
Proof.
  intros sites used.
  set (b := copy_trip n s d ms).
  assert (Member : In b (fn_blocks (copy_loop n s d ms))) by (right; now left).
  repeat split.
  - intro j. apply use_parameter with (k := P). now left.
  - intros j Time. eapply (use_phi_here _ _ _ _ _ _ _ Member); [now left|exact Time].
  - intros j Time. eapply (use_after _ _ _ _ _ _ [] _ _ Member); [reflexivity|now left|exact Time].
  - intros j Time.
    eapply (use_after _ _ _ _ _ _ (firstn 2 (move_insts n s d ms)) _ _ Member).
    + cbn [b copy_trip b_insts move_insts moves app map firstn]. reflexivity.
    + now left.
    + exact Time.
  - intros j Time.
    eapply (use_after _ _ _ _ _ _ (move_insts n s d ms) _ _ Member).
    + reflexivity.
    + now left.
    + now rewrite before_count.
  - intros j Time.
    eapply (use_after _ _ _ _ _ _ (move_insts n s d ms ++ [ir{ %"next" : L = Sub %"i", #1 }])
      ir{ %"more" : W = (Cmp Ne L) %"next", #0 } [] Member).
    + rewrite <- app_assoc. reflexivity.
    + now left.
    + rewrite length_app, Nat2Z.inj_add, before_count. exact Time.
Qed.


Theorem copy_dominance doms n s d ms :
  definitions_dominate (copy_loop n s d ms) doms = true.
Proof.
  destruct (loop_dominates doms n s d ms) as (P0 & Phi & Span & Value & Next & More).
  assert (Count : dominated_use (temp_sites (copy_loop n s d ms)) doms
      (TAtom "entry") 0 (TAtom "count") = true).
  { apply use_parameter with (k := L). right. now left. }
  unfold definitions_dominate.
  set (sites := temp_sites _).
  cbn [copy_loop copy_trip fn_blocks b_insts b_label b_phis b_jump forallb map app
       move_insts moves word_move direction inst_uses value_temps jump_uses flat_map fst snd].
  assert (Exit : (if negb (is_reachable doms (TAtom "exit")) then true else true) = true)
    by now destruct (negb _).
  cbn [andb]. rewrite Exit. destruct (is_reachable doms (TAtom "loop")); cbn [andb negb].
  2: now destruct (is_reachable doms (TAtom "entry")).
  change (nm_find (TAtom "entry") (nm_of_list _)) with (Some 0).
  change (nm_find (TAtom "loop") (nm_of_list _))
    with (Some (Z.of_nat (List.length (move_insts n s d ms ++ copy_count)))).
  rewrite length_app, Nat2Z.inj_add, before_count. cbn beta iota zeta.


  fold sites in Count, P0, Phi, Span, Value, Next, More.
  set (j := count_position ms) in *.
  change (Z.of_nat (List.length copy_count)) with 2.
  rewrite !andb_true_r, Count, P0, !Span, Value, Next by lia.
  match goal with
  | |- context[?walk (map word_move ms ++ copy_count) ?pos] =>
    assert (Tail : forall idx, 2 < idx -> j = idx + Z.of_nat (List.length ms) ->
        walk (map word_move ms ++ copy_count) idx = true)
  end.
  { clearbody sites j. induction ms as [|[[] z] ms IH]; intros idx Later Len.
    - cbn [map List.length app copy_count inst_uses value_temps flat_map forallb] in *.
      rewrite Phi, Next, More by lia. reflexivity.
    - cbn [map app word_move direction inst_uses value_temps forallb flat_map].
      rewrite Span, IH by (cbn [List.length] in Len; lia). reflexivity.
    - cbn [map app word_move direction inst_uses value_temps forallb flat_map].
      rewrite Value, Span, IH by (cbn [List.length] in Len; lia). reflexivity. }
  rewrite Tail by (unfold j,count_position; lia).
  now destruct (is_reachable doms (TAtom "entry")).
Qed.
