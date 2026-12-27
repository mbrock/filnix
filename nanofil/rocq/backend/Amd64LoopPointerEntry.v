(** The code for a pointer access can jump over part of its own
    shadow lookup or write barrier. We check the incoming edges
    of a range of lines to rule out branches into the middle from
    elsewhere in the function.

    The check examines the whole piece once. The result holds on
    every visit in a successful execution, including a visit after
    a backward jump. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Backend Require Import Asm Layout Amd64Machine Amd64Step Amd64Checks
  Amd64Flow Amd64Labels Amd64Procedure Amd64ProcedureLoop.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Possible jumps

    The procedure runner resolves a symbolic branch against the
    labels in the current function. Neither the processor's flags
    nor a returning helper can supply a different target. *)

Definition branch_target l :=
  match l with
  | Ins _ None [OSym (ELit (LSym name))] => Some name
  | _ => None
  end.

Local Lemma check_target h l s target u :
  check_step h l s = Some (Some target,u) -> branch_target l = Some target.
Proof.
  destruct l as [[|name]|op|op suffix args|d]; try discriminate.
  cbn [check_step].
  set (plain := match Amd64Asm.decode_line (Ins op suffix args) with
    | Some i => match step h i s with Next t => Some (@None string,t) | Fault _ => None end
    | None => None end).
  assert (Safe : plain <> Some (Some target,u)).
  { unfold plain. destruct (Amd64Asm.decode_line _); [destruct (step _ _ _)|]; discriminate. }
  clearbody plain.
  intro H. repeat lazymatch type of H with
    | plain = _ => contradiction
    | None = _ => discriminate H
    | Some (None,_) = _ => discriminate H
    | Some ((if ?b then _ else _),_) = _ =>
        destruct b; [injection H as <- _; reflexivity|discriminate H]
    | match ?x with _ => _ end = _ => destruct x
    end.
Qed.

Local Lemma extra_target rt h l s target u calls :
  extra_step rt h l s = Some (Some target,u,calls) -> branch_target l = Some target.
Proof.
  destruct l as [[|name]|op|op suffix args|d]; try discriminate.
  cbn [extra_step]. intro H.
  repeat lazymatch type of H with
    | None = _ => discriminate H
    | Some (None,_,_) = _ => discriminate H
    | Some (Some _,_,_) = _ => injection H as <- _ _; reflexivity
    | immediate_store _ _ _ _ _ = _ => unfold immediate_store in H
    | indexed_move _ _ _ _ _ _ = _ => unfold indexed_move in H
    | memory_add _ _ _ _ _ = _ => unfold memory_add in H
    | memory_arithmetic _ _ _ _ _ _ = _ => unfold memory_arithmetic in H
    | symbolic_address _ _ _ _ = _ => unfold symbolic_address in H
    | locked_exchange _ _ _ _ _ _ = _ => unfold locked_exchange in H
    | match ?x with _ => _ end = _ => destruct x
  end.
Qed.

Lemma procedure_target rt h l s target u :
  procedure_step rt h l s = Some (Continue (Some target),u) -> branch_target l = Some target.
Proof.
  destruct l as [[|name]|op|op suffix args|d]; try discriminate.
  cbn [procedure_step].
  set (ordinary := match flow_step rt h (Ins op suffix args) s with
    | Some (dst,t,[]) => Some (Continue dst,t)
    | _ => None end).
  assert (Safe : ordinary = Some (Continue (Some target),u) ->
                 branch_target (Ins op suffix args) = Some target).
  { unfold ordinary, flow_step.
    destruct (check_step _ _ _) as [[dst t]|] eqn:Step.
    - intro Eq. injection Eq as -> ->. exact (check_target _ _ _ _ _ Step).
    - destruct (extra_step _ _ _ _) as [[[dst t] [|c cs]]|] eqn:Extra; try discriminate.
      intro Eq. injection Eq as -> ->. exact (extra_target _ _ _ _ _ _ _ Extra). }
  clearbody ordinary.
  intro H. repeat lazymatch type of H with
    | ordinary = _ => exact (Safe H)
    | None = _ => discriminate H
    | Some (Continue None,_) = _ => discriminate H
    | Some (Stop _,_) = _ => discriminate H
    | Some ((if ?b then _ else _),_) = _ => destruct b; discriminate H
    | option_map _ ?x = _ => destruct x; discriminate H
    | match ?x with _ => _ end = _ => destruct x
  end.
Qed.

(** ## Checking the incoming edges

    The region begins at lo and ends just before hi. We check that
    its first line is an instruction and that no branch from outside
    lands strictly inside. Entry through the function's initial label
    follows the same rule as an outside branch. *)

Definition interior lo hi pc := (lo <? pc) && (pc <? hi).

Definition enters_inside code lo hi target :=
  match label_pc code target with
  | Some pc => interior lo hi pc
  | None => false
  end.

Fixpoint check_edges code lo hi src ls :=
  match ls with
  | [] => true
  | l :: tail =>
      let safe :=
        match branch_target l with
        | Some name => ((lo <=? src) && (src <? hi)) || negb (enters_inside code lo hi name)
        | None => true
        end in
      safe && check_edges code lo hi (S src) tail
  end.

Definition single_entry code entry lo hi :=
  match nth_error code lo with
  | Some (Ins _ _ _) =>
      negb (enters_inside code lo hi entry) && check_edges code lo hi 0 code
  | _ => false
  end.

Local Lemma inside_edge code lo hi i ls n l name :
  check_edges code lo hi i ls = true ->
  nth_error ls n = Some l -> branch_target l = Some name ->
  enters_inside code lo hi name = true -> lo <= i + n < hi.
Proof.
  revert i n. induction ls as [|a ls IH]; intros i [|n] Edges At; try discriminate.
  - injection At as ->. intros Target Inside.
    cbn [check_edges] in Edges. rewrite Target, Inside in Edges.
    rewrite andb_true_iff, orb_false_r, andb_true_iff, Nat.leb_le, Nat.ltb_lt in Edges. lia.
  - intros Target Inside. apply andb_true_iff in Edges as [_ Rest].
    specialize (IH (S i) n Rest At Target Inside). lia.
Qed.

Lemma interior_predecessor code lo hi start l rt h s dst v next :
  check_edges code lo hi 0 code = true ->
  nth_error code start = Some l ->
  procedure_step rt h l s = Some (Continue dst,v) ->
  next_pc code start dst = Some next ->
  lo < next < hi -> lo <= start < hi.
Proof.
  intros Edges Line Step Next Bound. destruct dst as [target|].
  - assert (Inside : enters_inside code lo hi target = true).
    { unfold enters_inside. change (label_pc code target = Some next) in Next.
      rewrite Next. unfold interior. now rewrite andb_true_iff, !Nat.ltb_lt. }
    exact (inside_edge _ _ _ _ _ _ _ _ Edges Line (procedure_target _ _ _ _ _ _ Step) Inside).
  - injection Next as <-. lia.
Qed.

(** ## Finding the most recent entry

    We follow an observed instruction back through the run.
    Either we find the region's first instruction or the run
    started strictly inside. In both cases the intervening
    trace stays strictly inside the region. *)

Definition stays_inside lo hi (tr : procedure_trace) start n :=
  forall j i u, start <= j <= n -> nth_error tr j = Some (i,u) ->
    (Z.of_nat lo < i < Z.of_nat hi)%Z.

Definition region_visit lo hi tr n :=
  exists k first, k <= n /\ nth_error tr k = Some (Z.of_nat lo,first) /\
    stays_inside lo hi tr (S k) n.

Local Definition reached lo hi pc tr n :=
  region_visit lo hi tr n \/ (lo < pc < hi /\ stays_inside lo hi tr 0 n).

Local Lemma prepend_visit lo hi pc u tail n :
  lo <= pc < hi -> stays_inside lo hi tail 0 n ->
  reached lo hi pc ((Z.of_nat pc,u) :: tail) (S n).
Proof.
  intros Bound Inside.
  assert (Later : stays_inside lo hi ((Z.of_nat pc,u) :: tail) 1 (S n)).
  { intros [|j] i v Range At; [lia|exact (Inside j i v ltac:(lia) At)]. }
  destruct (Nat.eq_dec pc lo) as [->|Other].
  - left. exists 0,u. split; [lia|now split].
  - right. split; [lia|]. intros [|j] i v Range At.
    + injection At as <- _. lia.
    + exact (Later (S j) _ _ ltac:(lia) At).
Qed.

Local Lemma at_head lo hi pc u tail :
  lo <= pc < hi -> reached lo hi pc ((Z.of_nat pc,u) :: tail) 0.
Proof.
  intro Bound. destruct (Nat.eq_dec pc lo) as [->|Other].
  - left. exists 0,u. split; [lia|]. split; [reflexivity|]. intros j i v Range. lia.
  - right. split; [lia|]. intros [|j] i v Range At; [|lia]. injection At as <- _. lia.
Qed.

Local Lemma run_at_visit fuel rt hs code tick start s why t tr n pc out lo hi :
  check_edges code lo hi 0 code = true ->
  (exists op suffix args, nth_error code lo = Some (Ins op suffix args)) ->
  run_at fuel rt hs code tick start s = Some (why,t,tr) ->
  lo <= pc < hi -> nth_error tr n = Some (Z.of_nat pc,out) ->
  reached lo hi start tr n.
Proof.
  intros Edges First. revert tick start s tr n.
  induction fuel as [|fuel IH]; [intros; discriminate|].
  intros tick start s tr n. cbn [run_at].
  destruct (nth_error code start) as [l|] eqn:At; [|discriminate].
  destruct l as [[|label]|m|op suffix args|d]; try discriminate.
  - intros Run Bound Seen.
    destruct (IH tick (S start) s tr n Run Bound Seen) as [Visit|[Range Inside]].
    + now left.
    + assert (Other : start <> lo).
      { destruct First as [f [size [ops Line]]]. congruence. }
      right. split; [lia|exact Inside].
  - destruct (procedure_step rt _ _ _) as [[[dst|exit] v]|] eqn:Step; [| |discriminate].
    + destruct (next_pc _ _ _) as [next|] eqn:Next; [|discriminate].
      destruct (run_at _ _ _ _ _ _ _) as [[[reason final] tail]|] eqn:Rest; [|discriminate].
      intro Run. injection Run as -> -> <-. intros Bound Seen. destruct n as [|n].
      * injection Seen as Index _. apply Nat2Z.inj in Index. subst pc. now apply at_head.
      * destruct (IH (S tick) next v tail n Rest Bound Seen)
          as [(k & first & Count & Here & Inside)|[Range Inside]].
        -- left. exists (S k),first. split; [lia|]. split; [exact Here|].
           intros [|j] i u Range AtEvent; [lia|]. exact (Inside j i u ltac:(lia) AtEvent).
        -- apply prepend_visit; [|exact Inside].
           exact (interior_predecessor _ _ _ _ _ _ _ _ _ _ _ Edges At Step Next Range).
    + intro Run. injection Run as _ _ <-. intros Bound Seen.
      destruct n as [|[|n]]; try discriminate.
      injection Seen as Index _. apply Nat2Z.inj in Index. subst pc. now apply at_head.
Qed.

Theorem loop_visit fuel rt hs entry code s why t tr n pc out lo hi :
  run_loop fuel rt hs entry code s = Some (why,t,tr) ->
  single_entry code entry lo hi = true ->
  lo <= pc < hi -> nth_error tr n = Some (Z.of_nat pc,out) ->
  exists k first, k <= n /\ nth_error tr k = Some (Z.of_nat lo,first) /\
    forall j i u, k < j <= n -> nth_error tr j = Some (i,u) ->
      (Z.of_nat lo < i < Z.of_nat hi)%Z.
Proof.
  unfold run_loop. destruct (unique_labels code); [|discriminate].
  destruct (label_pc code entry) as [start|] eqn:Entry; [|discriminate].
  intros Run Safe Bound Seen. unfold single_entry in Safe.
  destruct (nth_error code lo) as [[| |op suffix args|]|] eqn:Line; try discriminate.
  apply andb_true_iff in Safe as [Outside Edges].
  destruct (run_at_visit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Edges (ex_intro _ op (ex_intro _ suffix (ex_intro _ args Line))) Run Bound Seen)
    as [Visit|[Range _]]; [exact Visit|].
  unfold enters_inside, interior in Outside. rewrite Entry, negb_true_iff in Outside.
  rewrite andb_false_iff, !Nat.ltb_ge in Outside. lia.
Qed.
