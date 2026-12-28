(** We run the reuse pass on the whole loop. The
    entry edge and the poll supply no prior facts.
    The read and first store create two facts in the
    same bucket. We follow them across every later
    store and the countdown instructions. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg Validate ValidFast.
From Backend Require Import CheckReuse Checks Amd64Patch Amd64Overlay Amd64OverlayNames
  Amd64OverlayReuse Amd64TwinWords Amd64TwinReuse
  Amd64CopyLoop Amd64Relay Amd64RelayNames Amd64RelayDistance Amd64RelayHull.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition after_read :=
  mkFactsState [read_fact] (avail_names nm_empty read_fact)
    (nm_add (root_key (operand Base)) [(0,read_fact)] nm_empty).

Definition after_write d :=
  mkFactsState relay_facts (avail_names (fs_names after_read) second_fact)
    (nm_add (root_key (operand Base)) (relay_bucket d) (fs_by_root after_read)).

Lemma add_read d ws :
  state_add (relay_index d ws) read_fact state_empty = after_read.
Proof.
  unfold state_add. change (f_p read_fact) with (operand Base).
  rewrite relay_roots. reflexivity.
Qed.

Lemma add_write d ws :
  state_add (relay_index d ws) second_fact after_read = after_write d.
Proof.
  unfold state_add. change (f_p second_fact) with (operand Derived).
  rewrite relay_roots. reflexivity.
Qed.

Lemma match_relay q :
  reuse_access RForward (relay_use q) q = true.
Proof.
  unfold reuse_access. apply orb_true_iff. left. apply term_eqb_refl.
Qed.

Definition relay_pair d check ws :=
  relay_load d ++ check :: relay_write Derived :: map relay_write ws.

Definition relay_reused d ws :=
  [IFunc (relay_loop (relay_pair d (second_check None) (map (relay_at d) ws)))].

Lemma reused_later d all rep i ws :
  -2147483648 <= d <= 2147483647 ->
  1 <= i -> i + Z.of_nat (List.length ws) <= 2 + Z.of_nat (List.length all) ->
  reused_insts RForward (relay_once d all) rep (relay_index d all) (after_write d)
    (relay_checks i ws ++ copy_count) =
    (map relay_write (map (relay_at d) ws) ++ copy_count,relay_facts).
Proof.
  intro Fits. revert i. induction ws as [|to ws IH]; intros i Start End; [reflexivity|].
  cbn [List.length] in End. rewrite Nat2Z.inj_succ in End.
  pose proof (relay_one_reader d all i ltac:(lia)) as Single.
  specialize (IH (i+1) ltac:(lia) ltac:(lia)).
  cbn [map relay_checks relay_check app reused_insts].
  rewrite match_relay, relay_roots.
  change (nm_find (root_key (operand Base)) (fs_by_root (after_write d)))
    with (Some (relay_bucket d)).
  rewrite (relay_covered _ _ _ _ (relay_sees d all) Fits), Single.
  change (after_def (relay_index d all) (relay_use (numbered i)) (after_write d))
    with (after_write d).
  rewrite IH. reflexivity.
Qed.

(** ## First access to each address

    No earlier instruction covers the read. The
    read alone cannot establish write permission,
    even at displacement zero. Both checks therefore
    survive this pass. *)

Lemma reused_relay d ws rep :
  -2147483648 <= d <= 2147483647 ->
  reused_insts RForward (relay_once d ws) rep (relay_index d ws) state_empty
    ((relay_load d ++ relay_checks 1 (Derived :: ws)) ++ copy_count) =
    (relay_pair d (second_check None) (map (relay_at d) ws) ++ copy_count,relay_facts).
Proof.
  intro Fits.
  cbn [relay_load app relay_checks relay_check reused_insts].
  change (reuse_access RForward (Let (TAtom "y") L (RawLoad LdL 0) [Tmp (TAtom "chk0")])
    (TAtom "chk0")) with true. cbn beta iota zeta.
  change (Tmp (TAtom "p")) with (operand Base). rewrite relay_roots.
  change (delta d Base) with 0.
  cbn [fs_by_root state_empty]. rewrite nm_find_empty.
  match goal with
  | |- context[covering RForward _ [] _ _ _ _ _ ?op] =>
    change (covering RForward (relay_once d ws) [] 0 0 8 Read 1 op)
      with (@None (name * Z))
  end.
  change (state_kill (relay_index d ws) (TAtom "chk0") state_empty) with state_empty.
  fold read_fact. rewrite add_read.
  match goal with
  | |- context[reused_insts _ _ _ _ ?st _] => change st with after_read
  end.
  cbn [reused_insts]. rewrite match_relay, relay_roots.
  change (nm_find (root_key (operand Base)) (fs_by_root after_read))
    with (Some [(0,read_fact)]).
  rewrite no_write_yet.
  change (state_kill (relay_index d ws) (numbered 1) after_read) with after_read.
  match goal with
  | |- context[state_add _ ?fa _] => change fa with second_fact
  end.
  rewrite add_write.
  match goal with
  | |- context[reused_insts _ _ _ _ ?st _] => change st with (after_write d)
  end.
  rewrite reused_later by lia. reflexivity.
Qed.

Definition forwards mode := mode = RForward \/ mode = RGetter.

Lemma relay_no_jump d ws : setjmp_func (checked_relay d ws) = false.
Proof.
  unfold setjmp_func, checked_relay.
  cbn [relay_loop relay_trip fn_blocks existsb b_insts relay_load app].
  rewrite existsb_app.
  match goal with
  | |- context[existsb ?p (relay_checks 1 (Derived :: ws))] =>
    assert (NoneHere : forall xs i, existsb p (relay_checks i xs) = false)
  end.
  { intros xs. induction xs as [|to xs IH]; [reflexivity|]. intro i. apply IH. }
  rewrite NoneHere. reflexivity.
Qed.

Lemma reuse_relay_function md mode d ws :
  forwards mode -> -2147483648 <= d <= 2147483647 ->
  reuse_checks_func md mode (checked_relay d ws) =
    relay_loop (relay_pair d (second_check None) (map (relay_at d) ws)).
Proof.
  intros Modes Fits. unfold reuse_checks_func.
  destruct Modes as [->| ->]; rewrite relay_no_jump; cbn beta iota zeta.
  all: fold (relay_index d ws) (relay_once d ws).
  all: cbn [checked_relay relay_loop relay_trip fn_blocks reused_blocks b_insts
            reused_insts state_empty fs_facts].
  all: match goal with
       | |- context[reused_insts _ _ _ _ ?st _] => change st with state_empty
       end.
  all: rewrite reused_relay by exact Fits; reflexivity.
Qed.

Theorem forward_relay mode d ws :
  forwards mode -> -2147483648 <= d <= 2147483647 ->
  reuse_checks_module mode (relay_inserted d ws) = relay_reused d ws.
Proof.
  intros Modes Fits. unfold reuse_checks_module.
  change (relay_inserted d ws) with ([IFunc (checked_relay d ws)]).
  cbn [map reuse_checks_item]. now rewrite reuse_relay_function.
Qed.
