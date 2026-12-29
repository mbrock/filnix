(** The ABI keeps the local's name but drops its size. We recover
    the size from the source [[block]] and account for any locations
    that the compiler skipped around the allocation. *)
From Stdlib Require Import List Bool ZArith.
From Nanofil Require Import Syntax.
From Backend Require Import Plan Abi Layout Emit Regs Fuse SelectLayout SelectDriver SelectWindows SelectALU SelectCompare.
Import ListNotations.

Lemma local_chunk xs idx x : selected_chunk xs (EPlain idx (PAbi [AInitializeLocal x])) ->
  exists size, xs = [LocalAlloc x size].
Proof.
  intro C. inversion C as [ys j pi Plan|a b reads j p q e A B Flight]; subst.
  - destruct Plan as (fi & sy & payload & reads & F & L).
    assert (Fi : exists size, fi = FPlain (LocalAlloc x size)).
    { unfold lower_inst in L. repeat match type of L with
      | (match ?v with _ => _ end) = _ => destruct v
      end; try discriminate.
      all: try match type of L with context [small_copy ?s ?a ?b ?c] => destruct (small_copy s a b c); discriminate end.
      injection L as <-. eauto. }
    destruct Fi as [size ->]. exists size. inversion F as [single pr src rest fi take Step]; subst.
    unfold fused_step in Step. match type of Step with
    | (match ?found with _ => _ end) = _ => destruct found as [[[q offset] ptr]|] end.
    + destruct (_ && _) in Step; [|discriminate]. destruct (proven_access _ _ _ _) in Step; discriminate.
    + unfold fused_inst in Step. repeat match type of Step with
      | (match ?v with _ => _ end) = _ => destruct v
      end; try discriminate; injection Step as <- <- <-; reflexivity.
  - unfold try_fuse_flight in Flight. repeat match type of Flight with
    | (match ?v with _ => _ end) = _ => destruct v
    end; discriminate.
Qed.

Lemma local_source g idx x : interval g -> chosen g = [EPlain idx (PAbi [AInitializeLocal x])] ->
  exists size lead trail, source g = lead ++ LocalAlloc x size :: trail /\
    prepared_insts lead = [] /\ prepared_insts trail = [].
Proof.
  unfold interval. intros Cover Pick. rewrite Pick in Cover.
  inversion Cover as [|chunk op rest ops Chunk Tail Eq]; subst. inversion Tail; subst.
  destruct (local_chunk _ _ _ Chunk) as [size ->].
  destruct (split_locations (source g)) as (lead & xs & Src & Skip & Head).
  rewrite Src in Eq. unfold prepared_insts in Eq,Skip. rewrite flat_map_app,Skip in Eq.
  destruct xs as [|i xs]; [discriminate|].
  assert (Step : prepared_insts (i::xs) = prepared_check i :: prepared_insts xs) by (destruct i; try contradiction; reflexivity).
  change ([LocalAlloc x size] = prepared_insts (i::xs)) in Eq. rewrite Step in Eq. injection Eq as First Last.
  assert (I : i = LocalAlloc x size).
  { unfold prepared_check in First. repeat match type of First with
    | _ = (match ?v with _ => _ end) => destruct v end; try discriminate; now symmetry. }
  subst i. exists size,lead,xs. split; [exact Src|]. split; [exact Skip|now symmetry].
Qed.
