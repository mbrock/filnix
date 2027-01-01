(** If a loop allocates a local twice, the second allocation can
    exhaust the space the caller reserved. We check that no jump
    returns to the first [[block]] and that the function allocates
    all its locals there. A call can precede a declaration because
    the suspended [[frame]] keeps the reservation for that local. *)
From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Term Syntax Validate Dominance.
Import ListNotations.

Definition declarations ins := flat_map (fun i => match i with
  | LocalAlloc x n => [(x,n)] | _ => [] end) ins.

Definition prefix ins left := Nat.leb left (length (declarations ins)).

Definition once f := match fn_blocks f with
  | [] => false
  | b :: _ => prefix (b_insts b) (length (local_objects f)) &&
      forallb (fun block => forallb (fun t => negb (name_eqb (edge_label t) (b_label b)))
        (jump_targets (b_jump block))) (fn_blocks f)
  end.

Lemma entry_only f b bs : once f = true -> fn_blocks f = b :: bs ->
  local_objects f = declarations (b_insts b) /\
  forall block t, In block (fn_blocks f) -> In t (jump_targets (b_jump block)) -> edge_label t <> b_label b.
Proof.
  unfold once,local_objects. intros H Blocks. rewrite Blocks in *. apply andb_true_iff in H as [Start Edges].
  split.
  - unfold prefix in Start. apply Nat.leb_le in Start. rename Start into Bound.
    cbn [flat_map] in Bound |- *. fold (declarations (b_insts b)) in *.
    rewrite length_app in Bound. destruct (flat_map _ bs); [now rewrite app_nil_r|simpl in Bound; lia].
  - intros block t At Edge. apply forallb_forall with (x:=block) in Edges; [|exact At].
    apply forallb_forall with (x:=t) in Edges; [|exact Edge]. now apply negb_true_iff,name_eqb_false in Edges.
Qed.
