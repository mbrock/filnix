(** Register allocation can combine a pointer calculation
    with a [[check]] and its access. It can also move one
    or two final instructions into a branch. We follow the
    plan index through both transformations.

    In a combined instruction the second index identifies
    the access. Each such index occurs at most once in the
    block. It determines the exact prefix that the emitter
    will place before the access. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Plan Abi Layout EmitInst Regs Amd64Survives
  Amd64SelectedAccess Amd64StaticUsesIndex.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The index attached to an instruction

    A plain instruction keeps its index. Combining a pointer
    calculation with an access keeps both indices in order.
    We use the last of the two to identify the access. *)

Definition last_index ei :=
  match ei with
  | EPlain i _ => i
  | EFlightFused _ i _ _ _ _ _ _ => i
  end.

Local Lemma last_combined reads i first j second ei :
  try_fuse_flight reads i first j second = Some ei -> last_index ei = j.
Proof.
  unfold try_fuse_flight.
  repeat match goal with
  | |- (match ?t with _ => _ end) = _ -> _ => destruct t; try discriminate
  end; intros H; injection H as <-; reflexivity.
Qed.

Definition access_instruction fi :=
  match fi with FFused _ _ | FReused _ => True | _ => False end.

Definition chosen_access reads body fi ei :=
  match fi with
  | FFused c ac => access_choice reads body c ac ei
  | FReused ac => ei = EPlain (last_index ei) (PInst (FReused ac))
  | _ => False
  end.

Local Lemma keep_built reads ps i acc ei :
  In ei acc -> In ei (build_einsts_rev reads i ps acc).
Proof.
  revert ps i acc. fix IH 1. intros [|first tail] i acc Seen; [exact Seen|].
  destruct tail as [|second rest] eqn:Tail; [now right|].
  cbn [build_einsts_rev]. destruct (try_fuse_flight _ _ _ _ _) as [e|].
  - exact (IH rest (i+2) (e :: acc) (or_intror Seen)).
  - specialize (IH tail (i+1) (EPlain i first :: acc) (or_intror Seen)).
    now rewrite Tail in IH.
Qed.

Lemma access_selected_at reads body fi j ps i acc before :
  body = before ++ ps -> access_instruction fi ->
  nth_error ps j = Some (PInst fi) ->
  exists ei, last_index ei = i + Z.of_nat j /\
    chosen_access reads body fi ei /\
    In ei (build_einsts_rev reads i ps acc).
Proof.
  revert j ps i acc before. fix IH 1.
  intros [|j] [|first tail] i acc before Whole Access At; try discriminate At.
  - clear IH. injection At as ->. exists (EPlain i (PInst fi)). split; [cbn [last_index]; lia|].
    destruct fi; try contradiction.
    + split; [constructor|]. destruct tail as [|second rest]; [now left|].
      apply (keep_built reads (second :: rest) (i+1) (EPlain i (PInst (FFused c a)) :: acc)).
      now left.
    + split; [reflexivity|]. destruct tail as [|second rest]; [now left|].
      apply (keep_built reads (second :: rest) (i+1) (EPlain i (PInst (FReused a)) :: acc)).
      now left.
  - destruct tail as [|second rest]; [destruct j; discriminate|].
    cbn [build_einsts_rev].
    destruct (try_fuse_flight _ _ _ _ _) as [ei|] eqn:Fuse.
    + destruct j as [|j].
      * clear IH. injection At as ->.
        exists ei. split; [rewrite (last_combined _ _ _ _ _ _ Fuse); reflexivity|].
        split; [|apply keep_built; now left].
        destruct fi; try contradiction.
        -- exact (Amd64SelectedAccess.combined _ _ _ _ _ _ _ _ _ Whole Fuse).
        -- destruct (Amd64Survives.fused_not_plain _ _ _ _ _ _ Fuse) as [_ Impossible].
           exfalso. apply Impossible. right. eauto.
      * assert (Whole' : body = (before ++ [first;second]) ++ rest)
          by now rewrite <- app_assoc.
        destruct (IH j rest (i+2) (ei :: acc) _ Whole' Access At) as (picked & Id & Found).
        exists picked. split; [lia|exact Found].
    + assert (Whole' : body = (before ++ [first]) ++ second :: rest)
        by now rewrite <- app_assoc.
      destruct (IH j (second :: rest) (i+1) (EPlain i first :: acc) _ Whole' Access At)
        as (picked & Id & Found).
      exists picked. split; [lia|exact Found].
Qed.

(** ## Unique indices

    The selector never reuses a plan index. After each step
    the next counter exceeds all the indices that it has
    already assigned. *)

Local Definition fresh_at i acc :=
  NoDup (map last_index acc) /\ forall ei, In ei acc -> last_index ei < i.

Local Lemma advance i j ei acc :
  i <= last_index ei < j -> fresh_at i acc -> fresh_at j (ei :: acc).
Proof.
  intros Bounds [Unique Earlier]. split.
  - constructor; [|exact Unique].
    intros Collision. apply in_map_iff in Collision as (old & Same & At).
    specialize (Earlier old At). lia.
  - intros e [<-|At]; [lia|]. specialize (Earlier e At). lia.
Qed.

Local Lemma built_unique reads ps i acc :
  fresh_at i acc -> NoDup (map last_index (build_einsts_rev reads i ps acc)).
Proof.
  revert ps i acc. fix IH 1.
  intros [|first tail] i acc Fresh; [exact (proj1 Fresh)|].
  pose proof (advance i (i+1) (EPlain i first) acc ltac:(cbn [last_index]; lia) Fresh) as Next.
  destruct tail as [|second rest] eqn:Tail; [exact (proj1 Next)|].
  cbn [build_einsts_rev]. destruct (try_fuse_flight _ _ _ _ _) as [ei|] eqn:Fuse.
  - apply (IH rest). apply (advance i); [|exact Fresh].
    rewrite (last_combined _ _ _ _ _ _ Fuse). lia.
  - specialize (IH tail _ _ Next). now rewrite Tail in IH.
Qed.

Local Lemma chosen_past_let reads body fi ei i d k o args rest :
  chosen_access reads body fi ei ->
  In ei (EPlain i (PInst (FPlain (Let d k o args))) :: rest) -> In ei rest.
Proof.
  destruct fi; try contradiction.
  - apply Amd64SelectedAccess.past_let.
  - intros Choice [<-|At]; [discriminate Choice|exact At].
Qed.

Local Lemma unique_tail {A} (x : A) xs :
  NoDup (x :: xs) -> NoDup xs.
Proof. now inversion 1. Qed.

Theorem indexed_selection reads b j fi :
  access_instruction fi -> nth_error (pb_insts b) j = Some (PInst fi) ->
  let eb := build_eblock reads b in
  eb_label eb = pb_label b /\
  NoDup (map last_index (eb_insts eb)) /\
  exists ei, last_index ei = Z.of_nat j /\
    chosen_access reads (pb_insts b) fi ei /\ In ei (eb_insts eb).
Proof.
  intros Access At.
  destruct (access_selected_at reads (pb_insts b) fi j (pb_insts b) 0 [] []
    eq_refl Access At) as (ei & Id & Choice & Seen).
  pose proof (built_unique reads (pb_insts b) 0 [] ltac:(split; [constructor|contradiction]))
    as Unique.
  cbn zeta. unfold build_eblock.
  remember (build_einsts_rev reads 0 (pb_insts b) []) as eis.
  repeat match goal with
  | |- eb_label (match ?x with _ => _ end) = _ /\ _ => destruct x
  end.
  all: split; [reflexivity|]. all: cbn [eb_insts]; unfold rev'; rewrite <- rev_alt, map_rev.
  all: split.
  all: try (apply NoDup_rev; first [exact Unique|exact (unique_tail _ _ Unique)|
      exact (unique_tail _ _ (unique_tail _ _ Unique))]).
  all: exists ei; split; [exact Id|split; [exact Choice|rewrite <- in_rev]].
  all: first [exact Seen|exact (chosen_past_let _ _ _ _ _ _ _ _ _ _ Choice Seen)|
      eapply chosen_past_let; [exact Choice|eapply chosen_past_let; [exact Choice|exact Seen]]].
Qed.

(** ## The instructions that precede this access

    We search for the recorded index in the final instruction
    list, after folding any comparisons into the terminator.
    Uniqueness ensures that the search stops at the instruction
    selected for this occurrence. *)

Fixpoint before_index idx es :=
  match es with
  | [] => []
  | ei :: rest =>
      if last_index ei =? idx then [] else ei :: before_index idx rest
  end.

Lemma split_at_index idx es ei :
  NoDup (map last_index es) -> last_index ei = idx -> In ei es ->
  exists post, es = before_index idx es ++ ei :: post.
Proof.
  induction es as [|e es IH]; intros Unique Id Seen; [contradiction|].
  inversion Unique as [|x xs Fresh Tail]; subst.
  cbn [before_index]. destruct Seen as [->|Seen].
  - rewrite Z.eqb_refl. exists es. reflexivity.
  - destruct (last_index e =? last_index ei) eqn:Same.
    + exfalso. apply Fresh. apply Z.eqb_eq in Same. rewrite Same. now apply in_map.
    + destruct (IH Tail eq_refl Seen) as (post & Eq).
      exists post. cbn [app]. now f_equal.
Qed.

Lemma selected_position reads b j fi :
  access_instruction fi -> nth_error (pb_insts b) j = Some (PInst fi) ->
  let eb := build_eblock reads b in
  let idx := Z.of_nat j in
  let before := before_index idx (eb_insts eb) in
  eb_label eb = pb_label b /\
  exists ei post, last_index ei = idx /\ chosen_access reads (pb_insts b) fi ei /\
    eb_insts eb = before ++ ei :: post.
Proof.
  intros Access At eb idx before.
  destruct (indexed_selection reads b j fi Access At) as (Name & Unique & ei & Id & Choice & Seen).
  destruct (split_at_index _ _ _ Unique Id Seen) as (post & Eq).
  split; [exact Name|]. exists ei,post. exact (conj Id (conj Choice Eq)).
Qed.

Lemma allocated_at_ordinal pl ordinal pb :
  nth_error (pl_blocks pl) ordinal = Some pb ->
  nth_error (allocated_blocks pl) ordinal = Some (build_eblock (plan_reads pl) pb).
Proof.
  assert (Built : forall reads blocks acc,
    build_eblocks_acc reads blocks acc = rev acc ++ map (build_eblock reads) blocks).
  { intros reads blocks. induction blocks as [|b rest IH]; intro acc.
    - cbn [build_eblocks_acc map]. unfold rev'. now rewrite <- rev_alt, app_nil_r.
    - cbn [build_eblocks_acc map]. rewrite IH. cbn [rev]. now rewrite <- app_assoc. }
  intro At. unfold allocated_blocks. rewrite Built. cbn [rev app].
  now rewrite nth_error_map, At.
Qed.
