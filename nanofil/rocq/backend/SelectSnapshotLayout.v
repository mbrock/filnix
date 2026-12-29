(** The adapter passes the hidden pointer after the fixed arguments.
    Four words fit in registers. The adapter stores the remaining
    words in consecutive stack slots and rounds the size up to keep
    the stack aligned. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Plan Layout EmitObject Amd64Word Amd64Machine SelectPacket
  SelectWire SelectReservation SelectSnapshotArgs.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition hidden := [Wf L SrcSnapshot;Wf L SrcSnapshot].
Definition spills (k : nat) := (k-2)%nat.
Definition pop k := stack_bytes (Z.of_nat (spills k)).
Definition stores ws zs g := adapter_stack (map (adapter_word true) ws) (slots_from 0 zs) g.

Lemma pop_size k : (k <= 64)%nat -> 8 * Z.of_nat (spills k) <= pop k <= 496 /\ pop k mod 16 = 0.
Proof.
  intro Width. unfold pop,stack_bytes,sixteen,spills. split; [|apply Z.mod_mul; lia].
  pose proof (Z.div_mod (Z.of_nat (k-2)+1) 2 ltac:(lia)).
  pose proof (Z.mod_pos_bound (Z.of_nat (k-2)+1) 2 ltac:(lia)). lia.
Qed.

Lemma partition ts (zs : list Z) rs tail g : List.length ts = List.length zs ->
  let ls := map loc (firstn (List.length zs) rs) in
  (forall x, In x tail -> exists i, x = LocStack i) ->
  adapter_registers ts (ls ++ tail) g = adapter_registers (firstn (List.length rs) ts) ls g.
Proof.
  revert ts zs. induction rs as [|r rs IH]; intros ts zs Len ls.
  - unfold ls. rewrite firstn_nil. cbn [map app skipn firstn]. intro Stack.
    clear Len. revert tail Stack. induction ts as [|[k op] ts IH]; intros [|x tail] Stack; try reflexivity.
    destruct (Stack x (or_introl eq_refl)) as [i ->]. apply IH. intros; apply Stack; now right.
  - destruct ts as [|[k op] ts],zs as [|z zs]; try discriminate; try reflexivity.
    intro Stack. unfold ls. cbn [adapter_registers loc map firstn app List.length]. f_equal.
    apply IH; [now injection Len|exact Stack].
Qed.

Lemma stack_part ts (zs : list Z) rs tail g : List.length ts = List.length zs ->
  adapter_stack ts (map loc (firstn (List.length zs) rs) ++ tail) g = adapter_stack (skipn (List.length rs) ts) tail g.
Proof.
  revert ts zs. induction rs as [|r rs IH]; intros ts zs Len.
  - now rewrite firstn_nil.
  - destruct ts as [|[k op] ts],zs as [|z zs]; try discriminate; try reflexivity. apply IH. now injection Len.
Qed.

Lemma packet_layout v b m n ws zs g : Forall2 (fetch v b m n) ws zs ->
  let all := ws ++ hidden in let values := zs ++ [b;b] in let k := List.length zs in
  let ts := map (adapter_word true) all in let ls := fst (fst (typed_locations all Registers)) in
  reservation all = pop k /\ adapter_stack ts ls g = stores (skipn 4 all) (skipn 4 values) g /\
  adapter_registers ts ls g = adapter_registers (map (adapter_word true) (firstn 4 all))
    (map loc (firstn (List.length (firstn 4 values)) bank)) g /\
  Forall2 (fetch v b m n) (firstn 4 all) (firstn 4 values) /\
  Forall2 (fetch v b m n) (skipn 4 all) (skipn 4 values) /\ List.length (skipn 4 values) = spills k.
Proof.
  intros Fetch all values k ts ls.
  assert (Full : Forall2 (fetch v b m n) all values) by (apply Forall2_app; [exact Fetch|repeat constructor]).
  assert (Types : Forall (fun w => float_class (word_class w) = false) all).
  { unfold all,values in Full. unfold all. clear -Full. induction Full as [|w z xx yy Word Tail IH]; constructor; [destruct Word as [i t I [->| ->]|i I|]; reflexivity|exact IH]. }
  pose proof (Forall2_length Full) as Len. pose proof (Forall2_length Fetch) as Size.
  assert (Locs : ls = map loc (firstn (List.length values) bank) ++ slots_from 0 (skipn 4 values)).
  { exact (wire_locations (map word_class all) values ltac:(now rewrite length_map) ltac:(now apply Forall_map) bank 0). }
  assert (T : List.length ts = List.length values) by (unfold ts; now rewrite length_map).
  assert (Count : (List.length values - 4)%nat = spills k).
  { unfold values,spills,k. rewrite length_app. cbn [List.length]. lia. }
  rewrite Locs. split.
  - rewrite (proj1 (reservation_size _ Types)),Len,Count. unfold pop,stack_bytes,sixteen. apply Z.mul_comm.
  - split.
    + rewrite (stack_part _ _ _ _ _ T). unfold ts. now rewrite skipn_map.
    + split.
      * rewrite length_firstn. replace (firstn (Nat.min 4 (List.length values)) bank) with (firstn (List.length values) bank)
          by (destruct (List.length values) as [|[|[|[|[|j]]]]]; reflexivity).
        rewrite <- (firstn_map (adapter_word true) 4 all). apply (partition ts values bank); [exact T|].
        clear. generalize (skipn 4 values) 0. intros vs. induction vs; intros i x H; [contradiction|].
        destruct H as [<-|H]; [eexists; reflexivity|now apply (IHvs (i+1))].
      * rewrite length_skipn,Count. split; [|split; [|reflexivity]].
        -- clear -Full. generalize 4%nat. induction Full; intros [|count]; constructor; auto.
        -- clear -Full. generalize 4%nat. induction Full as [|w z ws' zs' Word Tail IH]; intros [|count].
           ++ constructor.
           ++ constructor.
           ++ exact (Forall2_cons _ _ Word Tail).
           ++ exact (IH count).
Qed.
