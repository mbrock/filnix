(** The adapter passes the hidden pointer after the fixed arguments.
    If the fixed prefix occupies three or four registers, the adapter
    reserves sixteen bytes for one or both words of that pointer. *)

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
Definition pop k := if Nat.eqb (spills k) 0 then 0 else 16.
Definition stores k := match spills k with
  | O => []
  | S n => [ins "mov" "q" [reg "r12";reg "rax"]; ins "mov" "q" [reg "rax";mem 0 "rsp"]] ++
           match n with O => [] | _ => [ins "mov" "q" [reg "r12";reg "rax"]; ins "mov" "q" [reg "rax";mem 8 "rsp"]] end end.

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

Lemma packet_layout v b m n ws zs g : Forall2 (fetch v b m n) ws zs -> (List.length zs <= 4)%nat ->
  let all := ws ++ hidden in let values := zs ++ [b;b] in let k := List.length zs in
  let ts := map (adapter_word true) all in let ls := fst (fst (typed_locations all Registers)) in
  reservation all = pop k /\ adapter_stack ts ls g = stores k /\
  adapter_registers ts ls g = adapter_registers (map (adapter_word true) (firstn 4 all))
    (map loc (firstn (List.length (firstn 4 values)) bank)) g /\
  Forall2 (fetch v b m n) (firstn 4 all) (firstn 4 values) /\
  skipn 4 values = repeat b (spills k).
Proof.
  intros Fetch Fit all values k ts ls.
  assert (Full : Forall2 (fetch v b m n) all values) by (apply Forall2_app; [exact Fetch|repeat constructor]).
  assert (Types : Forall (fun w => float_class (word_class w) = false) all).
  { unfold all,values in Full. unfold all. clear -Full. induction Full as [|w z xx yy Word Tail IH]; constructor; [destruct Word as [i t I [->| ->]|i I|]; reflexivity|exact IH]. }
  pose proof (Forall2_length Full) as Len. pose proof (Forall2_length Fetch) as Size.
  assert (Locs : ls = map loc (firstn (List.length values) bank) ++ slots_from 0 (skipn 4 values)).
  { exact (wire_locations (map word_class all) values ltac:(now rewrite length_map) ltac:(now apply Forall_map) bank 0). }
  assert (T : List.length ts = List.length values) by (unfold ts; now rewrite length_map).
  assert (Extra : skipn 4 values = repeat b (spills k) /\ skipn 4 ts = repeat (L,Some (AoReg "r12")) (spills k)).
  { unfold values,ts,all,k. rewrite skipn_map, !skipn_app, Size.
    assert (A : skipn 4 zs = []) by (apply skipn_all2; lia).
    assert (B : skipn 4 ws = []) by (apply skipn_all2; lia).
    rewrite A,B. destruct (List.length zs) as [|[|[|[|[|j]]]]]; try lia; split; reflexivity. }
  destruct Extra as [Extra Stack]. rewrite Locs. split.
  - rewrite (proj1 (reservation_size _ Types)),Len. unfold values,k. rewrite length_app.
    destruct (List.length zs) as [|[|[|[|[|j]]]]]; try reflexivity; lia.
  - split.
    + rewrite (stack_part _ _ _ _ _ T). change (List.length bank) with 4%nat. rewrite Stack,Extra.
      unfold k. destruct (List.length zs) as [|[|[|[|[|j]]]]]; try reflexivity; lia.
    + split.
      * rewrite length_firstn. replace (firstn (Nat.min 4 (List.length values)) bank) with (firstn (List.length values) bank)
          by (destruct (List.length values) as [|[|[|[|[|j]]]]]; reflexivity).
        rewrite <- (firstn_map (adapter_word true) 4 all). apply (partition ts values bank); [exact T|].
        rewrite Extra. unfold k. destruct (List.length zs) as [|[|[|[|[|j]]]]]; try lia; cbn; intros x H;
          repeat destruct H as [<-|H]; try contradiction; eexists; reflexivity.
      * split; [|exact Extra]. clear -Full. generalize 4%nat. intro count. revert count.
        induction Full; intros [|count]; constructor; auto.
Qed.
