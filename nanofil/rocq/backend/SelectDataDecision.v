(** Returning an object differs from loading a word. A null address
    returns an empty packet even with a bad [[capability]]. A live,
    aligned pointer at or past the end also returns an empty packet. *)

From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Checks Amd64NativeHeap
  SelectFootprint SelectDataFlags HandleHeader.
Import ListNotations.
Local Open Scope Z_scope.

Inductive action := Empty | Fail | Copy.

Definition decide v a b :=
  if a =? 0 then Empty else if b =? 0 then Fail else
  if Z.land (read_at S16 (bytes v) (b-2)) 1924 =? 0 then
    if a mod 8 =? 0 then
      if a <? b then Fail else if a <? read_at S64 (bytes v) (b-16) then Copy else Empty
    else Fail
  else Fail.

Definition explains (K : oid -> Prop) m v a b cap :=
  let answer := returned_data m (WPtr (mkPtr a cap)) in
  match decide v a b with
  | Empty => answer = Some (inl [])
  | Fail => exists why, answer = Some (inr why)
  | Copy => exists i obj, b = addr i /\ K i /\ object_region i (m_regions m) = Some obj /\ r_life obj = Live /\
      b <= a < r_end obj /\ a mod 8 = 0 /\
      answer = Some (inl (data_words m a (Z.to_nat (Z.max 0 (r_end obj-a) / 8))))
  end.

Lemma ordinary K m ro arrays v a b obj : heap_on K m ro arrays v -> K b ->
  object_region b (m_regions m) = Some obj -> explains K m v a (addr b) (object_cap b (ro b)).
Proof.
  intros Heap Keep Found. pose proof (headers_on _ _ _ _ _ Heap _ _ Keep Found) as Header.
  pose proof (lower_range _ _ _ _ Header) as Range.
  pose proof (end_word _ _ _ _ Header) as End. rewrite bytes_set_reg in End.
  unfold explains,decide. rewrite (ordinary_flags _ _ _ _ Header),End, (proj2 (Z.eqb_neq (addr b) 0) ltac:(lia)).
  unfold object_cap. destruct (ro b); unfold returned_data; cbn [ptr_addr ptr_cap];
    destruct (a =? 0); try reflexivity; rewrite Found; unfold live_bit; destruct (r_life obj) eqn:Life; try now eexists.
  all: destruct (a mod 8 =? 0) eqn:Align; [|now eexists]; destruct (a <? addr b) eqn:Low; [now eexists|].
  all: destruct (a <? r_end obj) eqn:High.
  all: try solve [apply Z.ltb_lt in High; apply Z.ltb_ge in Low; apply Z.eqb_eq in Align; exists b,obj; auto 9].
  all: apply Z.ltb_ge in High; rewrite Z.max_l by lia; reflexivity.
Qed.

(** A stale pointer may still name its old header, or the collector
    may have redirected it to the free singleton. Both have the free
    flag set and the IR remembers the same dead region. *)
Theorem agrees K m ro arrays v a b cap : heap_on K m ro arrays v -> lower_on K m ro v b cap ->
  explains K m v a b cap.
Proof.
  intros Heap [[[Root Kept]|(d & obj & Found & Dead & _ & -> & Cases)]|[(n & -> & Header)|[(d & -> & <- & Header)|(k & i & -> & -> & Held)]]].
  - destruct Root as [|d obj Found].
    + unfold explains,decide,returned_data. cbn [ptr_addr ptr_cap]. destruct (a =? 0); [reflexivity|now eexists].
    + destruct Kept as [Bad|(i & Eq & Keep)]; [destruct (ro d); discriminate|].
      assert (i = d) by (unfold object_cap in Eq; destruct (ro i), (ro d); congruence). subst i.
      eapply ordinary; eassumption.
  - assert (Flags : (Z.land (read_at S16 (bytes v) (b-2)) 1924 =? 0) = false /\ b <> 0).
    { destruct Cases as [[-> H]|[_ [H _]]]; pose proof (lower_range _ _ _ _ H);
        rewrite (ordinary_flags _ _ _ _ H); split; try lia; unfold live_bit; now try rewrite Dead. }
    destruct Flags as [Flags NZ]. unfold explains,decide. rewrite Flags,(proj2 (Z.eqb_neq _ _) NZ).
    unfold object_cap. destruct (ro d); unfold returned_data; cbn [ptr_addr ptr_cap];
      destruct (a =? 0); try reflexivity; rewrite Found; cbn; rewrite Dead; now eexists.
  - unfold explains,decide,returned_data. cbn [ptr_addr ptr_cap]. rewrite split_flags,(function_flags _ _ Header).
    destruct (a =? 0); [reflexivity|]. destruct (b =? 0); now eexists.
  - unfold explains,decide,returned_data. cbn [ptr_addr ptr_cap]. rewrite split_flags,(function_flags _ _ Header).
    destruct (a =? 0); [reflexivity|]. destruct (b =? 0); now eexists.
  - unfold explains,decide,returned_data. cbn [ptr_addr ptr_cap].
    rewrite split_flags,(flags_reject _ _ _ (special_headers _ _ _ _ _ Heap _ _ Held)).
    destruct (a =? 0); [reflexivity|]. destruct (addr i =? 0); now eexists.
Qed.
