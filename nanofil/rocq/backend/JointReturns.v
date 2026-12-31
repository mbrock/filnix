(** When promotion succeeds, the helper returns the snapshot address
    in two registers. It must protect the caller’s storage for every
    packet its input checks admit. *)
From Stdlib Require Import List Bool String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics Identity.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64File Amd64Checks Amd64Aux Gimso SelectTerms SelectRep SelectRuntime SelectFootprint SelectHeap
  SelectGetterExample SelectImportedExample ImageViews ViewCold LockHeap LockPublish LockHelpers
  Amd64GetterCold Amd64AuditRegisters Amd64AuditTransfer.
From Backend Require Import JointFiles JointWorld JointBase JointHeap JointPublish JointCopy JointPromote.
Import ListNotations PublishedData.
Local Open Scope Z_scope.
Lemma regs_ok v : kept_regs v (copy v) caller_saved.
Proof. intros r N. unfold copy. rewrite !get_set_reg_other; try reflexivity; intro E; subst r; apply N; cbn; auto. Qed.
Lemma returns D v : high_frame D -> can_copy v = true -> promote (W D) v (copy v).
Proof.
  intros DH A. destruct (fits _ A) as (Thread & Size & SP & Lo & Hi & _). split.
  - split.
    + constructor; [apply regs_ok|]. intros a [Low _]. change (stack v + 0 <= a) in Low. apply words. lia.
    + unfold top. rewrite Thread. apply words. change (144+8 <= 81904 \/ 81936 <= 144). lia.
  - cbn zeta. split; [reflexivity|]. rewrite Size. change (reg64_at (copy v) RAX) with 81920.
    intros K m ro arr xs Hist Heap Len Packet [NoneIssued _].
    assert (L : List.length xs = 2%nat) by lia. destruct xs as [|x [|y [|z xs]]]; try discriminate.
    assert (X : plain (word_at v 256) x) by (apply (plain_word v m K ro O x _ Hist A NoneIssued); [rewrite Thread; reflexivity|rewrite Thread; exact Lo|exact (Packet O x eq_refl)]).
    assert (Y : plain (word_at v 264) y) by (apply (plain_word v m K ro 1%nat y _ Hist A NoneIssued); [rewrite Thread; reflexivity|rewrite Thread; exact Hi|exact (Packet 1%nat y eq_refl)]).
    pose proof (copied v m x y Hist A X Y) as Post.
    split; [|split; [vm_compute; easy|]].
    + split; [vm_compute; easy|]. split; [reflexivity|]. split; [vm_compute; easy|].
      intros i r R _ Hit. change (collision q 81920 r = true) in Hit. rewrite (miss _ _ Hist A _ _ R) in Hit. discriminate.
    + split; [intros i r R Bad; change (victim q 81920 r = true) in Bad; rewrite (spared _ _ Hist A _ _ R) in Bad; discriminate|]. split; [exact Post|].
      exists 0. rewrite (slot v m Hist A).
      assert (New : shape (next m [x;y]) (grow K sid)
          (fun i => if oid_eqb i sid then true else ro i) (fun i => if oid_eqb i sid then 0 else arr i)).
      { intros i r Kept R. destruct (lookup v m _ _ _ Hist A R) as [[-> ->]|Old].
        - split; [reflexivity|right; repeat split].
        - assert (Ne : i <> sid) by (destruct (before _ _ Hist A _ _ Old) as [[-> _]|High]; [discriminate|intro E; subst; change (2^47 <= 81920) in High; lia]).
          destruct (oid_eqb i sid) eqn:E; [apply oid_eqb_eq in E; contradiction|]. apply (form _ _ _ _ _ Hist Heap i r); cbn [grow members] in Kept; tauto. }
      split; [apply (single _ _ _ _ _ _ Post New NoneIssued); reflexivity|].
      split; [exact NoneIssued|]. split; [intros k i Held; contradiction (NoneIssued k i Held)|].
      split; [intros; exact (rules _ _ _ _ _ _ _ New NoneIssued)|].
      split; [intros c H _; exact (apart D _ _ _ _ _ _ H New)|].
      split; [intros; exact (away _ _ _ _ _ _ DH New NoneIssued)|].
      intros c H _. exact (local_heap _ _ _ _ _ _ H Post New NoneIssued).
Qed.
Lemma storage D c v : high (call_machine c) -> can_copy v = true -> borrowed_storage (W D) c promote_name v (copy v).
Proof.
  intros H A. destruct (fits _ A) as (_ & _ & SP & _). destruct H as (Lim & Id & Top).
  split; [reflexivity|]. split.
  - intros x Loan _ _. apply outside. unfold lent,cc,cc_at in Loan. cbn zeta in Loan. lia.
  - assert (Lock : lock_state (W D) (bytes (copy v)) (tls (call_machine c)) = lock_state (W D) (bytes v) (tls (call_machine c))).
    { rewrite Id. change (ViewCold.lock (bytes (copy v)) 128 = ViewCold.lock (bytes v) 128). unfold ViewCold.lock. now rewrite outside by lia. }
    split.
    + rewrite Lock. intros Clean Apart. split; [|exact Apart]. rewrite Id in *.
      change (coherent v (ViewCold.lock (bytes v) 128)) in Clean. change (coherent (copy v) (ViewCold.lock (bytes v) 128)).
      unfold ViewCold.lock in *. destruct (_ =? _); [|apply clean]. apply acquired.
      destruct Clean as (_ & _ & _ & Pairs). inversion Pairs as [|? ? [[M [N [X Y]]] _] _]; subst.
      unfold cache_pair. cbn [pair address] in *. rewrite (proj1 (words v 16 ltac:(lia))), (proj1 (words v (16+8) ltac:(lia))). now repeat split.
    + split; [intros; exact Lock|]. split; [intros x Meta; split; [apply outside; pose proof (meta D x Meta); lia|reflexivity]|].
      split.
      * split.
        -- intros o p a _ Low. split; [apply words; lia|]. split; [intro; apply words; lia|]. intros _ k [Bound _]. apply words. lia.
        -- intros p o _ Low _ y Aux _. apply words. right. exact (storage_floor v (stack v) p o y 81936 ltac:(lia) ltac:(lia) Aux).
      * split; [apply words; lia|]. intros n g flag Entry x Range. destruct (published_entry _ _ _ Entry) as (_ & -> & _). cbn [address] in Range. split; [apply outside; lia|reflexivity].
Qed.
