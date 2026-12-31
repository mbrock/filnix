(** A caller saves its return address at byte 131400. An empty list
    passes every check on individual words but omits that address.
    Even a complete list needs a separate check for object headers. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import SelectFootprint Amd64Machine Amd64Word Amd64Memory Amd64Flow Amd64File SelectRep SelectRuntime SelectHeap
  PlainHandles SelectTerms SelectContext SelectImport SelectLinkExample SelectCrossRun SelectCrossImage SelectCrossCut.
Import ListNotations.
Local Open Scope Z_scope.

Example missing : registration_valid shared input child frame empty_frame /\
  ~ registered_at shared input child frame empty_frame.
Proof.
  split.
  - split; [intros x Bad; contradiction|]. split; [intros x cap Bad; contradiction|].
    split; [intros x Bad; contradiction|]. split; [intros x cap Bad; contradiction|]. split; [intros x Bad|split; intros b Bad]; contradiction.
  - intros (_ & Complete & _). apply (proj2 (Complete 131400)). right.
    apply (proj1 valid_stack). change (131312 <= 131400 < 131408). lia.
Qed.

Definition addresses_after := mkMem (fun _ => 0) [mkRegion (Oid 131408 O) 131416 Heap Live] (fun _ => CNone) (fun _ => None).
Definition keep_after := plain (fun b => b = Oid 131408 O).
Definition no_aux (_ : oid) := 0.

(** Suppose an allocator places eight bytes just above the caller's
    stack. The payload misses the stack, but the header covers the
    return address. We compare the two ranges here. We do not claim
    that the allocator can produce this layout. *)
Example header_overlap : separated saved_bytes keep_after addresses_after no_aux start /\
  protected_apart shared start keep_after addresses_after no_aux start /\
  ~ protected_apart shared input keep_after addresses_after no_aux start.
Proof.
  split.
  { apply plain_separated. intros x X b obj Hb E. change (b = Oid 131408 O) in Hb. subst b. change (131312 <= x < 131408) in X.
    split; [left; cbv [Values.addr]; lia|]. split; [intros [Bad _]; now apply Bad|].
    intros a q (r & _ & _ & Bad & _). exfalso. now apply Bad. }
  split.
  - intros x Word b obj Hb E. change (b = Oid 131408 O) in Hb. subst b. change (Some (mkRegion (Oid 131408 O) 131416 Heap Live) = Some obj) in E.
    injection E as Eq. subst obj. split.
    2: { split; [intros [Bad _]; now apply Bad|]. intros a q (r & _ & _ & Bad & _). exfalso. now apply Bad. }
    left. cbv [Values.addr]. destruct Word as [R|M|(p & o & Path & Low & At)|n g flag Data X|g Pending X|u b r a lw Change K O P NZ Read Lost X].
    + change (98304 <= x < 131312 \/ 128 <= x < 152 \/ 256 <= x < 768) in R. lia.
    + pose proof (fixed_addresses x (or_intror M)) as Fixed.
      assert (All : forallb (fun y => y <? 131392) fixed_bytes = true) by (vm_compute; reflexivity).
      apply forallb_forall with (x:=x) in All; [now apply Z.ltb_lt in All|exact Fixed].
    + assert (Only : p = 131360 /\ o = 32768).
      { clear -Path. induction Path as [NZ|p o Path [-> _] NZ]; [now split|exfalso; apply NZ; vm_compute; reflexivity]. }
      destruct Only as [-> ->]. destruct At as [[A|(i & I & A)]|(q & (i & (_ & _ & I) & _) & _)];
        [lia|change (0 <= i < 0) in I; lia|change (0 <= i < 0) in I; lia].
    + discriminate.
    + contradiction.
    + contradiction NZ. reflexivity.
  - intro A. specialize (A 131400 (protect_reserved shared input keep_after addresses_after no_aux start 131400 ltac:(left; change (98304 <= 131400 < 131408); lia))
      (Oid 131408 O) (mkRegion (Oid 131408 O) 131416 Heap Live) eq_refl eq_refl).
    destruct A as [Bad _]. change (131400 < 131392 \/ 131416 <= 131400) in Bad. lia.
Qed.
