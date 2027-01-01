(** Free leaves the payload in place and changes the header to describe
    an empty object. The caller keeps its stack and its other roots. *)
From Stdlib Require Import List String ZArith Lia Bool.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
 Amd64Checks Amd64Aux Gimso SelectTerms SelectRep SelectRuntime SelectFootprint SelectHeap
 ImageViews Amd64AuditTransfer Amd64AuditRegisters Amd64NativeHeap.
From Backend Require DirectGrants SelectFree SelectPublication LockHelpers.
From Backend Require Import ErrFiles ErrLinks ErrSlot.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Definition w := ErrLinks.W empty_frame.
Definition clear s := 128 + stack_slack <= limit s /\ 128 <= tls s /\ 128 <= stack s.
Lemma clear_frame u : DirectGrants.frame first u -> clear u.
Proof. intros [->|(L & T & S & _)]; [vm_compute;easy|]. unfold clear. rewrite L,T. change (98312 <= stack u < 131400) in S. split; [vm_compute;easy|split; [vm_compute;easy|lia]]. Qed.
Lemma keep v t m u K ro arr J flag aux (loan:function_call -> Prop) :
 (forall c, loan c -> clear (call_machine c)) -> history t u -> authorized w K -> authorized w J -> heap_on J u flag aux t ->
 keeps_heap w K loan v t m ro arr J u flag aux.
Proof.
 intros High H Old Auth Heap. split; [exact Heap|]. split; [exact Auth|].
 split; [intros k i Held; contradiction (Old k i Held)|].
 split; [intros; eapply no_shadow; [exact H|exact Heap|exact Auth]|].
 split; [|split; [intros c _ _ x Bad; contradiction|]].
 - intros c L _ x X b r B R. destruct (High c L) as (Low & Thread & Stack).
   pose proof (plain _ _ _ _ _ H Heap) as Zero. pose proof (ErrLinks.range _ _ _ _ H R).
   split; [|split; [intros [NZ _]|intros a q (o & _ & _ & NZ & _)]; contradiction (NZ (Zero b r B R))].
   destruct X as [Res|Meta|Frame|n g f Row Range|g Bad|y d o a lw Ch D F P NZ].
   + unfold reserved,cc,cc_at in Res; lia.
   + pose proof (meta empty_frame _ Meta); lia.
   + destruct Frame as (p & o & _ & Hi & [[A|(i & [I _] & A)]|(q & Aux & A)]);
      try pose proof (storage_floor (call_machine c) (stack (call_machine c)+8) p o q 128 ltac:(lia) ltac:(lia) Aux); lia.
   + destruct (published_entry _ _ _ Row) as (_ & -> & _). change (16 <= x < 32) in Range. lia.
   + contradiction.
   + contradiction (NZ (Zero d o D F)).
 - intros c L _ y M C. destruct (High c L) as (Low & Thread & Stack).
   eapply ErrLinks.move; [exact H|exact Heap|exact Auth|exact M|]. intros x X. apply C. unfold cc,cc_at; lia.
Qed.
Lemma words v z h a : h <= 128 -> 128 <= a -> same_word v (paint v z h) a.
Proof. intros H A. split; [apply read_at_agree; intros; apply ErrSlot.outside; lia|reflexivity]. Qed.
Lemma calling v z h : high v = true -> h <= 128 -> thread_call 0 None v (paint v z h).
Proof.
 unfold high. rewrite andb_true_iff,!Z.leb_le. intros [S T] H. split; [constructor|].
 - intros r Outside. destruct r; try reflexivity. exfalso. apply Outside. now left.
 - intros a [A _]. apply words;lia.
 - apply words; [lia|unfold thread_top_frame;lia].
Qed.
Lemma borrow c name v z h : (name = "filc_allocate" \/ name = SelectFree.implementation) -> high v = true ->
 128 <= tls (call_machine c) -> h <= 128 -> borrowed_storage w c name v (paint v z h).
Proof.
 unfold high. rewrite andb_true_iff,!Z.leb_le. intros N [S _] T H. change (128 <= stack v) in S.
 split; [reflexivity|]. split.
 - intros x _ _ [X _]. apply ErrSlot.outside. destruct N as [->| ->]; change (stack v + 0 <= x) in X; lia.
 - split; [intros _ _; split; [apply LockHelpers.clean|intros g Bad;contradiction]|]. split; [reflexivity|]. split.
   + intros x M. pose proof (meta empty_frame x M). split; [apply ErrSlot.outside; lia|reflexivity].
   + split.
     * split.
       -- intros o p a _ P. split; [apply words;lia|]. split; [intros;apply words;lia|]. intros _ i [I _]. apply words;lia.
       -- intros p o _ P _ q A _. apply words; [lia|]. exact (storage_floor v (stack v) p o q 128 S ltac:(lia) A).
     * split; [apply words;assumption|]. unfold cache_effect. assert (E : may_publish w name = false) by (destruct N as [->| ->];reflexivity).
       rewrite E. intros n g f Row x R. destruct (published_entry _ _ _ Row) as (_ & -> & _). change (16 <= x < 32) in R.
       split; [apply ErrSlot.outside;lia|reflexivity].
Qed.
Lemma release c K m ro arr v p t : SelectFree.offered w c K m ro arr v p -> take v = Some t ->
 SelectFree.returns w c K m ro arr v p t.
Proof.
 intros (Stack & _ & Thread & Limit & _ & _ & Addr & Home & H & Old & Auth & _).
 unfold take. destruct (_ && _) eqn:E; [|discriminate]. rewrite !andb_true_iff,Z.leb_le,!Z.eqb_eq in E.
 destruct E as ((((Hi & Floor) & Arg) & Lower) & Tag). intros Call. injection Call as <-.
 change (history v m) in H. assert (Rows : m_regions m = [live;PublishedData.obj]) by
   (destruct (proj1 (proj1 H)) as [[_ Z]|[[R _]|[_ Z]]]; congruence).
 assert (Above : clear (call_machine c)).
 { unfold high in Hi. rewrite andb_true_iff,!Z.leb_le in Hi. change (128 <= stack v /\ 128 <= reg64_at v RDI) in Hi.
   unfold clear. lia. }
 rewrite Addr in Arg. rewrite Lower in Home.
 assert (Cap : ptr_cap p = object_cap slot (ro slot)).
 { destruct Home as [[[Native _]|(b & r & _ & _ & _ & _ & _ & Bad & _)]|
     [(n & _ & B & _)|[(b & _ & _ & Bad & _)|(k & i & _ & _ & Held)]]].
   - inversion Native; subst. match goal with R : object_region _ _ = Some _ |- _ =>
       destruct (one _ _ _ _ H R) as [[-> _]|[-> _]]; [discriminate|reflexivity] end.
   - discriminate.
   - change (ErrFiles.lower n = Some 112) in B. unfold ErrFiles.lower in B. repeat destruct (name_eqb _ _); discriminate.
   - contradiction.
   - contradiction (Auth k i Held). }
 set (u := mkMem (m_bytes m) [dead;PublishedData.obj] (m_aux m) (atomic_address m)).
 assert (N : history (paint v 112 112) u).
 { destruct H as ([Rows2 [M Mark]] & Fix & Data). split.
   - unfold phase. rewrite ErrSlot.inside by lia. split; [right;right;now split|]. split; [exact M|intros;apply ErrSlot.inside;lia].
   - split; [intros x X; rewrite ErrSlot.outside by (unfold fixed in X;lia); exact (Fix x X)|].
     intros x X. rewrite ErrSlot.outside by lia. exact (Data x X). }
 exists u. split.
 - cbn [free_res]. rewrite Cap,Arg. unfold object_cap. destruct (ro slot); cbn [cap_free_res]; unfold object_free_res; rewrite Rows;reflexivity.
 - split; [apply calling;auto with zarith|]. split; [reflexivity|]. split; [reflexivity|]. split.
   + rewrite Arg. split.
     * intros _. unfold word_at. rewrite (slot_read _ _ S64 (112-8) H ltac:(lia) ltac:(vm_compute;easy)),Tag.
       rewrite (slot_read _ _ S64 (112-16) N ltac:(lia) ltac:(vm_compute;easy)),(slot_read _ _ S64 (112-8) N ltac:(lia) ltac:(vm_compute;easy)). repeat split.
     * intros x _ X. apply ErrSlot.outside;lia.
   + split; [apply borrow;[now right|exact Hi|exact (proj1 (proj2 Above))|lia]|]. split; [intros x Bad;contradiction|].
     split; [exact N|]. eapply keep; [intros d ->;exact Above|exact N|exact Auth|exact Auth|].
     eapply rebuild; [exact H|exact Old|exact N|exact Auth|reflexivity|intros;apply ErrSlot.outside;lia|auto|reflexivity|reflexivity|intros;repeat split| |discriminate].
     intro B. assert (R : object_region slot (m_regions m) = Some live) by (rewrite Rows;reflexivity).
     split; [|exact (plain _ _ _ _ _ H Old _ _ B R)].
     rewrite <- (readonly_flag _ _ _ _ (headers_on _ _ _ _ _ Old _ _ B R)). exact (readonly_flag _ _ _ _ (proj1 (ErrSlot.header _ _ _ H R))).
Qed.
