(** We project permissions after [free] back to the
    caller. The only extra permission is a read of
    the released object's header. No operation can
    touch even part of the former payload. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Checks Amd64Flow Amd64Procedure Amd64LoopAttempt
  Amd64NativeHeap Amd64Poll Amd64AuditWorld Amd64AuditState Amd64AuditTransfer
  Amd64AuditRegisters Amd64AuditClaims Amd64AuditCheck Amd64AuditAlloc
  Amd64AuditAllocFresh Amd64AuditAllocWorld
  Amd64AuditAccess Amd64AuditABI Amd64AuditAllocOriginal
  Amd64Release Amd64ReleaseWorld.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Older objects

    The region table still contains the original
    objects. The access check on a caller's pointer
    consults the same entry as it did before allocation. *)

Lemma released_access a w e r p n need al :
  well_placed a w -> allocation_result a w e -> In r (root_registers a) ->
  access_res (released_heap w e) p (authority w r) n need al =
  access_res (objects w) p (authority w r) n need al.
Proof.
  intros Layout Done Root.
  destruct (entry_roots _ _ Layout _ Root) as [|b obj Old]; [reflexivity|].
  pose proof (released_old _ _ _ _ _ Done Old) as Same.
  unfold object_cap. destruct (read_only w b); unfold access_res, cap_access_res;
    now rewrite Old, Same.
Qed.

Lemma released_entry a w e t r reg :
  well_placed a w -> allocation_result a w e -> ~ In RAX (root_registers a) ->
  In r (root_registers a) ->
  object_region (root_id (released_world w e t) r)
    (m_regions (objects (released_world w e t))) = Some reg ->
  object_region (root_id w r) (m_regions (objects w)) = Some reg.
Proof.
  intros Layout Done Free Root Here.
  assert (Other : r <> RAX) by (intros ->; contradiction).
  change (object_region (root_id (enlarged_world w e) r)
    (m_regions (released_heap w e)) = Some reg) in Here.
  unfold root_id in Here. rewrite (enlarged_authority _ _ _ Other) in Here.
  destruct (released_cases a w e (root_id w r) reg Done Here) as [[Eq _]|[_ Old]].
  - exfalso. apply (old_root_distinct _ _ _ _ Layout Done Root). now rewrite <- (root_address _ _ _ Layout Root), Eq.
  - exact Old.
Qed.

Theorem released_permission a w e t p n need al :
  well_placed a w -> allocation_result a w e -> ~ In RAX (root_registers a) ->
  0 < n -> admitted_payload (enlarged_bounds a) (released_world w e t) p n need al ->
  admitted_payload a w p n need al.
Proof.
  intros Layout Done Free Positive (r & obj & [<-|Root] & Here & Lo & Hi & Access).
  - pose proof (proj1 (release_revokes w e p n need al Positive)) as Denied.
    change (access_res (released_heap w e) p (Obj (allocation_id w e)) n need al =
       Some ok) in Access. congruence.
  - exists r,obj. split; [exact Root|].
    split; [exact (released_entry _ _ _ _ _ _ Layout Done Free Root Here)|].
    assert (Other : r <> RAX) by (intros ->; contradiction).
    change (root_word (enlarged_world w e) r <= p) in Lo.
    unfold root_word in Lo. rewrite (enlarged_input _ _ _ Other) in Lo.
    split; [exact Lo|]. split; [exact Hi|].
    rewrite <- (released_access _ _ _ _ _ _ _ _ Layout Done Root).
    rewrite <- (enlarged_authority w e r Other). exact Access.
Qed.

(** ## Excluding partial overlap

    Addresses from a different root cannot reach the
    released object either. The allocation contract
    separates its original extent from every older
    object and from the stack and thread record. *)

Definition after_release a w e p n need :=
  allowed a w p n need \/
  (need = Read /\ allocation_base e - 16 <= p /\ p + n <= allocation_base e).

Lemma released_allowed a w e t p n need :
  well_placed a w -> allocation_result a w e -> ~ In RAX (root_registers a) ->
  0 < n -> allowed (enlarged_bounds a) (released_world w e t) p n need ->
  after_release a w e p n need.
Proof.
  intros Layout Done Free Positive Permit.
  destruct Permit as [Lo Hi Limit | Lo Hi Limit | r obj ReadOnly Roots Here Lo Hi |
    r obj al Roots Here Lo Hi Access].
  - left. exact (InStack a w _ _ _ Lo Hi Limit).
  - left. exact (InThread a w _ _ _ Lo Hi Limit).
  - change (root_word (released_world w e t) r) with (root_word (enlarged_world w e) r) in Lo, Hi.
    destruct Roots as [<-|Root].
    + rewrite (enlarged_result _ _ _ Done) in Lo, Hi. right. now repeat split.
    + left. assert (Other : r <> RAX) by (intros ->; contradiction).
      unfold root_word in Lo, Hi. rewrite (enlarged_input _ _ _ Other) in Lo, Hi.
      exact (InHeader a w _ _ _ _ _ ReadOnly Root
        (released_entry _ _ _ _ _ _ Layout Done Free Root Here) Lo Hi).
  - assert (User : admitted_payload (enlarged_bounds a) (released_world w e t) p n need al).
    { exists r,obj. now repeat split. }
    destruct (released_permission _ _ _ _ _ _ _ _ Layout Done Free Positive User)
      as (q & reg & Root & Region & Lower & Upper & Check).
    left. exact (InPayload a w _ _ _ _ _ _ Root Region Lower Upper Check).
Qed.

Theorem released_disjoint a w e p n need :
  well_placed a w -> allocation_result a w e -> after_release a w e p n need ->
  p + n <= allocation_base e \/ allocation_limit e <= p.
Proof.
  intros Layout Done [Permit|[_ [_ Hi]]]; [|now left].
  pose proof (allocation_extent e).
  destruct Permit as [Lo Hi Limit | Lo Hi Limit | r obj ReadOnly Roots Here Lo Hi |
    r obj al Roots Here Lo Hi Access].
  - pose proof (alloc_stack _ _ _ Done). lia.
  - pose proof (alloc_thread _ _ _ Done). lia.
  - pose proof (root_address _ _ _ Layout Roots). pose proof (alloc_separate _ _ _ Done _ _ Here). lia.
  - pose proof (root_address _ _ _ Layout Roots). pose proof (alloc_separate _ _ _ Done _ _ Here). lia.
Qed.

(** ## Protecting the caller

    The postcondition of the helper supplies the
    caller's values at the return from [free]. The
    instruction proofs preserve those values as the
    procedure continues. *)

Theorem released_intact a w e u t :
  allocation_result a w e -> ~ In RAX (root_registers a) ->
  extends_intact a w u ->
  intact (enlarged_bounds a) (released_world w e u) t -> extends_intact a w t.
Proof.
  intros Done Free [Grow Same Return Protected] [[Map Headers] Ret Safe]. constructor.
  - intros x Here. rewrite Map. exact (Grow x Here).
  - intros b reg Here x At.
    rewrite (Headers _ _ (released_old _ _ _ _ _ Done Here) _ At).
    exact (Same _ _ Here _ At).
  - intros x At. rewrite (Ret _ At). exact (Return _ At).
  - intros b reg Here Guard x At.
    rewrite (Safe _ _ (released_old _ _ _ _ _ Done Here)
      (enlarged_protected _ _ _ _ _ Done Free Here Guard) _ At).
    exact (Protected _ _ Here Guard _ At).
Qed.

Theorem released_restored a w e u target t :
  allocation_result a w e -> ~ In RAX (root_registers a) -> extends_intact a w u ->
  restored (enlarged_bounds a) (released_world w e u) target t ->
  extends_restored a w target t.
Proof.
  intros Done Free Before [Safe Target Stack Registers]. constructor.
  - exact (released_intact _ _ _ _ _ Done Free Before Safe).
  - rewrite Target. apply read_at_agree. intros i Range.
    apply (old_return _ _ _ Before).
    change (0 <= i < 8) in Range. change (sp w <= sp w + i < sp w + 8). lia.
  - exact Stack.
  - intros r Saved. rewrite (Registers _ Saved). apply enlarged_input.
    intros ->. apply Saved. right. now left.
Qed.
