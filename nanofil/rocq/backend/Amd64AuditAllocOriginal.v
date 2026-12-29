(** The extra root authorizes only the fresh object.
    We translate the audit's permissions back to the
    caller's original heap. The caller retains its return
    address and saved registers even when the allocator
    maps new pages. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Checks
  Amd64NativeHeap Amd64AuditWorld Amd64AuditAccess Amd64AuditRegisters
  Amd64AuditABI Amd64AuditAlloc Amd64AuditAllocFresh Amd64AuditAllocWorld.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Projecting permissions

    A payload access in the enlarged world has two
    possible sources. The original argument still needs
    its original permission. The freshly returned pointer
    needs permission for the new region. *)

Lemma old_root_distinct a w e r :
  well_placed a w -> allocation_result a w e -> In r (root_registers a) ->
  root_word w r <> allocation_base e.
Proof.
  intros Layout Done Root.
  destruct (entry_roots _ _ Layout _ Root) as [|b obj Old].
  - pose proof (allocation_small _ _ _ Done). lia.
  - pose proof (alloc_separate _ _ _ Done _ _ Old). pose proof (allocation_extent e). lia.
Qed.

Lemma old_root_region a w e r obj :
  well_placed a w -> allocation_result a w e -> ~ In RAX (root_registers a) ->
  In r (root_registers a) ->
  object_region (root_id (enlarged_world w e) r)
    (m_regions (objects (enlarged_world w e))) = Some obj ->
  object_region (root_id w r) (m_regions (objects w)) = Some obj.
Proof.
  intros Layout Done Free Root Here.
  assert (Other : r <> RAX) by (intros ->; contradiction).
  unfold root_id in Here. rewrite (enlarged_authority _ _ _ Other) in Here.
  destruct (enlarged_cases a w e (root_id w r) obj Done Here) as [[Eq _]|[_ Old]].
  - exfalso. apply (old_root_distinct _ _ _ _ Layout Done Root). now rewrite <- (root_address _ _ _ Layout Root), Eq.
  - exact Old.
Qed.

Lemma allocation_permission a w e p n need al :
  well_placed a w -> allocation_result a w e -> ~ In RAX (root_registers a) ->
  admitted_payload (enlarged_bounds a) (enlarged_world w e) p n need al ->
  admitted_payload a w p n need al \/ allocated_access w e p n need al.
Proof.
  intros Layout Done Free (r & obj & [<-|Root] & Here & Lo & Hi & Access).
  - rewrite (enlarged_result _ _ _ Done) in Lo.
    change (object_region (allocation_id w e) (m_regions (enlarged_heap w e)) = Some obj) in Here. rewrite (enlarged_new w e) in Here. injection Here as <-.
    right. exact (conj Lo (conj Hi Access)).
  - left. exists r,obj. split; [exact Root|].
    split; [exact (old_root_region _ _ _ _ _ Layout Done Free Root Here)|].
    assert (Other : r <> RAX) by (intros ->; contradiction).
    unfold root_word in Lo. rewrite (enlarged_input _ _ _ Other) in Lo.
    split; [exact Lo|]. split; [exact Hi|].
    rewrite <- (old_access_unchanged _ _ _ _ _ _ _ _ Layout Done Root).
    now rewrite (enlarged_authority _ _ _ Other) in Access.
Qed.

Lemma allocation_allowed a w e p n need :
  well_placed a w -> allocation_result a w e -> ~ In RAX (root_registers a) ->
  allowed (enlarged_bounds a) (enlarged_world w e) p n need ->
  extended_allowed a w p n need.
Proof.
  intros Layout Done Free Permit.
  destruct Permit as [Lo Hi Limit | Lo Hi Limit | r obj ReadOnly Roots Here Lo Hi |
    r obj al Roots Here Lo Hi Access].
  - left. exact (InStack a w _ _ _ Lo Hi Limit).
  - left. exact (InThread a w _ _ _ Lo Hi Limit).
  - destruct Roots as [<-|Root].
    + rewrite (enlarged_result _ _ _ Done) in Lo, Hi.
      right. exists e. split; [exact Done|]. left. now repeat split.
    + left. assert (Other : r <> RAX) by (intros ->; contradiction).
      unfold root_word in Lo, Hi. rewrite (enlarged_input _ _ _ Other) in Lo, Hi.
      exact (InHeader a w _ _ _ _ _ ReadOnly Root
        (old_root_region _ _ _ _ _ Layout Done Free Root Here) Lo Hi).
  - assert (User : admitted_payload (enlarged_bounds a) (enlarged_world w e) p n need al).
    { exists r,obj. now repeat split. }
    destruct (allocation_permission _ _ _ _ _ _ _ Layout Done Free User)
      as [(q & reg & Root & Region & Lower & Upper & Check)|Fresh].
    + left. exact (InPayload a w _ _ _ _ _ _ Root Region Lower Upper Check).
    + right. exists e. split; [exact Done|]. right. now exists al.
Qed.

(** ## Projecting effects

    The new object is writable. It is disjoint from all
    protected objects of the caller, so they remain
    protected throughout the rest of the procedure. *)

Lemma enlarged_protected a w e b obj :
  allocation_result a w e -> ~ In RAX (root_registers a) ->
  object_region b (m_regions (objects w)) = Some obj -> write_protected a w b ->
  write_protected (enlarged_bounds a) (enlarged_world w e) b.
Proof.
  intros Done Free Here Protected r [<-|Root].
  - change (Obj (allocation_id w e) <> Obj b).
    intro Eq. injection Eq as <-. exact (older_distinct _ _ _ _ _ Done Here eq_refl).
  - assert (Other : r <> RAX) by (intros ->; contradiction).
    rewrite (enlarged_authority _ _ _ Other). now apply Protected.
Qed.

Theorem enlarged_intact a w e t :
  well_placed a w -> intact a w (before_alloc e) -> allocation_result a w e ->
  ~ In RAX (root_registers a) ->
  intact (enlarged_bounds a) (enlarged_world w e) t -> extends_intact a w t.
Proof.
  intros Layout Before Done Free [[Map Headers] Ret Safe].
  destruct (allocation_preserves _ _ _ Layout Before Done) as [Grow Same Return Protected].
  constructor.
  - intros x Here. rewrite Map. exact (Grow x Here).
  - intros b reg Here x At.
    rewrite (Headers _ _ (enlarged_old _ _ _ _ _ Done Here) _ At).
    exact (Same _ _ Here _ At).
  - intros x At. rewrite (Ret _ At). exact (Return _ At).
  - intros b reg Here Guard x At.
    rewrite (Safe _ _ (enlarged_old _ _ _ _ _ Done Here)
      (enlarged_protected _ _ _ _ _ Done Free Here Guard) _ At).
    exact (Protected _ _ Here Guard _ At).
Qed.

Theorem enlarged_restored a w e target t :
  well_placed a w -> intact a w (before_alloc e) -> allocation_result a w e ->
  ~ In RAX (root_registers a) ->
  restored (enlarged_bounds a) (enlarged_world w e) target t ->
  extends_restored a w target t.
Proof.
  intros Layout Before Done Free [Safe Target Stack Registers]. constructor.
  - exact (enlarged_intact _ _ _ _ Layout Before Done Free Safe).
  - rewrite Target. apply read_at_agree. intros i Range.
    apply (old_return _ _ _ (allocation_preserves _ _ _ Layout Before Done)).
    change (0 <= i < 8) in Range. change (sp w <= sp w + i < sp w + 8). lia.
  - exact Stack.
  - intros r Saved. rewrite (Registers _ Saved). apply enlarged_input.
    intros ->. apply Saved. right. now left.
Qed.
