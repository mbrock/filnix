(** A nested call borrows the caller's stack arguments. The callee
    can change local objects through their [[capability|capabilities]],
    but it must preserve private slots and the saved frame link. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64AllocatedHome Amd64NativeHeap Amd64LocalAccessLayout Amd64LocalAccessSeparate
  Located LocatedAllocation Gimso SelectHeap SelectRep.
Import ListNotations.
Local Open Scope Z_scope.

(** Every physical stack home comes from the slot table. This lets
    the layout proof separate it from a local object's entire storage. *)
Lemma home_slot f pl rc n k d : occupies (allocated_placement f pl rc) n k (HSlot d) ->
  exists key, slot (rc_cx rc) key = Some d.
Proof.
  intros [Eq|[_ Eq]]; cbn [allocated_placement pm_home pm_lower] in Eq.
  - unfold temp_home, key_pm_loc in Eq. destruct (has_home _ _ _); [|discriminate].
    destruct (nm_find n (rc_reg rc)); [discriminate|]. exists (KTmp n).
    destruct (slot _ _); inversion Eq. reflexivity.
  - unfold lower_home in Eq. destruct (has_home _ _ _); [|discriminate].
    exists (KLower (KTmp n)). destruct (slot _ _); inversion Eq. reflexivity.
Qed.

Lemma local_private rc s id obj a : locals_separate (rc_cx rc) -> saves_below_locals rc ->
  nm_find id (cx_locals (rc_cx rc)) = Some obj -> private_word rc s a ->
  a + 8 <= at_slot s (ls_aux obj) \/ at_slot s (local_top obj) <= a.
Proof.
  intros Layout Saves Local Word. destruct (Layout id obj Local) as (Bounds & Slots & _).
  unfold local_bounds in Bounds. unfold private_word in Word. unfold frame_link, at_slot in *. unfold local_top in *.
  assert (Apart : forall key d, slot (rc_cx rc) key = Some d ->
    d <= ls_payload obj - ls_padded obj \/ ls_aux obj + 8 <= d).
  { intros key d E. exact (Slots _ _ E). }
  destruct Word as [(key & d & Slot & ->)|[(x & Save & Ne)|[_ ->]]]; [specialize (Apart _ _ Slot); lia| |lia].
  destruct Save as [[-> _]|[[-> _]|[(d & Slot & -> & _)|[(r & d & Reg & -> & _)|Link]]]];
    unfold frame_link, at_slot in *; try lia.
  - specialize (Apart _ _ Slot). lia.
  - specialize (Saves _ _ _ _ Local Reg). lia.
  - destruct (rc_framed rc) in Link; intuition lia.
Qed.

(** The location semantics lets a call destroy R10 and R11. We
    choose their actual machine words, including for dead temporaries.
    The allocation proof decides which names can still be read. *)
Definition refresh (st : store) v : store := fun h =>
  match h with
  | HReg HR10 => CWord (WInt (get_reg S64 R10 v))
  | HReg HR11 => CWord (WInt (get_reg S64 R11 v))
  | _ => st h
  end.

Lemma refresh_loses sy f st v : loses (lo_return (allocated_layout sy) f) st (refresh st v).
Proof.
  intros [r| |] Keep; try reflexivity. destruct r; try reflexivity; exfalso; apply Keep;
    cbn [allocated_layout lo_return]; unfold scratch_home; eexists; split; simpl; auto.
Qed.

(** The caller needs the new heap only to interpret its old roots.
    This statement does not require unchanged payloads, shadow words,
    or a fixed set of objects. *)
Theorem resume_frame f pl rc s m ro arrays st u v m' ro' :
  let pm := allocated_placement f pl rc in
  body pm rc s m ro arrays st u -> intact rc s u v ->
  get_reg S64 RBP v = get_reg S64 RBP u -> stack v = stack u -> top_link s v = top_link s u ->
  (forall r, In r callee_saved_hregs -> get_reg S64 (home_register r) v = get_reg S64 (home_register r) u) ->
  (forall lw cap, native_root m ro lw cap -> native_root m' ro' lw cap) ->
  homes pm rc s m' ro' (refresh st v) v /\ frame rc s v.
Proof.
  intros pm [_ Homes (BP & SP & Thread & Regs & Words) _ _] Keep Base Stack Link Saved Roots.
  assert (Cell : forall c x, encodes m ro c x -> encodes m' ro' c x).
  { intros [w|i|cap] x; [destruct w; trivial|trivial|apply Roots]. }
  assert (Word : forall a, private_word rc s a -> read_at S64 (bytes v) a = read_at S64 (bytes u) a).
  { intros a Private. apply read_at_agree. exact (Keep a Private). }
  split.
  - intros n k h Member Here. specialize (Homes n k h Member Here).
    destruct h as [r|d|]; [| |exact I].
    + destruct Homes as [Kind Value]. split; [exact Kind|].
      destruct r; try reflexivity; rewrite Saved by (simpl; tauto); now apply Cell.
    + destruct Homes as (Kind & Range & Align & Value).
      split; [exact Kind|]. split; [exact Range|]. split; [exact Align|].
      unfold contents. rewrite Word; [now apply Cell|].
      destruct (home_slot _ _ _ _ _ _ Here) as [key Slot]. left. now exists key,d.
  - unfold frame. rewrite Base, Stack. split; [exact BP|]. split; [exact SP|]. split; [exact Thread|].
    split; [intros r CS Missing; rewrite Saved by assumption; now apply Regs|].
    intros a x At. rewrite <- (Words a x At). destruct (Z.eq_dec a (tls s + 16)) as [->|Ne].
    + exact Link.
    + apply Word. right. left. now exists x.
Qed.

(** ## Borrowing the stack

    Each call moves the stack down by one return address or more.
    A nested function's stack arguments belong to its caller. Only
    the outermost function borrows arguments from outside the file. *)

Lemma pushed_stack u addr : 8 <= stack u -> stack (push_address u addr) = stack u - 8.
Proof.
  intro Low. unfold stack, push_address. rewrite get_set_reg_same by easy. rewrite wrap_wrap.
  apply wrap_small. pose proof (get_reg_range S64 RSP u). unfold stack in *. lia.
Qed.

Lemma pushed_tls u addr : tls (push_address u addr) = tls u.
Proof. unfold tls, push_address. rewrite get_set_reg_other by discriminate. reflexivity. Qed.

Lemma chain_bounds md outer cs entry v links : chain md outer cs entry v links ->
  stack entry <= stack outer /\ limit entry = limit outer /\ tls entry = tls outer.
Proof.
  intro Chain. induction Chain; [auto using Z.le_refl|].
  rewrite pushed_stack by lia. rewrite pushed_tls. intuition (congruence || lia).
Qed.

Definition borrowed outer inner := inner = outer \/
  forall i, In (LocStack i) (inputs (call_function inner)) ->
    limit (call_machine inner) - 16 <= stack (call_machine inner) + 8 + 8*i /\
    stack (call_machine inner) + 16 + 8*i <= stack (call_machine outer).

Theorem local_owned md outer inner cs v links m u p n r :
  chain md (call_machine outer) cs (call_machine inner) v links -> borrowed outer inner ->
  FileCall.owned inner m u p n r -> FileCall.owned outer m u p n r.
Proof.
  intros Chain [->|Args]; [trivial|]. destruct (chain_bounds _ _ _ _ _ _ Chain) as (SP & Limit & TLS).
  unfold FileCall.owned. intros [Stack|[Thread|[[Read (i & InArg & Lo & Hi)]|Heap]]].
  - left. intuition lia.
  - right. left. now rewrite <- TLS.
  - specialize (Args i InArg). left. split; [lia|]. split; [lia|congruence].
  - right. right. right. assumption.
Qed.

(** ## The collector's view

    The active frame contributes a separate link. Starting at its
    predecessor, the collector sees exactly the framed callers in
    youngest-first order before it reaches the original thread link. *)
Fixpoint linked_prefix v tail head (links : list Z) : Prop :=
  match links with
  | [] => head = tail
  | p::ps => head = p /\ p <> 0 /\ linked_prefix v tail (read_at S64 (bytes v) p) ps
  end.

Lemma frame_top rc s u : frame rc s u ->
  top_link s u = if rc_framed rc then frame_link rc s else top_link s s.
Proof.
  intros (_ & _ & _ & _ & Words). apply Words. right. right. right. right.
  destruct (rc_framed rc); [right|]; split; reflexivity.
Qed.

Lemma frame_parent rc s u : frame rc s u -> rc_framed rc = true ->
  read_at S64 (bytes u) (frame_link rc s) = top_link s s.
Proof.
  intros (_ & _ & _ & _ & Words) Framed. apply Words. right. right. right. right.
  rewrite Framed. left. split; reflexivity.
Qed.

Theorem chain_links md outer cs entry v links : chain md outer cs entry v links ->
  linked_prefix v (top_link outer outer) (top_link entry entry) links.
Proof.
  intro Chain. induction Chain as [v|lf pd cs parent before u addr v links m pl rc ro sy f
    Chain IH Plan Ctx Body Range Order TLS Limit Top Base Regs Keep Args Bounds Link]; [reflexivity|].
  pose proof (body_frame _ _ _ _ _ _ _ _ Body) as Frame.
  rewrite (frame_top _ _ _ Frame) in Top.
  assert (Thread : tls (push_address u addr) = tls parent) by (now rewrite pushed_tls).
  unfold top_link at 2. rewrite Thread. fold (top_link parent (push_address u addr)). rewrite Top.
  destruct (rc_framed rc) eqn:Framed; [|exact IH].
  destruct (Link eq_refl) as [Nonzero Apart]. split; [reflexivity|]. split; [exact Nonzero|].
  rewrite <- (frame_parent _ _ _ Frame Framed) in IH.
  assert (Private : private_word rc parent (frame_link rc parent)).
  { right. left. exists (top_link parent parent). split; [|exact Apart].
    right. right. right. right. rewrite Framed. left. split; reflexivity. }
  rewrite (read_at_agree S64 _ _ _ (Keep _ Private)). exact IH.
Qed.

Theorem suspended_prefix md outer cs entry v links rc : chain md outer cs entry v links ->
  frame rc entry v ->
  linked_prefix v (top_link outer outer)
    (if rc_framed rc then read_at S64 (bytes v) (top_link entry v) else top_link entry v) links.
Proof.
  intros Chain Frame. rewrite (frame_top _ _ _ Frame). destruct (rc_framed rc) eqn:E.
  - rewrite (frame_parent _ _ _ Frame E). now apply (chain_links md _ cs).
  - now apply (chain_links md _ cs).
Qed.
