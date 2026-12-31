(** Advancing a variadic cursor overwrites a word in the list object.
    The [[capability]] for that word identifies a retained object. Its
    bytes cannot overlap the stack slots that restore the caller. *)

From Stdlib Require Import List Bool String ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Ops Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Amd64AuditCompiler Amd64StaticUsesLines
  Located LocatedAllocation Gimso SelectTerms SelectRep SelectStack SelectInv SelectDriver SelectReturn
  SelectRuntime SelectRetained SelectRuntimePoll SelectPoll SelectGetter SelectHelper SelectCold SelectCopy
  SelectGetterFrame SelectFile SelectCollect SelectMap SelectMapHelper SelectScalar.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition helper := "filc_get_next_ptr_bytes_for_va_arg".

Lemma list_read m p k x next : va_arg_res k p m = Some (RVal x,next) ->
  access_res m (ptr_addr p) (ptr_cap p) 8 Read 8 = Some ok.
Proof.
  unfold va_arg_res. destruct (access_res _ _ _ _ _ _) as [[[]| |]|]; congruence.
Qed.

(** The caller puts the list address in RDI. To find the top of the
    stack, we use the thread address the caller had before that move.
    Both views share the same stack and saved registers. *)
Definition thread_view s v := set_reg S64 RDI (tls s) v.

Lemma cursor_intact w c v t K m ro arrays p k x next :
  let u := thread_view (call_machine c) v in
  cursor_input w K m ro arrays v p k -> va_arg_res k p m = Some (RVal x,next) ->
  protected_apart w (call_machine c) K m arrays v -> tls u = tls (call_machine c) ->
  limit (call_machine c) <= stack v -> stack v <= top u -> top u + 16 <= stack (call_machine c) -> top u <> 0 ->
  borrowed_storage w c helper v t -> convention 0 (Some (reg64_at v RDI)) v t ->
  top_link (call_machine c) t = top_link (call_machine c) v ->
  intact w c u t /\ word_at t (top u+8) = word_at u (top u+8).
Proof.
  intros u (_ & _ & Heap & Addr & Lower & _) Get Apart Thread Room Low High NZ
    (Map & Stack & _ & _ & Meta & Frames & Limit & _) Conv Head.
  destruct (retained_range _ _ _ _ _ _ _ _ 8 _ _ Heap Lower ltac:(lia) (list_read _ _ _ _ _ Get))
    as (id & obj & EqId & Live & Found & Lo & Hi & _).
  assert (Away : forall y, stack v <= y < stack (call_machine c)+8 -> y < reg64_at v RDI \/ reg64_at v RDI + 8 <= y).
  { intros y Range. assert (R : reserved (call_machine c) y) by (left; unfold stack_slack; lia).
    pose proof (proj1 (Apart y (protect_reserved _ _ _ _ _ _ _ R) _ _ Live Found)). lia. }
  unfold frame_storage in Frames.
  assert (Top : top_link (call_machine c) v = top u) by (unfold top_link; rewrite <- Thread; reflexivity).
  cbn zeta in Frames. change (word_at v (tls (call_machine c) + thread_top_frame)) with (top_link (call_machine c) v) in Frames.
  rewrite Top in Frames. destruct Frames as [Frames Aux].
  assert (Chain : forall o b a, linked_frame u o b a -> frame_chain v (top u) o b a).
  { intros o b a Link. induction Link as [N|h g L IH N]; [now apply current|exact (parent _ _ _ _ _ IH N)]. }
  split.
  - constructor.
    + intros r Ne. rewrite (registers_kept _ _ _ _ Conv r Ne). unfold u,thread_view.
      rewrite get_set_reg_other; [reflexivity|intro Eq; subst r; apply Ne; simpl; tauto].
    + exact (eq_trans Head Top).
    + exact Limit.
    + intros origin Bounds b o Link. destruct (Frames _ _ _ (Chain _ _ _ Link) (proj1 (Bounds _ _ Link))) as [[Next _] [Origin _]].
      split; [exact Next|]. intro Other. exact (proj1 (Origin (or_introl Other))).
    + exact Map.
    + intros y [L Bound] Other Above _. change (stack v <= y) in Above. apply Stack; [exact L|exact Other|].
      split; [change (stack v + 0 <= y); lia|]. split; [apply Away; lia|exact I].
    + exact Meta.
    + intros origin Bounds b o Link. destruct (Frames _ _ _ (Chain _ _ _ Link) (proj1 (Bounds _ _ Link))) as [Next [Origin Row]].
      split; [exact Next|]. split; [intros Ne; apply Origin; now left|exact Row].
    + intros origin Bounds b o Link Upper Lower' i Cell Match q Q.
      destruct (SelectAuxGetter.switch_cell _ _ _ _ _ _ _ _ _ Match Link Cell) as (r & Path & Listed & I' & Good & Apart').
      apply (Aux b r (Chain _ _ _ Path) (proj1 (Bounds _ _ Link)) Listed q); [|exact (Apart' _ Q)].
      exists i. split; [exact I'|]. split; [|exact Q]. eapply SelectAuxKeep.lower_floor; [|exact Good]. lia.
  - destruct (Frames _ _ _ (current v (top u) 0 NZ) Low) as [_ [Origin _]].
    apply Origin. right. change (Some (reg64_at v RDI) <> Some (top u+8)).
    specialize (Away (top u+8) ltac:(lia)). intro E. injection E. lia.
Qed.

(** A write to the list leaves the region table alone. In particular,
    the published cache entries still name the same live objects. *)
Lemma cursor_retained w md c l last v t K ro arrays rt :
  let m := lc_mem l in let next := lc_mem last in
  ready w md c -> honest w rt -> valid_call w helper v -> borrows w c helper v ->
  call_helper rt helper v = Some t -> helper_prefix c v -> retained_on w md c l v K ro arrays ->
  borrowed_storage w c helper v t -> m_regions next = m_regions m -> represents_memory w t next ->
  keeps_heap w K (loans w helper v) v t m ro arrays K next ro arrays ->
  retained_on w md c last t K ro arrays /\
  lock_state w (bytes t) (tls (call_machine c)) = lock_state w (bytes v) (tls (call_machine c)).
Proof.
  intros m next Ready H Valid Loan Call Prefix [_ Lock Apart Private Data Meta Shadows Initial Held Hidden]
    (_ & _ & Locks & Same & Saved & _ & _ & Caches) Regions Hist (_ & _ & NewHandles & Rules & Protect & Space & Stable).
  destruct (Locks Lock Apart) as [Lock' Apart']. split.
  - constructor; try assumption.
    + now apply (Stable c Loan).
    + change (cache_state w K next ro t). unfold cache_state. rewrite Regions.
      exact (cache_unchanged _ _ _ _ v t Data Caches).
    + exact (Protect c Loan Meta).
    + exact (Rules c Loan Shadows).
    + eapply keep_metadata; eassumption.
    + eapply held_helper with (name:=helper); [exact Ready|exact H|exact Valid|exact Loan|exact Call|exact Prefix|eassumption|exact Held|apply (Space c Loan)|auto|].
      intros lw cap Meta' Lower. eapply home_change; [exact Lower|exact Regions|auto|auto|auto|exact Meta'].
    + unfold next in Regions. rewrite Regions. exact Hidden.
  - apply Same. intros [Bad|[Bad|[Bad|[]]]]; discriminate.
Qed.
