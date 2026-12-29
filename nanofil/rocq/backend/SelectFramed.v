(** An outside caller needs more than the value in the result registers.
    Its spills must survive the call, and each saved [[lower]] must still
    describe a pointer in the same heap as the result. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Regs Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64Step
  Amd64NativeHeap Amd64AllocatedHome Amd64Procedure Amd64File Located Gimso
  SelectHeap SelectFootprint SelectRep SelectRuntime SelectRetained SelectReturn.
Local Open Scope Z_scope.

(** The caller describes its storage by address. It need not use the
    compiler's frame layout or even have an IR function. *)
Record footprint := Footprint {
  private : Z -> Prop;
  roots : Z -> cap -> Prop
}.

Definition unchanged F s v := forall x, private F x ->
  bytes v x = bytes s x /\ mapped v x = mapped s x.

Definition separated F (K : Z -> Prop) m arrays := forall x, private F x ->
  forall b obj, K b -> object_region b (m_regions m) = Some obj ->
    (x < b \/ r_end obj <= x) /\ ~ in_array arrays b obj x.

Definition typed F w K m ro v := forall p cap, roots F p cap ->
  home_lower w K m ro v (word_at v p) cap.

(** The caller includes all eight bytes of each slot in its footprint.
    The collector finds nonzero lowers by following the frame links,
    rather than by consulting the caller's description. *)
Definition frame_ready F w md c :=
  let s := call_machine c in let m := call_memory c in
  (forall x, private F x -> ~ lent c x /\
    forall n g flag, data_cache w n = Some (g,flag) -> x < address g \/ address g+16 <= x) /\
  (forall p cap, roots F p cap -> (forall x, p <= x < p+8 -> private F x) /\
    accessible S64 p s = true /\ (word_at s p <> 0 -> exists a o i,
      linked_frame s (saved_origin s) a o /\ listed w o (word_at s o) /\
      ordinary s (word_at s o) i /\ p = a+16+8*i)) /\
  FileCall.ready_for (function_lower w) (fun K ro => caller_roots w K ro s m (call_arguments c) /\
    cache_state w K m ro s /\ origin_tables w md s /\
    shadow_rules w s K m (arrays_of s) s /\ protected_apart w s K m (arrays_of s) s /\
    separated F K m (arrays_of s) /\ typed F w K m ro s) md c.

(** A returning helper can allocate storage for a new object or an
    auxiliary array. Neither may overlap the caller's private bytes.
    The collector may drop only roots that the caller no longer needs. *)
Definition frame_runtime F w rt c := forall name v t,
  valid_call w name v -> borrows w c name v -> call_helper rt name v = Some t ->
  unchanged F v t /\ forall K m ro arrays,
    represents_memory w t m -> heap_on K m ro arrays t ->
    separated F K m arrays.

(** The located frame has disappeared by the time control reaches the
    caller. Only its memory enters the retained heap invariant. *)
Definition retained_world w md c m v K ro arrays :=
  exists l, lc_mem l = m /\ retained_on w md c l v K ro arrays.

Definition restored c pc v := let s := call_machine c in
  pc = caller_pc s /\ stack v = wrap S64 (stack s + 8) /\
  get_reg S64 RBP v = get_reg S64 RBP s /\
  (forall r, In r callee_saved_hregs -> get_reg S64 (home_register r) v = get_reg S64 (home_register r) s) /\
  top_link s v = top_link s s.

Definition words_on w K m ro c pc v o :=
  FileCall.registers K ro m (fn_ret (call_function c)) pc v o /\
  match o with
  | Ret (WPtr p) => home_lower w K m ro v (get_reg S64 RCX v) (ptr_cap p)
  | _ => True end.

Record preserved F w md c m v K ro arrays : Prop := {
  retained_at_exit : retained_world w md c m v K ro arrays;
  unlocked : lock_state w (bytes v) (tls (call_machine c)) = released;
  backing_kept : backed c v;
  limit_kept : word_at v (tls (call_machine c)) = limit (call_machine c);
  bytes_kept : unchanged F (call_machine c) v;
  roots_kept : typed F w K m ro v
}.

(** The epilogue writes just the top link in the thread record. The
    caller's stack limit occupies the first word of that record. *)
Lemma unlink_preserves F w md c m u t K ro arrays :
  ready w md c -> frame_ready F w md c -> preserved F w md c m u K ro arrays ->
  mapped t = mapped u ->
  (forall x, x < tls (call_machine c)+16 \/ tls (call_machine c)+24 <= x -> bytes t x = bytes u x) ->
  preserved F w md c m t K ro arrays /\
  forall lw cap, home_lower w K m ro u lw cap -> home_lower w K m ro t lw cap.
Proof.
  intros Ready [Away [Slots _]] [(l & <- & Kept) Lock Back Limit Same Roots] Map Eq.
  assert (Change : private_change (call_machine c) u t).
  { intros x Out. split; [apply Eq; lia|now rewrite Map]. }
  assert (Move : forall lw cap, home_lower w K (lc_mem l) ro u lw cap -> home_lower w K (lc_mem l) ro t lw cap).
  { intros lw cap Root. eapply home_change; [exact Root|reflexivity|auto|auto|].
    intros x Meta. apply Change. destruct (proj2 (proj2 (initial_origins _ _ _ Ready)) x Meta) as [_ Out].
    unfold reserved in Out. lia. }
  assert (Keep : unchanged F u t).
  { intros x P. split; [apply Eq|now rewrite Map]. destruct (Away x P) as [Out _]. unfold lent in Out. lia. }
  split; [constructor|exact Move].
  - exists l. split; [reflexivity|]. eapply retained_change; eassumption.
  - rewrite (proj2 (private_stable _ _ _ Ready u t _ (history_at _ _ _ _ _ _ _ _ Kept) Change)). exact Lock.
  - intros x L. rewrite Map. now apply Back.
  - rewrite <- Limit. apply read_at_agree. intros i R. cbn in R. apply Eq. lia.
  - intros x P. destruct (Keep x P), (Same x P). split; congruence.
  - intros p cap Slot. apply Move. replace (word_at t p) with (word_at u p); [now apply Roots|].
    symmetry. apply read_at_agree. intros i R. cbn in R. apply Keep. apply (proj1 (Slots p cap Slot)). lia.
Qed.

(** ## Returning to the outside caller

    The last two instructions pop RBP and the return address. They leave
    the result registers and the caller's storage alone, so we can give
    the caller one heap witness for all its pointers. *)

Definition framed_result F w md c why t o m := match why with
  | Returned pc => restored c pc t /\ exists K ro arrays,
      words_on w K m ro c pc t o /\ preserved F w md c m t K ro arrays
  | _ => FileCall.result (function_lower w) c why t o m end.

Lemma framed_result_old F w md c why t o m : framed_result F w md c why t o m ->
  FileCall.result (function_lower w) c why t o m.
Proof.
  destruct why as [pc| |]; try exact (fun H => H).
  intros [[Addr [SP [BP [Saved Top]]]] (K & ro & arrays & [Words Root] & State)].
  destruct (retained_at_exit _ _ _ _ _ _ _ _ _ State) as (l & <- & Kept).
  split.
  - exists K,ro,arrays. split; [eapply retained_heap; exact Kept|exact Words].
  - split; [exact Addr|]. split; [exact SP|]. split; [exact BP|]. split; [exact Saved|]. split; [exact Top|].
    destruct o; try exact I. destruct x; try exact I.
    destruct (ptr_cap p) eqn:E; try exact I.
    destruct Root as [[[Native _]|(b & obj & _ & _ & _ & Cap & _)]|(n' & Eq & Pin & _)];
      [inversion Native; destruct (ro (get_reg S64 RCX t)); discriminate|destruct (ro b); discriminate|congruence].
Qed.

Lemma finish_return F w md c m u t K ro arrays o :
  let s := call_machine c in
  let v := set_reg S64 RSP (stack s + 8) (set_reg S64 RSP (stack s) (set_reg S64 RBP (get_reg S64 RBP s) t)) in
  ready w md c -> frame_ready F w md c -> preserved F w md c m u K ro arrays ->
  mapped t = mapped u -> (forall x, x < tls s+16 \/ tls s+24 <= x -> bytes t x = bytes u x) ->
  top_link s t = top_link s s -> get_reg S64 RCX t = get_reg S64 RCX u ->
  (forall r, In r callee_saved_hregs -> get_reg S64 (home_register r) t = get_reg S64 (home_register r) s) ->
  FileCall.registers K ro m (fn_ret (call_function c)) (caller_pc s) t o ->
  match o with
  | Ret (WPtr p) => home_lower w K m ro u (get_reg S64 RCX u) (ptr_cap p)
  | _ => True end ->
  framed_result F w md c (Returned (caller_pc s)) v o m.
Proof.
  intros s v Ready Entry State Map Same Top Y Saved Words Root.
  destruct (unlink_preserves F w md c m u v K ro arrays Ready Entry State Map Same) as [After Move].
  split.
  - split; [reflexivity|]. split; [unfold stack at 1,v; now rewrite get_set_reg_same by easy|].
    split; [change (wrap S64 (wrap S64 (get_reg S64 RBP s)) = get_reg S64 RBP s); unfold get_reg; now rewrite !wrap_wrap|].
    split; [intros r CS; specialize (Saved r CS); destruct r; exact Saved|exact Top].
  - assert (Pin : match o with
      | Ret (WPtr p) => home_lower w K m ro v (get_reg S64 RCX v) (ptr_cap p)
      | _ => True end).
    { destruct o; try exact I. destruct x; try exact I.
      change (home_lower w K m ro v (get_reg S64 RCX t) (ptr_cap p)). rewrite Y. now apply Move. }
    exists K,ro,arrays. split; [|exact After]. split; [|exact Pin].
    unfold FileCall.registers,exit_registers in Words |- *. repeat match goal with
    | |- context [match ?x with _ => _ end] => destruct x end; try exact Words.
    all: split; [exact (proj1 Words)|split; [exact (proj1 (proj2 Words))|exact (proj1 (home_evidence _ _ _ _ _ _ _ Pin))]].
Qed.
