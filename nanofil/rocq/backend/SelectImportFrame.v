(** The thunk restores two registers from its own stack. The callee
    preserves the other three. Together these guarantees let the caller
    recover its register allocation and the older frames. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64File Amd64AuditCompiler Amd64AllocatedHome Amd64StaticUsesLines Located LocatedAllocation
  Gimso SelectRep SelectFile SelectFragment SelectStack SelectCall SelectDriver SelectInv SelectThunkExit.
From Backend Require SelectRuntime SelectSuspended.
Import ListNotations.
Local Open Scope Z_scope.

Definition thunk_saves entry child := saved_words entry child /\ stack child + 8 <= stack entry - 24 /\
  forall r, In r [R13;R14;R15] -> get_reg S64 r child = get_reg S64 r entry.

Lemma saved_after entry child v : thunk_saves entry child ->
  get_reg S64 RBP v = get_reg S64 RBP child ->
  (forall x, stack entry - 24 <= x < stack entry + 8 -> bytes v x = bytes child x /\ mapped v x = mapped child x) ->
  saved_words entry v.
Proof.
  intros [(BP & Access & A & B & C & D) _] Frame Same.
  assert (Read : forall p, stack entry - 24 <= p <= stack entry -> read_at S64 (bytes v) p = read_at S64 (bytes child) p).
  { intros p Range. apply read_at_agree. intros i I. cbn in I. exact (proj1 (Same (p+i) ltac:(lia))). }
  split; [congruence|]. split.
  - intros p Range. specialize (Access p Range). unfold accessible in *. rewrite all_mapped_spec in Access |- *.
    intros i I. rewrite (proj2 (Same (p+i) ltac:(cbn in I; lia))). now apply Access.
  - rewrite !Read by lia. auto.
Qed.

Lemma unwind_saved entry child v : thunk_saves entry child ->
  (forall r, In r callee_saved_hregs -> get_reg S64 (home_register r) v = get_reg S64 (home_register r) child) ->
  let t := unwind entry v in
  get_reg S64 RBP t = get_reg S64 RBP entry /\
  (forall r, In r callee_saved_hregs -> get_reg S64 (home_register r) t = get_reg S64 (home_register r) entry) /\
  stack t = wrap S64 (stack entry + 8).
Proof.
  intros (_ & _ & High) Regs t. unfold t,unwind,pop. split.
  - rewrite get_set_reg_other,get_set_reg_same by easy. apply wrap_small,get_reg_range.
  - split; [|unfold stack; now rewrite get_set_reg_same].
    intros r Saved. specialize (Regs _ Saved). destruct r; try solve [simpl in Saved; intuition discriminate];
      cbn [home_register] in Regs |- *; repeat rewrite get_set_reg_other by discriminate;
      try solve [rewrite get_set_reg_same by easy; apply wrap_small,get_reg_range];
      rewrite Regs; apply High; simpl; auto.
Qed.

(** The callee can change the heap mapping, so we rebuild the caller's
    slot permissions from the stack loan. The bytes in that loan above
    the thunk still hold the caller's frame and its saved links. *)
Theorem restored_frame w md os {rt} (a : addresses rt (output_lines os)) c l parent before rest pl rc entry child t :
  let base := call_machine c in let lf := lc_frame l in let f := lf_fn lf in
  let next := mkLConfig (with_store lf (refresh (lf_store lf) t)) (lc_callers l) (lc_mem l) (lc_fuel l) in
  active_frame w md os a c parent l before -> backed c before -> backed c t ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> frame_link rc parent <> 0 ->
  suspended md base (lc_callers l) parent before rest rc entry entry ->
  (forall x, stack before <= x < stack base + 8 -> bytes t x = bytes entry x) ->
  get_reg S64 RBP t = get_reg S64 RBP entry -> top_link entry t = top_link entry entry ->
  (forall r, In r callee_saved_hregs -> get_reg S64 (home_register r) t = get_reg S64 (home_register r) entry) ->
  stack t = get_reg S64 RBP t - depth rc -> callers_linked w base child t ->
  tls child = tls parent -> top_link parent child = top_link parent before ->
  SelectRuntime.word_at t (tls base) = limit base -> active_frame w md os a c parent next t.
Proof.
  intros base lf f next State Map Back Plan Ctx Framed NZ Suspended Bytes BP Top Regs SP Links TLS Head Limit.
  destruct State as [(p & r & P & R & Body) Paid Area Slots [ls [Older Callers]] Old Cont Align _ Origin].
  unfold f,lf in *. rewrite Plan in P. injection P as <-. rewrite Ctx in R. injection R as <-.
  destruct (pop_frame md base (lc_frame l) _ entry t parent rest pl rc before entry Suspended Bytes Plan Ctx Body BP Top Regs SP)
    as (_ & Homes & Frame).
  destruct Suspended as (Tail & _ & Low & Snapshot & Bounds & _).
  destruct (chain_bounds _ _ _ _ _ _ Tail) as (Hi & Lim & Thread).
  pose proof (suspended_floor _ _ _ (body_frame _ _ _ _ _ Body) Bounds) as Floor.
  assert (Same : forall x, stack before <= x < stack base + 8 -> bytes t x = bytes before x).
  { intros x X. rewrite Bytes by lia. now apply Snapshot. }
  unfold next. constructor; try assumption.
  - exists pl,rc. split; [exact Plan|]. split; [exact Ctx|]. now constructor.
  - intros pl0 rc0 A B. exact (proj1 (frame_mapping c parent before t rc0 Map Back Hi Lim Thread (Area _ _ A B))).
  - intros pl0 rc0 n k d g pm A B Member Home. eapply (proj2 (frame_mapping c parent before t rc0 Map Back Hi Lim Thread (Area _ _ A B))).
    exact (Slots _ _ _ _ _ A B Member Home).
  - exists ls. split; [eapply chain_above; [exact Older|]|eapply SelectSuspended.keep_callers; [exact Older|exact Callers|]];
      intros; apply Same; unfold base in *; lia.
  - exact (tail_links _ _ _ _ _ _ _ Links Old Hi TLS Head Framed NZ (body_frame _ _ _ _ _ Body) Frame).
  - now rewrite Thread,Lim.
  - intros pl0 rc0 g A B F. unfold g in *. cbn [lc_frame with_store lf_fn] in A,B.
    rewrite Plan in A. injection A as <-. rewrite Ctx in B. injection B as <-.
    destruct (Origin _ _ Plan Ctx F) as (which & Kind & Address). exists which. split; [exact Kind|].
    cbn [lc_frame lf_fn with_store]. rewrite Address. f_equal. symmetry. apply read_at_agree. intros i I. cbn in I. apply Same.
    specialize (Bounds _ (or_intror (or_intror (conj Framed eq_refl)))). lia.
Qed.
