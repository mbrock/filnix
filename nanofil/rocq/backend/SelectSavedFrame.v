(** The caller recovers its frame in two stages. First the callee
    returns the old stack and a filled buffer. Then the caller writes
    the results to its own homes. Only the first stage needs the old
    contents of every byte above the buffer. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Syntax Values Semantics.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Flow Amd64File Amd64AuditCompiler Amd64StaticUsesLines Located LocatedAllocation
  SelectTerms SelectRep SelectFile SelectFragment SelectMoves SelectStack SelectCall SelectReturn
  SelectInv SelectRelease ResultArea ResultExit SelectBuffer.
From Backend Require SelectSavedCopies SelectSavedReturn SelectRuntime SelectSuspended
  SelectBufferCall SelectBufferRet SelectBufferPop.
Import ListNotations.
Local Open Scope Z_scope.
Module C := SelectSavedCopies.
Module R := SelectSavedReturn.

(** Frame slots lie below the saved base pointer. The allocator also
    leaves room for the origin word next to the collector link. *)
Lemma local rc s t ks hs : Forall2 (C.destination rc s t) ks hs -> forall p y z,
  frame rc s z -> local_bytes s z y -> local_bytes s z (C.replay s t p hs y).
Proof.
  intro Dests. induction Dests as [|k h ks hs Dest More IH]; intros p y z Frame Same.
  - exact Same.
  - cbn [C.replay]. apply IH; [exact Frame|]. intros q Q. rewrite <- Same by exact Q.
    destruct h as [r|d|]; [reflexivity| |contradiction]. apply write_bytes_outside. cbn.
    destruct Dest as [_ [Range _ _ _ Bound _ _ Sep]]. rewrite (frame_top _ _ _ Frame) in Q.
    unfold stack_slack in Q. destruct (rc_framed rc); unfold at_slot in *; [specialize (Sep eq_refl)|]; lia.
Qed.

Section Parent.
Context {rt os} (a : addresses rt (output_lines os)) (w : SelectRuntime.world) (md : Syntax.module)
  (outer parent c : function_call) (l : lconfig) (before : machine) (lf : lframe) (pl : plan) (rc : rctx)
  (n : Z) (ws : list Plan.word) (site : nat) (u t : machine).
Let par := call_machine parent.
Let o := call_machine outer.
Let s := entry c.
Let sy := module_symbols md.
Let f := lf_fn (lc_frame l).
Let pm := function_placement sy (lf_fn lf).
Let lend := fun p => stack before - buffer_bytes n <= p < stack before.
Let resume st m fuel := mkLConfig (with_store lf st) (lc_callers l) m fuel.
Hypothesis Ready : SelectRuntime.ready w md outer.
Hypothesis Cont : R.continuation w md os rt a outer parent c l before lf pl rc n ws site u.
Hypothesis Back : backed outer t.
Hypothesis Restored : R.restored md outer parent c l lf rc n ws t.
Hypothesis Links : callers_linked w o s u.
Hypothesis Limit : SelectRuntime.word_at u (tls s) = limit s.
Context (T : FileCall.table) (K : SelectFootprint.tracked) (ro : oid -> bool) (m : Memory.mem) (r : rctx) (out : outcome).
Hypothesis Delivered : SelectBufferRet.delivered T K ro m c n u r lend t out.

(** The child may change the heap. Its reply confines the last stores
    to the result area and the thread's top link. Neither overlaps a
    saved caller or the thread's stack limit. *)
Lemma project h j m' fuel :
  let z := released (buffer_bytes n) j (released (packet n ws) h t) in
  active_frame w md os a outer par (resume (refresh (lf_store lf) z) m' fuel) z.
Proof.
  intro z. destruct (R.apart w md os rt a outer parent c l before lf pl rc n ws site Ready u Cont) as [_ Off].
  destruct Cont as (_ & State & Old & Fn & _ & Plan & Alloc & Fr & N & Small & Packet & Loan & TLS & _ &
    (v & ls & Passed & Entered & Susp) & Same).
  destruct (SelectBufferCall.from_caller w md outer c rt rc n ws par before v l _ pl
    Ready State Old Plan Alloc Fr Small Passed Entered Packet N) as (_ & _ & Lim & Region & Head).
  fold s o in Lim,Region,Head,TLS. destruct Delivered as (Map & _ & _ & _ & Bytes).
  assert (ZB : bytes z = bytes t) by (unfold z; now rewrite !released_bytes).
  assert (ZM : mapped z = mapped t) by (unfold z; now rewrite !released_map).
  assert (ZBack : backed outer z) by (intros p L; rewrite ZM; now apply Back).
  assert (Private : private_change o u z).
  { intros p Outside. rewrite ZB,ZM,Map. split; [|reflexivity]. apply Bytes.
    - intro A. apply Outside. left. now apply Region.
    - intros _. unfold SelectBufferPop.off_top. fold s. rewrite TLS. lia. }
  assert (Child : callers_linked w o s z).
  { apply (keep_nodes w md outer s u z Ready Links Private). intros p origin x Node X.
    rewrite ZB. destruct (Links _ _ Node) as (_ & Away & _). apply Bytes.
    - intro A. assert (Below : x < p).
      { clear X Away. induction Node as [Nz|q tag Path IH Nz]; [exact (Head x A Nz)|].
        destruct (Links _ _ Path) as (_ & _ & _ & _ & Up). specialize (Up Nz). specialize (Region x A). lia. }
      lia.
    - intros _. unfold SelectBufferPop.off_top. fold s. lia. }
  assert (Stack : forall p, stack before <= p < stack o + 8 -> bytes z p = bytes before p).
  { intros p X. destruct Susp as (_ & _ & _ & Snapshot & _).
    rewrite ZB,Bytes; [rewrite Same; [now apply Snapshot|exact X]| |exact (fun _ => Off p X)].
    intro A. pose proof (granted _ _ _ Loan p A) as Lend. unfold lend in Lend. lia. }
  destruct Susp as (Tail & _ & _ & _ & Bounds & Thread & Top & _).
  destruct (chain_bounds _ _ _ _ _ _ Tail) as (High & Low & Th).
  destruct State as [(p & q & P & Q & Body) Paid Area Slots [rest [Older Callers]] OldLinks Ret Align _ Origin].
  fold sy f in P,Q,Plan,Alloc,Fn. assert (p = pl) by congruence. subst p. assert (q = rc) by congruence. subst q.
  pose proof (body_frame _ _ _ _ _ Body) as Before.
  pose proof (suspended_floor _ _ _ Before Bounds) as Floor.
  pose proof (proj2 (proj2 (proj2 (Restored h j)))) as Now. fold z pm in Now.
  pose proof (Area pl rc Plan Alloc) as Exit.
  fold par o in High,Low,Th,Before,Floor,Exit,Now,Bounds,Thread,Top.
  assert (NZ : frame_link rc par <> 0).
  { pose proof (exit_low _ _ _ Exit). pose proof (proj1 (exit_link _ _ _ Exit Fr)). unfold frame_link,at_slot. lia. }
  constructor; cbn [resume with_store lc_frame lc_callers lf_fn lf_store]; try rewrite Fn.
  - exists pl,rc. cbn [resume with_store lc_frame lf_fn lf_store]. rewrite Fn.
    split; [exact Plan|]. split; [exact Alloc|]. now rewrite Fn in Now.
  - exact Paid.
  - intros p q A B. exact (proj1 (frame_mapping outer par before z q Old ZBack High Low Th (Area _ _ A B))).
  - intros p q d k off A B Member Occ.
    eapply (proj2 (frame_mapping outer par before z q Old ZBack High Low Th (Area _ _ A B))).
    exact (Slots _ _ _ _ _ A B Member Occ).
  - exists rest. split; [eapply chain_above; [exact Older|]|eapply SelectSuspended.keep_callers; [exact Older|exact Callers|]];
      intros; apply Stack; unfold o,par in *; lia.
  - exact (tail_links _ _ _ _ _ _ _ Child OldLinks High Thread Top Fr NZ Before (body_frame _ _ _ _ _ Now)).
  - exact Ret.
  - exact Align.
  - fold s in Thread. rewrite <- Thread,Low,<- Lim,<- Limit. apply read_at_agree. intros i I. cbn in I.
    refine (proj1 (Private (tls s+i) _)). pose proof (limit_apart w md outer o before [] [] Ready (chain_nil _ _ _)).
    rewrite TLS. unfold cc,cc_at. lia.
  - intros p q A B F. unfold f,sy in *. rewrite Plan in A. injection A as <-. rewrite Alloc in B. injection B as <-.
    destruct (Origin _ _ Plan Alloc F) as (which & Kind & At). exists which. split; [exact Kind|].
    rewrite At. f_equal. symmetry. apply read_at_agree. intros i I. cbn in I. apply Stack.
    specialize (Bounds _ (or_intror (or_intror (conj Fr eq_refl)))). fold par. lia.
Qed.

(** A spill changes local bytes, so the caller need not recover a
    snapshot of its own slots after the copies. The new body supplies
    those values. The projected frame supplies the older callers. *)
Theorem transport ks hs h k j st m' fuel :
  Forall2 (C.destination rc par t) ks hs ->
  let y := SelectSavedStatus.checked k (released (packet n ws) h t) in
  let v := released (buffer_bytes n) j (C.replay par t (base c+8) hs y) in
  mapped v = mapped t -> body pm rc par st v ->
  active_frame w md os a outer par (resume st m' fuel) v.
Proof.
  intros Dests y v Map Body.
  eapply keep_frame_local; [exact Ready|exact (project h j m' fuel)| |reflexivity| |reflexivity|].
  - destruct Cont as (_ & _ & _ & Fn & _ & Plan & Alloc & _).
    exists pl,rc. cbn [resume with_store lc_frame lf_fn lf_store]. unfold pm in Body.
    rewrite Fn in Body |- *. auto.
  - now rewrite Map,!released_map.
  - intros p Q. unfold v. rewrite released_bytes. eapply local; [exact Dests| | |exact Q].
    + exact (body_frame _ _ _ _ _ (proj2 (proj2 (proj2 (Restored h j))))).
    + intros x _. rewrite released_bytes. reflexivity.
Qed.
End Parent.
