(** We prove that every attempt to store through the argument of
    [count_down] has permission from the caller's [[capability]].
    The input address may point anywhere, even at the slot for the
    saved lower bound. We use the first successful check to prove
    that a store cannot reach that slot. *)

From Stdlib Require Import String List ZArith Bool Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Layout Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Checks Amd64Flow Amd64Guarded
  Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64LoopAttempt
  Amd64NativePolicy Amd64NativeHeader Amd64NativeTransfer Amd64NativeHeap
  Amd64NativeEntry Amd64NativeObject Amd64NativeCaller Amd64NativeReuseExample
  Amd64ProcedureLoopExamples Amd64ProcedureLoopCount Amd64ProcedureLoopIRGuard
  Amd64Poll Amd64NativeLoopEntry Amd64NativeLoopEntryExamples.
Import ListNotations CountExecution.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Local Opaque repeat_code.

(** ## The caller's layout

    Nanofil saves registers and metadata in a stack frame.
    It also links that frame into the thread record. The frame
    must miss the heap, and the link must not overwrite a header. *)

Definition count_frame m s :=
  64 <= entry_bp s /\
  (forall base reg, object_region base (m_regions m) = Some reg ->
     Z.max (addr base) (r_end reg) <= entry_bp s - 64 \/ entry_bp s + 8 <= addr base - 16) /\
  outside_headers m (effective_address (mkAddress RDI 16) s) 8.

Definition count_runtime rt m s :=
  count_poll rt s /\
  forall u t, call_helper rt poll_helper u = Some t ->
    get_reg S64 RBP u = entry_bp s ->
    same_headers m u t \/ denied_count s t.

Lemma count_frame_word m s d :
  count_frame m s -> -64 <= d <= 0 ->
  outside_headers m (wrap S64 (entry_bp s + d)) 8.
Proof.
  intros (Bound & Disjoint & _) Offset base reg Region.
  assert (Range : entry_bp s < size_modulus S64).
  { unfold entry_bp. apply wrap_range. }
  rewrite wrap_small by lia. specialize (Disjoint _ _ Region). lia.
Qed.

Lemma headers_refl m s : same_headers m s s.
Proof. split; reflexivity. Qed.

Lemma setup_headers rt h s m i l u v :
  count_frame m s -> (5 <= i < 21)%nat ->
  nth_error repeat_code i = Some l ->
  Amd64NativeLoopEntry.setting_up s i u ->
  get_reg S64 RDI u = get_reg S64 RDI s ->
  procedure_step rt h l u = Some (Continue None,v) ->
  get_reg S64 RDI v = get_reg S64 RDI s /\ same_headers m u v.
Proof.
  intros Frame Bound Line (_ & _ & Sp & Bp & _) Thread Step.
  count_line 21%nat i l Line.
  all: run_count Step.
  all: split; [exact Thread|].
  all: try solve [split; reflexivity].
  all: split; [reflexivity|]; intros b obj Found a Span; cbn [bytes set_bytes];
    apply write_bytes_outside; cbn [size_bytes].
  1: { change (a < entry_bp u \/ entry_bp u + 8 <= a).
    assert (BpEq : entry_bp u = entry_bp s).
    { unfold entry_bp. now rewrite (Sp ltac:(lia)). }
    rewrite BpEq. destruct Frame as (_ & Apart & _).
    specialize (Apart _ _ Found). lia. }
  all: unfold effective_address; cbn [address_base address_displacement].
  all: try solve [
    rewrite (Bp ltac:(lia));
    match goal with
    | |- _ < wrap S64 (entry_bp _ + ?d) \/ _ =>
      pose proof (count_frame_word _ _ d Frame ltac:(lia) b obj Found); lia
    end ].
  rewrite Thread. destruct Frame as (_ & _ & Link).
  specialize (Link _ _ Found). unfold effective_address in Link.
  cbn [address_base address_displacement] in Link. lia.
Qed.

Lemma count_frame_setup rt hs s m k pc v :
  count_frame m s -> arrives rt hs repeat_entry repeat_code s k pc v ->
  (pc <= 21)%nat -> get_reg S64 RDI v = get_reg S64 RDI s /\ same_headers m s v.
Proof.
  intros Frame Seen. induction Seen as [i Entry|n i u name Prior IH At
    |n i u op sz args dst v next Prior IH At Step Next]; intro Bound.
  - split; [reflexivity|apply headers_refl].
  - apply IH. lia.
  - destruct dst as [target|].
    + destruct (Amd64NativeLoopEntry.inside_count _ _ _ _ _ _ _ _ At Step Next ltac:(lia))
        as [_ Edges]. lia.
    + injection Next as <-.
      destruct (Amd64NativeLoopEntry.reaches_setup _ _ _ _ _ _ Prior ltac:(lia)) as [Lo Before].
      destruct (IH ltac:(lia)) as [Thread Keep].
      destruct (setup_headers _ _ _ _ i _ _ _ Frame ltac:(lia) At Before Thread Step)
        as [Same Headers].
      split; [exact Same|exact (same_headers_trans _ _ _ _ Keep Headers)].
Qed.

(** ## Polling and writes

    A poll can preserve the headers or revoke write permission.
    The second case prevents a later store. We keep that case
    separate so that revocation never needs to preserve the
    old object description. *)

Definition count_history m s v :=
  same_headers m s v \/ get_reg S64 RCX s = 0 \/ denied_count s v.

Lemma header_flags_agree m ro s id reg u v :
  represents_headers m ro s ->
  addr id = get_reg S64 RCX s -> object_region id (m_regions m) = Some reg ->
  same_headers m u v ->
  read_at S8 (bytes u) (count_flags s) = read_at S8 (bytes v) (count_flags s).
Proof.
  intros Headers Lower Region [_ Keep].
  pose proof (lower_range _ _ _ _ (Headers _ _ Region)).
  pose proof (get_reg_range S64 RCX s).
  symmetry. apply read_at_agree. intros i Range. apply (Keep _ _ Region).
  unfold count_flags, effective_address. cbn [address_base address_displacement].
  rewrite wrap_small by lia. cbn in Range. lia.
Qed.

Lemma keep_count_history m ro s c u v :
  represents_headers m ro s -> native_root m ro (get_reg S64 RCX s) c ->
  count_history m s u -> same_headers m u v -> count_history m s v.
Proof.
  intros Headers Root [Before|[Null|Denied]] Keep.
  - left. exact (same_headers_trans _ _ _ _ Before Keep).
  - right. now left.
  - right. inversion Root as [|base reg Region].
    + left. reflexivity.
    + right. unfold denied_count in *. rewrite <- (header_flags_agree m ro s base reg u v)
        by (auto; congruence). exact Denied.
Qed.

Record count_input rt s m ro c : Prop := {
  heap_frame : count_frame m s;
  heap_separate : separate_objects m;
  heap_headers : represents_headers m ro s;
  heap_pointer : native_root m ro (get_reg S64 RCX s) c;
  heap_runtime : count_runtime rt m s
}.

Lemma store_history s v m :
  get_reg S64 RCX v = get_reg S64 RCX s ->
  native_policy v None 8 Write 1 ->
  count_history m s v -> same_headers m s v.
Proof.
  intros Base (_ & [Nonzero _] & _ & _ & Header) [Keep|[Null|Denied]].
  - exact Keep.
  - congruence.
  - destruct (Header eq_refl) as [_ Cleared]. exfalso. apply Denied.
    unfold count_flags, effective_address in *.
    cbn [address_base address_displacement] in *. now rewrite Base in Cleared.
Qed.

Definition count_transfer rt hs s (k : nat) v m ro c :=
  same_headers m s v /\
  separate_count_slot s /\
  caller_permission s v m c 0 8 Write /\
  permitted_transfer rt (hs k 37%nat) count_store v m ro (get_reg S64 RCX s)
    c S64 (mkAddress RAX 0) Write 1.

Lemma count_heap_store rt hs s k v m ro c :
  count_input rt s m ro c ->
  arrives rt hs repeat_entry repeat_code s k 37 v ->
  loop_roots s v -> count_history m s v ->
  count_transfer rt hs s k v m ro c.
Proof.
  intros [Frame Separate Headers Root Runtime] Seen (Bp & Addr & Saved) History.
  destruct (loop_store_inputs _ _ _ _ _ _ Seen) as (A & B & Pass).
  unfold count_lower, count_slot, effective_address in B.
  cbn [address_base address_displacement] in B. rewrite Bp in B. unfold saved_count in Saved. rewrite Saved in B.
  rewrite Addr in A.
  pose proof (store_history _ _ _ B Pass History) as Keep.
  pose proof (headers_unchanged _ _ _ _ Headers Keep) as Present.
  pose proof (headers_at_operand _ _ _ _ _ _ Present Root eq_refl eq_refl B) as Input.
  pose proof (native_live _ _ _ _ 8 _ _ ltac:(lia) B Input Pass) as LiveNow.
  assert (Apart : separate_count_slot s).
  { destruct LiveNow as (id & reg & flag & Lower & _ & Region & _ & _ & Lo & Hi).
    destruct Frame as [Bound [Space _]]. specialize (Space _ _ Region).
    unfold separate_count_slot, saved_count.
    assert (Range : entry_bp s < size_modulus S64) by (unfold entry_bp; apply wrap_range).
    rewrite wrap_small by lia. lia. }
  split; [exact Keep|]. split; [exact Apart|]. split.
  - exact (count_permission _ _ _ _ _ _ _ Apart (proj1 Runtime) Seen Input).
  - destruct (every_count_attempt _ _ _ _ _ _ _ _ Seen
      Amd64ProcedureLoopIRGuard.count_store_line eq_refl)
      as (_ & _ & _ & _ & Transfer).
    exact (transfer_preserves_objects _ _ _ _ _ _ _ _ _ _ _ _ _ Separate Present Root B Transfer).
Qed.

(** ## The induction over execution

    At each back edge we need the saved argument and the
    relationship to the incoming headers. A poll can make a
    later visit impossible. A successful store must preserve
    the saved argument and every header for the next visit. *)

Lemma body_headers rt hs s m ro c n i l u dst v :
  count_input rt s m ro c ->
  (21 <= i <= 50)%nat -> nth_error repeat_code i = Some l ->
  loop_roots s u -> count_history m s u ->
  (i = 37%nat -> count_transfer rt hs s n u m ro c) ->
  procedure_step rt (hs n i) l u = Some (Continue dst,v) ->
  count_history m s v.
Proof.
  intros [Frame Separate Headers Root [_ Poll]] Bound Line Roots History Store Step.
  count_line 51%nat i l Line.
  all: try solve [run_count Step; subst v; exact History].
  - destruct (Store eq_refl) as (Original & _ & _ & _ & _ & _ & Effect).
    destruct (Effect _ _ Step) as (_ & _ & _ & Keep & _).
    left. exact (same_headers_trans _ _ _ _ Original Keep).
  - change (procedure_step rt (hs n 46%nat) (ins0 "call" [plt poll_helper]) u =
      Some (Continue dst,v)) in Step.
    rewrite procedure_helper in Step by discriminate.
    destruct (call_helper rt poll_helper u) as [t|] eqn:Call; [|discriminate].
    injection Step as _ <-. destruct (Poll u t Call (proj1 Roots)) as [Keep|Revoked].
    + exact (keep_count_history _ _ _ _ _ _ Headers Root History Keep).
    + right. now right.
  - run_count Step. subst v.
    eapply (keep_count_history _ _ _ _ _ _ Headers Root History).
    eapply write_misses_headers; [exact (count_frame_word _ _ (-56) Frame ltac:(lia))|reflexivity|].
    intros a Outside. cbn [bytes set_bytes]. unfold effective_address.
    cbn [address_base address_displacement]. rewrite (proj1 Roots).
    now apply write_bytes_outside.
Qed.

Lemma initial_roots_and_headers rt hs s m ro c k v :
  count_input rt s m ro c ->
  arrives rt hs repeat_entry repeat_code s k 21 v ->
  loop_roots s v /\ count_history m s v.
Proof.
  intros [Frame _] Seen. split.
  - exact (count_entry_arguments _ _ _ _ _ Seen).
  - left. exact (proj2 (count_frame_setup _ _ _ _ _ _ _ Frame Seen ltac:(lia))).
Qed.

Theorem count_heap_invariant rt hs s m ro c k pc v :
  count_input rt s m ro c ->
  arrives rt hs repeat_entry repeat_code s k pc v ->
  (21 <= pc <= 50)%nat -> loop_roots s v /\ count_history m s v.
Proof.
  intros Input Seen.
  induction Seen as [i Entry|n i u name Prior IH At
    |n i u op sz args dst v next Prior IH At Step Next]; intro Inside.
  - assert (Start : label_pc repeat_code repeat_entry = Some 5%nat)
      by (vm_compute; reflexivity).
    rewrite Start in Entry. injection Entry as <-. lia.
  - destruct (Nat.eq_dec (S i) 21) as [First|Later].
    + pose proof (ArriveLabel _ _ _ _ _ _ _ _ _ Prior At) as Here.
      rewrite First in Here. exact (initial_roots_and_headers _ _ _ _ _ _ _ _ Input Here).
    + exact (IH ltac:(lia)).
  - destruct (Nat.eq_dec next 21) as [First|Later].
    + subst next. eapply initial_roots_and_headers; [exact Input|].
      eapply ArriveNext; eassumption.
    + assert (Body : (21 <= i <= 50)%nat).
      { destruct dst as [target|].
        - exact (proj1 (Amd64NativeLoopEntry.inside_count _ _ _ _ _ _ _ _
            At Step Next (proj2 Inside))).
        - injection Next as <-. lia. }
      destruct (IH Body) as [Roots History].
      assert (Write : i = 37%nat -> count_transfer rt hs s n u m ro c).
      { intros ->. exact (count_heap_store _ _ _ _ _ _ _ _ Input Prior Roots History). }
      split.
      * pose proof (proj1 (heap_runtime _ _ _ _ _ Input)) as Poll.
        eapply (Amd64NativeLoopEntry.through_body _ _ _ _ _ _ _ _
            (fun Eq => proj1 (proj2 (Write Eq))) Poll Body At Roots); [|exact Step].
        intros ->. exact (proj1 (loop_store_inputs _ _ _ _ _ _ Prior)).
      * exact (body_headers _ _ _ _ _ _ _ _ _ _ _ _ Input Body At Roots History Write Step).
Qed.

(** No hypothesis limits the number of visits, requires a
    successful return, or presupposes that the address belongs
    to the heap. We rule out a store into the stack even if
    the caller supplies the address of the saved root itself. *)

Theorem every_count_transfer rt hs s m ro c k v :
  count_input rt s m ro c ->
  arrives rt hs repeat_entry repeat_code s k 37 v ->
  count_transfer rt hs s k v m ro c.
Proof.
  intros Input Seen. destruct (count_heap_invariant _ _ _ _ _ _ _ _ _ Input Seen ltac:(lia))
    as [Roots History]. exact (count_heap_store _ _ _ _ _ _ _ _ Input Seen Roots History).
Qed.

Corollary saved_root_cannot_be_written rt hs s m ro c k v :
  count_input rt s m ro c ->
  get_reg S64 RDX s = saved_count s ->
  ~ arrives rt hs repeat_entry repeat_code s k 37 v.
Proof.
  intros Input Address Seen. destruct (every_count_transfer _ _ _ _ _ _ _ _ Input Seen)
    as (_ & Apart & _). unfold separate_count_slot in Apart. lia.
Qed.

Corollary denied_count_argument rt hs s m ro c k v :
  count_input rt s m ro c ->
  access_res m (get_reg S64 RDX s) c 8 Write 1 <> Some ok ->
  ~ arrives rt hs repeat_entry repeat_code s k 37 v.
Proof.
  intros Input Denied Seen. destruct (every_count_transfer _ _ _ _ _ _ _ _ Input Seen)
    as (_ & _ & [Address [Pass _]] & _).
  rewrite Address, Z.add_0_r in Pass. contradiction.
Qed.
