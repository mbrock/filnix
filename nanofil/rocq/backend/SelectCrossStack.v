(** A caller places arguments that do not fit in registers above
    the return address. All of those words must fit inside the stack
    the first caller lent to this thread. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Plan Abi Layout Amd64Machine Amd64Flow Amd64File Amd64Procedure Gimso SelectRep
  Amd64Word Amd64Memory Amd64NativeHeap Amd64AuditWorld Amd64AuditInterface SelectHeap SelectFootprint
  SelectRuntime SelectRetained SelectContext SelectCrossHeap.
Local Open Scope Z_scope.

Lemma bank_span ks rs x lo : let '(ls,hi,_) := bank_locations ks rs x lo in
  lo <= hi /\ forall i, In (LocStack i) ls <-> lo <= i < hi.
Proof.
  revert rs x lo. induction ks as [|k ks IH]; intros rs x lo; [simpl; split; [lia|intro i; lia]|].
  cbn [bank_locations]. destruct (float_class k); [destruct (x <? eight)|destruct rs];
    match goal with |- context [bank_locations ks ?r ?n ?s] =>
      specialize (IH r n s); destruct (bank_locations ks r n s) as [[ls hi] last] end;
    destruct IH as [Size Slots].
  all: split; [lia|]; intro i; cbn [In]; rewrite Slots.
  all: split; [intros [Eq|Range]; [inversion Eq; lia|lia]|intro Range].
  all: try (right; lia).
  all: destruct (Z.eq_dec lo i); [left; congruence|right; lia].
Qed.

Section Stack.
Variable F : SelectContext.context.
Variable w : SelectRuntime.world.
Variable c : function_call.
Let s := call_machine c.
Let base := outer F.
Let f := call_function c.
Let env := Amd64AuditWorld.World s (call_memory c) (readonly F) (fun _ => CNone).
Hypothesis Entry : entered F w c.
Hypothesis Nested : stack s < stack base.

Lemma below i : In (LocStack i) (inputs f) -> 0 <= i /\ stack s + 16 + 8*i <= stack base.
Proof.
  intros I. destruct Entry as (_ & _ & _ & _ & [[E _]|Args] & _).
  - unfold s,base in Nested. rewrite E in Nested. lia.
  - split; [|exact (proj2 (Args i I))]. unfold inputs,typed_locations in I.
    match type of I with context [bank_locations ?ks ?rs 0 0] =>
      pose proof (bank_span ks rs 0 0) as Span; destruct (bank_locations ks rs 0 0) as [[ls hi] last] end.
    exact (proj1 (proj1 (proj2 Span i) I)).
Qed.

Lemma subloan x : lent c x -> reserved base x.
Proof.
  pose proof Entry as (_ & _ & _ & _ & _ & Limit & Thread & High & _).
  unfold lent,typed_locations. cbn zeta. unfold reserved,cc,cc_at,base. rewrite Limit,Thread.
  pose proof below as Args. unfold inputs,typed_locations,f in Args.
  match goal with |- context [bank_locations ?ks ?rs 0 0] =>
    pose proof (bank_span ks rs 0 0) as Span; destruct (bank_locations ks rs 0 0) as [[ls hi] last] end.
  cbn [fst snd] in Args |- *. destruct Span as [Size Slots].
  destruct (Z.eq_dec hi 0); [lia|]. specialize (Args (hi-1) (proj2 (Slots (hi-1)) ltac:(lia))). unfold s,base in Args. lia.
Qed.

Variable o : function_call.
Variable image : machine.
Variable floor : Z.
Hypothesis Outer : outermost w o image floor.
Hypothesis Base : outer F = call_machine o.
Hypothesis Loan : loan F = lent o.

Lemma limits : stack base + 8 <= size_modulus S64 /\ tls base + 24 <= size_modulus S64 /\
  0 <= limit base - stack_slack /\
  (tls base + 24 <= limit base - stack_slack \/ stack base + 8 <= tls base) /\
  forall x, limit base - stack_slack <= x < stack base + 8 \/ tls base <= x < tls base + 24 -> mapped s x = true.
Proof.
  destruct (reservation _ _ _ _ Outer) as (sy & spec & u & _ & _ & Init & Check & _ & (Low & Sep & Map) & _).
  pose proof (FileCall.entry_top Check) as SP. pose proof (FileCall.entry_thread_top Check) as TLS.
  unfold base. rewrite Base, <- Init. split; [exact SP|]. split; [exact TLS|]. split; [exact Low|]. split; [exact Sep|].
  intros x X. destruct Entry as (_ & _ & _ & Back & _). unfold s. rewrite Back; [rewrite Base,<- Init; exact (Map x X)|].
  rewrite Loan. rewrite Init in X. destruct X; [now apply lent_stack|right; now left].
Qed.

Lemma cross_entry a : 8 <= stack_depth a <= stack s + 16 -> FileCall.entry_check (function_lower w) a env /\
  backing (limit s - stack_slack) env.
Proof.
  intros [Lower Bound]. destruct limits as (SP & TLS & Low & Sep & Map).
  pose proof Entry as (_ & _ & Align & _ & _ & Limit & T & Depth & _).
  fold s base in Align,Limit,T,Depth. split.
  - constructor; [exact Bound|exact Align|change (stack s + 8 <= size_modulus S64); lia|
      change (tls s + 24 <= size_modulus S64); lia|].
    intro Room. change (limit s < stack s - stack_depth a + 16) in Room. constructor.
    + change (8 <= stack_depth a <= stack s). unfold stack_slack in Low. lia.
    + exact Align.
    + change (stack s + 8 <= size_modulus S64). lia.
    + change (tls s + 24 <= size_modulus S64). lia.
    + change (tls s + 24 <= stack s - stack_depth a \/ stack s+8 <= tls s). unfold stack_slack in Sep. lia.
    + intros r Bad. contradiction.
  - split; [lia|]. split.
    + change (tls s + 24 <= limit s - stack_slack \/ stack s+8 <= tls s). lia.
    + intros x X. change (limit s - stack_slack <= x < stack s+8 \/ tls s <= x < tls s+24) in X. apply Map. lia.
Qed.

Lemma cross_inputs (K : oid -> Prop) : inline_space o -> (forall b, K b -> kept F b) -> FileCall.stack_inputs_for f env K.
Proof.
  intros [_ Inline] Sub i I. destruct (below i I) as [Lo Hi]. destruct limits as (SP & _ & _ & Sep & Map).
  pose proof Entry as (_ & Low & _ & _ & _ & Limit & T & _ & State & _).
  fold s base in Low,Limit,T. split; [exact Lo|]. split; [change (stack s + 8 + 8*i + 8 <= size_modulus S64); lia|].
  intros x X. change (stack s+8+8*i <= x < stack s+8+8*i+8) in X.
  assert (Reserved : reserved base x) by (left; lia).
  split; [apply Map; left; lia|]. split.
  { change (~reserved s x). intros [Bad|[Bad|Buffer]]; try lia.
    unfold cc in Buffer. rewrite T in Buffer. unfold base in *. rewrite Base in *.
    exact (proj2 (Inline x Buffer) ltac:(lia)). }
  intros b obj B O. apply Sub in B. change (~in_array (arrays_of s) b obj x). unfold in_array.
  assert (Eq : arrays_of s b = arrays F b) by exact (proj2 (array_on _ _ _ _ _ (before _ _ _ Entry) b obj B O)).
  rewrite Eq. exact (proj1 (proj2 (apart _ _ _ _ _ _ _ State x (protect_reserved _ _ _ _ _ _ _ Reserved) b obj B O))).
Qed.
End Stack.
