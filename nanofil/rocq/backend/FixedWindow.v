(** The adapter writes below its public return address. The private
    call can borrow the copied arguments there without touching the
    [[frame]] that supplied the packet. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64File Amd64ProcedureLoop Gimso SelectTerms SelectRep SelectStack SelectRuntime
  SelectGenericEntry SelectGenericRead SelectCrossStack.
From Backend Require SelectHomes SelectReturn BufferedOrigin FixedSender.
Import ListNotations.
Local Open Scope Z_scope.

Lemma loan c label u : let s := call_machine c in let f := call_function c in
  let b := mkFunctionCall label f (call_arguments c) (call_memory c) u in
  stack u + 16 + stack_bytes (SelectHomes.stack_words f) = stack s ->
  limit u - stack_slack + 8 <= stack u -> borrowed c b.
Proof.
  intros s f b SP Low. right. unfold b. cbn [call_machine call_function]. intros i I.
  unfold inputs,typed_locations in I. unfold SelectHomes.stack_words,typed_locations,stack_bytes,sixteen in SP.
  match type of I with context [bank_locations ?ks ?rs 0 0] =>
    pose proof (bank_span ks rs 0 0) as Span; destruct (bank_locations ks rs 0 0) as [[ls hi] last] end.
  cbn [fst snd] in I,SP. apply (proj1 (proj2 Span i)) in I. fold s.
  pose proof (Z.div_mod (hi+1) 2 ltac:(lia)). pose proof (Z.mod_pos_bound (hi+1) 2 ltac:(lia)). lia.
Qed.

Lemma window w md c how need h t pc : let s := call_machine c in
  let pop := stack_bytes (SelectHomes.stack_words (call_function c)) in let u := push_address t pc in
  BufferedOrigin.fixed_ready w md c how -> installed (ready_bank c s need h) t pop ->
  stack u + 16 + pop = stack s -> limit s - stack_slack + 8 <= stack u ->
  mapped u = mapped s /\ stack u < stack s /\ stack u mod 16 = 8 /\
  (forall x, x < stack u \/ stack s <= x -> bytes u x = bytes s x) /\
  top_link s u = top_link s s /\ SelectReturn.caller_pc u = wrap S64 pc /\
  word_at u (stack s - 8) = get_reg S64 RBX s /\ get_reg S64 RBX u = tls s /\
  (forall r, In r [RBP;R12;R13;R14;R15] -> get_reg S64 r u = get_reg S64 r s) /\
  word_at u (stack s) = SelectReturn.caller_pc s.
Proof.
  intros s pop u Ready (Range & Mod & Pos & Map & Keep & Same) SP Low.
  destruct (FixedSender.bounds _ _ _ _ Ready) as (_ & _ & Base & Sep & _).
  destruct Ready as (_ & site & xs & (_ & _ & _ & _ & _ & _ & Align & _) & _).
  fold s in Base,Sep,Align. pose proof (get_reg_range S64 RSP s) as S. fold (stack s) in S.
  assert (Bank : stack (ready_bank c s need h) = stack s - 8).
  { change (wrap S64 (wrap S64 (stack s - 8)) = stack s - 8). rewrite wrap_wrap,wrap_small; lia. }
  assert (At : stack u = stack t - 8) by lia.
  assert (Image : bytes u = write_at S64 (bytes t) (stack u) pc).
  { rewrite At. unfold u,push_address. cbn [bytes set_reg set_bytes].
    rewrite wrap_small; [reflexivity|pose proof (get_reg_range S64 RSP t); unfold stack in *; lia]. }
  assert (Outside : forall x, x < stack u \/ stack s <= x -> bytes u x = bytes s x).
  { intros x X. rewrite Image. unfold write_at. rewrite write_bytes_outside by (cbn; lia).
    rewrite Same by lia. change (write_at S64 (bytes s) (stack s - 8) (get_reg S64 RBX s) x = bytes s x).
    apply write_bytes_outside. cbn; lia. }
  split; [exact Map|]. split; [lia|]. split.
  { pose proof (Z.div_mod (stack s) 16 ltac:(lia)). pose proof (Z.div_mod pop 16 ltac:(lia)).
    symmetry. apply Z.mod_unique with (q:=stack s / 16 - 1 - pop / 16); lia. }
  split; [exact Outside|]. split.
  { apply read_at_agree. intros i I. apply Outside. change (0 <= i < 8) in I. lia. }
  split; [unfold SelectReturn.caller_pc; rewrite Image; apply read_write_at_same|]. split.
  { unfold word_at. rewrite Image,read_write_at_apart by (cbn; lia).
    transitivity (read_at S64 (bytes (ready_bank c s need h)) (stack s - 8)).
    - apply read_at_agree. intros i I. apply Same. change (0 <= i < 8) in I. lia.
    - change (read_at S64 (write_at S64 (bytes s) (stack s-8) (get_reg S64 RBX s)) (stack s-8) = get_reg S64 RBX s).
      rewrite read_write_at_same. apply wrap_small,get_reg_range. }
  split.
  { unfold u,push_address. rewrite get_set_reg_other by discriminate.
    change (get_reg S64 RBX t = tls s). rewrite Keep by (cbn; intuition discriminate).
    unfold ready_bank. rewrite get_set_reg_same by easy. apply wrap_small,get_reg_range. }
  split.
  - intros r R. destruct R as [<-|[<-|[<-|[<-|[<-|[]]]]]]; unfold u,push_address;
      rewrite get_set_reg_other by discriminate; cbn [get_reg set_bytes];
      apply Keep; cbn; intuition discriminate.
  - apply read_at_agree. intros i I. apply Outside. change (0 <= i < 8) in I. lia.
Qed.
