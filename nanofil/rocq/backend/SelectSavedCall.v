(** The prologue checker sees a shifted register bank. The IR and the
    reply still name the original call. In particular, the thread comes
    from RSI and the result address comes from RDI. Neither move changes
    the stack word that holds the return address. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Validate.
From Backend Require Import Plan Abi Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Flow Amd64Frame Amd64StaticUsesLines Amd64Labels Amd64EmitListing SelectTerms SelectRep
  SelectEntry ResultArea ResultExit SelectBuffer.
From Backend Require SelectReturn SelectSavedBuffer SelectSavedCell SelectBufferPreserve SetjmpExit.
Local Open Scope Z_scope.
Module S := SelectSavedBuffer.

Lemma original c : call_machine (S.view c) = entry c /\
  stack (entry c) = stack (call_machine c) /\ tls (entry c) = get_reg S64 RSI (call_machine c) /\
  SelectReturn.caller_pc (entry c) = SelectReturn.caller_pc (call_machine c).
Proof.
  destruct (taken_facts (call_machine c)) as (Sp & Th & _ & Bytes & _).
  split; [reflexivity|]. split; [exact Sp|]. split; [exact Th|].
  unfold SelectReturn.caller_pc,entry. now rewrite Bytes,Sp.
Qed.

(** Only the machine instruction checker uses the extra argument.
    The caller's loan covers every stack read before the result area. *)
Theorem start rt rc c pl n im u lend :
  let f := call_function c in let s := entry c in
  pl_return pl = Buffer n -> 0 <= n -> loan lend c n -> 0 <= depth rc ->
  depth rc + 24 <= stack s -> stack s + 8 <= size_modulus S64 ->
  tls s + 24 <= size_modulus S64 ->
  (tls s + 24 <= stack s - depth rc - 24 \/ stack s + 8 <= tls s) ->
  (forall name, In name (symbolic_labels (allocated_tail f pl rc)) -> exists p, symbol_address rt name = Some p) ->
  S.image_for f pl rc = Some im -> S.checked rc im = true -> opened rc s u ->
  installs rt rc (S.view c) (fun v => frame rc s v /\ SetjmpExit.returns_at rc s v (base c))
    (S.rows f pl rc) u.
Proof.
  intros f s Large Count Loan Pos Low High Top Apart Names Run Test Open.
  destruct Loan as [Place Limit Read _]. unfold incoming_words in Place. fold f s in Place.
  refine (S.install rt rc c pl n im u Large Pos Low High Top Apart _ _ Names Run Test Open).
  - change (stack s + 8 + packet n (fast_params (fn_params f)) <= size_modulus S64). lia.
  - intros x Span. fold f in Span. change (stack s + 8 <= x < stack s + 8 + packet n (fast_params (fn_params f))) in Span.
    exact (proj2 (Read x ltac:(fold s; lia))).
Qed.

(** The body can overwrite RAX. The saved word still equals the
    destination that the caller supplied before either entry move. *)
Theorem reached md sy c pl rc n u : let f := call_function c in
  valid md = Some true -> In (IFunc f) md -> lower_function sy f = Some pl ->
  allocated_context sy f pl = Some rc -> pl_return pl = Buffer n ->
  frame rc (entry c) u -> SetjmpExit.returns_at rc (entry c) u (base c).
Proof.
  intros f Valid Fn Low Chosen Large Frame.
  destruct (SelectSavedCell.allocated _ _ _ _ _ Low Chosen Large) as [d Slot].
  pose proof (proj1 (SelectBufferPreserve.isolated _ _ _ _ _ Valid Fn Low Chosen)) as Layout.
  pose proof (proj1 (Layout _ _ Slot)) as Bound.
  exists d. split; [exact Slot|]. split; [exact Bound|].
  exact (S.destination rc (call_machine c) u d Frame Slot Bound).
Qed.
