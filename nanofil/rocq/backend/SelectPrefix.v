(** A recursive call can return to the same instruction as its caller.
    We stop following a call when the processor pops its own return
    word. A return through a deeper slot still belongs to this call. *)

From Stdlib Require Import List String ZArith.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64Procedure
  Amd64ProcedureLoop Amd64File Gimso SelectRep SelectReturn SelectDriver SelectContext.
Import ListNotations.
Local Open Scope Z_scope.

Section Prefix.
Context {rt code} (a : addresses rt code) (F : context) (c : function_call).

Definition resumes l u dst := is_ret l = true /\ stack u = stack (call_machine c) /\
  caller_pc u = continuation F /\ line_at a (continuation F) = Some dst.

Inductive prefix (hs : nat -> nat -> havoc) : nat -> nat -> machine -> Prop :=
| start pc : label_pc code (call_label c) = Some pc -> prefix hs O pc (call_machine c)
| label_step tick pc u name : prefix hs tick pc u ->
    nth_error code pc = Some (Label (LSym name)) -> prefix hs tick (S pc) u
| inside tick pc u op suf args dst v : prefix hs tick pc u ->
    nth_error code pc = Some (Ins op suf args) ->
    file_step a (hs tick pc) pc (Ins op suf args) u = Some (Go dst,v) ->
    ~ resumes (Ins op suf args) u dst -> prefix hs (S tick) dst v
| jump_inside tick pc u op suf args why dst v : prefix hs tick pc u ->
    nth_error code pc = Some (Ins op suf args) ->
    file_step a (hs tick pc) pc (Ins op suf args) u = Some (Halt why,v) ->
    resumes_at a (call_machine c) why v = Some dst -> prefix hs (S tick) dst v.

(** A return to a line in the file ends this call even though the
    machine keeps running. A trap or an external return stops the file. *)
Definition ends why v := exists hs tick pc u op suf args,
  prefix hs tick pc u /\ nth_error code pc = Some (Ins op suf args) /\
  let step := file_step a (hs tick pc) pc (Ins op suf args) u in
  step = Some (Halt why,v) \/ exists dst, step = Some (Go dst,v) /\
    resumes (Ins op suf args) u dst /\ why = Procedure (Returned (continuation F)).

Lemma follows hs tick pc v : prefix hs tick pc v ->
  arrives a hs (call_label c) (call_machine c) tick pc v.
Proof. intro P. induction P; [now apply at_entry|eapply at_label|eapply at_next|eapply at_resume]; eassumption. Qed.

(** The outer caller can justify a helper call in a descendant. Its
    execution reaches the descendant's entry and follows the same steps
    from there, choosing the flags that the descendant used. *)
Lemma from_outer o hs tick pc v : stack (call_machine c) <= stack (call_machine o) ->
  (forall j, label_pc code (call_label c) = Some j -> amd64_reaches a o j (call_machine c)) ->
  prefix hs tick pc v -> amd64_reaches a o pc v.
Proof.
  intros Below At P. induction P.
  - now apply At.
  - destruct IHP as (flags & n & Run). exists flags,n. eapply at_label; eassumption.
  - eapply reaches_step; eassumption.
  - eapply reaches_resume; [eassumption..|]. destruct why; try discriminate. cbn [resumes_at] in *.
    destruct (Z.ltb_spec (get_reg S64 RSP v) (get_reg S64 RSP (call_machine c))) as [Inner|]; [|discriminate].
    unfold stack in Below. rewrite (proj2 (Z.ltb_lt _ _) (Z.lt_le_trans _ _ _ Inner Below)). assumption.
Qed.

Hypothesis outside : line_at a (continuation F) = None.

Lemma external_prefix hs tick pc v : arrives a hs (call_label c) (call_machine c) tick pc v ->
  prefix hs tick pc v.
Proof.
  intro Run. induction Run; [now apply start|eapply label_step; eassumption| |eapply jump_inside; eassumption].
  eapply inside; [eassumption|eassumption|eassumption|]. intros (_ & _ & _ & Eq). congruence.
Qed.

Theorem external_ends why v : ends why v <-> amd64_stops a c why v.
Proof.
  split.
  - intros (hs & tick & pc & u & op & suf & args & Run & Line & [Stop|(dst & _ & (_ & _ & _ & Eq) & _)]).
    + exists hs,tick,pc,u,op,suf,args. exact (conj (follows _ _ _ _ Run) (conj Line Stop)).
    + congruence.
  - intros (hs & tick & pc & u & op & suf & args & Run & Line & Stop).
    exists hs,tick,pc,u,op,suf,args. split; [now apply external_prefix|]. split; [exact Line|now left].
Qed.
End Prefix.
