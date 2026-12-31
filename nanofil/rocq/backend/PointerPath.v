(** A refused call still runs machine instructions. Each step on
    the path to the reporter must decode and write only inside the
    part of the stack that the caller lent. *)
From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout EmitObject Amd64Word Amd64Machine Amd64Memory Amd64Step Amd64Asm
 Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Amd64AuditDecode Amd64AuditEffect Amd64AuditDecodeProof
 Amd64LoopGuard Gimso SelectRep SelectTerms SelectRuntime SelectImport SelectCrossEdge FunctionImage ImageViews
 SelectGenericEntry SelectStubFrame.
From Backend Require Refusal.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Section Image.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable rel : id -> string -> option Z.
Variable j : id.
Variable c : function_call.
Let B := files j.
Let writes := Refusal.stack_writes files j c.
Let step := FunctionImage.step files locate rel j.
Inductive path : nat -> machine -> Prop :=
| stop pc v : nth_error (code B) pc = Some Refusal.reporter -> writes pc v ->
    foreign files locate rel j Refusal.reporter v = None -> routed_line files locate rel j Refusal.reporter = Refusal.reporter ->
    label_pc (code B) "filc_cc_args_check_failure" = None -> path pc v
| silent pc v op suf args effect : nth_error (code B) pc = Some (Ins op suf args) ->
    file_decode (code B) (Ins op suf args) = Some effect -> writes pc v ->
    (forall h, exists q t, step pc h (Ins op suf args) v = Some (next j q None,t) /\ path q t) -> path pc v.
Lemma forget pc v : path pc v -> Refusal.reaches_reporter files locate rel j c pc v.
Proof.
  revert pc v. fix IH 3. intros pc v H. destruct H as [p v At W X Y N|p v op suf args e At Dec W Go].
  - now constructor.
  - eapply Refusal.silent; [exact At|exact W|]. intro h. destruct (Go h) as (q & t & Eq & Next). exists q,t. exact (conj Eq (IH q t Next)).
Qed.
Lemma info pc v : path pc v -> recognised (code B) pc /\ writes pc v /\
  (exists op suf args, nth_error (code B) pc = Some (Ins op suf args)) /\
  forall op suf args h, nth_error (code B) pc = Some (Ins op suf args) ->
  step pc h (Ins op suf args) v = Some (done (Reporter (Semantics.Trap ArgumentSize)),v) \/
  exists q t, step pc h (Ins op suf args) v = Some (next j q None,t) /\ path q t.
Proof.
  intro H. destruct H as [p v At W X Y N|p v op suf args e At Dec W Go].
  - split.
    { intros op suf args Line. rewrite At in Line. injection Line as <- <- <-.
      exists (Extra (Report (Semantics.Trap ArgumentSize))). unfold file_decode. cbn [local_call helper_form ins0 plt]. now rewrite N. }
    split; [exact W|]. split; [do 3 eexists;exact At|]. intros op suf args h Line. rewrite At in Line. injection Line as <- <- <-.
    left. exact (Refusal.halt files locate rel j p h v X Y N).
  - split; [intros op' suf' args' Line; rewrite At in Line; injection Line as <- <- <-; now exists e|].
    split; [exact W|]. split; [do 3 eexists;exact At|]. intros op' suf' args' h Line. rewrite At in Line. injection Line as <- <- <-. right. apply Go.
Qed.
End Image.
