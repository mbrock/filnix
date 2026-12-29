(** The caller jumps to a thunk in its own file. We check the code at
    that label and the epilogue independently. The fast path jumps over
    the generic adapter between them. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64ProcedureLoop Amd64AuditCompiler Amd64Compiled
  Amd64File Amd64Machine Amd64Word Amd64Procedure Amd64LoopGuard Gimso SelectDriver SelectWindows SelectImportSegment SelectRep.
From Backend Require SelectMemoryALU SelectPacket SelectResult SelectStubGetter SelectStubRun SelectImport
  SelectThunkExit SelectCold SelectRuntime SelectRoutes.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** To check that no proof starts inside a thunk, we can ask about
    each machine instruction in turn. That makes us compute the same
    return addresses for every instruction. Instead we compute the
    addresses once and check each against the whole interval. *)
Definition clear_span os md pc size :=
  let stop := (pc + size)%nat in
  forallb (fun x => forallb (fun j => (j <? pc)%nat || (stop <=? j)%nat)
    (start os x :: resumes os md x)) (items md).

Lemma clear_span_eq os md pc size : clear_span os md pc size =
  forallb (fun j => negb (cuts os md j)) (seq pc size).
Proof.
  unfold clear_span. apply eq_true_iff_eq. rewrite !forallb_forall. split.
  - intros All j J. apply in_seq in J. apply negb_true_iff. destruct (cuts os md j) eqn:Cut; [|reflexivity].
    unfold cuts in Cut. apply existsb_exists in Cut as (x & X & Hit).
    apply existsb_exists in Hit as (k & K & Eq). apply Nat.eqb_eq in Eq.
    specialize (All x X). apply forallb_forall with (x:=k) in All; [|exact K].
    rewrite orb_true_iff,Nat.ltb_lt,Nat.leb_le in All. lia.
  - intros All x X. apply forallb_forall. intros j J. rewrite orb_true_iff,Nat.ltb_lt,Nat.leb_le.
    destruct (in_dec Nat.eq_dec j (seq pc size)) as [Inside|Away].
    + specialize (All j Inside). rewrite (cut_member os md x j X ltac:(destruct J; [left; now symmetry|now right])) in All. discriminate.
    + assert (~ (pc <= j < pc + size)%nat) by (intro H; apply Away; now apply in_seq). lia.
Qed.

Definition span os md pc lines :=
  let size := List.length lines in
  if SelectMemoryALU.same_lines (firstn size (skipn pc (output_lines os))) lines
  then clear_span os md pc size else false.

Definition thunk_spans os md name sig args :=
  let code := output_lines os in let target := entry_symbol (SigNumber sig) (name_text name) in
  let g := (".L" ++ target)%string in let out := (g ++ ".out")%string in
  match label_pc code target,label_pc code out with
  | Some entry,Some exit =>
    let setup := SelectStubRun.setup args name (g ++ ".fail")%string sig (g ++ ".generic")%string g in
    negb (variadic_thunk md (ins0 "call" [sym target])) && SelectStubGetter.external md code RefStrong name &&
    span os md entry (setup ++ [SelectImport.fast_line;ins0 "jmp" [sym out]]) &&
    span os md exit SelectThunkExit.epilogue
  | _,_ => false end.

Local Open Scope nat_scope.
Lemma span_spec os md pc lines : span os md pc lines = true -> straight md os pc lines.
Proof.
  unfold span. destruct (SelectMemoryALU.same_lines _ _) as [Same|]; [|discriminate].
  rewrite clear_span_eq. intro Clear. split.
  - exact (SelectCold.subrows (pc:=0) (xs:=output_lines os) pc lines
      ltac:(intros k line At; exact At) Same).
  - intros j J. apply forallb_forall with (x:=j) in Clear; [now apply negb_true_iff|now apply in_seq].
Qed.

Lemma split_span md os pc left right : straight md os pc (left ++ right) ->
  straight md os pc left /\ straight md os (pc + List.length left) right.
Proof.
  intros [Here Quiet]. destruct (SelectRoutes.placed_split _ _ _ _ Here) as [A B]. rewrite length_app in Quiet.
  split; split; try assumption; intros; apply Quiet; lia.
Qed.

(** An external call returns through its thunk without entering another
    IR function in this file. Its caller needs no return cut. *)
Lemma not_entry md os pc : cuts os md pc = false -> entry_at os md pc = false.
Proof.
  intros Clear. apply not_true_iff_false. intro H. apply existsb_exists in H as (x & X & Eq).
  destruct (action x); try discriminate; apply Nat.eqb_eq in Eq;
    now rewrite (cut_member os md x pc X (or_introl Eq)) in Clear.
Qed.

Definition target n sig := entry_symbol (SigNumber sig) (name_text n).
Definition prefix_name n sig := (".L" ++ target n sig)%string.
Definition out n sig := (prefix_name n sig ++ ".out")%string.
Definition setup n sig args := let g := prefix_name n sig in
  SelectStubRun.setup args n (g ++ ".fail")%string sig (g ++ ".generic")%string g.

Lemma thunk_spec os md n sig args : thunk_spans os md n sig args = true ->
  SelectStubGetter.external md (output_lines os) RefStrong n = true /\ exists entry exit,
  label_pc (output_lines os) (target n sig) = Some entry /\
  (entry_at os md entry || variadic_thunk md (ins0 "call" [sym (target n sig)])) = false /\
  label_pc (output_lines os) (out n sig) = Some exit /\ straight md os entry (setup n sig args) /\
  straight md os (entry + List.length (setup n sig args)) [SelectImport.fast_line;ins0 "jmp" [sym (out n sig)]] /\
  straight md os exit SelectThunkExit.epilogue.
Proof.
  unfold thunk_spans. cbn zeta. fold (target n sig) (prefix_name n sig) (out n sig) (setup n sig args).
  destruct (label_pc (output_lines os) (target n sig)) as [entry|] eqn:Entry; [|discriminate].
  destruct (label_pc (output_lines os) (out n sig)) as [exit|] eqn:Exit; [|discriminate]. rewrite !andb_true_iff.
  intros [[[External Getter] Start] End]. apply span_spec,split_span in Start as [Begin Fast].
  split; [exact Getter|]. exists entry,exit. split; [reflexivity|]. split.
  - apply orb_false_iff. split; [|now apply negb_true_iff].
    apply not_entry,(proj2 Begin). split; [lia|]. apply Nat.lt_add_pos_r. apply Nat.lt_0_succ.
  - split; [reflexivity|]. split; [exact Begin|]. split; [exact Fast|now apply span_spec].
Qed.
