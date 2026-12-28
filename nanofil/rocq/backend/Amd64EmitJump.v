(** A direct jump can close a fragment whenever the
    outgoing facts cover the row at its target. We test
    the rule on graphs of jumps with arbitrary cycles
    and on a backedge that loses a required fact. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64AuditWorld Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditDecode
  Amd64AuditAccess Amd64AuditPermit Amd64Poll Amd64AuditEffect Amd64AuditCheck Amd64AuditDirect
  Amd64AuditRegisters Amd64AuditSpans Amd64AuditTable Amd64AuditRun Amd64AuditABI
  Amd64AuditABIRun Amd64AuditWords Amd64EmitStable Amd64EmitReuse Amd64EmitLinear
  Amd64EmitTable Amd64EmitPath Amd64EmitLocal Amd64EmitChain Amd64EmitPair Amd64EmitLinks Amd64EmitGraph.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.


Lemma segment_jump a code cx table pc k dst :
  checked_edge weaker table k (label_pc code dst) = true ->
  segment a code cx table pc k [ins0 "jmp" [sym dst]] [Some k] None.
Proof.
  intro Edge. eapply segment_one with (post := k) (targets := [Some dst]).
  - apply explain_local. destruct k as [[reg slots] grants]. reflexivity.
  - intros _ next [<-|[]]. exact Edge.
Qed.

Definition jump_fragment (edge : string * string) :=
  Fragment (fst edge) starts [ins0 "jmp" [sym (snd edge)]] [Some starts] [].

Definition destinations (edges : list (string * string)) :=
  forall src dst, In (src,dst) edges -> In dst (map fst edges).

Theorem jump_graph a cx entry edges :
  In entry (map fst edges) -> destinations edges ->
  let fs := map jump_fragment edges in
  abi_table a (graph_code [] fs []) entry cx (graph_table frag_rows [] fs []) = true.
Proof.
  intros Enter Closed fs. eapply graph_checked; [reflexivity| | | |].
  - apply in_map_iff in Enter as (e & Name & Member).
    exists (jump_fragment e). split; [now apply in_map|now split].
  - intros g Found. split; [reflexivity|].
    intros f Member.
    apply in_map_iff in Found as (first & <- & _).
    apply in_map_iff in Member as (second & <- & _).
    now split.
  - intros f Member. apply in_map_iff in Member as (edge & <- & _).
    split; [discriminate|reflexivity].
  - intros f Member. apply in_map_iff in Member as ([src dst] & <- & Member).
    intros table Links pc At. apply segment_jump.
    specialize (Closed _ _ Member). apply in_map_iff in Closed as (e & <- & Target).
    apply (Links (jump_fragment e)). now apply in_map.
Qed.


(** Both the move and the jump have local explanations.
    The second row forgets the old value in RDX. The
    jump fails because the loop header expects the
    original argument. *)

Definition clobber := ins "mov" "q" [imm 0; reg "rdx"].

Definition lost_argument := Knowledge (forget initial_facts [RDX]) [].

Definition clobber_loop :=
  Fragment "head" starts [clobber; ins0 "jmp" [sym "head"]]
    [Some starts; Some lost_argument] [].

Example backedge_loses_argument cx :
  let a := CallBounds 72 [RCX] in
  let code := graph_code [] [clobber_loop] [] in
  let table := graph_table frag_rows [] [clobber_loop] [] in
  explains a code cx 1 starts clobber lost_argument [None] /\
  explains a code cx 2 lost_argument (ins0 "jmp" [sym "head"]) lost_argument [Some "head"] /\
  checked_edge weaker table lost_argument (label_pc code "head") = false /\
  abi_table a code "head" cx table = false.
Proof.
  intros a code table. split; [apply explain_local; reflexivity|].
  split; [apply explain_local; reflexivity|]. split; reflexivity.
Qed.

(** ## Two routes into a loop

    The first trip reaches the label by falling
    through from the move. Later trips jump past
    that label. Both routes need the original value
    of RDX at the loop header. *)

Definition falls_from l :=
  [Fragment "enter" starts [l] [Some starts] [];
   jump_fragment ("head","head")].

Example fallthrough_checked a cx :
  let fs := falls_from (ins "mov" "q" [reg "rdx";reg "rdx"]) in
  abi_table a (graph_code [] fs []) "enter" cx (graph_table frag_rows [] fs []) = true.
Proof.
  intro fs. eapply layout_checked; [reflexivity| | | |].
  - exists (Fragment "enter" starts [ins "mov" "q" [reg "rdx";reg "rdx"]] [Some starts] []).
    split; [now left|now split].
  - intros f [<-|[<-|[]]]; split; try reflexivity.
    all: intros g [<-|[<-|[]]]; now split.
  - intros f [<-|[<-|[]]]; split; [discriminate|reflexivity|discriminate|reflexivity].
  - split.
    + intros table Edges pc At. apply segment_next. eapply explain_less; [apply explain_local; reflexivity|reflexivity].
    + split; [|exact I]. intros table Edges pc At.
      apply segment_jump. apply (Edges (jump_fragment ("head","head"))). right; now left.
Qed.

Example fallthrough_loses_argument cx :
  let fs := falls_from clobber in
  abi_table (CallBounds 72 [RCX]) (graph_code [] fs []) "enter" cx
    (graph_table frag_rows [] fs []) = false.
Proof. reflexivity. Qed.
