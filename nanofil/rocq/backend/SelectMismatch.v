(** A call whose signature differs from the function object's signature
    jumps over the fast call. The caller still has its saved arguments
    when it starts filling the thread's inline buffer. *)

From Stdlib Require Import List String ZArith Bool Relations.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout EmitInst Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64File Amd64Checks
  Located Gimso SelectRep SelectFile SelectFragment SelectALU SelectSpill SelectSpanGuard SelectFastGuard.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma dispatch {rt code} (a : addresses rt code) c ge lo l (functions : FileCall.table)
  u n b sig tag generic dst pc next (post : option target -> lconfig -> machine -> Prop) :
  symbol_address rt (function_object_symbol (name_text n)) = Some (b-16) ->
  16 <= b < 2^48 -> get_reg S64 RCX u = b -> accessible S64 (b+16) u = true ->
  read_at S64 (bytes u) (b+16) = tag ->
  (tag <> sig -> 0 <= sig < size_modulus S64 /\ label_pc code generic = Some dst) ->
  lreachable ge lo l next ->
  (forall v, unchanged u v RAX -> post (if tag =? sig then None else Some (Named generic)) next v) ->
  fragment (FileCall.result functions) a c ge lo post (compare_lines sig generic) pc l u.
Proof.
  intros Link Range C Map Word Branch Steps End. destruct (Z.eqb_spec tag sig) as [->|Diff].
  { eapply trace_fragment; [discriminate|exact (signature_equal a c lo l u n b sig generic Link Range C Map Word)|].
    intros v Same. exists next. split; [exact Steps|now apply End]. }
  destruct (Branch Diff) as [Fits Target]. unfold compare_lines.
  eapply prefix_trace; [exact (signature_flags a c lo l _ _ _ _ _ Link Range C Map Word Fits)|].
  intros v [Flag Same]. apply Z.eqb_neq in Diff. rewrite Diff in Flag. split.
  - exists (Basic (Jump (Some CondNE) generic)). split; [reflexivity|].
    intros p z r Touch. rewrite file_attempted_basic in Touch. discriminate.
  - intro h. set (j := (pc + List.length (signature_test sig))%nat).
    assert (Step : file_step a h j (ins0 "jne" [sym generic]) v = Some (Go dst,v)).
    { change (option_map (fun k => (Go k,v)) (resume_pc code (S j)
        (if negb (flags v ZF) then Some generic else None)) = Some (Go dst,v)).
      rewrite Flag. cbn [negb resume_pc]. now rewrite Target. }
    rewrite Step. exists next. split; [exact Steps|]. right. exists (Named generic). split; [exact Target|now apply End].
Qed.
