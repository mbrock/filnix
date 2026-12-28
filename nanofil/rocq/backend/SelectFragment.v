(** The allocator can turn one instruction into several lines or
    erase a copy altogether. We check the lines at any program counter
    where they occur. Placement then supplies the address at which
    the compiler actually emitted them. *)

From Stdlib Require Import List String Arith Relations Lia.
From Nanofil Require Import Syntax Semantics.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64ProcedureLoop
  Amd64LoopGuard Amd64AuditCompiler Located Gimso SelectRep SelectLayout Amd64File SelectFile.
Import ListNotations.
Local Open Scope nat_scope.

(** ## A local run

    We check the operand before executing the line, even when the
    processor would fault. The current located instruction supplies
    the [[capability]] until the proof advances to its successor.
    The file rules also check indexed transfers and stack accesses.

    Pointer transfers must pair the payload with its [[aux]] word.
    Allocation must extend the heap with a fresh region. A poll must
    preserve live roots across the helper, and a call must also save
    the caller's frame and resume it with the returned value. *)
Section Run.
Context {rt : linkage} {code : list line} (addrs : addresses rt code)
  (c : function_call) (ge : genv) (lo : layout)
  (post : option string -> lconfig -> machine -> Prop).

(** The postcondition names the permitted exits. A fallthrough has
    no name. Every choice of undefined flags must produce a step. *)
Fixpoint fragment (lines : list line) pc l u : Prop :=
  match lines with
  | [] => post None l u
  | Label (LSym _) :: tail => fragment tail (S pc) l u
  | (Ins _ _ _ as line) :: tail => permitted FileCall.owned (code:=code) lo c l u line /\
      forall h, match file_step addrs h pc line u with
      | Some (Go j,v) => exists l', lreachable ge lo l l' /\
          ((j = S pc /\ fragment tail j l' v) \/
           exists name, label_pc code name = Some j /\ post (Some name) l' v)
      | Some (Halt why,v) => finished FileCall.result ge lo c l why v
      | None => False
      end
  | _ => False
  end.
End Run.

(** An erased group must reach the next IR point without modifying
    the machine. The previous machine instruction can take these
    extra IR steps before the next cut. *)
Definition implements md c {rt code} (addrs : addresses rt code) ge lo lines l u successor :=
  represents md (call_machine c) l u ->
  let end_at := fun dst l' v => successor dst l' /\ represents md (call_machine c) l' v in
  match lines with
  | [] => exists l', lreachable ge lo l l' /\ end_at None l' u
  | _ => forall pc, placed_at code pc lines -> fragment addrs c ge lo end_at lines pc l u
  end.

(** ## From a position to a segment

    The root of a segment must execute a line. Each internal line
    continues the local proof, while a jump or the last fallthrough
    restores the invariant at the destination cut. *)
Section Bridge.
Context {rt : linkage} {code : list line} (addrs : addresses rt code)
  (hs : nat -> nat -> havoc) (c : function_call) (ge : genv) (lo : layout)
  (cut : nat -> bool) (rep : function_call -> lconfig -> nat -> machine -> Prop)
  (post : option string -> lconfig -> machine -> Prop) (last : nat) (start : lconfig).

Hypothesis exit_at : forall dst l v j, lreachable ge lo start l -> post dst l v ->
  (match dst with None => j = last | Some name => label_pc code name = Some j end) ->
  cut j = true /\ rep c l j v.

Lemma placed_segment lines pc l u : lreachable ge lo start l ->
  placed_at code pc lines -> pc + List.length lines = last ->
  (forall j, pc < j < last -> cut j = false) -> fragment addrs c ge lo post lines pc l u ->
  segment FileCall.owned FileCall.result addrs hs ge lo cut rep c
    (match lines with [] => cut pc | _ => false end) l pc u.
Proof.
  revert pc l u. induction lines as [|line tail IH]; intros pc l u Path Here Size Interior Run.
  - destruct (exit_at None l u pc Path Run ltac:(cbn in Size |- *; lia)) as [Cut State].
    rewrite Cut. now apply leaf.
  - pose proof (Here O line eq_refl) as At. rewrite Nat.add_0_r in At.
    assert (More : forall l' v, lreachable ge lo start l' -> fragment addrs c ge lo post tail (S pc) l' v ->
      segment FileCall.owned FileCall.result addrs hs ge lo cut rep c (cut (S pc)) l' (S pc) v).
    { intros l' v Path' Next. cbn [List.length] in Size.
      replace (cut (S pc)) with (match tail with [] => cut (S pc) | _ => false end).
      - apply IH; [exact Path'| |lia|intros; apply Interior; lia|exact Next].
        intros k a Pos. rewrite Nat.add_succ_l, <- Nat.add_succ_r. exact (Here (S k) _ Pos).
      - destruct tail; [reflexivity|]. symmetry. apply Interior. cbn in Size. lia. }
    destruct line as [[|name]| |op suf args|]; try contradiction.
    + eapply skip_label; [exact At|now apply More].
    + destruct Run as [Safe Step]. eapply line_rule; [exact At|exact Safe|]. intro h.
      specialize (Step h). destruct (file_step addrs h pc (Ins op suf args) u) as [[[j|why] v]|];
        [|exact Step|contradiction].
      destruct Step as (l' & Reach & [[-> Next]|(name & Target & End)]); exists l'; split; try assumption.
      * apply More; [eapply rt_trans; eassumption|exact Next].
      * destruct (exit_at (Some name) l' v j (rt_trans _ _ _ _ _ Path Reach) End Target) as [Cut State].
        rewrite Cut. now apply leaf.
Qed.
End Bridge.

(** Placement supplies the actual instructions. The caller connects
    each permitted successor to the corresponding cut in the file. *)
Theorem position_segment md c rt hs ge lo outputs index f pl rc start first pc lines u successor
    cut rep (addrs : addresses rt (output_lines outputs)) :
  listing outputs index f pl rc ->
  position outputs index f pl rc (lf_at (lc_frame first)) pc lines -> lines <> [] ->
  lreachable ge lo start first -> represents md (call_machine c) first u ->
  implements md c addrs ge lo lines first u successor ->
  (forall j, pc < j < pc + List.length lines -> cut j = false) ->
  (forall dst l v j, lreachable ge lo start l -> successor dst l -> represents md (call_machine c) l v ->
    (match dst with None => j = pc + List.length lines | Some name => label_pc (output_lines outputs) name = Some j end) ->
    cut j = true /\ rep c l j v) ->
  segment FileCall.owned FileCall.result addrs hs ge lo cut rep c false first pc u.
Proof.
  intros Listing Pos Nonempty Path Rep Impl Interior Exit.
  pose proof (position_lines _ _ _ _ _ Listing _ _ _ Pos) as Here.
  specialize (Impl Rep). destruct lines as [|x xs]; [contradiction|].
  refine (placed_segment addrs hs c ge lo cut rep _ _ start _ _ _ _ _ Path Here eq_refl Interior (Impl pc Here)).
  intros dst l v j Reach [Next State]. now apply Exit.
Qed.
