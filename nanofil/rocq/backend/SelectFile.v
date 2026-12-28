(** A caller can stop its local proof at the callee's entry, even
    when it calls itself. The invariant at that entry must account for
    every suspended caller. A return starts the next proof at the line
    named by the word the machine actually popped. *)

From Stdlib Require Import List String ZArith Relations.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64Procedure
  Amd64ProcedureLoop Amd64AuditDecode Amd64AuditEffect Located LocatedAllocation SelectTerms Amd64File.
Import ListNotations.
Local Open Scope Z_scope.

Section File.
Context (ready : function_call -> Prop)
        (owned : function_call -> mem -> machine -> Z -> Z -> rights -> Prop)
        (result : function_call -> procedure_exit -> machine -> outcome -> mem -> Prop)
        {rt : linkage} {code : list line} (addrs : addresses rt code)
        (hs : nat -> nat -> havoc) (ge : genv) (lo : layout).

(** A [[capability]] can justify an ordinary operand. Only the machine's
    own storage can justify a local call or return. *)
Definition permitted s l u line :=
  exists o, file_decode code line = Some o /\
    forall p n need, file_attempted addrs o u p n need ->
      let lf := lc_frame l in
      owned s (lc_mem l) u p n need \/
      (local_call code line = None /\ is_ret line = false /\
       access_through (view (lo_place lo (lf_fn lf)) (lf_store lf)) (lc_mem l)
                      (next_uses (lf_at lf)) p n need).

(** The IR has neither a stack limit nor a divide exception. Its
    integer division is total, so allowing a divide fault establishes
    memory safety alone. The explicit invalid opcode must match a
    reachable [Unreachable] jump. *)
Definition finished s l why v :=
  match why with
  | Procedure StackOverflow | DivisionFault => True
  | InvalidOpcode => exists last, lreachable ge lo l last /\ lfinal ge lo last Unreachable
  | Reporter reason => exists last, lreachable ge lo l last /\ lfinal ge lo last (Semantics.Trap reason)
  | Procedure reason => exists last o, lreachable ge lo l last /\ lfinal ge lo last o /\
      same_exit reason o /\ result s reason v o (lc_mem last)
  end.

Record selected : Type := {
  sel_rep : function_call -> lconfig -> nat -> machine -> Prop;
  sel_entry : forall s pc,
    ready s -> label_pc code (call_label s) = Some pc ->
    exists fr st fuel, call_frame (call_function s) (call_arguments s) = Some fr /\ fuel < 0 /\
      loaded (lo_place lo (call_function s)) (fr_env fr) st /\
      sel_rep s (mkLConfig (placed fr st) [] (call_memory s) fuel) pc (call_machine s);
  sel_label : forall s l pc u name,
    sel_rep s l pc u -> nth_error code pc = Some (Label (LSym name)) ->
    sel_rep s l (S pc) u;
  sel_step : forall s l tick pc u op suffix args v next,
    sel_rep s l pc u -> nth_error code pc = Some (Ins op suffix args) ->
    file_step addrs (hs tick pc) pc (Ins op suffix args) u = Some (Go next,v) ->
    exists l', lreachable ge lo l l' /\ sel_rep s l' next v;
  sel_access : forall s l pc u op suffix args,
    sel_rep s l pc u -> nth_error code pc = Some (Ins op suffix args) ->
    permitted s l u (Ins op suffix args);
  sel_stop : forall s l tick pc u op suffix args why v,
    sel_rep s l pc u -> nth_error code pc = Some (Ins op suffix args) ->
    file_step addrs (hs tick pc) pc (Ins op suffix args) u = Some (Halt why,v) ->
    finished s l why v;
  sel_progress : forall s l tick pc u op suffix args,
    sel_rep s l pc u -> nth_error code pc = Some (Ins op suffix args) ->
    exists act v, file_step addrs (hs tick pc) pc (Ins op suffix args) u = Some (act,v)
}.

Lemma arrives_located (sel : selected) s tick pc v :
  ready s -> arrives addrs hs (call_label s) (call_machine s) tick pc v ->
  exists fr st fuel l, call_frame (call_function s) (call_arguments s) = Some fr /\ fuel < 0 /\
    loaded (lo_place lo (call_function s)) (fr_env fr) st /\
    lreachable ge lo (mkLConfig (placed fr st) [] (call_memory s) fuel) l /\ sel_rep sel s l pc v.
Proof.
  intros Ready Path. induction Path.
  - destruct (sel_entry sel _ _ Ready H) as (fr & st & fuel & F & N & L & R).
    exists fr, st, fuel, (mkLConfig (placed fr st) [] (call_memory s) fuel).
    repeat split; try assumption. apply rt_refl.
  - destruct IHPath as (fr & st & fuel & l & F & N & L & Reach & R).
    exists fr, st, fuel, l. repeat split; try assumption. eapply sel_label; eassumption.
  - destruct IHPath as (fr & st & fuel & l & F & N & L & Reach & R).
    destruct (sel_step sel _ _ _ _ _ _ _ _ _ _ R H H0) as (l' & More & R').
    exists fr, st, fuel, l'. repeat split; try assumption. eapply rt_trans; eassumption.
Qed.

(** ## Finite segments

    We describe a segment by a tree of instruction proofs. The root
    must take a step even at a cut. Below the root, reaching a cut
    ends the branch and restores the invariant. *)
Context (cut : nat -> bool) (rep : function_call -> lconfig -> nat -> machine -> Prop).

Local Unset Elimination Schemes.
Inductive segment (s : function_call) : bool -> lconfig -> nat -> machine -> Prop :=
| leaf l pc u : rep s l pc u -> segment s true l pc u
| skip_label l pc u name : nth_error code pc = Some (Label (LSym name)) ->
    segment s (cut (S pc)) l (S pc) u -> segment s false l pc u
| execute l pc u op suffix args : nth_error code pc = Some (Ins op suffix args) ->
    permitted s l u (Ins op suffix args) ->
    (forall tick next v, file_step addrs (hs tick pc) pc (Ins op suffix args) u = Some (Go next,v) ->
      exists l', lreachable ge lo l l' /\ segment s (cut next) l' next v) ->
    (forall tick why v, file_step addrs (hs tick pc) pc (Ins op suffix args) u = Some (Halt why,v) ->
      finished s l why v) ->
    (forall tick, exists act v, file_step addrs (hs tick pc) pc (Ins op suffix args) u = Some (act,v)) ->
    segment s false l pc u.

(** A local proof can compute the step once for both continuations. *)
Lemma line_rule s l pc u op suffix args : nth_error code pc = Some (Ins op suffix args) ->
  permitted s l u (Ins op suffix args) ->
  (forall h, match file_step addrs h pc (Ins op suffix args) u with
    | Some (Go next,v) => exists l', lreachable ge lo l l' /\ segment s (cut next) l' next v
    | Some (Halt why,v) => finished s l why v
    | None => False end) -> segment s false l pc u.
Proof.
  intros At Access Step. eapply execute; [exact At|exact Access| | |].
  - intros tick dst v E. specialize (Step (hs tick pc)). now rewrite E in Step.
  - intros tick dst v E. specialize (Step (hs tick pc)). now rewrite E in Step.
  - intro tick. specialize (Step (hs tick pc)).
    destruct (file_step addrs (hs tick pc) pc (Ins op suffix args) u) as [[act v]|].
    + now exists act, v.
    + contradiction.
Qed.

Hypothesis local_proofs : forall s l pc u, cut pc = true -> rep s l pc u -> segment s false l pc u.
Hypothesis entry_proof : forall s pc,
  ready s -> label_pc code (call_label s) = Some pc ->
  exists fr st fuel, call_frame (call_function s) (call_arguments s) = Some fr /\ fuel < 0 /\
    loaded (lo_place lo (call_function s)) (fr_env fr) st /\ cut pc = true /\
    rep s (mkLConfig (placed fr st) [] (call_memory s) fuel) pc (call_machine s).

Lemma restart s l pc u : segment s (cut pc) l pc u -> segment s false l pc u.
Proof.
  destruct (cut pc) eqn:C; [|trivial]. intro T. inversion T; subst. now apply local_proofs.
Qed.

Definition between s := segment s false.

(** The simulation at an intermediate line consists of the remaining
    subtree. At a leaf we replace it with the proof for the new cut. *)
Theorem compose : selected.
Proof.
  refine {| sel_rep := between |}. all: unfold between.
  - intros s pc Ready At.
    destruct (entry_proof _ _ Ready At) as (fr & st & fuel & F & N & L & C & R).
    exists fr, st, fuel. repeat split; try assumption. now apply local_proofs.
  - intros s l pc u name T At. inversion T; subst; try congruence. now apply restart.
  - intros s l tick pc u op suffix args v next T At GoTo.
    inversion T as [| |a i t o z xs Here Access Step End Progress]; subst; try congruence.
    rewrite At in Here. injection Here as <- <- <-.
    destruct (Step _ _ _ GoTo) as (l' & Reach & More). exists l'. split; [exact Reach|now apply restart].
  - intros s l pc u op suffix args T At.
    inversion T; subst; congruence.
  - intros s l tick pc u op suffix args why v T At Stop.
    inversion T as [| |a i t o z xs Here Access Step End Progress]; subst; try congruence.
    rewrite At in Here. injection Here as <- <- <-. exact (End _ _ _ Stop).
  - intros s l tick pc u op suffix args T At.
    inversion T as [| |a i t o z xs Here Access Step End Progress]; subst; try congruence.
    rewrite At in Here. injection Here as <- <- <-. exact (Progress tick).
Defined.
End File.
