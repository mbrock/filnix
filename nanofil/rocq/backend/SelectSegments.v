(** A loop can revisit the same piece of assembly with different values
    in every register. We prove the piece once, starting from an invariant
    at its first line. A branch to another such line ends the proof of
    this piece, even when the branch goes back to its own first line. *)

From Stdlib Require Import List String ZArith Relations.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64Procedure
  Amd64ProcedureLoop Amd64LoopAttempt Amd64AuditDecode Amd64AuditEffect Located LocatedAllocation SelectProcedure.
From Backend Require Amd64Step.
Import ListNotations.
Local Open Scope Z_scope.

Section Segments.
Context (ready : string -> func -> list word -> mem -> machine -> Prop)
        (owned : machine -> mem -> Z -> Z -> rights -> Prop)
        (result : procedure_exit -> machine -> outcome -> mem -> Prop)
        (rt : linkage) (hs : nat -> nat -> havoc)
        (ge : genv) (lo : layout) (code : list line)
        (cut : nat -> bool) (point : lconfig -> nat -> Prop)
        (rep : machine -> lconfig -> machine -> Prop).

(** The position distinguishes the prologue from a block and can also
    identify the predecessor on an edge. The invariant need not describe
    temporary register values inside a segment. *)
Definition boundary s l pc u := cut pc = true /\ point l pc /\ rep s l u.

(** A prefix starts at the cut and excludes the next cut. As in
    [SelectProcedure.selected], each instruction must work at any tick of the
    schedule. Labels leave both the machine and the located state alone. *)
Inductive prefix (base : nat) (initial : machine) : nat -> machine -> Prop :=
| prefix_here : prefix base initial base initial
| prefix_label pc u name : prefix base initial pc u ->
    nth_error code pc = Some (Label (LSym name)) -> cut (S pc) = false ->
    prefix base initial (S pc) u
| prefix_step pc u tick op suffix args dst v next : prefix base initial pc u ->
    nth_error code pc = Some (Ins op suffix args) ->
    procedure_step rt (hs tick pc) (Ins op suffix args) u = Some (Continue dst,v) ->
    next_pc code pc dst = Some next -> cut next = false -> prefix base initial next v.

(** A fused [[check]] and load can keep the pointer live until the load.
    Other segments can advance the located state earlier. The annotation
    records which state supplies the [[capability]] at each intermediate line. *)
Section LocalProof.
Context (s : machine) (first : lconfig) (base : nat) (initial : machine)
        (mark : lconfig -> nat -> machine -> Prop).

Definition inside l pc u := prefix base initial pc u /\ lreachable ge lo first l /\ mark l pc u.

Definition resume l pc u := if cut pc then boundary s l pc u else mark l pc u.

Record segment : Prop := {
  seg_start : mark first base initial;
  seg_label : forall l pc u name, inside l pc u ->
    nth_error code pc = Some (Label (LSym name)) -> resume l (S pc) u;
  seg_step : forall l pc u tick op suffix args dst v next, inside l pc u ->
    nth_error code pc = Some (Ins op suffix args) ->
    procedure_step rt (hs tick pc) (Ins op suffix args) u = Some (Continue dst,v) ->
    next_pc code pc dst = Some next ->
    exists l', lreachable ge lo l l' /\ resume l' next v;
  seg_access : forall l pc u op suffix args, inside l pc u ->
    nth_error code pc = Some (Ins op suffix args) ->
    exists o, audit_decode (Ins op suffix args) = Some o /\
      forall addr n need, touches o = Operand addr n need ->
        let p := Amd64Step.effective_address addr u in
        let lf := lc_frame l in
        owned s (lc_mem l) p n need \/
        access_through (view (lo_place lo (lf_fn lf)) (lf_store lf)) (lc_mem l)
                       (next_uses (lf_at lf)) p n need;
  seg_stop : forall l pc u tick op suffix args why v, inside l pc u ->
    nth_error code pc = Some (Ins op suffix args) ->
    procedure_step rt (hs tick pc) (Ins op suffix args) u = Some (Stop why,v) ->
    exists last o, lreachable ge lo l last /\ lfinal ge lo last o /\
      same_exit why o /\ result why v o (lc_mem last)
}.
End LocalProof.

(** Only the last cut matters. Its proof may choose a different annotation
    on each visit, so the relation stores no history before that cut. *)
Definition between s l pc u := exists first base initial mark,
  boundary s first base initial /\ segment s first base initial mark /\
  inside first base initial mark l pc u.

Hypothesis local_proofs : forall s l pc u, boundary s l pc u ->
  exists mark, segment s l pc u mark.

Lemma restart s l pc u : boundary s l pc u -> between s l pc u.
Proof.
  intro B. destruct (local_proofs _ _ _ _ B) as [mark ProofAt].
  exists l, pc, u, mark. split; [exact B|]. split; [exact ProofAt|].
  split; [constructor|]. split; [apply rt_refl|exact (seg_start _ _ _ _ _ ProofAt)].
Qed.

Hypothesis entry_proof : forall entry f xs m s pc,
  ready entry f xs m s -> label_pc code entry = Some pc ->
  exists fr st fuel, call_frame f xs = Some fr /\ fuel < 0 /\
    loaded (lo_place lo f) (fr_env fr) st /\ boundary s (mkLConfig (placed fr st) [] m fuel) pc s.

(** At a cut we discard the prefix and start again. Otherwise we extend
    the prefix by one line and compose the located steps in execution order. *)
Theorem compose : selected ready owned result rt hs ge lo code.
Proof.
  refine {| sel_rep := between |}.
  - intros entry f xs m s pc Ready At.
    destruct (entry_proof _ _ _ _ _ _ Ready At) as (fr & st & fuel & Frame & Neg & Load & B).
    exists fr, st, fuel. repeat split; try assumption. now apply restart.
  - intros s l pc u name (a & i & t & mark & B & P & Run) At.
    pose proof (seg_label _ _ _ _ _ P _ _ _ _ Run At) as Next.
    unfold resume in Next. destruct (cut (S pc)) eqn:C; [now apply restart|].
    destruct Run as [Path Rest]. exists a, i, t, mark. split; [exact B|]. split; [exact P|].
    split; [eapply prefix_label; eassumption|now split].
  - intros s l tick pc u op suffix args dst v next (a & i & t & mark & B & P & Run) At Go To.
    destruct (seg_step _ _ _ _ _ P _ _ _ tick _ _ _ _ _ _ Run At Go To) as (l' & Reach & Next).
    exists l'. split; [exact Reach|]. unfold resume in Next.
    destruct (cut next) eqn:C; [now apply restart|].
    destruct Run as (Path & Earlier & _). exists a, i, t, mark. split; [exact B|]. split; [exact P|].
    split; [eapply prefix_step; eassumption|]. split; [eapply rt_trans; eassumption|exact Next].
  - intros s l pc u op suffix args (a & i & t & mark & B & P & Run) At.
    exact (seg_access _ _ _ _ _ P _ _ _ _ _ _ Run At).
  - intros s l tick pc u op suffix args why v (a & i & t & mark & B & P & Run) At Go.
    exact (seg_stop _ _ _ _ _ P _ _ _ tick _ _ _ _ _ Run At Go).
Defined.
End Segments.
