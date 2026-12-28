(** The single-procedure examples follow the machine up to its first
    return. They use this simulation because they never transfer control
    to another compiled function. *)

From Stdlib Require Import List String Bool ZArith Relations.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64LoopAttempt Amd64AuditDecode Amd64AuditEffect.
From Backend Require Amd64Step.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Located LocatedAllocation.
From Backend Require Export SelectTerms.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The selection obligation

    Instruction selection has to relate each machine state to a
    located configuration. The relation is the proof's own invariant.
    The caller supplies the entry convention, the storage the code
    owns and the way the stopped machine represents the IR result
    and its final memory. *)

Section Selection.

Context (ready : string -> func -> list word -> mem -> machine -> Prop)
        (owned : machine -> mem -> Z -> Z -> rights -> Prop)
        (result : procedure_exit -> machine -> outcome -> mem -> Prop)
        (rt : Amd64Flow.linkage) (hs : nat -> nat -> havoc)
        (ge : genv) (lo : layout) (code : list line).

(** A selection proof supplies a relation [sel_rep] between the
    entry state, a located configuration, a line number and the
    current machine state. The relation holds at entry, survives a
    label, and follows every instruction with zero or more located
    steps. At each instruction it accounts for the memory operand.
    The entry uses a negative fuel, which the IR never exhausts.

    This is partial correctness. A machine that runs forever need
    not match an infinite IR run. Once the machine stops, however,
    the located program must finish, even if it took no steps while
    the machine ran the body. *)
Record selected : Type := mkSelected {
  sel_rep : machine -> lconfig -> nat -> machine -> Prop;
  sel_entry : forall entry f xs m s pc,
    ready entry f xs m s -> label_pc code entry = Some pc ->
    exists fr st fuel,
      call_frame f xs = Some fr /\ fuel < 0 /\
      loaded (lo_place lo f) (fr_env fr) st /\
      sel_rep s (mkLConfig (placed fr st) [] m fuel) pc s;
  sel_label : forall s l pc u name,
    sel_rep s l pc u -> nth_error code pc = Some (Label (LSym name)) ->
    sel_rep s l (S pc) u;
  sel_step : forall s l tick pc u op suffix args dst v next,
    sel_rep s l pc u -> nth_error code pc = Some (Ins op suffix args) ->
    procedure_step rt (hs tick pc) (Ins op suffix args) u = Some (Continue dst, v) ->
    next_pc code pc dst = Some next ->
    exists l', lreachable ge lo l l' /\ sel_rep s l' next v;
  sel_access : forall s l pc u op suffix args,
    sel_rep s l pc u -> nth_error code pc = Some (Ins op suffix args) ->
    exists o, audit_decode (Ins op suffix args) = Some o /\
      forall addr n need, touches o = Operand addr n need ->
        let p := Amd64Step.effective_address addr u in
        let lf := lc_frame l in
        owned s (lc_mem l) p n need \/
        access_through (view (lo_place lo (lf_fn lf)) (lf_store lf)) (lc_mem l)
                       (next_uses (lf_at lf)) p n need;
  sel_stop : forall s l tick pc u op suffix args why v,
    sel_rep s l pc u -> nth_error code pc = Some (Ins op suffix args) ->
    procedure_step rt (hs tick pc) (Ins op suffix args) u = Some (Stop why, v) ->
    exists last o, lreachable ge lo l last /\ lfinal ge lo last o /\
      same_exit why o /\ result why v o (lc_mem last)
}.

(** ## Composing the halves

    A machine run from a ready state stays related to a located run,
    by induction on the machine's steps. Allocation soundness turns
    the located run into an IR run. *)

Lemma arrives_located (sel : selected) entry f xs m s tick pc v :
  ready entry f xs m s ->
  arrives rt hs entry code s tick pc v ->
  exists fr st fuel l,
    call_frame f xs = Some fr /\ fuel < 0 /\ loaded (lo_place lo f) (fr_env fr) st /\
    lreachable ge lo (mkLConfig (placed fr st) [] m fuel) l /\
    sel_rep sel s l pc v.
Proof.
  intros Ready Run.
  induction Run as [pc Entry|n pc u name Prev IH At|n pc u op suffix args dst v next Prev IH At Go Next].
  - destruct (sel_entry sel _ _ _ _ _ _ Ready Entry) as (fr & st & fuel & Frame & Neg & Loaded & Rep).
    exists fr, st, fuel, (mkLConfig (placed fr st) [] m fuel).
    split; [exact Frame|]. split; [exact Neg|]. split; [exact Loaded|]. split; [apply rt_refl|exact Rep].
  - destruct IH as (fr & st & fuel & l & Frame & Neg & Loaded & Reach & Rep).
    exists fr, st, fuel, l.
    split; [exact Frame|]. split; [exact Neg|]. split; [exact Loaded|]. split; [exact Reach|].
    exact (sel_label sel _ _ _ _ _ Rep At).
  - destruct IH as (fr & st & fuel & l & Frame & Neg & Loaded & Reach & Rep).
    destruct (sel_step sel _ _ _ _ _ _ _ _ _ _ _ Rep At Go Next) as (l' & More & Rep').
    exists fr, st, fuel, l'.
    split; [exact Frame|]. split; [exact Neg|]. split; [exact Loaded|]. split; [|exact Rep'].
    exact (rt_trans _ _ _ _ _ Reach More).
Qed.

(** Every state the machine reaches represents a configuration that
    the IR reaches from the same call. *)
Theorem machine_refines (sel : selected) md entry f xs m s tick pc v :
  allocation_sound md lo -> ge_module ge = md -> In (IFunc f) md ->
  ready entry f xs m s ->
  arrives rt hs entry code s tick pc v ->
  exists fr fuel c l,
    call_frame f xs = Some fr /\
    reachable ge (mkConfig fr [] m fuel) c /\
    matches lo c l /\ sel_rep sel s l pc v.
Proof.
  intros Sound Module Member Ready Run.
  destruct (arrives_located sel _ _ _ _ _ _ _ _ Ready Run)
    as (fr & st & fuel & l & Frame & _ & Loaded & Reach & Rep).
  assert (Start : starts lo f xs m fuel (mkConfig fr [] m fuel)
                    (mkLConfig (placed fr st) [] m fuel)).
  { exists fr, st. split; [exact Frame|]. split; [exact Loaded|]. split; reflexivity. }
  destruct (Sound ge f xs m fuel _ _ Module Member Start l Reach) as (c & IR & Match & _).
  exists fr, fuel, c, l. split; [exact Frame|]. split; [exact IR|]. split; [exact Match|exact Rep].
Qed.

(** Every memory operand the machine attempts is in storage the code
    owns, or the IR instruction at that point reads a capability that
    permits it. The attempt counts even when the instruction would
    fault. *)
Theorem attempts_authorized (sel : selected) md entry f xs m s tick pc v op suffix args :
  allocation_sound md lo -> ge_module ge = md -> In (IFunc f) md ->
  ready entry f xs m s ->
  arrives rt hs entry code s tick pc v ->
  nth_error code pc = Some (Ins op suffix args) ->
  exists fr fuel c,
    call_frame f xs = Some fr /\
    reachable ge (mkConfig fr [] m fuel) c /\
    exists o, audit_decode (Ins op suffix args) = Some o /\
      forall addr n need, touches o = Operand addr n need ->
        let p := Amd64Step.effective_address addr v in
        owned s (c_mem c) p n need \/
        access_through (fr_env (c_frame c)) (c_mem c)
                       (next_uses (fr_at (c_frame c))) p n need.
Proof.
  intros Sound Module Member Ready Run At.
  destruct (machine_refines sel _ _ _ _ _ _ _ _ _ Sound Module Member Ready Run)
    as (fr & fuel & c & l & Frame & IR & Match & Rep).
  exists fr, fuel, c. split; [exact Frame|]. split; [exact IR|].
  destruct (sel_access sel _ _ _ _ _ _ _ Rep At) as (o & Decode & Operands).
  exists o. split; [exact Decode|]. intros addr n need Touch p.
  destruct (Operands addr n need Touch) as [Own|Access].
  - left. destruct Match as (_ & _ & Mem & _). rewrite Mem. exact Own.
  - right. exact (access_matches _ _ _ _ _ _ Match Access).
Qed.

End Selection.
