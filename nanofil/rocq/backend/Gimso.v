(** Fil-C promises memory safety for any C program, including a
    wrong one. This file states that promise for the code nanofil
    emits and proves it from the theorems the campaign still owes.
    Each of those is a premise of [GIMSO], so the list of premises is
    the list of open work.

    The proof has two halves that meet at the located program of
    Located.v. Allocation shows that every located run is an IR run.
    Selection shows that every run of the emitted AMD64 is a located
    run, and that each memory operand the machine attempts is either
    in storage the compiled code owns or is authorized by a
    [[capability]] that the IR instruction at that point reads.

    The machine model below runs one compiled function with the
    runtime's helpers as contracts. A call from one compiled function
    to another needs a model of the whole file, which this statement
    leaves for later. *)

From Stdlib Require Import List String Bool ZArith Relations.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64LoopAttempt Amd64AuditDecode Amd64AuditEffect.
From Backend Require Amd64Step Abi Regs Amd64Compiled Amd64AuditCompiler.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Nanofil Require Validate.
From Backend Require Import Located LocatedAllocation.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## What an access needs

    The IR performs a [[raw-access|raw access]] through a pointer or
    a [[proof]] that the instruction names as an operand. A machine
    operand in an object's payload is justified when one of those
    operands carries a capability that permits the bytes. *)

Definition access_through (e : env) (m : mem) (uses : list name)
    (p n : Z) (need : rights) : Prop :=
  exists q a c, In q uses /\ lookup q e = Some (WPtr (mkPtr a c)) /\
    access_res m p c n need 1 = Some (RVal tt).

(** ## The selection obligation

    Instruction selection has to relate each machine state to a
    located configuration. The relation is the proof's own invariant.
    Two definitions are fixed from outside, because the final theorem
    mentions them. The first says when a machine state is ready to
    call a function with given arguments and memory. The second says
    which bytes the compiled code owns: its frame, the thread record,
    the object headers and the shadow words. *)

Section Selection.

Context (ready : string -> func -> list word -> mem -> machine -> Prop)
        (owned : machine -> mem -> Z -> Z -> rights -> Prop)
        (rt : Amd64Flow.linkage) (hs : nat -> nat -> havoc)
        (ge : genv) (lo : layout) (code : list line).

(** A selection proof supplies a relation [sel_rep] between the
    entry state, a located configuration, a line number and the
    current machine state. The relation holds at entry, survives a
    label, and follows every instruction with zero or more located
    steps. At each instruction it accounts for the memory operand.
    The entry uses a negative fuel, which the IR never exhausts. *)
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
                       (next_uses (lf_at lf)) p n need
}.

(** ## Composing the halves

    A machine run from a ready state stays related to a located run,
    by induction on the machine's steps. Allocation soundness turns
    the located run into an IR run. *)

Lemma arrives_located (sel : selected) entry f xs m s tick pc v :
  ready entry f xs m s ->
  arrives rt hs entry code s tick pc v ->
  exists fr st fuel l,
    call_frame f xs = Some fr /\ loaded (lo_place lo f) (fr_env fr) st /\
    lreachable ge lo (mkLConfig (placed fr st) [] m fuel) l /\
    sel_rep sel s l pc v.
Proof.
  intros Ready Run.
  induction Run as [pc Entry|n pc u name Prev IH At|n pc u op suffix args dst v next Prev IH At Go Next].
  - destruct (sel_entry sel _ _ _ _ _ _ Ready Entry) as (fr & st & fuel & Frame & _ & Loaded & Rep).
    exists fr, st, fuel, (mkLConfig (placed fr st) [] m fuel).
    split; [exact Frame|]. split; [exact Loaded|]. split; [apply rt_refl|exact Rep].
  - destruct IH as (fr & st & fuel & l & Frame & Loaded & Reach & Rep).
    exists fr, st, fuel, l.
    split; [exact Frame|]. split; [exact Loaded|]. split; [exact Reach|].
    exact (sel_label sel _ _ _ _ _ Rep At).
  - destruct IH as (fr & st & fuel & l & Frame & Loaded & Reach & Rep).
    destruct (sel_step sel _ _ _ _ _ _ _ _ _ _ _ Rep At Go Next) as (l' & More & Rep').
    exists fr, st, fuel, l'.
    split; [exact Frame|]. split; [exact Loaded|]. split; [|exact Rep'].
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
    as (fr & st & fuel & l & Frame & Loaded & Reach & Rep).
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
  destruct Match as ((_ & _ & _ & Point) & _ & Mem & _ & Reads).
  destruct (Operands addr n need Touch) as [Own|(q & a & cap & Used & Value & Allowed)].
  - left. rewrite Mem. exact Own.
  - right. exists q, a, cap. rewrite Mem, Point.
    split; [exact Used|]. split; [|exact Allowed].
    rewrite <- (Reads _ q (loses_same _ _) Used). exact Value.
Qed.

End Selection.

(** ## Garbage in, memory safety out

    The theorem takes validated IR. The earlier theorems
    [PizlonateProof.pizlonate_module_valid] and
    [ChecksProof.checks_module_preserves_valid] produce validated IR
    from any well-formed input in every check mode, so the C source
    and the optimizer are outside the premises. [covered] is the set
    of modules the campaign has reached. The work is to widen it to
    every module the backend compiles and to discharge the three
    hypotheses for it. *)

Section Gimso.

Context (covered : module -> Prop)
        (honest : Amd64Flow.linkage -> Prop)
        (ready : module -> string -> func -> list word -> mem -> machine -> Prop)
        (owned : machine -> mem -> Z -> Z -> rights -> Prop).

Let layout_of md := allocated_layout (Abi.module_symbols md).
Let compiled md outputs :=
  Amd64Compiled.force_pieces (Regs.module_code_allocated md) = Some outputs.

(** The backend produces assembly for every covered module. *)
Hypothesis compiles : forall md,
  Validate.valid md = Some true -> covered md -> exists outputs, compiled md outputs.

(** The compiler's homes are a sound allocation. *)
Hypothesis allocation : forall md,
  Validate.valid md = Some true -> covered md -> allocation_sound md (layout_of md).

(** The emitted lines implement the located program under a runtime
    that keeps its contracts. *)
Hypothesis selection : forall md outputs rt hs ge,
  Validate.valid md = Some true -> covered md -> compiled md outputs ->
  ge_module ge = md -> honest rt ->
  inhabited (selected (ready md) owned rt hs ge (layout_of md)
                      (Amd64AuditCompiler.output_lines outputs)).

Theorem GIMSO md :
  Validate.valid md = Some true -> covered md ->
  exists outputs, compiled md outputs /\
  let code := Amd64AuditCompiler.output_lines outputs in
  forall rt hs ge entry f xs m s tick pc v op suffix args,
    honest rt -> ge_module ge = md -> In (IFunc f) md ->
    ready md entry f xs m s ->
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
  intros Valid Covered.
  destruct (compiles md Valid Covered) as (outputs & Built).
  exists outputs. split; [exact Built|].
  intros code rt hs ge entry f xs m s tick pc v op suffix args Honest Module Member Ready Run At.
  destruct (selection md outputs rt hs ge Valid Covered Built Module Honest) as [sel].
  exact (attempts_authorized (ready md) owned rt hs ge (layout_of md) code sel md
           entry f xs m s tick pc v op suffix args
           (allocation md Valid Covered) Module Member Ready Run At).
Qed.

End Gimso.
