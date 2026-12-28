(** Each family proves one part of the same simulation. A call starts
    before the prologue saves any words. A return reaches the caller
    before the result moves from RDX to its assigned home. The program
    counter distinguishes these states from ordinary instructions. *)

From Stdlib Require Import List Bool ZArith Relations Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Regs Amd64Word Amd64Machine Amd64AllocatedHome Amd64Flow Amd64ProcedureLoop
  Amd64StaticUsesLines Amd64AuditCompiler Amd64Compiled Amd64File Located LocatedAllocation Gimso
  SelectLayout SelectFile SelectRep SelectFragment SelectEntry SelectCall SelectDriver.
From Backend Require SelectRuntime.
Import ListNotations.
Local Open Scope nat_scope.

(** The initial environment binds only parameters. Each remaining
    register or spill already has bits in the incoming machine. We
    choose those bits for the located store so a prologue need not
    initialize a temporary before its first definition. *)
Definition incoming_store (s : machine) : store := fun h => CWord (WInt
  (match h with
   | HReg r => get_reg S64 (home_register r) s
   | HSlot d => contents s s d
   | HGhost _ _ => 0%Z
   end)).

Definition seeded pm (e : env) (st : store) s := forall h,
  (forall n k, In (n,k) (pm_temps pm) -> occupies pm n k h -> lookup n e = None) ->
  st h = incoming_store s h.

Section File.
Context (w : SelectRuntime.world) (md : Syntax.module) (outputs : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines outputs)) (ge : genv).
Let lo := layout_of md.

Definition resume_at pc := exists x, In x (items md) /\ In pc (resumes outputs x).

(** A pending result needs at least one more line in the call item.
    A return directly to the next item must already supply its homes. *)
Definition resume_suffix pc := exists x, In x (items md) /\ In pc (resumes outputs x) /\
  pc < start outputs x + List.length (emitted x).

(** A located run remembers its start so that an instruction can use
    typing facts about reachable operands. A suspended caller must
    have a continuation in the file. *)
Definition reached c l := exists fuel initial first,
  (fuel < 0)%Z /\ starts lo (call_function c) (call_arguments c) (call_memory c) fuel initial first /\
  lreachable ge lo first l.

(** At entry without a predecessor the machine still owes the frame
    setup. Once the frame is open it carries no deferred failure, and
    a suspended caller has a return address in the listing. *)
Definition frame_ready l :=
  let fr := lc_frame l in let f := lf_fn fr in
  lf_doomed fr = None /\ (local_objects f = [] -> lf_locals fr = []) /\
  (lc_callers l <> [] -> exists pc, resume_at pc) /\
  (forall name, lf_at fr <> Enter name None).

Inductive phase c : lconfig -> nat -> machine -> Prop :=
| arriving fr st pc : call_frame (call_function c) (call_arguments c) = Some fr ->
    loaded (lo_place lo (call_function c)) (fr_env fr) st ->
    seeded (lo_place lo (call_function c)) (fr_env fr) st (call_machine c) ->
    label_pc (output_lines outputs) (call_label c) = Some pc ->
    phase c (mkLConfig (placed fr st) [] (call_memory c) (-1)) pc (call_machine c)
| running l pc u : frame_ready l -> represents md (call_machine c) l u -> phase c l pc u
| resuming l pc u rc d : resume_suffix pc -> pending_register md c rc d l u -> phase c l pc u.

Record inv c l pc u : Prop := {
  prepared : SelectRuntime.ready w md c;
  external : returns_outside a c;
  origin : exists entry, label_pc (output_lines outputs) (call_label c) = Some entry;
  path : reached c l;
  mapping : backed c u;
  state : phase c l pc u
}.

(** The first cut precedes the prologue. The entry item executes
    [SelectEntry.prologue] and establishes the first running frame. *)
Lemma seed_at c pc fr st x : SelectRuntime.ready w md c -> returns_outside a c ->
  label_pc (output_lines outputs) (call_label c) = Some pc ->
  call_frame (call_function c) (call_arguments c) = Some fr ->
  loaded (lo_place lo (call_function c)) (fr_env fr) st ->
  seeded (lo_place lo (call_function c)) (fr_env fr) st (call_machine c) ->
  pc = start outputs x -> site outputs md x (mkLConfig (placed fr st) [] (call_memory c) (-1)) pc ->
  cuts outputs md pc = true /\ rep outputs md inv c (mkLConfig (placed fr st) [] (call_memory c) (-1)) pc (call_machine c).
Proof.
  intros Ready Outside At Frame Load Seed Start Site. split.
  - apply existsb_exists. exists x. split; [exact (proj1 Site)|]. apply existsb_exists. exists pc.
    split; [now left|apply Nat.eqb_refl].
  - split; [now exists x|]. constructor; try assumption.
    + now exists pc.
    + exists (-1)%Z, (mkConfig fr [] (call_memory c) (-1)), (mkLConfig (placed fr st) [] (call_memory c) (-1)).
      split; [lia|]. split; [exists fr,st; auto|apply rt_refl].
    + intros p _. reflexivity.
    + now constructor.
Qed.

Section Families.
Context (hs : nat -> nat -> havoc).

Definition run_family (fam : plan_item -> bool) := forall x c l pc u,
  fam x = true -> site outputs md x l pc -> cuts outputs md pc = true -> inv c l pc u ->
  segment FileCall.owned FileCall.result a hs ge lo (cuts outputs md) (rep outputs md inv) c false l pc u.

(** A local proof supplies the successor point and its position.
    The bridge carries reachability and the caller's mappings across
    all the lines, including the last jump. *)
Lemma run_position x c l pc u lines successor :
  site outputs md x l pc -> inv c l pc u ->
  position outputs (index x) (fn x) (lowered x) (context x) (lf_at (lc_frame l)) pc lines ->
  lines <> [] -> represents md (call_machine c) l u ->
  implements md c a ge lo lines l u successor -> keeps a (backed c) lines ->
  (forall j, pc < j < pc + List.length lines -> cuts outputs md j = false) ->
  (forall dst next j, lreachable ge lo l next -> successor dst next ->
    destination (output_lines outputs) (pc + List.length lines) dst j ->
    cuts outputs md j = true /\ (exists y, site outputs md y next j) /\ frame_ready next) ->
  segment FileCall.owned FileCall.result a hs ge lo (cuts outputs md) (rep outputs md inv) c false l pc u.
Proof.
  intros (_ & _ & Listing & _) [Ready Outside Origin (fuel & initial & first & Neg & Start & Path) Map _]
    Pos Nonempty State Impl Keep Interior Exit.
  refine (position_segment_with FileCall.owned FileCall.result md c rt hs ge lo outputs _ _ _ _ l l pc lines u
    successor _ _ a (backed c) Listing Pos Nonempty (rt_refl _ _ _) Map State Impl Keep Map Interior _).
  intros dst next v j Reach Next Rep Back Dst.
  destruct (Exit dst next j Reach Next Dst) as (Cut & Site & Frame).
  split; [exact Cut|]. split; [exact Site|]. constructor; try assumption.
  - exists fuel,initial,first. split; [exact Neg|]. split; [exact Start|eapply rt_trans; eassumption].
  - now apply running.
Qed.
End Families.
End File.
