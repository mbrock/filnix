(** The adapter has already passed a [[snapshot]] to the private body
    when the body reaches its first instruction. Only after the prologue
    can we describe its machine [[frame]] as a running frame. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Semantics.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64File Amd64AuditCompiler Amd64ProcedureLoop Gimso Located SelectTerms SelectRep SelectRuntime SelectRouting.
From Backend Require OpenIR ImageOrigin ImageEntering SelectInv SelectRetained SelectLocalState
  SelectLiveness LocatedReplay RootKind OpenLocated Ledger PacketBodyCut SelectHomes.
Import ListNotations.


Section Cuts.
Context (E : OpenIR.effect) (w : world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv).

(** The public record owns the IR path, heap and budget. The private
    record determines the machine phase, including an unfinished pointer
    result. Both views skip the same pending destination. *)
Record current (allow_locals : bool) (sites : function_call -> Prop) (skip : list name) o inner l pc v : Prop := {
  ready : ImageOrigin.facts w md o;
  outside : returns_outside a o /\ sites o;
  label : exists p, label_pc (output_lines os) (call_label o) = Some p;
  program : SelectInv.program_ok md ge;
  path : SelectLiveness.reached md ge o l;
  replay : LocatedReplay.replay md ge o l;
  mapping : ImageOrigin.backed o v;
  base : RootKind.anchor w md os a o inner v;
  body : PacketRoot.adapter o = true -> lc_callers l = [] -> SelectInv.frame_ready l;
  phase : SelectInv.phase_at w md os a skip inner l pc v;
  roots : SelectRetained.resident_with skip w md o l v;
  locals : SelectLocalState.live w md o l v;
  bank : SelectInv.balance w allow_locals o (lc_frame l) (lc_callers l) (lc_mem l)
}.

(** A pending result cannot coincide with the first instruction. At that
    instruction [ImageEntering.entering] obtains the incoming roots from
    the private machine instead of reading a public register packet. *)
Definition at_root {o} (z : RootKind.kind o) allow_locals sites skip l pc v := match z with
  | RootKind.Fixed _ => SelectInv.inv_with w md os a ge allow_locals sites skip o l pc v
  | RootKind.Adapter inner _ => current allow_locals sites skip o inner l pc v \/
      (skip = [] /\ ImageEntering.entering E w md os a ge o inner l pc v)
  end.

(** The driver chooses its predicate before promotion creates the private
    call. Each family opens the witness and preserves that same call as
    it advances the public IR execution and accounts for allocations. *)
Definition adapter_cut o (test : PacketRoot.adapter o = true) allow_locals sites skip l pc v :=
  exists inner, at_root (o:=o) (RootKind.Adapter inner test) allow_locals sites skip l pc v /\
    OpenLocated.open_reached E md ge o l /\ Ledger.account w (call_memory o) (lc_mem l).

(** The private body has the same local objects as the public function.
    The adapter spends three saved registers, a return address and the
    spilled arguments before a nested callee can allocate its locals. *)
Lemma credit o inner : call_function inner = SelectHomes.private_body (call_function o) ->
  PacketBodyCut.private_frame (call_machine o) (call_machine inner) (PacketRoot.drop (call_function o)) ->
  local_credit o = (local_credit inner + 32 + PacketRoot.drop (call_function o))%Z.
Proof.
  intros Fn (Pos & _ & SP & Low & _ & Lim & _). unfold local_credit. rewrite Fn,Lim.
  change (local_objects (SelectHomes.private_body (call_function o))) with (local_objects (call_function o)).
  lia.
Qed.

(** Fixed functions use the old proof by conversion, even during a
    pointer return or when the caller has local allocations. *)
Lemma fixed o test allow_locals sites skip : at_root (o:=o) (RootKind.Fixed test) allow_locals sites skip =
  SelectInv.inv_with w md os a ge allow_locals sites skip o.
Proof. reflexivity. Qed.

(** The first instruction starts on the private entry machine. Later
    instructions may change its registers, but they must preserve the
    bytes that the adapter will read when it returns. *)
Lemma saved o inner test allow_locals sites skip l pc v x :
  at_root (o:=o) (RootKind.Adapter inner test) allow_locals sites skip l pc v ->
  (stack (call_machine inner) <= x < stack (call_machine o) + 8)%Z ->
  bytes v x = bytes (call_machine inner) x.
Proof.
  intros [Now|[_ Start]] Range.
  - pose proof (base _ _ _ _ _ _ _ _ Now) as Anchor.
    unfold RootKind.anchor in Anchor. rewrite test in Anchor.
    destruct Anchor as (pl & b & resume & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Keep).
    exact (Keep x Range).
  - destruct (ImageEntering.entry_only _ _ _ _ _ _ _ _ _ _ _ Start) as (_ & _ & Same & _).
    now rewrite Same.
Qed.
End Cuts.
Print Assumptions fixed.
Print Assumptions saved.
Print Assumptions credit.
