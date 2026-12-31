(** The adapter has already passed a [[snapshot]] to the private body
    when the body reaches its first instruction. Only after the prologue
    can we describe its machine [[frame]] as a running frame. *)
From Stdlib Require Import String List ZArith Lia.
From Nanofil Require Import Term Syntax Semantics.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64File Amd64AuditCompiler Amd64ProcedureLoop Gimso Located SelectTerms SelectRep SelectRuntime SelectRouting.
From Backend Require OpenIR ImageOrigin ImageEntering SelectInv SelectRetained SelectLocalState
  SelectLiveness LocatedReplay RootKind OpenLocated Ledger PacketBodyCut SelectHomes.
From Backend Require Import Plan Regs Amd64Word SelectMoves SelectFragment SelectDriver SelectImportLane SelectRelease.
From Backend Require SelectCall.
Import ListNotations.


Section Cuts.
Context (E : OpenIR.effect) (w : world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv).

(** A wide return can write two stack slots. The private caller owns
    those writes, but the public call still owns the heap. The stores
    must leave the adapter's saved registers and return address intact.
    [WideReturn.resumed] exhibits this case at a real wide return.
    Branch 5 of the adapter proof must establish it for nested returns
    in general, so that [AdapterWide.resume] can finish the moves. *)
Definition wide_post o inner l u v := ImageOrigin.backed o v /\
  (exists s, SelectInv.active_frame w md os a inner s l v /\ local_bytes s u v) /\
  SelectRetained.resident w md o l v /\ SelectLocalState.live w md o l v.

Definition pending_moves o inner l u rc pop d := match d with
  | General _ => SelectInv.pending_moves w md os a inner l u rc pop d
  | Longs x y => forall h, let t := released pop h u in get_reg S64 RAX t = 0%Z /\
    forall g, exists mid v, moves a inner (layout_of md) l (SelectCall.tested g t) (rstore_key rc "rdx" (KTmp x)) mid /\
      get_reg S64 RCX mid = get_reg S64 RCX t /\
      moves a inner (layout_of md) l mid (rstore_key rc "rcx" (KTmp y)) v /\ wide_post o inner l u v
  | Lane p n => forall h, let t := released pop h u in get_reg S64 RAX t = 0%Z /\
    forall g, exists v, moves a inner (layout_of md) l (extracted p g t) (rstore_key rc "rax" (KTmp n)) v /\
      wide_post o inner l u v
  end.

(** At the start of an item the usual phase describes the private
    machine. Inside a call the return address selects its result moves.
    A pointer still follows the separate rule for its pending lower. *)
Definition phase_at (skip : list name) o inner l pc u := match skip with
  | [] => (item_start os md pc /\ SelectInv.phase w md os a inner l pc u) \/
      (SelectInv.resume_suffix md os pc /\ SelectInv.frame_ready l /\ exists rc d pop,
       (0 <= pop <= stack_slack - 16)%Z /\
       SelectInv.channel_window md os (lc_frame l) (lc_callers l) rc (channels_of d) pop pc /\
       pending_moves o inner l u rc pop d)
  | _ => SelectInv.phase_at w md os a skip inner l pc u
  end.

(** At a fresh instruction there is no return suffix. At a scalar
    return the two rules require exactly the same moves. The window
    must identify the channel because the phase hides its destination. *)
Lemma general_phase o inner l pc u :
  (SelectInv.resume_suffix md os pc -> forall rc d pop,
    (0 <= pop <= stack_slack - 16)%Z ->
    SelectInv.channel_window md os (lc_frame l) (lc_callers l) rc (channels_of d) pop pc ->
    exists dest, d = General dest) ->
  (phase_at [] o inner l pc u <-> SelectInv.phase_at w md os a [] inner l pc u).
Proof.
  intros Only. split.
  - intros [[_ Phase]|(Suffix & Ready & rc & d & pop & Room & Window & Moves)]; [exact Phase|].
    destruct (Only Suffix rc d pop Room Window) as [dest ->].
    refine (SelectInv.resuming w md os a inner l pc u rc (General dest) Suffix _ (proj2 (proj2 (proj2 Ready)))).
    split; [exact Ready|]. now exists pop.
  - intros Phase. pose proof Phase as Keep. cbn [SelectInv.phase_at] in Phase.
    destruct Phase as [child fr st cs fuel p v _ _ _ _ (x & X & At & _)|l p v _ _ Start|l p v rc d Suffix [Ready (pop & Room & Window & Moves)] _|child f b st cs fuel p v Entry].
    + left. split; [now exists x|exact Keep].
    + left. now split.
    + destruct (Only Suffix rc d pop Room Window) as [dest ->]. right. split; [exact Suffix|].
      split; [exact Ready|]. exists rc,(General dest),pop. exact (conj Room (conj Window Moves)).
    + destruct Entry as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & x & im & X & _ & At & _).
      left. split; [now exists x|exact Keep].
Qed.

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
  phase : phase_at skip o inner l pc v;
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
