(** The allocator returns a header address. The private body adds
    sixteen bytes and saves the pointer and its [[lower]]. The public
    IR step must use that same address even after collection. *)
From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics Dominance.
From Backend Require Import Asm Plan Layout Emit EmitInst Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64LoopAttempt
  Amd64AuditDecode Amd64File Amd64Checks Amd64AllocatedHome Amd64StaticUsesLines
  Located LocatedAllocation LocatedNeed SelectRep SelectFile SelectRoutes SelectFragment SelectCompare SelectRouting
  SelectMoves SelectLet SelectPointerDemand SelectDriver SelectWindows Fuse Gimso SelectRuntimePoll SelectAccessStep SelectLiveness SelectInv.
From Backend Require SelectRuntime LocatedReplay SelectPointerWrite RootLocalReturn OpenReplay OpenLocated PacketTransfer.
From Backend Require Import SelectAllocResult.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

From Backend Require RemoteReplay RemoteSnapshot LinkedIR MissEntry.
Lemma grant_path E w md ge c ys K ro site words rc f st out locals cs b lead locs rest j m fuel d al arg n base :
  let lo := layout_of md in let q := heap_req al n in let mem' := allocated m q base in
  let i := Let d P (Alloc al) [arg] in let ins := lead ++ i :: locs ++ rest in
  let l := cursor f st locals cs b ins j m fuel in let next := cursor f out locals cs b rest j mem' fuel in
  program_ok md ge -> MissEntry.entry w md c K ro site ys words rc ->
  RemoteReplay.replay E md ge c ys l -> RemoteReplay.replay LinkedIR.E_boundary md ge c ys l ->
  prepared_insts lead = [] -> prepared_insts locs = [] -> 0 <= n -> fresh m q base -> base + req_extent q <= 2^48 ->
  lstep ge lo (cursor f st locals cs b (i :: locs ++ rest) j m fuel) (cursor f out locals cs b (locs ++ rest) j mem' fuel) ->
  lreachable ge lo l next /\ RemoteReplay.replay E md ge c ys next /\ RemoteReplay.replay LinkedIR.E_boundary md ge c ys next /\
  forall y e, In (y,P) (function_temps f) -> needed f (Exec b rest j) y ->
    pm_lower (lo_place lo f) y = HSlot e -> y <> d -> needed f (Exec b ins j) y.
Proof.
  intros lo q mem' i ins l next Program Entry Actual Replay Lead Skip Nonneg Grant End Step.
  pose proof (proj1 (proj1 Entry)) as Ready.
  pose proof Program as (Valid & Plain & Reads & Env).
  pose proof (local_locations ge lo [] f st locals cs b lead (i :: locs ++ rest) j m fuel Lead) as Before.
  pose proof (local_locations ge lo [] f out locals cs b locs rest j mem' fuel Skip) as After.
  pose proof (proj1 (RemoteSnapshot.pointers _ _ _ _ _ _ _ _ _ _ _ Program Entry Replay)) as Path.
  destruct (SelectLiveness.carry_path_body md ge _ _ _ Valid Plain Reads Env Path Before) as (At & _ & A).
  destruct (SelectLiveness.carry_pointer_body md ge _ _ Valid Plain Reads Env At Step eq_refl) as [_ B].
  assert (Advance : forall F, RemoteReplay.replay F md ge c ys l ->
    RemoteReplay.replay F md ge c ys (cursor f out locals cs b (locs ++ rest) j mem' fuel)).
  { intros F Start. pose proof (RemoteReplay.local _ _ _ _ _ _ _ _ Program Ready Start Before) as Old.
    assert (Size : 0 <= req_extent q).
    { cbn [q heap_req req_extent]. apply Z.mul_nonneg_nonneg; [apply Z.div_pos|]; lia. }
    destruct (OpenIR.grant_bounds m q base (conj (proj1 Old) (proj1 (proj2 Old))) Grant ltac:(lia) End) as [Fit Empty].
    exact (RemoteReplay.advance _ _ _ _ _ _ _ Program Ready Old
      (OpenLocated.located_core _ _ _ _ _ Step) (Identity.allocated_persists m q base) Fit Empty). }
  pose proof (proj1 (RemoteSnapshot.pointers _ _ _ _ _ _ _ _ _ _ _ Program Entry (Advance _ Replay))) as Past.
  destruct (SelectLiveness.carry_path_body md ge _ _ _ Valid Plain Reads Env Past After) as (Last & _ & C).
  split.
  - eapply rt_trans; [exact (local_run _ _ _ _ _ Before)|].
    eapply rt_trans; [apply rt_step; exact Step|exact (local_run _ _ _ _ _ After)].
  - split; [exact (RemoteReplay.local _ _ _ _ _ _ _ _ Program Ready (Advance _ Actual) After)|]. split.
    + exact (RemoteReplay.local _ _ _ _ _ _ _ _ Program Ready (Advance _ Replay) After).
    + intros y e Member Need Slot Other.
      pose proof (proj1 (C y Need Member ltac:(auto) e Slot)) as Tail.
      pose proof (proj1 (B y Tail Member ltac:(intros [Eq|[]]; exact (Other (eq_sym Eq))))) as Head.
      exact (proj1 (A y Head Member ltac:(auto) e Slot)).
Qed.
