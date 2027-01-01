(** A failed function check can read the header of a freed object.
    The caller loads both words from its own frame. The retained
    [[lower]] justifies the header read even in a nested call. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs EmitInst Emit Amd64Word Amd64Memory Amd64Machine
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64File Amd64StaticUsesLines Amd64AuditCompiler
  Amd64Compiled Amd64Labels Located LocatedAllocation Gimso SelectRep SelectFile SelectFragment SelectMoves SelectReturn
  SelectPacket SelectALU SelectSpill SelectDriver SelectInv SelectCall SelectInvoke SelectRetained
  SelectRejected SelectNotFunction SelectFastSetup SelectRoutes.
From Backend Require SelectRuntime.
From Backend Require Import SelectRouting SelectExternal.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

From Backend Require BufferedSegment BufferedBase BufferEntry.
Lemma loads_run {result : FileCall.exit_contract} (LocalExit : SelectCall.local_exit result) w md os x {rt} (a : addresses rt (output_lines os)) ge c inner how s l next u p addr lw pc :
  let rc := context x in let lo := layout_of md in let loads := rflight_load rc (Tmp p) in
  let z := set_reg S64 RCX lw (set_reg S64 RAX addr u) in
  BufferedBase.setup w md c inner -> BufferedBase.anchor w md os a how c inner u ->
  active_frame w md os a inner s l u -> exit_area rc s u -> get_reg S64 RBP u = stack s - 8 ->
  pair_input rc s u (Tmp p) addr lw -> lreachable ge lo l next ->
  fragment_with BufferEntry.owned result a c ge lo (fun dest l' t => dest = (@None target) /\ l' = next /\ t = z) loads pc l u.
Proof.
  intros rc lo loads z Setup Anchor State Area BP Pair Steps.
  assert (Small : wrap S64 addr = addr).
  { destruct Pair as [A _]. destruct (nm_find _ _) in A.
    - rewrite A. apply wrap_wrap.
    - destruct A as (e & _ & _ & ->). apply wrap_small,read_at_range. }
  assert (Nonempty : loads <> []).
  { destruct Pair as [_ (d & Slot & _)]. unfold loads,rflight_load,rlower_load,lower_load,slot_load,with_slot.
    rewrite Slot. intro E. apply app_eq_nil in E as [_ E]. discriminate. }
  set (v := set_reg S64 RAX addr u).
  set (post := fun dest l' t => dest = (@None target) /\ l' = next /\ t = z).
  destruct (current_call w md os a inner s _ _ (SelectInv.continuation _ _ _ _ _ _ _ _ State)) as (parent & Eq & Borrow).
  assert (Run : fragment result a parent ge lo post loads pc l u).
  { eapply trace_fragment with (post:=eq z); [exact Nonempty| |intros t <-; exists next; now split].
    rewrite Eq in Area,BP,Pair.
    pose proof (load_arg a parent lo l rc u Area BP u ("a",RAX) false (Tmp p) addr
      (or_intror (or_introl eq_refl)) ltac:(repeat split; reflexivity) (proj1 Pair)) as Address.
    cbn [width] in Address. rewrite Small in Address.
    pose proof (load_lower a parent lo l rc u Area BP v ("c",RCX) (Tmp p) addr lw
      (or_intror (or_intror (or_intror (or_introl eq_refl))))
      ltac:(repeat split; try reflexivity; intros g; destruct g; reflexivity) Pair) as Lower.
    unfold loads,rflight_load. eapply trace_app with (mid:=eq v); [eapply trace_move; [exact Address|reflexivity]|].
    intros t <-. eapply trace_move; [exact Lower|reflexivity]. }
  assert (Outer : fragment result a inner ge lo post loads pc l u).
  { destruct Borrow as [->|[Borrow [at' Local]]]; [exact Run|].
    destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & _). rewrite Eq in Chain,Local.
    eapply (nested_fragment LocalExit); [exact Chain|exact Borrow|exact Local|exact Run]. }
  destruct (BufferedBase.lookup _ _ _ _ how _ _ _ Anchor) as (j & PC & Found).
  exact (BufferedSegment.adapter_fragment LocalExit c inner a ge lo _ _ _ _ _ j
    (BufferedBase.private_root _ _ _ _ Setup) ltac:(now rewrite PC) Outer).
Qed.
