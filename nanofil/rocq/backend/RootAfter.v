(** A [[getter]] can change the active origin word. The adapter's
    saved registers lie above that word, inside the public loan.
    We recover the private frame and the public map after the call. *)
From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64File Amd64AuditCompiler Amd64StaticUsesLines Located LocatedAllocation Gimso SelectTerms SelectRep
  SelectStack SelectInv SelectDriver SelectReturn SelectRuntime SelectRetained SelectRuntimePoll
  SelectPoll SelectGetter SelectHelper SelectCold SelectCopy SelectMap SelectGetterFrame.
From Backend Require RootSaved RootCarry RootKind RootScan PacketRoot PacketTransfer ColdOrigin ProviderRoot.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma restrict w md c inner u t : RootSaved.setup w md c inner ->
  intact w (PacketTransfer.physical c) u t -> intact w inner u t.
Proof.
  intros Setup [Regs Top Limit Links Map Bytes Meta Rows Arrays].
  pose proof (ProviderRoot.below _ _ (RootSaved.root _ _ _ _ Setup)) as Below.
  destruct (RootSaved.root _ _ _ _ Setup) as (A & (_ & _ & _ & _ & TLS & _) & _).
  assert (Part : forall x, lent inner x -> lent (PacketTransfer.physical c) x).
  { intros x X. apply (proj1 (PacketTransfer.physical_loan c x A)). exact (RootSaved.subloan _ _ _ _ Setup _ X). }
  cbn [PacketTransfer.physical call_machine] in Top,Limit,Bytes,Arrays.
  constructor; try assumption.
  - unfold top_link. now rewrite TLS.
  - now rewrite TLS.
  - intros x X. now apply Map,Part.
  - rewrite TLS. intros x [X High]. apply Bytes. split; [now apply Part|lia].
  - now rewrite TLS.
Qed.

Theorem returned w md os rt (a : addresses rt (output_lines os)) c inner s f st locals cs b ins j m fuel u t pl rc ls K ro K' ro' original arrays :
  let base := call_machine c in let sy := Abi.module_symbols md in let pm := function_placement sy f in
  let l := at_inst f st locals cs b ins j m fuel in
  let next := at_inst f (after_poll st t) locals cs b ins j m fuel in
  validated md -> RootSaved.setup w md c inner -> origin_links w rt -> In (IFunc f) md ->
  RootKind.anchor w md os a c inner u -> retained_on w md c l u K ro arrays -> mapped_slots w base K m u ->
  active_frame w md os a inner s l u -> PacketRoot.backed c u -> chain md (call_machine inner) cs s u ls ->
  Forall2 (SelectSuspended.caller md rt u) cs ls -> Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  rc_framed rc = true -> body pm rc s st u -> protected pm rc s u -> top u <> 0 ->
  stack u <= top u -> top u+16 <= stack s -> limit base <= stack u ->
  intact w (PacketTransfer.physical c) u t -> (word_at t (top u+8) = word_at u (top u+8) \/
    symbol_address rt (origin_label (name_text (fn_name f)) "c") = Some (word_at t (top u+8))) ->
  growth m K K' ro ro' ->
  demands w md K m ro u (with_store (lc_frame l) original) (get_reg S64 RBP u) [] -> waiting_all w md K m ro u cs ls ->
  RootKind.anchor w md os a c inner t /\ PacketRoot.backed c t /\ active_frame w md os a inner s next t /\
  suspended_demands w md c next t K' ro' /\
  demands w md K' m ro' t (with_store (lc_frame l) original) (get_reg S64 RBP t) [] /\ mapped_slots w base K' m t.
Proof.
  intros base sy pm l next Valid Setup Origins Fn Anchor Heap Scanned State Map Chain Parents Plan Ctx Framed Body Protect NZ Low Limit Room Keep Origin Grow Active Wait.
  pose proof (RootSaved.ready _ _ _ _ Setup) as Ready.
  pose proof (ProviderRoot.below _ _ (RootSaved.root _ _ _ _ Setup)) as Below.
  destruct (RootSaved.root _ _ _ _ Setup) as (A & (_ & _ & _ & _ & TLS & Bound & Top & _) & _).
  pose proof (proj1 (chain_bounds _ _ _ _ _ _ Chain)) as High.
  destruct (RootSaved.limits _ _ _ _ Setup) as (_ & Apart & _).
  fold base in TLS,Bound,Top,Below,Apart. unfold stack_slack in Apart.
  assert (Head : top (call_machine inner) = top base).
  { change (top_link (call_machine inner) (call_machine inner) = top_link base base). unfold top_link. now rewrite TLS. }
  assert (Back : PacketRoot.backed c t).
  { intros x X. rewrite (intact_maps _ _ _ _ Keep _ (proj1 (PacketTransfer.physical_loan c x A) X)). now apply Map. }
  split.
  - unfold RootKind.anchor in *. rewrite A in Anchor |- *.
    destruct Anchor as (p & z & pc & P & E & F & B & R & L & C & D & M & U & T & H & Saved).
    exists p,z,pc. do 12 (split; [assumption|]). intros x X. rewrite <- Saved by assumption.
    apply (intact_stack _ _ _ _ Keep); change (call_machine (PacketTransfer.physical c)) with base; fold base in X.
    + split; [apply lent_stack; change (call_machine (PacketTransfer.physical c)) with base; unfold stack_slack; lia|lia].
    + lia.
    + lia.
    + lia.
  - split; [exact Back|].
    pose proof (ColdOrigin.source_preservation w md c (proj2 (ColdOrigin.source_entry _ _ _) (or_intror Ready))) as Preserve.
    exact (proj2 (returned_by w md os rt a inner c s f st locals cs b ins j m fuel u t pl rc ls K ro K' ro' original arrays
      Preserve Origins Fn TLS Head (Z.lt_le_incl _ _ Below)
      (proj1 (RootScan.active_shape w md os rt a inner c s l u K ro arrays Valid Setup Origins Map Fn State Heap (proj1 Scanned)))
      (RootScan.stack_word w md c t (top u+8) Ready Back ltac:(fold base; unfold stack_slack; lia) ltac:(fold base; lia))
      Heap Scanned State (RootSaved.backing _ _ _ _ Setup _ Map) Chain Parents Plan Ctx Framed Body Protect NZ Low Limit
      ltac:(lia) ltac:(lia) (restrict _ _ _ _ _ _ Setup Keep) Origin (intact_meta _ _ _ _ Keep) Grow Active Wait)).
Qed.
