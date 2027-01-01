(** When the child returns, the private caller releases the argument
    area and tests the exception register. A spill may change a slot
    below the adapter but must leave its saved [[snapshot]] intact. *)
From Stdlib Require Import String List ZArith Relations Lia.
From Nanofil Require Import Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Memory Amd64Word Amd64Machine Amd64Flow Amd64ProcedureLoop
  Amd64AuditCompiler Amd64Compiled Amd64File Located Gimso SelectLayout SelectFile SelectRep SelectFragment
  SelectEntry SelectCall SelectDriver SelectStack SelectReturn SelectMoves SelectReservation SelectRelease
  SelectAdapterFrame SelectRouting Amd64Procedure Amd64LoopGuard SelectInv SelectImportLane SelectTerms.
From Backend Require ConvertedChild ConvertedCut ConvertedDelivery ConvertedInvoke FixedSender BufferedAccess BufferedSegment BufferedMoves
  BufferEntry MissEntry SelectRun SelectRuntime SelectLocalState SelectRetained SelectResult RootRecovery RootPosition.
Import ListNotations.
Local Open Scope nat_scope.

Section Resume.
Context (E : OpenIR.effect) (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (mode : routing a) (ge : genv)
  (c : function_call) (ys : list Values.word) (call : ExternalMachine.call_site).
Let result := ConvertedDelivery.returned E w ge call.
Let rep := ConvertedChild.combined E w md os a mode ge c ys call.
Let lo := layout_of md.
Let run := run_by mode (OutsideStep:=E) BufferEntry.owned result ge lo (cuts os md) rep c.

Lemma finish l last v : channel_exit md os (lc_frame l) (lc_callers l) last ->
  (forall j, item_start os md j -> (exists x, site os md x l j) -> rep c l j v) ->
  run (cuts os md last) l last v.
Proof.
  intros [([Cut Start] & Site)|(name & dst & At & Open & Label & [Cut Start] & Site)] Restore.
  - rewrite Cut. apply as_tree,SelectRun.leaf. apply Restore; [exact Start|destruct l as [[] cs mem fuel]; apply Site].
  - rewrite Open. eapply routed_line; [exact At|apply ordinary_here; discriminate| |].
    + exists (Basic (Amd64AuditDecode.Jump None name)). split; [reflexivity|].
      intros addr size need Touch. rewrite file_attempted_basic in Touch. discriminate.
    + intro h. assert (GoTo : file_step a h last (ins0 "jmp"%string [sym name]) v = Some (Go dst,v)).
      { change (option_map (fun k => (Go k,v)) (label_pc (output_lines os) name) = Some (Go dst,v)). now rewrite Label. }
      unfold ins0 in GoTo. rewrite GoTo. exists l. split; [apply rt_refl|]. rewrite Cut. apply as_tree,SelectRun.leaf.
      apply Restore; [exact Start|destruct l as [[] cs mem fuel]; apply Site].
Qed.

Theorem resume K ro words ctx l pc u : SelectRuntime.origin_links w rt -> program_ok md ge ->
  MissEntry.entry w md c K ro call ys words ctx -> ConvertedChild.pending E w md os a ge c ys c l pc u ->
  run false l pc u.
Proof.
  intros Origins Program Entry (_ & No & Frame & Actual & Replay & Bank & Spare & Map & Roots &
    inner & rc & d & pop & Anchor & Direct & Room & (Here & Interior & Exit) & Pending).
  destruct (ConvertedChild.setup w md os a c ys call _ _ _ _ _ _ Entry Anchor) as (Setup & apc & Addr & Lookup).
  pose proof (channel_member _ _ _ _ _ Exit) as Member.
  set (lines := (release pop ++ rfast_result rc Plan.Registers (SelectCall.channel d))%list) in *.
  assert (Nonempty : lines <> []) by (unfold lines,release; destruct (pop >? 0)%Z; discriminate).
  set (post := fun (dst : option target) next v => dst = None /\ next = l /\ exists s, active_frame w md os a inner s l v /\
    local_bytes s u v /\ mapped v = mapped u /\ get_reg S64 RBP v = get_reg S64 RBP u /\ SelectRetained.resident w md c l v).
  refine (RootPosition.segment E md os a mode ge c result rep post lines pc l u Nonempty Here
    (result_stays mode rc pop (General (SelectResult.Plain d))) Interior _ _).
  2: { intros dst next v j (-> & -> & s & Body & Local & Same & BP & Kept) Dst. cbn [destination] in Dst. subst j.
       apply finish; [exact Exit|]. intros j Start Site.
       assert (Keep : ConvertedCut.anchor w md os a c ys inner v).
       { destruct (suspended_at _ _ _ _ _ _ _ _ Body) as (ls & Chain & _).
         pose proof (proj1 (chain_bounds _ _ _ _ _ _ Chain)).
         eapply ConvertedChild.keep; [exact Anchor|]. intros p Range. apply Local. lia. }
       assert (Live : SelectLocalState.live w md c l v) by (intro Has; contradiction).
       destruct (lc_callers l) as [|pair cs] eqn:CS.
       - left. left. pose proof (SelectInv.continuation _ _ _ _ _ _ _ _ Body) as Parent. rewrite CS in Parent.
         change (s = call_machine inner) in Parent. subst s.
         unfold ConvertedInvoke.direct in Direct. rewrite CS in Direct. destruct Direct as [Fn _].
         split; [reflexivity|]. split; [exact Site|]. split; [exact Start|]. split; [exact CS|]. split; [exact Fn|].
         split; [exact Frame|]. split; [exact Actual|]. split; [exact Replay|]. split; [exact Bank|].
         split; [unfold balance in Spare; cbn [flat_map] in Spare; now rewrite app_nil_r in Spare|].
         split; [|exact (conj Kept (conj Live (ex_intro _ inner (conj Keep Body))))].
         intros p H. rewrite Same. apply Map. unfold BufferedOrigin.lent. rewrite (proj1 (BufferedAccess.public _ _ _ _ Setup)).
         destruct Anchor as (pl & base & addr & _ & _ & _ & _ & [Test _] & _). exact (proj1 (PacketTransfer.physical_loan _ _ Test) H).
       - right. left. split; [exact Site|]. split; [reflexivity|]. split; [congruence|].
         split; [exact Actual|]. split; [exact Replay|]. split; [exact Bank|]. split; [now rewrite CS|].
         split; [unfold FixedSender.backed; now rewrite Same|]. split; [exact Kept|]. split; [exact Live|].
         split; [exact Start|]. exists inner. split; [exact Keep|]. split; [apply running; eauto|].
         unfold ConvertedInvoke.direct,BufferedAccess.level in Direct |- *.
         destruct (lf_at (lc_frame l)) as [|b [pred|]|] eqn:Point; try (now rewrite BP).
         exact (False_rect _ (proj2 (proj2 (proj2 Frame)) b None Point)). }
  apply (BufferedSegment.adapter_fragment (ConvertedChild.local_exit E w ge call) c inner a ge lo _ _ _ _ _ apc
    (BufferedAccess.private_root _ _ _ _ Setup) ltac:(now rewrite Addr)).
  destruct Pending as [Reg|(Empty & n & pl & s & e & -> & Plan & Ctx & Dest & Slot & [kind [Temp Home]] & Cell & Bounds & Spill)].
  - eapply result_post with (P:=fun dst next v => dst = None /\ next = l /\
      (exists s, active_frame w md os a inner s l v) /\ bytes v = bytes u /\ mapped v = mapped u /\ get_reg S64 RBP v = get_reg S64 RBP u).
    + apply release_step; [exact Room|]. intro h.
      pose proof (resume_register (result:=result) _ a inner ge lo (pc + List.length (release pop)) _ rc d l (Reg h)) as Run.
      unfold released in *. destruct (pop >? 0)%Z; exact Run.
    + intros dst next v (-> & -> & [s Body] & Bytes & Same & BP). split; [reflexivity|]. split; [reflexivity|].
      exists s. split; [exact Body|]. split; [intros p _; now rewrite Bytes|]. split; [exact Same|]. split; [exact BP|].
      refine (RootRecovery.register_roots _ _ _ _ _ _ (BufferedAccess.preserve _ _ _ (BufferedAccess.public _ _ _ _ Setup)) Roots _ Bytes Same BP).
      intros b At. now elim (proj2 (proj2 (proj2 Frame)) b None).
  - apply release_step; [exact Room|]. intro h. destruct (Spill h) as (Zero & Before & Good & Write).
    eapply SelectResult.resume_spilled; [exact Zero|exact Bounds|exact Before|exact Dest|exact Slot|exact Good|].
    intro g. specialize (Write g).
    assert (Live : SelectLocalState.live w md c l u).
    { intro Has. contradiction. }
    destruct (BufferedMoves.scalar_access w md os a ge c inner l u s pl rc _ e _ (get_reg S64 RDX (released pop h u))
      Live Setup Frame Empty Roots Plan Ctx Write Before Good Cell (released_bytes pop h u) (released_map pop h u)
      (released_reg pop h u S64 RBP ltac:(discriminate)) eq_refl Origins Program Member
      (ex_intro _ n (ex_intro _ kind (conj Slot (conj Temp Home))))) as [Kept Alive].
    exists s. split; [exact Write|]. split; [|exact (conj (released_map pop h u) (conj (released_reg pop h u S64 RBP ltac:(discriminate)) Kept))].
    intros p Away. rewrite <- (released_bytes pop h u). apply (private_slot _ _ _ _ (get_reg S64 RDX (released pop h u)) Good Before).
    unfold top_link. now rewrite released_bytes.
Qed.
End Resume.
