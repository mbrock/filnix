(** A scalar result may stay in a register or spill into the private
    [[frame]]. Neither path may overwrite the public caller's roots. *)
From Stdlib Require Import String List Bool ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Memory Amd64Word Amd64Machine Amd64Flow Amd64ProcedureLoop
  Amd64AuditCompiler Amd64Compiled Amd64File Located Gimso SelectLayout SelectFile SelectRep SelectFragment
  SelectEntry SelectCall SelectDriver SelectStack SelectReturn SelectMoves SelectReservation SelectRelease
  SelectAdapterFrame SelectRouting Amd64Procedure Amd64LoopGuard SelectInv SelectImportLane.
From Backend Require RootRecovery PacketRoot RootCut RootKind RootCarry RootMoves OpenIR OpenLocated
  SelectLocalState SelectRuntime Ledger BufferEntry ProviderDelivery SelectResult ColdOrigin.
From Backend Require AdapterCases AdapterFinish.
Import ListNotations.
Local Open Scope nat_scope.
Section File.
Context (E : OpenIR.effect) (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (m : routing a) (c : function_call).
Let lo := layout_of md.
Let result := AdapterFinish.no_return.

(** A void call follows the register path and leaves memory alone.
    For a spill we use the assigned slot to bound the write. *)
Lemma scalar inner l pc u rc d pop : PacketRoot.adapter c = true -> SelectRuntime.origin_links w rt ->
  RootCut.current w md os a ge true (RootKind.support w md os a m) [] c inner l pc u ->
  OpenLocated.open_reached E md ge c l -> Ledger.account w (call_memory c) (lc_mem l) ->
  frame_ready l -> (0 <= pop <= stack_slack - 16)%Z -> result_window md os (lc_frame l) (lc_callers l) rc d pop pc ->
  pending_moves w md os a inner l u rc pop (General (SelectResult.Plain d)) ->
  run_by m (OutsideStep:=E) BufferEntry.owned (ProviderDelivery.result E w ge) ge lo (cuts os md)
    (AdapterCases.either E w md os a ge m c) c false l pc u.
Proof.
  intros Test Origins Now Path Bank Frame Room (Here & Interior & Exit) Pending.
  pose proof Now as [Ready _ _ Program _ _ _ Anchor _ _ Roots Live _].
  pose proof (RootCarry.setup _ _ _ _ _ _ Test _ Ready Anchor) as Setup.
  pose proof (channel_member _ _ _ _ _ Exit) as Member.
  set (lines := (release pop ++ rfast_result rc Plan.Registers (SelectCall.channel d))%list) in *.
  assert (Nonempty : lines <> []) by (unfold lines,release; destruct (pop >? 0)%Z; discriminate).
  destruct Pending as [Reg|(Empty & n & pl & s & e & -> & Plan & Ctx & Dest & Slot & [kind [Temp Home]] & Cell & Bounds & Spill)].
  - assert (Run : fragment result a inner ge lo (fun dst next v =>
      dst = None /\ next = l /\ (exists s, active_frame w md os a inner s l v) /\ bytes v = bytes u /\ mapped v = mapped u /\
      get_reg S64 RBP v = get_reg S64 RBP u) lines pc l u).
    { apply release_step; [exact Room|]. intro h.
      pose proof (resume_register (result:=result) _ a inner ge lo
        (pc + List.length (release pop)) _ rc d l (Reg h)) as Run.
      unfold released in *. destruct (pop >? 0)%Z; exact Run. }
    refine (AdapterFinish.finish E w md os a ge m c Test inner l pc u lines _ Anchor Ready Nonempty
      (result_stays m rc pop (General (SelectResult.Plain d))) Here Interior Run _).
    intros dst next v j (-> & -> & [s Body] & Bytes & Map & BP) Dst. cbn [destination] in Dst. subst j.
    refine (AdapterFinish.restore E w md os a ge m c Test _ _ _ _ _ _ _ _ Now Path Bank Frame Body _ Map _ _ Exit).
    + intros p _. now rewrite Bytes.
    + destruct Ready as [Ready _ _]. unfold ImageOrigin.source in Ready. rewrite Test in Ready.
      pose proof (ColdOrigin.source_preservation w md c (proj2 (ColdOrigin.source_entry _ _ _) (or_intror Ready))) as Preserve.
      eapply RootRecovery.register_roots; try eassumption.
      intros b Eq. now elim (proj2 (proj2 (proj2 Frame)) b None).
    + unfold SelectLocalState.live,SelectLocalState.installed_at,SelectLocalState.uninstalled_at. now rewrite Bytes,BP.
  - assert (Run : fragment result a inner ge lo (fun dst next v =>
      dst = None /\ next = l /\ exists h g, v = SelectResult.install_slot s e g (released pop h u)) lines pc l u).
    { apply release_step; [exact Room|]. intro h. destruct (Spill h) as (Zero & Before & Good & _).
      eapply SelectResult.resume_spilled; [exact Zero|exact Bounds|exact Before|exact Dest|exact Slot|exact Good|].
      intro g. now exists h,g. }
    refine (AdapterFinish.finish E w md os a ge m c Test inner l pc u lines _ Anchor Ready Nonempty
      (result_stays m rc pop (General (SelectResult.Plain (Some n)))) Here Interior Run _).
    intros dst next v j (-> & -> & h & g & ->) Dst. cbn [destination] in Dst. subst j.
    destruct (Spill h) as (_ & Before & Good & Write). specialize (Write g).
    destruct (RootMoves.adapter_scalar_roots w md os a ge c inner l u s pl rc _ e _ (get_reg S64 RDX (released pop h u))
      Live Setup Frame Empty Roots Plan Ctx Write Before Good Cell (released_bytes pop h u) (released_map pop h u)
      (released_reg pop h u S64 RBP ltac:(discriminate)) eq_refl Origins Program Member
      (ex_intro _ n (ex_intro _ kind (conj Slot (conj Temp Home))))) as [Kept Alive].
    refine (AdapterFinish.restore E w md os a ge m c Test _ _ _ _ _ _ _ _ Now Path Bank Frame Write _ (released_map pop h u) Kept Alive Exit).
    intros p Away. rewrite <- (released_bytes pop h u). apply (private_slot _ _ _ _ (get_reg S64 RDX (released pop h u)) Good Before).
    unfold top_link. now rewrite released_bytes.
Qed.
End File.
Print Assumptions scalar.
