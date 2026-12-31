(** The caller cannot read a returned pointer until it has stored the
    lower bound alongside the address. We restore the destination to
    the public roots after both parts of the [[capability]] are in place. *)
From Stdlib Require Import String List Bool ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Memory Amd64Word Amd64Machine Amd64Flow Amd64ProcedureLoop
  Amd64AuditCompiler Amd64Compiled Amd64File Located Gimso SelectLayout SelectFile SelectRep SelectFragment
  SelectEntry SelectCall SelectDriver SelectStack SelectReturn SelectMoves SelectReservation SelectRelease
  SelectAdapterFrame SelectRouting Amd64Procedure Amd64LoopGuard SelectInv SelectImportLane.
From Backend Require RootSaved RootRecovery PacketRoot ProviderRoot RootCut RootKind RootPaths RootCarry RootSegment
  RootMoves OpenIR OpenLocated SelectRun SelectLocalState SelectRetained SelectRuntime Ledger BufferEntry ProviderDelivery SelectResult.
From Backend Require AdapterCases AdapterFinish.
Import ListNotations.
Local Open Scope nat_scope.
Section File.
Context (E : OpenIR.effect) (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (m : routing a) (c : function_call).
Let lo := layout_of md.
Let result := AdapterFinish.no_return.

(** A spilled address takes an extra store. In both cases we check that
    the writes leave the adapter's saved words intact. *)
Lemma pointer d : PacketRoot.adapter c = true -> SelectRuntime.origin_links w rt ->
  AdapterCases.handles E w md os a ge m c [d] (fun _ _ => True).
Proof.
  intros Test Origins x l pc u inner Site Cut Reach _ Now Path Bank.
  pose proof Now as [Ready _ _ Program _ _ _ Anchor _ Phase Roots _Live _].
  pose proof (RootCarry.setup _ _ _ _ _ _ Test _ Ready Anchor) as Setup.
  destruct Phase as [rc pop Suffix Frame Room Empty (Here & Interior & Exit) (pl & Plan & Ctx) Pending].
  pose proof (channel_member _ _ _ _ _ Exit) as Member.
  set (lines := (release pop ++ rfast_result rc Plan.Registers (SelectResult.pointer_channel d))%list) in *.
  assert (Nonempty : lines <> []) by (unfold lines,release; destruct (pop >? 0)%Z; discriminate).
  destruct Pending as [Temp [Pending|(s & e & off & Dest & Slot & Low & Lower & Home & Cell & Bounds & Pending)]].
  2: { assert (Run : fragment result a inner ge lo (fun dst next v =>
         dst = None /\ next = l /\ exists h g, v = SelectResult.install_pair s e off g (released pop h u)) lines pc l u).
       { apply release_step; [exact Room|]. intro h. destruct (Pending h) as (Zero & Before & Good & Root & _).
         eapply SelectResult.resume_spilled_pointer; [exact Zero|exact Bounds|exact Before|exact Dest|exact Slot|exact Good|exact Low|exact Root|].
         intro g. now exists h,g. }
       refine (AdapterFinish.finish E w md os a ge m c Test inner l pc u lines _ Anchor Ready Nonempty
         (result_stays m rc pop (General (SelectResult.Pair d))) Here Interior Run _).
       intros dst next v j (-> & -> & h & g & ->) Dst. cbn [destination] in Dst. subst j.
       destruct (Pending h) as (_ & Before & Good & Root & Write). specialize (Write g).
       assert (Local : local_bytes s u (SelectResult.install_pair s e off g (released pop h u))).
       { intros p Away. rewrite <- (released_bytes pop h u). apply (pair_local _ _ _ _ _ g Before Good Root).
         unfold top_link. now rewrite released_bytes. }
       assert (New : let v := SelectResult.install_pair s e off g (released pop h u) in
         SelectRetained.resident w md c l v /\ SelectLocalState.live w md c l v).
       2: { exact (AdapterFinish.restore E w md os a ge m c Test _ _ _ _ _ _ _ _ Now Path Bank Frame Write Local
              (released_map pop h u) (proj1 New) (proj2 New) Exit). }
       refine (RootMoves.adapter_pointer_roots w md os a ge _ _ _ _ _ _ _ _ _ _ _ (SelectResult.install_slot s e g (released pop h u))
           _Live Temp Setup Frame Empty Roots Plan Ctx Write Lower Before Root (released_bytes _ _ _) _ Local _ (released_map pop h u) Origins Program Member _ _ _).
       - apply released_reg. discriminate.
       - unfold SelectResult.install_pair. cbn [set_bytes bytes]. now rewrite released_reg by discriminate.
       - intros i Al Away. refine (spill_other s (released pop h u) e (get_reg S64 RDX (released pop h u)) i _ Al (slot_align _ _ _ _ Good)). congruence.
       - intros i Al Away. refine (spill_other s (released pop h u) e (get_reg S64 RDX (released pop h u)) i _ Al (slot_align _ _ _ _ Good)).
         intros ->. now apply (Away d).
       - intros. eapply result_word; eassumption. }
  set (flags := fun _ : flag => false).
  set (t := released pop flags u).
  assert (Run : fragment result a inner ge lo (fun dst next v =>
    dst = None /\ next = l /\ (exists s off, (active_frame w md os a inner s l v /\ pm_lower (lo_place lo (lf_fn (lc_frame l))) d = HSlot off) /\
      frame rc s t /\ slot_ok rc s t off /\ bytes v = write_at S64 (bytes u) (at_slot s off) (get_reg S64 RCX u)) /\ mapped v = mapped u)
    lines pc l u).
  { apply release_step; [exact Room|]. intro h.
    pose proof (SelectResult.resume_pointer (result:=result) _ a inner ge lo
      (pc + List.length (release pop)) _ rc d l (Pending h)) as Run.
    eapply result_post; [exact Run|]. intros dst next v (-> & -> & (s & off & Done & Before & Slot & Bytes) & Map').
    split; [reflexivity|]. split; [reflexivity|]. split; [|now rewrite Map',released_map].
    exists s,off. split; [exact Done|]. rewrite released_bytes,released_reg in Bytes by discriminate.
    unfold t,released in *. destruct (pop >? 0)%Z.
    all: split; [exact Before|]; split; [destruct Slot; constructor; assumption|exact Bytes]. }
  refine (AdapterFinish.finish E w md os a ge m c Test inner l pc u lines _ Anchor Ready Nonempty
    (result_stays m rc pop (General (SelectResult.Pair d))) Here Interior Run _).
  intros dst next v j (-> & -> & (s & off & [Body Dest] & Before & Slot & Bytes) & Effect) Dst. cbn [destination] in Dst. subst j.
  assert (Local : local_bytes s u v).
  { intros p Away. rewrite Bytes,<- (released_bytes pop flags u). apply (private_slot _ _ _ _ (get_reg S64 RCX u) Slot Before).
    unfold top_link,t. now rewrite released_bytes. }
  assert (New : SelectRetained.resident w md c l v /\ SelectLocalState.live w md c l v).
  2: { exact (AdapterFinish.restore E w md os a ge m c Test _ _ _ _ _ _ _ _ Now Path Bank Frame Body Local Effect (proj1 New) (proj2 New) Exit). }
  refine (RootMoves.adapter_pointer_roots w md os a ge _ _ _ _ _ _ _ _ _ _ _ t _Live Temp Setup Frame Empty Roots Plan Ctx Body Dest Before Slot
      (released_bytes _ _ _) _ Local _ Effect Origins Program Member ltac:(reflexivity) ltac:(reflexivity) ltac:(reflexivity)).
  - apply released_reg. discriminate.
  - unfold t. now rewrite released_bytes.
Qed.
End File.
Print Assumptions pointer.
