(** The IR caller already has its result when the machine caller
    still needs to copy it. We show that the copy reaches the right
    register or stack slot after the caller removes its arguments. *)

From Stdlib Require Import List ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Steps.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64AllocatedHome Amd64Flow Amd64ProcedureLoop Amd64StaticUsesLines Amd64File Amd64AuditCompiler
  Located LocatedAllocation Gimso SelectRep SelectStack SelectCall SelectReturn SelectDriver SelectInv
  SelectFile SelectFragment SelectMoves SelectRelease SelectAdapterStep.
From Backend Require SelectRuntime SelectResult SelectForwardWindow.
Import ListNotations.
Local Open Scope Z_scope.

Definition pending_names d := match d with SelectResult.Pair n => [n] | _ => [] end.

Section Bind.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (c : function_call)
  (parent entry : machine) (rc : rctx) (lf : lframe) (cs : list (lframe * pending))
  (m : Memory.mem) (fuel : Z) (f : func) (st : store) (b : name) (j : jump)
  (outgoing : Z) (resume : nat) (v : machine) (g : havoc).
Let lo := layout_of md.
Let pm := lo_place lo (lf_fn lf).
Let t := released outgoing g v.
Let fresh := mkLConfig (with_store lf (refresh (lf_store lf) t)) cs m fuel.

Theorem thunk_bind d x cap :
  let pd := mkPending (SelectResult.result_binding rc d) None in
  let l := mkLConfig (mkLFrame f st [] None (Exec b [] j)) ((lf,pd)::cs) m fuel in
  SelectRuntime.ready w md c -> saved_continuation md os a entry outgoing lf cs m fuel rc (SelectImportLane.General d) resume ->
  frame_ready (mkLConfig lf cs m fuel) -> SelectForwardWindow.vacant (lf_fn lf) (lf_at lf) ->
  active_frame w md os a c parent fresh t -> fn_ret f = SelectResult.result_type rc d ->
  body_value ge (view (lo_place lo f) st) f j x cap -> get_reg S64 RAX v = 0 ->
  (d <> SelectResult.Plain None -> get_reg S64 RDX v = x) ->
  exists out, let next := mkLConfig (with_store lf out) cs m fuel in
    lstep ge lo l next /\ phase_at w md os a (pending_names d) c next resume v /\
    match d with SelectResult.Pair n => read_temp pm out n P = Some (WPtr (mkPtr x cap)) | _ => True end.
Proof.
  intros pd l Ready (Objects & Suffix & Window & _ & Point & _ & _ & Room & _ & pl & Plan & Ctx & Result)
    Control Empty Current Ret Value Clear Data.
  destruct (here _ _ _ _ _ _ _ _ Current) as (p & q & A & B & Fresh).
  change (Abi.lower_function (Abi.module_symbols md) (lf_fn lf) = Some p) in A. rewrite Plan in A. injection A as <-.
  change (allocated_context (Abi.module_symbols md) (lf_fn lf) pl = Some q) in B. rewrite Ctx in B. injection B as <-.
  pose proof (body_frame _ _ _ _ _ Fresh) as Frame.
  assert (Slots : forall n k e, In (n,k) (pm_temps pm) -> occupies pm n k (HSlot e) -> slot_ok rc parent t e).
  { assert (Eq : pm = allocated_placement (lf_fn lf) pl rc).
    { unfold pm,lo,layout_of. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
    rewrite Eq. intros. eapply (slots _ _ _ _ _ _ _ _ Current pl rc); eassumption. }
  assert (Zero : get_reg S64 RAX t = 0) by (unfold t; now rewrite released_reg by easy).
  assert (Keep : forall out y, active md parent (mkLConfig (with_store lf out) cs m fuel) y -> mapped y = mapped t ->
    local_bytes parent t y -> active_frame w md os a c parent (mkLConfig (with_store lf out) cs m fuel) y).
  { intros. eapply keep_frame_local; [exact Ready|exact Current|eassumption|reflexivity|eassumption|reflexivity|assumption]. }
  unfold body_value in Value. rewrite Ret in Value. unfold l,pd.
  destruct d as [[n|]|n].
  - set (k := if temp_is_w rc n then W else L) in *.
    assert (Input : exists src, j = JRet src /\ value_x ge (view (lo_place lo f) st) k src = Some (WInt (get_reg S64 RDX t))).
    { unfold t. rewrite released_reg,Data by discriminate. cbn [SelectResult.result_type destination_type] in Value.
      unfold k. destruct (temp_is_w rc n),j; try contradiction; eexists; split; [reflexivity|tauto|reflexivity|tauto]. }
    destruct Input as (src & -> & Read). destruct Result as (Member & Only & [(r & Dest & Home & Saved)|(e & Dest & At & Home)]).
    + destruct (bind_register md ge t parent pl rc k f st [] b src lf cs m m fuel n r Plan Ctx Fresh Ret Read eq_refl Zero Dest Home Member Only Saved)
        as (out & Step & _ & r' & Place & Write).
      exists out. split; [exact Step|]. split; [|exact I].
      eapply resuming with (rc:=rc) (d:=SelectImportLane.General (SelectResult.Plain (Some n))); [exact Suffix| |exact Point].
      split; [exact Control|]. exists outgoing. split; [exact Room|]. split; [exact Window|]. left. intro h.
      split; [now rewrite released_reg by easy|]. exists r'. split; [exact Place|]. intro h'. exists parent.
      destruct (Write h') as (p & q & A & B & [Homes State]). apply Keep.
      * exists p,q. split; [exact A|]. split; [exact B|]. unfold t,released in Homes,State |- *.
        destruct (outgoing >? 0); constructor; assumption.
      * unfold t,released. destruct (outgoing >? 0); reflexivity.
      * unfold t,released,local_bytes. destruct (outgoing >? 0); reflexivity.
    + pose proof (Slots n k e Member (or_introl (eq_sym Home))) as Good.
      destruct (SelectResult.bind_spilled md ge t parent pl rc f st b src lf cs m fuel n e _ [] m eq_refl Plan Ctx Fresh Ret Read Home Good Member Only)
        as (out & Step & Cell & Write).
      exists out. split; [exact Step|]. split; [|exact I].
      eapply resuming with (rc:=rc) (d:=SelectImportLane.General (SelectResult.Plain (Some n))); [exact Suffix| |exact Point].
      split; [exact Control|]. exists outgoing. split; [exact Room|]. split; [exact Window|]. right. split; [exact Empty|].
      exists n,pl,parent,e. split; [reflexivity|]. split; [exact Plan|]. split; [exact Ctx|]. split; [exact Dest|]. split; [exact At|].
      split; [eexists; exact (conj Member Home)|].
      split; [change (forall k, out (HSlot e) <> CCap k); rewrite Cell; destruct (temp_is_w _ _); discriminate|].
      split; [exact (bounds_at _ _ _ _ _ _ _ _ Current)|]. intro h. split; [now rewrite released_reg by easy|].
      split; [unfold t,released in Frame |- *; destruct (outgoing >? 0); exact Frame|].
      split; [unfold t,released in Good |- *; destruct (outgoing >? 0); destruct Good; constructor; assumption|].
      intro h'. destruct (Write h') as (p & q & A & B & [Homes State]). pose proof (private_slot _ _ _ _ (get_reg S64 RDX t) Good Frame) as Safe.
      apply Keep.
      * exists p,q. split; [exact A|]. split; [exact B|]. unfold t,released in Homes,State |- *.
        destruct (outgoing >? 0); constructor; assumption.
      * unfold t,released. destruct (outgoing >? 0); reflexivity.
      * unfold t,released in Safe |- *. destruct (outgoing >? 0); exact Safe.
  - destruct j; try contradiction. exists (refresh (lf_store lf) t). split.
    + pose proof (discard_converted ge (Abi.module_symbols md) f st b JRetVoid lf cs m fuel x cap t ltac:(unfold body_value; now rewrite Ret)) as Step.
      unfold SelectAdapterFrame.converted_pending in Step. rewrite Ret in Step. exact Step.
    + split; [|exact I]. eapply resuming with (rc:=rc) (d:=SelectImportLane.General (SelectResult.Plain None)); [exact Suffix| |exact Point]. split; [exact Control|].
      exists outgoing. split; [exact Room|]. split; [exact Window|]. left. intro h.
      split; [apply clear_bit; now rewrite released_reg by easy|]. intro h'. exists parent. apply Keep.
      * exists pl,rc. split; [exact Plan|]. split; [exact Ctx|]. unfold fresh,t,released in Fresh |- *.
        destruct (outgoing >? 0); destruct Fresh; constructor; assumption.
      * unfold t,released. destruct (outgoing >? 0); reflexivity.
      * unfold t,released,local_bytes. destruct (outgoing >? 0); reflexivity.
  - cbn [SelectResult.result_type] in Value. destruct j; try contradiction.
    assert (Payload : get_reg S64 RDX t = x) by (unfold t; now rewrite released_reg,Data by discriminate).
    rewrite <- Payload in Value |- *. destruct Result as (off & Wide & Low & Lower & Member & Only & Place).
    pose proof (Slots n P off Member (or_intror (conj eq_refl (eq_sym Lower)))) as Slot.
    destruct Place as [(r & Dest & Home & Saved)|(e & Dest & At & Home & Distinct)].
    + destruct (SelectResult.bind_pointer md ge t parent pl rc f st b _ lf cs m fuel n r off cap Plan Ctx Fresh Ret Value Home Lower Slot Member Only Saved)
        as (out & Step & Read & Write).
      exists out. split; [exact Step|]. split; [|exact Read].
      refine (resuming_pointer w md os a c (mkLConfig (with_store lf out) cs m fuel) resume v n rc outgoing Suffix Control Room Empty Window (ex_intro _ pl (conj Plan Ctx)) _).
      split; [exact Member|]. left. intro h. split; [now rewrite released_reg by easy|]. exists parent,r,off.
      split; [exact (bounds_at _ _ _ _ _ _ _ _ Current)|]. split; [exact Dest|]. split; [exact Wide|]. split; [exact Low|].
      split; [unfold t,released in Slot |- *; destruct (outgoing >? 0); destruct Slot; constructor; assumption|].
      split; [unfold t,released in Frame |- *; destruct (outgoing >? 0); exact Frame|].
      intro h'. split; [|exact Lower]. destruct (Write h') as (p & q & A & B & [Homes State]). pose proof (private_slot _ _ _ _ (get_reg S64 RCX t) Slot Frame) as Safe.
      apply Keep.
      * exists p,q. split; [exact A|]. split; [exact B|]. unfold t,released in Homes,State |- *.
        destruct (outgoing >? 0); constructor; assumption.
      * unfold t,released. destruct (outgoing >? 0); reflexivity.
      * unfold t,released in Safe |- *. destruct (outgoing >? 0); exact Safe.
    + pose proof (Slots n P e Member (or_introl (eq_sym Home))) as Good.
      destruct (SelectResult.bind_spilled_pointer md ge t parent pl rc f st b _ lf cs m fuel n e off cap Plan Ctx Fresh Ret Value Home Lower Distinct Good Slot Member Only)
        as (out & Step & Read & Write).
      exists out. split; [exact Step|]. split; [|exact Read].
      refine (resuming_pointer w md os a c (mkLConfig (with_store lf out) cs m fuel) resume v n rc outgoing Suffix Control Room Empty Window (ex_intro _ pl (conj Plan Ctx)) _).
      split; [exact Member|]. right. exists parent,e,off. split; [exact Dest|]. split; [exact At|]. split; [exact Low|]. split; [exact Lower|]. split; [exact Home|]. split.
      { change (forall k, out (HSlot e) <> CCap k).
        change (read_temp (lo_place (layout_of md) (lf_fn lf)) out n P = Some (WPtr (mkPtr (get_reg S64 RDX t) cap))) in Read.
        unfold read_temp in Read. rewrite Home in Read. intros k E. now rewrite E in Read. }
      split; [exact (bounds_at _ _ _ _ _ _ _ _ Current)|]. intro h. split; [now rewrite released_reg by easy|].
      split; [unfold t,released in Frame |- *; destruct (outgoing >? 0); exact Frame|].
      split; [unfold t,released in Good |- *; destruct (outgoing >? 0); destruct Good; constructor; assumption|].
      split; [unfold t,released in Slot |- *; destruct (outgoing >? 0); destruct Slot; constructor; assumption|].
      intro h'. destruct (Write h') as (p & q & A & B & [Homes State]). pose proof (pair_local _ _ _ _ _ h' Frame Good Slot) as Safe.
      apply Keep.
      * exists p,q. split; [exact A|]. split; [exact B|]. unfold t,released in Homes,State |- *.
        destruct (outgoing >? 0); constructor; assumption.
      * unfold t,released. destruct (outgoing >? 0); reflexivity.
      * unfold t,released in Safe |- *. destruct (outgoing >? 0); exact Safe.
Qed.
End Bind.
