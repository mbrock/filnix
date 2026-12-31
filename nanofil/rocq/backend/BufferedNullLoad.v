(** A copied address without a [[capability]] fails its first full
    [[check]]. The processor branches to the reporter before it can
    read the payload, even if the address points into a live object. *)
From Stdlib Require Import List String ZArith Bool Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import Asm Plan Layout Regs Fuse EmitInst Emit Amd64Word Amd64Machine
  Amd64Step Amd64LoopGuard Amd64File Amd64Labels Amd64Compiled Amd64AuditCompiler Amd64Checks
  Located LocatedAllocation LocatedTyped SelectRep SelectFile Gimso SelectFragment SelectCompare
  SelectDriver SelectInv SelectMoves SelectLayout SelectCopy SelectWindows SelectLocalWindow
  SelectAccessSetup SelectAccessSource SelectLoadForm SelectLoad SelectRetained SelectSpill
  SelectOffset SelectFlightInputs SelectALU SelectDivide SelectGuard SelectReport Amd64Guarded
  Amd64IR SelectRouting.
From Backend Require Import SelectNullLoad RootReport.
From Backend Require LocatedCuts SelectStack ProviderLoan PacketTransfer BufferedOrigin BufferEntry
  RootNullLoad BufferedBase BufferedSegment BufferedFrame BufferedReadWindow BufferedLet.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** The reporter ends the run before the load needs a readable payload. *)
Theorem null_load {how : BufferedOrigin.binding} {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge (route : routing a) :
  unique_labels (output_lines os) = true -> force_pieces (module_code_allocated md) = Some os ->
  forall x outer inner l pc u, BufferedOrigin.buffered outer = true -> fam_null_load x = true -> site os md x l pc ->
  BufferedBase.current w md os a how ge (BufferedBase.support w md os a route) [] outer inner l pc u ->
  run_by route (OutsideStep:=OutsideStep) BufferEntry.owned (BufferedBase.result OutsideStep w ge) ge (layout_of md) (cuts os md)
    (BufferedBase.either w md os a how OutsideStep ge route outer) outer false l pc u.
Proof.
  intros Labels Built x outer inner l pc u Adapter Ok Site Inv.
  apply BufferedSegment.provider.
  set (rep := BufferedBase.either w md os a how OutsideStep ge route outer).
  refine (ProviderLoan.transfer a route OutsideStep (BufferedBase.checked OutsideStep w ge) ge (layout_of md) outer
    (cuts os md) rep (cuts os md) (fun _ H => H) false l pc u _).
  set (mode := ProviderLoan.restricted a route). set (c := PacketTransfer.physical outer).
  destruct (access_site false null_item os md x Ok) as (ord & eb & k & e & Act & Test & Empty & Original).
  destruct (BufferedReadWindow.instruction_window _ _ _ _ _ _ _ _ _ _ _ _ _ _ Built Act Empty Site Inv)
    as (s & st & locals & cs & b & pre & g & post & extra & rest & m & fuel & -> & -> & _ & Active & B & Aligned & Prefix & Pick & One & Extra & Body & Here & Inside & _).
  destruct (original_interval false _ _ _ _ _ _ _ _ Aligned Prefix Pick (Original _ B)) as [Chunk All].
  destruct (null_shape _ _ _ Test Chunk All) as (n & r & al & q & v & src & literal & lead & ins & Link & Kind & Size & Loc & Code & Lead & Lines & Shape).
  destruct (Lines (eb_label eb)) as [tail Lines']. unfold emitted in Here,Inside. rewrite Act,Lines' in Here,Inside.
  rewrite Code, <- app_assoc in Active,Inv |- *.
  pose proof (proj1 Site) as X. destruct (item_facts _ _ X) as (At & _ & Plan & Ctx & _). apply nth_error_In in At.
  pose proof Inv as [Facts _ _ Program Path _ _ Anchor _ _ Roots _ _].
  pose proof (BufferedBase.start _ _ _ _ how _ _ _ Adapter Facts Anchor) as Setup.
  pose proof (BufferedBase.public _ _ _ _ Setup) as Ready.
  pose proof (conj (BufferedBase.physical _ _ _ Ready) (proj1 (BufferedBase.limits _ _ _ Ready))) as Loan.
  destruct Roots as (K & ro & arrays & Ret & _). apply kind_member in Kind.
  destruct (SelectInv.suspended_at _ _ _ _ _ _ _ _ Active) as (ls & Chain & _).
  destruct (SelectStack.chain_bounds _ _ _ _ _ _ Chain) as (_ & _ & TLS).
  destruct (BufferedFrame.frame _ _ _ _ _ _ _ _ _ Anchor (bounds_at _ _ _ _ _ _ _ _ Active))
    as [Bounds _]. pose proof (BufferedFrame.shape _ _ _ _ _ _ _ _ Anchor) as (_ & _ & Thread & _). rewrite Thread in TLS.
  set (lo := layout_of md). set (pm := lo_place lo (fn x)).
  assert (Pm : pm = allocated_placement (fn x) (lowered x) (context x)).
  { unfold pm,lo,layout_of. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
  assert (Image : body pm (context x) s st u).
  { destruct (here _ _ _ _ _ _ _ _ Active) as (pl & rc & Plan' & Ctx' & Image). cbn [at_inst lc_frame lf_fn lf_store] in Plan',Ctx',Image.
    rewrite Plan in Plan'. injection Plan' as <-. rewrite Ctx in Ctx'. now injection Ctx' as <-. }
  set (cur := cursor (fn x) st locals cs (b_label b) (ins ++ extra ++ rest) (b_jump b) m fuel).
  pose proof (skip_locations ge lo (fn x) st locals cs (b_label b) lead (ins ++ extra ++ rest) (b_jump b) m fuel Lead) as Strip.
  assert (Stop : allowed (context x) c m u S64 src /\ exists last, lreachable ge lo cur last /\
    lc_mem last = m /\ lfinal ge lo last (Trap NullCapability)).
  { destruct Shape as [(z & more & V & Is)|(p & arg & lw & gap & more & V & Member & Ghost & Arg & Cap & Gap & Is)]; subst v ins.
    - injection Loc as <-. split; [exact I|]. exists cur. split; [apply rt_refl|]. split; [reflexivity|].
      exists st. split; [apply loses_same|reflexivity].
    - set (i := Flight p Copy [arg] lw).
      assert (Operands : operand_reads pm st i).
      { destruct Path as (ticks & init & first & Neg & Start & Run). apply (BufferedLet.typed w md ge outer cur how Program Facts).
        exists ticks,init,first. split; [exact Neg|]. split; [exact Start|]. eapply SelectLiveness.append_core; eassumption. }
      rewrite Pm in Operands,Image.
      destruct (flight_value x c s u st i Bounds Image (fun y ty off => slots _ _ _ _ _ _ _ _ Active _ _ y ty off Plan Ctx)
        Operands ge m arg src Arg Loc) as [Access Eval].
      { intros y E. destruct arg; cbn [flight_arg_val] in E; subst; now left. }
      rewrite <- Pm in Eval. split; [exact Access|]. apply temp_member in Member.
      pose proof (valid_function_temps _ _ (proj1 Program) At) as Unique.
      assert (Inventory : pm_temps pm = function_temps (fn x)) by now rewrite Pm.
      unfold kept in Ghost.
      destruct (copied_null ge lo (fn x) st locals cs (b_label b) ((gap ++ Let q A (Check 0 n r al) [Tmp p] :: more) ++ extra ++ rest)
        (b_jump b) m fuel p arg lw _ Eval (Cap _ _) ltac:(fold pm; now rewrite Inventory)
        ltac:(fold pm; rewrite Inventory; intros j J; exact (LocatedCuts.unique_class _ _ _ _ Unique J Member))
        ltac:(fold pm; rewrite Pm; cbn [allocated_placement pm_home]; unfold temp_home; now rewrite Ghost)
        ltac:(fold pm; rewrite Pm; cbn [allocated_placement pm_lower]; unfold lower_home; now rewrite Ghost)) as (last & Step & Read).
      eexists. split.
      + eapply rt_trans; [apply rt_step; exact Step|rewrite <- app_assoc; now apply skip_locations].
      + split; [reflexivity|]. exists last. split; [apply loses_same|].
        unfold final. cbn [app Semantics.step config_of with_store c_frame c_mem lc_frame lc_mem frame_of lf_at lf_doomed fr_at fr_doomed inst_step fr_env lf_store lf_fn value_x map2_option op_arg_classes].
        now rewrite Read. }
  destruct Stop as (Access & last & Run & Mem & Final).
  refine (RootNullLoad.null_segment_by (result:=fun _ => BufferedBase.checked OutsideStep w ge outer) (fun _ _ _ _ h => h)
    os md x a mode ge lo _ w c s _ last u K ro arrays n r al
    (start os x) _ tail pm st Built Labels X Link Kind Loan Bounds TLS Image (SelectInv.area _ _ _ _ _ _ _ _ Active _ _ Plan Ctx)
    (ProviderLoan.retained _ _ _ _ _ _ _ _ Ret) Size _ _ (rt_trans _ _ _ _ _ Strip Run) Mem Final Here Inside).
  - intros z Member t. apply in_app_iff in Member as [Load|Clear].
    + refine (word_load_stays a mode (context x) v "a" z _ t).
      destruct v as [y| |]; try exact Load. unfold rload_into in Load. cbn [rload class_half].
      destruct (nm_find y _) as [reg|]; [destruct (_ && _)%bool; [contradiction|]|]; exact Load.
    + destruct literal; destruct Clear as [<-|[]]; apply ordinary_here; discriminate.
  - eapply null_setup; eassumption.
Qed.
