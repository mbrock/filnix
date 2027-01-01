(** The cursor reads the original [[snapshot]] even if the adapter
    changed a named argument. The packet execution supplies the live
    pointers that the cursor instruction must preserve. *)
From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Machine Amd64Flow Amd64ProcedureLoop Amd64File
  Amd64Compiled Amd64AuditCompiler Located LocatedAllocation Gimso SelectTerms SelectRep SelectFile SelectDriver
  SelectInv SelectRouting SelectFragment SelectTyped SelectLiveness SelectCursorForm SelectSnapshot SelectRetained
  LocatedNeed LocatedBindings LocatedTyped.
From Backend Require ConvertedCut ConvertedDelivery MissEntry RemoteReplay BufferBody BufferEntry LinkedIR ProviderRoot
  ProviderLoan PacketTransfer SelectCursorSite SelectLocalState SelectRun PacketRun ConvertedLive LocatedSharedCaps.
Import ListNotations.
Local Open Scope Z_scope.

Lemma pointers w md ge c K ro call ys words rc l :
  program_ok md ge -> MissEntry.entry w md c K ro call ys words rc ->
  RemoteReplay.replay LinkedIR.E_boundary md ge c ys l -> SelectLiveness.body_history md l /\
  forall n, let lf := lc_frame l in let f := lf_fn lf in In (n,P) (function_temps f) -> needed f (lf_at lf) n ->
    exists p, read_temp (lo_place (layout_of md) f) (lf_store lf) n P = Some (WPtr p).
Proof.
  intros (V & Plain & Reads & [G Env]) Entry Replay.
  pose proof (ConvertedLive.parameters _ _ _ _ _ _ _ _ _ Entry) as Params.
  destruct Entry as ((Member & _ & _ & Body & _) & _).
  destruct (RemoteReplay.path _ _ _ _ _ _ Replay) as (fuel & fr & st & _ & Frame & Load & Path).
  destruct (PacketRun.packet_run _ _ V Plain Reads ge _ (ys,call_arguments c) _ _ _ _ G Member Frame Load l Path)
    as (state & Run & Link & _).
  split.
  - exists state. split; [exact Link|]. exact (PacketRun.packet_history _ _ _ _ (ys,call_arguments c) _ _ _ _ V Plain G Member Frame Run).
  - assert (Initial : state_form md (mkConfig fr [] (call_memory c) fuel))
      by exact (conj I (entry_form md _ (ys,call_arguments c) fr V Member Params Frame)).
    assert (Bytes : LocatedMemory.canonical_memory (c_mem (mkConfig fr [] (call_memory c) fuel)))
      by exact (BufferBody.memory_ok _ _ _ Body).
    assert (Valid : LocatedMemory.canonical_memory (c_mem state) /\ state_form md state).
    { clear -Run V G Env Initial Bytes. induction Run; [eapply SelectTyped.import_step; eassumption|auto|].
      destruct (IHRun1 Initial Bytes). now apply IHRun2. }
    destruct Link as [f e store ls why pt cs ds m z D M Stack R Cov Agree].
    destruct Valid as [_ (_ & _ & Bound & E & Start & Present)]. cbn [lc_frame lf_fn lf_store lf_at fr_env fr_fn fr_at c_frame] in *.
    intros n Class Need. pose proof (LocatedSharedCaps.needed_ready md f pt n V M (Plain f M) Need) as Known.
    specialize (Present n (Known _ Start)). specialize (Agree n (conj (Known _ R) Need)).
    destruct (lookup n e) as [x|] eqn:X; [|contradiction]. specialize (Bound n P x Class X).
    destruct x as [|p|]; try contradiction. exists p. rewrite <- (pointer_view md f store n V M Class). exact (eq_sym Agree).
Qed.

Lemma snapshot E w md os rt (a:addresses rt (output_lines os)) (mode:routing a) ge c ys call K ro words rc x l pc u :
  force_pieces (module_code_allocated md) = Some os -> program_ok md ge -> SelectRuntime.honest w rt ->
  MissEntry.entry w md c K ro call ys words rc ->
  SelectDriver.site os md x l pc -> fam_snapshot x = true -> ConvertedCut.first E w md os a ge c ys c l pc u ->
  run_by mode (OutsideStep:=E) BufferEntry.owned (ConvertedDelivery.returned E w ge call) ge (layout_of md)
    (cuts os md) (ConvertedCut.initial E w md os a mode ge c ys call) c false l pc u.
Proof.
  intros Built Program Honest Entry Site Ok (_ & _ & Begin0 & CS & Fn & Control & Actual & Boundary & Account & Bank & Back & Roots & inner & Anchor & Active).
  destruct (pointers _ _ _ _ _ _ _ _ _ _ _ Program Entry Boundary) as [Path Inputs].
  destruct Entry as ((Member & _ & _ & _ & Preserve & _) & _ & _ & _ & _ & NoLoc & _ & _ & _ & _ & _ & (_ & Apart & _) & _).
  assert (Locals : SelectLocalState.live w md c l u) by (intro Ne; elim Ne; now rewrite Fn).
  destruct (snapshot_shape _ Ok) as (ord & eb & pos & idx & off & d & Act & Source & Dest & No).
  refine (SelectCursorSite.cursor_window w md os a x inner l pc u ord eb pos idx _ (Let d P VaArgs [Const off]) _ Built Act eq_refl No Site
    (running w md os a inner l pc u Control (ex_intro (fun s => active_frame w md os a inner s l u) _ Active) Begin0) _).
  intros s st locals cs b lead trail rest j m fuel Eq Lead Trail _ Frame Here Open [Stop Begin] Next.
  destruct (suspended_at _ _ _ _ _ _ _ _ Frame) as (ls & Chain & _). rewrite CS in Chain.
  assert (Same : s = call_machine inner) by (inversion Chain; reflexivity). subst s l.
  pose proof Anchor as (pl & base & resume & Plan & Zero & Fresh & Child & Return & Addr & Tail & Loan & Saved & Prior & Meta & Links & Keep).
  assert (Root : ProviderRoot.root c inner) by exact (conj (proj1 Return) (conj (proj1 (proj2 Return)) Loan)).
  pose proof (ProviderRoot.below _ _ Root) as Low. destruct Root as (_ & (_ & _ & _ & _ & TLS & Lim & Head & _) & _).
  assert (Bound : within c (call_machine inner)) by (split; [lia|exact Lim]).
  refine (ProviderLoan.transfer a mode E (ConvertedDelivery.returned E w ge call) ge (layout_of md) c (cuts os md)
    (ConvertedCut.initial E w md os a mode ge c ys call) (cuts os md) (fun _ H => H) false _ pc u _).
  refine (snapshot_from (allow_locals:=true) w md os a ge (ProviderLoan.restricted a mode) _ c (PacketTransfer.physical c) inner
    x pc u ord eb pos idx off d _ st locals cs b lead trail rest j m fuel Honest Program Inputs Preserve
    (Z.lt_le_incl _ _ Low) TLS Head Bound Bound _ (proj1 Site) Act Source Dest Path Roots Locals Lead Trail Frame Here Open _).
  - change (tls (call_machine c) + 24 <= limit (call_machine c) - stack_slack \/ stack (call_machine c) + 8 <= tls (call_machine c)) in Apart. lia.
  - intros out v last More After Map Local Live Resident. rewrite Stop. apply as_tree,SelectRun.leaf. unfold ProviderLoan.next.
    rewrite Stop. apply as_tree,SelectRun.leaf. left. destruct (Next out m) as [AfterFrame Later].
    split; [reflexivity|]. split; [exact Later|]. split; [exact Begin|]. split; [exact CS|]. split; [exact Fn|].
    split; [exact AfterFrame|]. split; [exact (RemoteReplay.local _ _ _ _ _ _ _ _ Program Member Actual More)|].
    split; [exact (RemoteReplay.local _ _ _ _ _ _ _ _ Program Member Boundary More)|]. split; [exact Account|].
    split; [exact Bank|]. split; [intros p H; rewrite Map; now apply Back|]. split; [exact Resident|].
    exists inner. split; [|exact After]. exists pl,base,resume. do 12 (split; [assumption|]).
    intros p Range. rewrite Local by (right;left;lia). now apply Keep.
Qed.
