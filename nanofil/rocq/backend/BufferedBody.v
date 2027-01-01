(** A nested variadic call may move arguments before it reaches the
    private entry label. We follow those moves and show that each
    pointer still has its [[lower]] when the prologue starts. *)
From Backend Require BufferedArrivalStack BufferedArrivalSetup.
From Backend Require BufferedBase BufferedSegment BufferedFrame FixedSender BufferedLoan BufferedScan BufferedSaved.
From Backend Require BufferedOrigin.
From Stdlib Require Import List Bool String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import Asm Plan Layout Emit Regs Fuse Amd64Word Amd64Memory Amd64Machine Amd64AllocatedHome
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64Labels
  Amd64AuditInterface Amd64AuditOperand Amd64AuditWorld Amd64AuditCompiler Amd64Survives Amd64StaticUsesLines
  Amd64Compiled Amd64File Amd64EmitSetup Amd64FlightAdd Amd64AuditDecode Located LocatedAllocation LocatedTyped Gimso SelectRep SelectFile
  SelectLayout SelectEdges SelectFragment SelectCopy SelectMoves SelectJump SelectReturn SelectEntry SelectDriver SelectInv SelectWindows.
From Backend Require Import SelectInstall SelectHomes SelectWire Amd64NativeHeap.
From Backend Require Import SelectIdentity.
From Backend Require Import SelectEndLocals SelectTrack SelectRouting.
From Backend Require Import SelectInvoke SelectCallee SelectDirect SelectReservation SelectImportLane.
From Backend Require Import Amd64Checks Text.
From Backend Require Import SelectFamilies.
From Backend Require RootSaved RootCarry RootSegment PacketRoot ImageOrigin ColdOrigin RootRecovery
  OpenIR AdapterExit BufferEntry SelectRuntime SelectCall SelectRetained.
From Backend Require SelectBodyEntry SelectBodyShim.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Section Setup.
Context {how : BufferedOrigin.binding}.
Context {OutsideStep : OpenIR.effect}.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (route : routing a).
Let result := BufferedBase.checked OutsideStep w ge.
Let LocalExit := BufferedBase.local OutsideStep w ge.
Let lo := layout_of md.

Theorem body : BufferedArrivalSetup.handler (how:=how) (OutsideStep:=OutsideStep) w md os a ge route fam_body.
Proof.
  intros Honest Built [i f pl rc act] c baseCall sites l pc u rep Adapter Ok (X & Fn & List & Match) Cut Inv Reach Account NextCut.
  assert (Kind : act = Entry \/ act = PrivateEntry) by (destruct act; try discriminate; auto).
  assert (Check : SelectBodyEntry.body_ok f pl rc = true) by (destruct Kind as [-> | ->]; exact Ok).
  destruct (item_facts _ _ X) as (Index & Plain & P & R & MemberItem).
  cbn [index fn lowered context] in Fn,List,Index,Plain,P,R,MemberItem.
  assert (PublicItem : In (Item i f pl rc Entry) (items md)).
  { apply item_origin. exists i,f,pl,rc. repeat split; try assumption. now left. }
  assert (Start : pc = start os (Item i f pl rc act) /\ exists n, lf_at (lc_frame l) = Enter n None).
  { destruct Kind as [-> | ->]; destruct (lf_at _) as [|name [pred|]|]; try contradiction;
      split; [exact (proj1 Match)|eauto|exact (proj1 Match)|eauto]. }
  destruct Start as [Start [name Entered]].
  pose proof Inv as [Facts Outside Origin Program Path Replay Map Anchor Body Phase Roots StateLocals ReserveSpace].
  destruct Phase as [[_ Phase]|[Suffix _]]; [|subst pc; now elim (fresh_cut md os Built _ X)].
  destruct (SelectBodyEntry.body_spec _ _ _ Check) as (b & bs & im & rs & Blocks & Phis & [Layout TargetSize] & Ret & Image & Shim & Var & Pos & Fits & Words & Free & Saved & OriginTest & Slots & Params & Stable).
  destruct Phase as [inner fr st cs fuel pc v0 Fr Load Seed Incoming Before|l pc u (_ & _ & _ & Block) State _|l pc u r d Resume _ _|inner g first st cs fuel pc v0 Promotion].
  { unfold call_frame in Fr. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks _) as [|h tl]; [discriminate|].
    injection Fr as <-. change (call_function inner = f) in Fn. rewrite Fn,Var in Entered. discriminate. }
  { now elim (Block name None Entered). }
  { subst pc. now elim (fresh_cut md os Built _ X). }
  change (g = f) in Fn. subst g. subst pc.
  destruct Promotion as (Credit & F & _ & Nonempty & Negative & [tail First] & Nested & Typed & Load & Packet & Borrow & [ls [Chain Callers]] & Links & Cont & Room & Align & Inputs & other & actual & Other & _ & Same & Extent & Img & Store & Before).
  rewrite Blocks in First. injection First as <- <-.
  assert (Eq : Item i f pl rc act = other).
  { pose proof (entry_nonempty (Item i f pl rc act) Kind).
    assert (K : action other = Entry \/ action other = PrivateEntry) by (destruct Before as [[E _]|[E _]]; auto).
    pose proof (entry_nonempty other K). destruct (file_apart os md _ _ Built X Other) as [Eq|[A|A]];
      unfold finish in *; assumption || lia. }
  subst other. cbn [action fn lowered context] in Before,Img,Extent.
  rewrite Image in Img. injection Img as <-.
  pose proof (BufferedBase.start _ _ _ _ how _ _ _ Adapter Facts Anchor) as Ready.
  assert (Backed : FixedSender.backed c (call_machine inner)).
  {
    destruct Before as [[_ ->]|[_ [r [_ Before]]]]; [exact Map|].
    intros p H. rewrite <- (proj1 (proj2 (proj1 Before))). now apply Map. }
  destruct (BufferedArrivalStack.stack_inputs w md c baseCall inner rc (fun _ => false) _ ls Ready Chain Borrow Backed Align ltac:(now rewrite F) Pos)
    as (Stack & Top & Thread & Mapping & Place).
  destruct (SelectBodyEntry.nested_pc _ _ _ _ _ _ _ _ _ Cont Nonempty) as [resume Target].
  assert (BodyEntry : act = (if has_private_entry (entry_plan f pl) then PrivateEntry else Entry) \/
    (act = Entry /\ has_private_entry (entry_plan f pl) = true)).
  { destruct (has_private_entry (entry_plan f pl)) eqn:H; destruct Kind as [-> | ->]; auto.
    unfold function_items in MemberItem. cbn zeta in MemberItem. rewrite H in MemberItem.
    destruct MemberItem as [Bad|Rest]; [discriminate|]. apply numbered_in in Rest as (n & eb & _ & Rest).
    apply in_app_iff in Rest as [Lab|More].
    - destruct (targeted _ _); [destruct Lab as [Bad|[]]; discriminate|contradiction].
    - apply in_app_iff in More as [Ops|[Bad|[]]]; [|discriminate].
      apply numbered_in in Ops as (k & op & _ & [Bad|[]]). discriminate. }
  destruct BodyEntry as [BodyEntry|[-> Private]].
  2: { destruct Before as [[_ ->]|[Bad _]]; [|discriminate].
       set (x := Item i f pl rc Entry) in *.
       set (y := Item i f pl rc PrivateEntry).
       assert (Y : In y (items md)).
       { apply item_origin. exists i,f,pl,rc. repeat split; try assumption. right. apply in_or_app. left. rewrite Private. now left. }
       assert (Code : emitted x = shim f pl rc) by (cbn [x emitted action fn lowered context]; now rewrite Private).
       assert (Next : (start os x + List.length (shim f pl rc))%nat = start os y).
       { cbn [x y start index fn lowered context action]. rewrite !length_app. lia. }
       assert (Here : placed_at (output_lines os) (start os x) (shim f pl rc)).
       { destruct List as [tail File]. unfold head in File. change (allocated_head f pl rc) with
           (symbol_lines (entry_plan f pl) (rc_cx rc) ++ shim f pl rc ++ rentry_lines rc (entry_plan f pl)) in File.
         rewrite File, <- !app_assoc,app_assoc. apply placed_in_piece. }
       assert (No : resumes os md x = []) by (unfold resumes; rewrite Code; exact (shim_no_calls _ _ _ _ Shim _ _ _)).
       pose proof Shim as S0. rewrite <- F in S0 at 1.
       set (l := entry_state f st b cs (call_memory inner) fuel) in *.
       pose proof (shim_correct (result:=result) rt inner a ge lo l _ Original rs (start os x) (call_machine inner)
         Stack ltac:(repeat split; reflexivity) S0) as Local.
       pose proof (SelectCall.nested_fragment LocalExit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Chain Borrow Target Local) as Steps.
       destruct (BufferedBase.lookup _ _ _ _ how _ _ _ Anchor) as (apc & Addr & Lookup0).
       pose proof (BufferedSegment.adapter_fragment LocalExit c baseCall a ge lo _ _ _ _ _ apc (BufferedBase.private_root _ _ _ _ Ready) ltac:(now rewrite Addr) Steps) as Public.
       pose proof (entry_nonempty x (or_introl eq_refl)) as NE. rewrite Code in NE.
       replace false with (match shim f pl rc with [] => cuts os md (start os x) | _ => false end) by (destruct (shim f pl rc); [inversion NE|reflexivity]).
       refine (placed_by route BufferEntry.owned result ge lo (cuts os md) rep c
         (fun dst next v => dst = None /\ next = l /\ before_setup rt inner rs v) (start os y) l _ (shim f pl rc) (start os x) l _
         (OpenLocated.lift_run _ _ _ _ _ (rt_refl _ _ _)) Here Next ltac:(rewrite <- Next; exact (straight md os Built _ _ X Code No)) _).
       2: { apply SelectRun.instruction_fragment_lift; [|exact Public].
            eapply Forall_impl; [|exact (local_shim _ _ _ _ Shim)].
            intros [| |op suf args|] H; try exact I. intro state. now apply (ordinary_here route). }
       intros dst last v j _ [-> [-> Setup]] Dst. change (j = start os y) in Dst. subst j.
       rewrite (cut_member os md y _ Y (or_introl eq_refl)). apply RootSegment.local_leaf.
       apply NextCut; [| |exact Reach|exact Account].
         + exists y. split; [exact Y|]. split; [reflexivity|]. split; [exact List|]. split; [reflexivity|now exists b,bs].
         + constructor; try assumption.
           * intros p H. rewrite (proj1 (proj2 (proj1 Setup))). now apply Map.
           * refine (BufferedBase.carry _ _ _ _ how _ _ _ _ Adapter Facts Anchor (rt_step _ _ _ _ (BufferedSaved.spill _ _ _ _ _ _ _))).
             intros p _. rewrite (proj1 (proj1 Setup)),(proj1 (proj2 (proj1 Setup))). now split.
           * left. split; [now exists y|]. apply promoted with (inner:=inner). unfold promoted_entry. cbn zeta.
             split; [exact Credit|]. split; [exact F|]. split; [exact Var|]. split; [assumption|]. split; [assumption|]. split; [eauto|].
             split; [exact Nested|]. split; [exact Typed|]. split; [exact Load|]. split; [exact Packet|].
             split; [exact Borrow|]. split; [now exists ls|]. split; [exact Links|]. split; [exact Cont|].
             split; [exact Room|]. split; [exact Align|]. split; [exact Inputs|].
             exists y,im. split; [exact Y|]. split; [reflexivity|]. split; [reflexivity|].
             split; [exact Extent|]. split; [exact Image|]. split; [exact Store|]. right. split; [reflexivity|now exists rs].
           * pose proof Setup as [(Bytes & M & _ & BP & _) _].
             pose proof (FixedSender.preservation _ _ _ _ Facts) as Preserve.
             eapply RootRecovery.register_roots; try eassumption.
             intros label _. right. unfold l,entry_state. cbn [lc_frame lc_mem].
             intros K ro. exact (SelectBodyShim.preserve _ _ _ _ _ _ _ _ _ _ _ _ Var Setup Stable). }
  assert (Setup : before_setup rt inner rs v0).
  { destruct Before as [[-> ->]|[_ [r [Eq Before]]]].
    - destruct (has_private_entry _) eqn:E; [discriminate|]. unfold shim in Shim. rewrite E in Shim.
      injection Shim as <-. repeat split; reflexivity.
    - rewrite Shim in Eq. now injection Eq as <-. }
  set (world := World (call_machine inner) (call_memory inner) (fun _ => false) (fun _ => CNone)).
  unfold body_image in Image. rewrite Shim in Image.
  assert (Pm : lo_place lo f = allocated_placement f pl rc).
  { change (function_placement (Abi.module_symbols md) f = allocated_placement f pl rc). unfold function_placement. now rewrite P,R. }
  fold lo in Store. rewrite Pm in Store.
  destruct (BufferedArrivalSetup.ordinary w md os a ge _ _ _ _ _ _ _ Adapter Inv Reach Account NextCut) as [Start0 Continue].
  refine (BufferedArrivalSetup.setup_run_by w md os a ge route Built result LocalExit c baseCall inner i f pl rc act b bs st cs fuel v0 (private_body f) rs im world [] ls (SelectRetained.body_sources f)
    (CallBounds (depth rc + 24) (incoming_registers pl)) rep Honest X List BodyEntry Adapter Nonempty Start0 Blocks Phis Layout Credit _ Ret Pos Fits Words Free F Setup Image Saved OriginTest Slots Params
    Store Load _ Negative (or_intror (conj Borrow (ex_intro _ resume Target))) Chain Callers Links Cont Align eq_refl Stack Extent Room Top Thread Mapping Place Continue).
  - intros _ Has. now apply Nested.
  - destruct cs; [contradiction|]. rewrite Var. split; [reflexivity|]. split; [reflexivity|]. split; [exact Packet|].
    unfold entry_state. cbn [lc_frame]. intros K ro. eapply SelectBodyShim.recover; eassumption.
Qed.
End Setup.
