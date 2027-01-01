(** A fixed function called below a packet entry receives its
    arguments from another [[frame]]. We rule out a fresh public call
    and recover the argument locations from the suspended caller. *)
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
From Backend Require RootCarry RootSegment PacketRoot ImageOrigin OpenIR SelectRuntime SelectLocalStart SelectRetained.
From Backend Require SelectGenericStack SelectCall BufferEntry.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Section Setup.
Context {how : BufferedOrigin.binding}.
Context {OutsideStep : OpenIR.effect}.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (route : routing a).

Theorem fixed exit (Exit : SelectCall.local_exit exit) x c baseCall l pc u rep :
  SelectRuntime.honest w rt -> force_pieces (module_code_allocated md) = Some os ->
  BufferedOrigin.buffered c = true -> fam_entry x = true -> site os md x l pc ->
  BufferedArrivalSetup.start_state w md os a ge c baseCall l u -> lc_callers l <> [] ->
  phase w md os a baseCall l pc u -> BufferedArrivalSetup.continuation w md os a ge c baseCall l u rep ->
  run_by route (OutsideStep:=OutsideStep) BufferEntry.owned exit ge (layout_of md) (cuts os md) rep c false l pc u.
Proof.
  destruct x as [i f pl rc act]. intros Honest Built Adapter Ok (X & Fn & List & Match) Inv NE Phase NextCut.
  assert (Kind : act = Entry \/ act = PrivateEntry) by (destruct act; try discriminate; auto).
  assert (Check : entry_ok f pl rc = true) by (destruct Kind as [-> | ->]; exact Ok).
  destruct (item_facts _ _ X) as (Index & Plain & P & R & MemberItem).
  cbn [index fn lowered context] in Fn,List,Index,Plain,P,R,MemberItem.
  assert (PublicItem : In (Item i f pl rc Entry) (items md)).
  { apply item_origin. exists i,f,pl,rc. repeat split; try assumption. now left. }
  assert (Start : pc = start os (Item i f pl rc act) /\ exists n, lf_at (lc_frame l) = Enter n None).
  { destruct Kind as [-> | ->]; destruct (lf_at _) as [|name [pred|]|]; try contradiction;
      split; [exact (proj1 Match)|eauto|exact (proj1 Match)|eauto]. }
  destruct Start as [Start [name Entered]].
  pose proof Inv as [Ready Lookup Program Map Roots StateLocals ReserveSpace Objects].
  destruct Phase as [inner fr st cs fuel pc v0 Fr Load Seed Incoming (other & Other & Same & Before)|l pc u (_ & _ & _ & Block) State _|l pc u r d Resume _ _|inner g first st cs fuel pc v0 (_ & _ & Var & _)].
  4: { change (g = f) in Fn. subst g. destruct (entry_spec _ _ _ Check) as (_ & _ & _ & _ & _ & _ & _ & _ & Fixed & _). congruence. }
  2: { now elim (Block name None Entered). }
  2: { subst pc. now elim (fresh_cut md os Built _ X). }
  subst pc.
  assert (Eq : Item i f pl rc act = other).
  { pose proof (entry_nonempty (Item i f pl rc act) Kind).
    assert (K : action other = Entry \/ action other = PrivateEntry) by (destruct (action other); contradiction || auto).
    pose proof (entry_nonempty other K). destruct (file_apart os md _ _ Built X Other) as [Eq|[A|A]];
      unfold finish in *; assumption || lia. }
  subst other. cbn [action fn lowered context] in Before.
  assert (F : call_function inner = f).
  { unfold call_frame in Fr. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks _) as [|b bs]; [discriminate|].
    injection Fr as <-. exact Fn. }
  destruct (entry_spec _ _ _ Check) as (b & bs & im & Blocks & Phis & Locals & Ret & [rs Shim] & Var & Pos & Fits & Words & Free & Image & Saved & OriginTest & PublicSlots & Params).
  assert (LenArgs : List.length (call_arguments inner) = List.length (fn_params f)).
  { rewrite <- F. destruct (proj2 Incoming) as [(_ & Nil & _)|(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Len)]; [now elim NE|exact Len]. }
  assert (First : call_frame f (call_arguments inner) = Some (Semantics.mkFrame f (bindings f (call_arguments inner)) (SelectLocalStart.pending f) None (Enter (b_label b) None))).
  { unfold call_frame. rewrite Blocks,Var,<- LenArgs,Nat.ltb_irrefl,firstn_all. reflexivity. }
  rewrite F,First in Fr. injection Fr as <-.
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
  2: { destruct Before as [-> Outer].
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
       destruct (Outer Private) as [(_ & Nil & _)|[Nested Only]]; [now elim NE|].
            rewrite Only in Next,Here. specialize (Here 0%nat _ eq_refl). rewrite Nat.add_0_r in Here.
            cbn [List.length] in Next. rewrite Nat.add_1_r in Next.
            eapply routed_skip; [exact Here|]. rewrite Next,(cut_member os md y _ Y (or_introl eq_refl)).
            apply RootSegment.local_leaf. apply NextCut; [|apply rt_refl|reflexivity|exact NE|intros; now split|intros; reflexivity|exact Map|now exists y| |exact Roots|exact StateLocals|exact ReserveSpace|reflexivity|reflexivity|reflexivity].
            - exists y. split; [exact Y|]. split; [reflexivity|]. split; [exact List|]. split; [reflexivity|now exists b,bs].
            - apply arriving; try assumption; [now rewrite F,First|].
              exists y. split; [exact Y|]. split; [reflexivity|]. destruct cs; [contradiction|].
              unfold before_setup,same_base. repeat split; reflexivity. }
  destruct cs as [|caller cs]; [now elim NE|].
  assert (Setup : before_setup rt inner Original v0).
  { destruct Kind as [-> | ->].
    - destruct Before as [-> _]. destruct (has_private_entry _) eqn:E; [discriminate|]. unfold shim in Shim. rewrite E in Shim.
      repeat split; reflexivity.
    - exact Before. }
  destruct Seed as (pl0 & rc0 & actual & Lower & Alloc & I & CheckAt & Store).
      rewrite F,P in Lower. injection Lower as <-. rewrite F,R in Alloc. injection Alloc as <-.
      rewrite F in I,CheckAt,Store. unfold direct_check in CheckAt. rewrite !andb_true_iff in CheckAt.
  destruct Incoming as [Credit [(_ & Nil & _)|(Neg & Borrow & Local & [ls [Chain Callers]] & Links & Cont & Room & Align & [Indices Extent] & Args & _)]]; [discriminate|].
  assert (Back : FixedSender.backed c (call_machine inner)).
  {
    intros p H; rewrite <- (proj1 (proj2 (proj1 Setup))); now apply Map. }
  destruct (BufferedArrivalStack.stack_inputs_access w md c baseCall inner rc (fun _ => false) _ ls Ready Chain Borrow Back Align Indices Pos)
    as (Stack & Top & Thread & Mapping & Place).
  rewrite F in Extent,Cont,Args,Credit.
  rewrite F in Load.
  refine (BufferedArrivalSetup.setup_run_by w md os a ge route Built exit Exit c baseCall inner i f pl rc act b bs st _ fuel v0 f Original actual
    (World (call_machine inner) (call_memory inner) (fun _ => false) (fun _ => CNone)) [] ls (direct_args md f)
    (CallBounds (depth rc + 24) (RSI :: RAX :: incoming_registers pl)) rep Honest X List BodyEntry Adapter NE Inv Blocks Phis Locals Credit _ Ret Pos Fits Words Free F Setup I
    ltac:(apply CheckAt) ltac:(apply CheckAt) ltac:(apply CheckAt) ltac:(apply CheckAt) Store Load _ Neg (or_intror (conj Borrow Local)) Chain Callers Links Cont Align eq_refl Stack (Extent _ _ P R) Room Top Thread Mapping Place NextCut).
  { intros Nonempty Has. destruct (proj1 (StateLocals Has) Nonempty) as [Bad|(_ & Nested & Paid)].
    - change (variadic_func f = true) in Bad. congruence.
    - exact Nested. }
  rewrite Var,(SelectRetained.fixed_body_params _ Var). split; [reflexivity|]. split; [reflexivity|].
  split; [exact Args|]. intros K ro. apply (proj1 (SelectGenericStack.setup_roots rt inner v0 w md K _ ro _ Setup)).
Qed.

Theorem entry : BufferedArrivalSetup.handler (how:=how) (OutsideStep:=OutsideStep) w md os a ge route fam_entry.
Proof.
  intros Honest Built x c baseCall sites l pc u rep Adapter Ok Site Cut Inv Reach Account NextCut.
  destruct (BufferedArrivalSetup.ordinary w md os a ge _ _ _ _ _ _ _ Adapter Inv Reach Account NextCut) as [Start Continue].
  refine (fixed _ (BufferedBase.local OutsideStep w ge) x c baseCall l pc u rep Honest Built Adapter Ok Site Start _ _ Continue).
  all: destruct Inv as [_ _ _ _ _ _ _ _ Body Phase _ _ _]; destruct Site as (X & _ & _ & Match);
    destruct x as [i f pl rc act]; destruct act; try discriminate;
    destruct (lf_at _) as [|name [pred|]|] eqn:At; try contradiction.
  all: try (intro Nil; exact (proj2 (proj2 (proj2 (Body Nil))) name None At)).
  all: destruct Phase as [[_ Phase]|[Suffix _]]; [exact Phase|rewrite (proj1 Match) in Suffix; now elim (fresh_cut md os Built _ X)].
Qed.
End Setup.
