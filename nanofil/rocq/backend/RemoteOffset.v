(** Adding a constant to a converted pointer changes its address but
    preserves its [[lower]]. The machine copies the lower only when
    the allocator gave the result a different root slot. *)
From Stdlib Require Import List String Bool ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics Dominance ExternalMachine.
From Backend Require Import Asm Plan Layout Emit EmitInst Regs Fuse Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AllocatedHome Amd64StaticUsesLines
  Amd64File Amd64Compiled Amd64AuditCompiler Amd64Survives Located LocatedAllocation LocatedTyped LocatedNeed
  Gimso SelectRep SelectFile SelectFragment SelectMoves SelectDriver SelectRouting SelectInv SelectLet SelectCompare
  SelectALU SelectSpill SelectLayout SelectWindows SelectTerms SelectJump SelectCopy SelectIdentity SelectFamilies Amd64FlightAdd.
From Backend Require SelectFlight BufferEntry PacketTransfer ProviderRoot ProviderLoan ConvertedCut ConvertedLive
  ConvertedDelivery SelectRuntime SelectRun MissEntry.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Section Offset.
Context (effect : OpenIR.effect) (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (route : routing a) (c : function_call)
  (ys : list Values.word) (call : call_site) (K : SelectFootprint.tracked).
Hypothesis Built : force_pieces (module_code_allocated md) = Some os.
Hypothesis Origins : SelectRuntime.origin_links w rt.
Hypothesis Program : program_ok md ge.
Let lo := layout_of md.
Let out := ConvertedDelivery.returned effect w ge call.
Let rep := ConvertedCut.initial effect w md os a route ge c ys call.

(** The next machine instruction can follow several source locations.
    The packet replay follows those silent steps before we restore the
    private [[frame]] at the next cut. *)
Lemma fallthrough ro words rc x l pc u n eb k op i :
  MissEntry.entry w md c K ro call ys words rc -> action x = Instruction n eb k op -> plain_lines x = true ->
  (forall xs, source_shape op xs -> xs = [i]) -> site os md x l pc -> ConvertedCut.first effect w md os a ge c ys c l pc u ->
  (forall root s0 st locals cs b rest j m fuel, let curr := at_inst (fn x) st locals cs b (i::rest) j m fuel in
    active_frame w md os a root s0 curr u -> located_operands lo curr ->
    private_impl (fun _ => out c) md (PacketTransfer.physical c) s0 a ge lo (reinst_lines (context x) b op) curr u
      (fun dst next => dst = None /\ exists last, next = at_inst (fn x) last locals cs b rest j m fuel)) ->
  run_by route (OutsideStep:=effect) BufferEntry.owned out ge lo (cuts os md) rep c false l pc u.
Proof.
  intros Entry Act Plain Shape (X & Fn & List & Match) First Local.
  pose proof First as (_ & _ & _ & _ & _ & (Doom & Locals & NegFuel & _) & _ & Replay & _ & _ & _ & _ & _ & root & Anchor & Frame).
  pose proof Anchor as (pl & base & resume & _ & _ & _ & _ & Return & _ & _ & Loan & _).
  assert (Root : ProviderRoot.root c root) by exact (conj (proj1 Return) (conj (proj1 (proj2 Return)) Loan)).
  pose proof (ProviderRoot.below _ _ Root) as Below. destruct Root as (_ & (_ & _ & _ & _ & _ & Lim & _) & _).
  assert (Bound : within (PacketTransfer.physical c) (call_machine root)) by (split; [exact (Z.lt_le_incl _ _ Below)|exact Lim]).
  pose proof (proj1 (ConvertedLive.typed _ _ _ _ _ _ _ _ _ _ _ Program Entry Replay)) as Reads.
  destruct (plain_facts md os a x Plain) as (Nonempty & No & Stay).
  unfold matches in Match. rewrite Act in Match.
  destruct l as [[f st locals doom pt] cs m fuel].
  cbn [lc_frame lc_callers lf_doomed lf_locals lf_fn lf_at] in Fn,Match,Doom,Locals.
  subst f doom. destruct pt as [|name [pred|]|]; try contradiction.
  destruct Match as [[-> At]|[Bad _]]; [|rewrite No in Bad; contradiction].
  pose proof (instruction_position os _ _ _ _ _ _ Act At) as Pos.
  pose proof (position_lines _ _ _ _ _ List _ _ _ Pos) as Here.
  pose proof At as (b & pre & g & post & B & E & Aligned & Prefix & Pick & Point & Form).
  pose proof (Shape _ Form) as Src. rewrite Src in Point. injection Point as -> -> ->.
  assert (Al : aligned (lowered x) b eb ((pre ++ [g]) ++ post)) by (rewrite <- app_assoc; exact Aligned).
  destruct (suffix_site os md x X List n b eb (pre ++ [g]) post B E Al) as ([Cut Begin] & locs & rest & Parts & Empty & Next).
  rewrite <- app_assoc in Parts. cbn [app] in Parts. rewrite Parts in *.
  rewrite flat_map_app,Prefix in Cut,Begin,Next. cbn [flat_map] in Cut,Begin,Next.
  rewrite Pick,!app_nil_r,flat_map_app,length_app,Nat.add_assoc in Cut,Begin,Next.
  cbn [flat_map] in Cut,Begin,Next. rewrite app_nil_r in Cut,Begin,Next.
  set (curr := at_inst (fn x) st locals cs (b_label b) (i :: locs ++ rest) (b_jump b) m fuel).
  set (successor := fun (dst : option target) last => dst = None /\ exists s,
    last = at_inst (fn x) s locals cs (b_label b) rest (b_jump b) m fuel).
  assert (Code : emitted x = reinst_lines (context x) (b_label b) op) by (unfold emitted; now rewrite Act,(proj1 Aligned)).
  assert (Impl : private_impl (fun _ => out c) md (PacketTransfer.physical c) (call_machine root) a ge lo (emitted x) curr u successor).
  { intros Bounds Active end_at.
    pose proof (Local root _ st locals cs (b_label b) (locs ++ rest) (b_jump b) m fuel Frame Reads Bounds Active) as Run.
    rewrite <- Code in Run. unfold plain_lines in Plain.
    destruct (emitted x) as [|line tail]; [contradiction|]. intros j Placed.
    eapply settle; [exact Plain|discriminate| |exact (Run j Placed)].
    intros dst last v _ [[[-> [s ->]] Rep] Effect]. exists (at_inst (fn x) s locals cs (b_label b) rest (b_jump b) m fuel).
    split; [now apply skip_locations|]. split; [split; [split; [reflexivity|now exists s]|exact Rep]|].
    destruct Effect as [Same (ds & Steps & (Names & Later & Words) & Flow)]. split; [exact Same|].
    exists ds. split; [eapply rt_trans; [exact Steps|now apply local_locations]|].
    split; [|exact Flow]. split; [exact Names|]. split; [|exact Words].
    etransitivity; [|exact Later]. symmetry. exact (skip_declarations _ rest Empty). }
  pose proof (straight md os Built _ _ X eq_refl No) as Interior.
  specialize (Impl Bound (here _ _ _ _ _ _ _ _ Frame)). specialize (Stay route).
  refine (ProviderLoan.transfer a route effect out ge lo c (cuts os md) rep (cuts os md) (fun _ H => H) false curr (start os x) u _).
  remember (emitted x) as lines. destruct lines as [|line lines]; [contradiction|].
  refine (segment_local (ProviderLoan.restricted a route) (PacketTransfer.physical c) ge lo (cuts os md) _ _ _ curr _ _ _ _ _ Stay
    (rt_refl _ _ _) Here eq_refl Interior (Impl _ Here)).
  intros dst next v j Reach [[[-> [s ->]] After] Step] Dst. unfold destination in Dst. subst j.
  rewrite Heqlines. unfold start,emitted. rewrite Act. split; [exact Cut|].
  unfold ProviderLoan.next. rewrite Cut. apply as_tree,SelectRun.leaf. left.
  refine (ConvertedLive.advance effect w md os a ge c ys _ _ _ _ _ _ _ _ _ _ _ Program Origins Entry First _ Begin _ _).
  - now apply Next.
  - split; [reflexivity|]. split; [exact Locals|]. split; [exact NegFuel|discriminate].
  - now exists root.
Qed.

(** Adding an immediate changes the pointer address. The destination
    receives the same [[lower]] even when it uses another slot. *)
Theorem flight ro words rc x l pc u :
  MissEntry.entry w md c K ro call ys words rc -> fam_flight x = true -> site os md x l pc ->
  ConvertedCut.first effect w md os a ge c ys c l pc u ->
  run_by route (OutsideStep:=effect) BufferEntry.owned out ge lo (cuts os md) rep c false l pc u.
Proof.
  intros Entry Ok Site First. pose proof (proj1 Site) as X. pose proof (proj1 Program) as Valid.
  destruct (flight_spec x Ok) as (n & eb & k & idx & p & d & delta & Act & Check).
  unfold flight_ok in Check. destruct (integer_immediate _ _) as [iv|] eqn:Imm; [|discriminate].
  rewrite !andb_true_iff,negb_true_iff in Check.
  destruct Check as [[[[[[NZ Input] Dest] Write] From] To] Plain].
  refine (fallthrough ro words rc x l pc u _ _ _ _ (flight_add p d delta) Entry Act Plain (fun _ H => H) Site First _).
  intros root s0 st locals cs b rest j m fuel curr CurrentFrame Reads.
  destruct (item_facts _ _ X) as (_ & _ & Plan & Ctx & _).
  assert (Pm : lo_place lo (fn x) = placement_of x).
  { change (function_placement (Abi.module_symbols md) (fn x) = placement_of x). unfold function_placement. now rewrite Plan,Ctx. }
  unfold register_input in Input. destruct (pm_home _ _) as [src| |] eqn:Home; try discriminate.
  destruct (temp_at md Valid _ _ _ X Input) as [PI PK]. destruct (temp_at md Valid _ _ _ X Dest) as [DI DK].
  destruct (dest_reg md true false x d s0 u Write) as (dst & Dst & Out).
  destruct (lower_at _ _ From) as (from & SlotP & LowP). destruct (lower_at _ _ To) as (dest & SlotD & LowD).
  specialize (Reads p P (or_introl eq_refl)). cbn [curr at_inst lc_frame lf_fn lf_store] in Reads. rewrite Pm in Reads.
  destruct (Reads PI) as (v & _ & Read & _).
  assert (Ptr : exists addr cap, v = WPtr (mkPtr addr cap)).
  { unfold read_temp in Read. destruct (st (pm_home _ _)) as [[addr| |]| |]; try discriminate.
    destruct (st (pm_lower _ _)) as [| |cap]; try discriminate. injection Read as <-. now exists addr,cap. }
  destruct Ptr as (addr & cap & ->).
  refine (SelectFlight.immediate_flight md (PacketTransfer.physical c) s0 a ge (lowered x) (context x) idx (fn x) st locals cs b rest j m fuel
    p d delta iv src dst from dest addr cap u Plan Ctx _ _ _ _ (reg_at _ _ _ Home) _ Dst _ SlotP _ SlotD _ _ _ Imm NZ).
  all: unfold lo,layout_of in Pm; try rewrite Pm; try assumption.
  intros _. split.
  - exact (free_slot w md os a _ _ _ _ _ _ _ _ X CurrentFrame eq_refl PI (or_intror (conj eq_refl (eq_sym LowP)))).
  - exact (free_slot w md os a _ _ _ _ _ _ _ _ X CurrentFrame eq_refl DI (or_intror (conj eq_refl (eq_sym LowD)))).
Qed.
End Offset.
