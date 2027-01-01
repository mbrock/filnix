(** A caller that entered through a buffer keeps a private frame under
    its public entry. A named fast call must preserve the bytes between
    those frames while it borrows its own outgoing argument slots. *)
From Stdlib Require Import String Bool List ZArith Lia Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Semantics ExternalMachine.
From Backend Require Import SelectTerms Layout Regs Amd64Word Amd64Machine Amd64Step Amd64ProcedureLoop
  Amd64File Amd64AuditCompiler Amd64AllocatedHome Amd64StaticUsesLines Located Gimso SelectRep SelectStack
  SelectDriver SelectRuntime SelectInv SelectRetained OpenLocated OpenReplay SelectImport
  SelectImportResult SelectImportRoots SelectImportEntry SelectStubRoots SelectImportLane SelectRouting SelectCrossEdge
  SelectTrack FileCuts.
From Backend Require Import Amd64Flow SelectCall SelectContext SelectFramedSafety SelectProjection OpenIR.
From Backend Require SelectSuspended SelectFreeLocated SelectMixed Hit SelectReservation SelectMixedWire
  SelectIndirectWords SelectRelease SelectRun ImagePolicy OutsideFast OutsideEntry OutsidePaid OutsideService
  ServiceBoundary BufferedOrigin PacketAdmit PacketProtect PacketPending FixedSender BufferedBase BufferedPush
  BufferEntry Ledger BufferedFrame BufferedSplitRestore.
Import ListNotations.
Local Open Scope Z_scope.

Section Run.
Context {extra : list Values.ptr} (svc : OpaqueService.service) (L : LinkedIR.links).
Context {count:nat} (files : Fin.t count -> file) (locate : Z -> option (Fin.t count * nat))
  (i : Fin.t count) (w : world) (shared : Z -> option string) (relocate : Fin.t count -> string -> option Z).
Let A := files i.
Let ge := env A.
Let md := program A.
Let lo := layout_of md.
(** A named response works with either caller. The portable caller
    keeps its linked history. The service caller also permits opaque
    events at other instructions. *)
Definition effect_by cold (events:bool) := if events then OutsideService.execution (extra:=extra) svc L cold else LinkedIR.E_link_roots extra L.
Definition effect := effect_by false.
Section Choice.
Variable cold events : bool.
Let E := effect_by cold events.

Theorem run_with {how:BufferedOrigin.binding} os (a : addresses (rt A) (output_lines os)) (route:routing a)
    c priv l call base sig pc v x key g parent u pl rc dest xs zs :
  let outer := call_machine c in let lf := lc_frame l in let f := lf_fn lf in
  let pm := lo_place lo f in let args := site_args call in let n := site_name call in
  let code := output_lines os in let k := address_of a (S pc) in let entry := push_address v k in
  let resume := resume_frame_at call lf (lf_store lf) in
  let R := fun lw cap => forall K ro, active_demands w md c l u K ro -> home_lower w K (lc_mem l) ro u lw cap in
  A = File md code (rt A) a ge (table A) ->
  (forall z t, SelectRun.leaves (policy_of route) z t = ImagePolicy.leaves files locate relocate i z t) ->
  balance w true c lf (lc_callers l) (lc_mem l) -> Ledger.account w (call_memory c) (lc_mem l) -> open_reached E md ge c l ->
  (forall d, saved_row (waiting_calls l call) d -> InitialCaps.sources_ok ge (map Values.WPtr extra ++ xs)%list (lc_mem l)) ->
  (local_objects f <> [] -> 2^47 <= fst (local_space w) /\ stable w) ->
  FixedSender.ready w md c how -> BufferedBase.anchor w md os a how c priv u ->
  program_ok md ge -> BufferedBase.setup w md c priv -> honest w (rt A) -> open_reached LinkedIR.E_boundary md ge c l -> open_replay LinkedIR.E_boundary md ge c l ->
  returns_outside a c /\ BufferedBase.support w md os a route c -> (exists start, label_pc code (call_label c) = Some start) ->
  active_frame w md os a priv parent l u -> FixedSender.backed c u -> resident w md c l u -> frame_ready l ->
  SelectLocalState.live w md c l u -> In (IFunc f) md -> SelectSuspended.call_suffix resume ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> SelectRep.depth rc mod 16 = 0 -> dynamic_home pm rc dest -> site_result call = binding_of rc dest ->
  indirect_site ge (config_of lo l) call -> L ge n = None -> function_lower w n = Some base ->
  OutsideFast.bind files locate i w call = Some (g,sig,(x,key)) ->
  OutsideEntry.restrict files locate shared i x = Some key -> Hit.good call g ->
  OutsideService.service_by (extra:=extra) files locate i w shared cold how c l call xs g sig x key pc v ->
  SelectMixed.mixed rc parent u (view pm (lf_store lf)) R args xs zs ->
  get_reg S64 RSI v = base -> represents_memory w v (lc_mem l) ->
  mapped v = mapped u -> stack v + SelectReservation.reservation (Abi.fast_args args) = stack u -> tls v = tls parent ->
  (forall x, x < stack v \/ stack u <= x -> bytes v x = bytes u x) -> get_reg S64 RBP v = get_reg S64 RBP u ->
  (forall r, In r callee_saved_hregs -> get_reg S64 (home_register r) v = get_reg S64 (home_register r) u) ->
  (S pc < length code)%nat -> nth_error code pc = Some fast_line ->
  SelectMixedWire.packet (Abi.fast_args args) zs entry (stack entry + 8) ->
  resume_suffix md os (S pc) ->
  (forall st m, let next := resume_at l call m st in channel_window md os (lc_frame next) (lc_callers next) rc (channels_of dest) (SelectReservation.reservation (Abi.fast_args args)) (S pc) /\
    exists y, SelectDriver.site os md y next (S pc)) ->
  run_by route (OutsideStep:=E) BufferEntry.owned (BufferedBase.checked E w ge) ge lo (cuts os md)
    (BufferedBase.either w md os a how E ge route c) c false l pc v.
Proof.
  intros outer lf f pm args n code k entry resume R Listing Policy Reserve Trace Actual Sources Laws Facts Anchor Program Ready Honest Reach Replay Outside Origin
    State Back (K & ro & arrays & Heap & Homes & [Active _] & Older & Slots & Lock) Control LocalState Member Suffix Plan Ctx
    Framed Depth Home Res Site Link Pin Bind Shared Good Service Given Base Hist Map SP Thread Bytes BP Regs Bound Line Send Return Window.
  destruct Good as [Matched Name Ordinary Scalar Max Supported Allowed Match Params].
  set (b := Binding key g ge).
  destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & Count).
  destruct (SelectIndirectWords.fast_values _ _ _ _ _ _ _ _ _ _ Given Supported Allowed Match Params) as (ys & Conv & Sent).
  set (inner := mkFunctionCall key (callee b) ys (lc_mem l) entry).
  assert (Amount : SelectRelease.packet_bytes inner = SelectReservation.reservation (Abi.fast_args args))
    by exact (proj1 (SelectIndirectWords.matching_layout _ _ Params)).
  destruct (SelectMixedWire.wire_layout (Abi.fast_args args)) as (_ & _ & Even & Nonneg & _).
  assert (Room : 0 <= SelectRelease.packet_bytes inner <= stack_slack - 16) by (rewrite Amount; exact (conj Nonneg Max)).
  destruct (PacketProtect.protect w md os a ge c priv l call b pl rc parent u ls K ro arrays v k key ys true Program Ready (BufferedBase.prior _ _ _ _ Ready) Honest Reach
    (SelectFreeLocated.invocation _ _ _ _ Site) State LocalState Homes Member Suffix Plan Ctx Framed Depth Chain Count Heap Active Older Back Slots Lock
    Room ltac:(fold entry inner; now rewrite Amount) Map
    ltac:(fold entry inner; now rewrite Amount) Thread Bytes BP Regs)
    as (Saved & Child & Pos & Align & Low & Back' & Prior & Clear & Links & Context & [thread Reg]
      & Typed & Apart & Meta & Away & Frames & Preserved & Strict & Past & Rows & Pages & Live).
  fold entry in Saved,Child,Pos,Align,Low,Back',Prior,Clear,Context,Reg,Typed,Meta,Away,Live.
  fold inner in Pos.
  pose proof (SelectMixed.mixed_values _ _ _ _ _ _ _ _ ge Given) as Args.
  set (J := SelectCrossMap.live w K entry (lc_mem l)) in Live.
  assert (Packet : SelectMixed.mixed rc parent u (view pm (lf_store lf)) (home_lower w J (lc_mem l) ro u) args xs zs).
  { clear -Given Live. induction Given; [constructor|now apply SelectMixed.scalar|]. apply SelectMixed.pointer; auto. }
  assert (Adapted : SelectGenericRead.adapted (home_lower w J (lc_mem l) ro u) (fn_params g) ys zs).
  { clear -Sent Live. induction Sent; constructor; auto. }
  assert (Nonnegative : 0 <= stack entry) by (apply (proj1 (get_reg_range S64 RSP entry))).
  pose proof (proj1 (BufferedBase.private_root _ _ _ _ Ready)) as Less. fold outer in Less.
  pose proof (proj1 (chain_bounds _ _ _ _ _ _ Chain)) as High. fold outer in High,Low.
  destruct (here _ _ _ _ _ _ _ _ State) as (p & z & P0 & A0 & Body).
  change (Abi.lower_function (Abi.module_symbols md) f = Some p) in P0. rewrite Plan in P0. injection P0 as <-.
  change (allocated_context (Abi.module_symbols md) f pl = Some z) in A0. rewrite Ctx in A0. injection A0 as <-.
  destruct (BufferedPush.call_space _ _ _ _ _ _ _ _ _ Ready Back Chain (body_frame _ _ _ _ _ Body)
    (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) Framed (entry_aligned _ _ _ _ _ _ _ _ State) Depth) as (Range & Floor & _).
  assert (Fit : stack entry + 8 + SelectRelease.packet_bytes inner <= stack outer) by lia.
  destruct (PacketAdmit.admit_indirect w md ge a c priv l call b pc (frame_link rc parent::ls) K ro arrays v key ys thread _
    rc parent u _ zs true Program Facts Ready Reach Replay Bound Line (ex_intro _ xs Packet)
    (conj Params (conj Adapted (conj Send Fit))) Child Low Align Back' Prior Clear Context Reg Typed Apart Meta Strict Past Rows Pages)
    as [(Cont & _ & Valid & Source & _ & Wire & Enter) Registered].
  assert (Lower : function_lower w (site_name call) = Some (get_reg S64 RSI v)) by now rewrite Base.
  set (links := frame_link rc parent :: ls).
  set (F := SelectContext.Context outer (BufferedOrigin.lent c) k links (SelectProjection.local_projection md (waiting_calls l call) links (lc_mem l) outer entry) K ro arrays (args_of (callee b))).
  set (D := snapshot md (waiting_calls l call) links c inner (registered_frame w) (lent inner) K).
  refine (OutsideService.invoke_by svc L files locate i w shared relocate cold E how c l call xs g sig x key pc v ys F thread D
    BufferEntry.owned (BufferedBase.checked E w ge) (cuts os md) _
    Honest Bind Shared Service Lower Hist Site Link Args Conv ltac:(lia) _ os a route Listing Policy
    Cont Bound Valid Source Line Wire Enter Registered _).
  - pose proof Saved as (_ & _ & [Above _] & _). left. fold outer. intuition lia.
  - intros t o m Delivery Safe Library.
    destruct (OutsidePaid.paid (extra:=extra) w c L ge l call xs (observed (site_result call) o) m Link
      (conj (proj1 Replay) (proj1 (proj2 Replay))) (fun _ => Sources)
      ltac:(now rewrite Ordinary))
      as (Paid & Keep & OldKeep & Bank & _ & Stacks & SpaceAfter).
    destruct (BufferedSplitRestore.restore_scoped w md os a c priv l call b ys o m parent u pl rc ls K ro arrays k entry key t true
      Ready Links Plan Ctx Framed State Back Saved Pos Child Prior Away Frames (SelectFreeLocated.invocation _ _ _ _ Site) LocalState
      (fun _ => Keep) (fun H _ => SpaceAfter (proj1 (Laws H)) (proj2 (Laws H))) OldKeep Context Delivery Stacks)
      as (Same & Current & Map' & Old & K' & ro' & arrays' & Waiting & Saved' & Restored & World & Scan & Lock' & Space & Words).
    assert (Anchor' : BufferedBase.anchor w md os a how c priv t).
    { apply (BufferedFrame.carry _ _ _ _ _ _ _ _ _ Anchor). intros y Y.
      rewrite Same,Preserved by assumption.
      exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (BufferedFrame.shape _ _ _ _ _ _ _ _ Anchor)))))) y Y). }
    assert (OpenSite : open_site ge (config_of lo l) call).
    { right. apply ordinary_site. exact (conj Site Ordinary). }
    destruct (OutsideService.read w inner call rc dest t o m K' ro' k Match Res Words) as [Read Held].
    destruct (PacketPending.resume_fast w md os a route ge c priv l call xs (observed (site_result call) o) m t entry parent pl rc ls K' ro' arrays' dest k (S pc) (SelectRelease.packet_bytes inner) (Bank Reserve) Facts Anchor' Program Ready
      Reach Replay Outside Origin Control Restored OpenSite Args
      (if events as b0 return LinkedIR.accepted (effect_by cold b0) ge call xs (lc_mem l) (observed (site_result call) o) m
       then Safe else Library) Plan Ctx Framed Home Res Room Current Map' Old Waiting
      Saved' World Scan Lock' (linked_origins _ _ Honest) Read Held Return ltac:(fold inner; rewrite Amount; exact (fun st => Window st m))) as (next & Memory & Step0 & Point & Inv).
    exists next. split; [exact Step0|]. apply as_tree.
    destruct Return as (y & Y & InR & _).
    assert (Stop : cuts os md (S pc) = true).
    { apply existsb_exists. exists y. split; [exact Y|]. apply existsb_exists. exists (S pc). split; [now right|apply Nat.eqb_refl]. }
    rewrite Stop. apply SelectRun.leaf. split; [reflexivity|]. split; [exact Point|].
    assert (Path : open_reached E md ge c next) by (eapply extend_run; [exact Actual|now apply rt_step]).
    assert (Account : Ledger.account w (call_memory c) (lc_mem next)) by (rewrite Memory; exact (Ledger.advance _ _ _ _ Trace Paid)).
    destruct dest as [[d|d]|p d|e g0]; [left|right; exists d|left|left]; exists priv; auto.
Qed.
End Choice.
Definition run events {how} := @run_with false events how.
Definition run_framed {how} := @run_with true true how.
End Run.
