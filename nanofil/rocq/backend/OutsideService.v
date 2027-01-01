(** An outside fast call has no compiled body to replay. Its service must
    restore the machine frame and justify the caller's observed result in
    the same memory. The caller then consumes that reply exactly once. *)
From Stdlib Require Import String Bool List ZArith Lia Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Semantics ExternalMachine.
From Backend Require Import SelectTerms Layout Regs Amd64Word Amd64Machine Amd64Step Amd64ProcedureLoop
  Amd64File Amd64AuditCompiler Amd64AllocatedHome Amd64StaticUsesLines Located Gimso SelectRep SelectStack
  SelectDriver SelectRuntime SelectInv SelectRetained OpenLocated OpenReplay SelectImport
  SelectImportResult SelectImportRoots SelectImportEntry SelectStubRoots SelectIndirectFrame
  SelectIndirectEntry SelectImportLane SelectRouting SelectCrossEdge FunctionImage ImageViews FileCuts.
From Backend Require Import Amd64Flow SelectCall SelectContext SelectFramedSafety SelectProjection OpenIR.
From Backend Require SelectSuspended SelectFreeLocated SelectMixed Hit SelectReservation SelectMixedWire
  SelectIndirectWords SelectRelease SelectIndirectRun ExitHistory SelectRun ImagePolicy OutsideFast OutsideEntry
  OutsidePaid PrivateHeap SelectIndirectExit CallerPending ServiceBoundary BufferedOrigin BufferedEvent
  ServiceLink ServiceOld ColdProduce ColdLinked Lift.
Import ListNotations.
Local Open Scope Z_scope.

Section Run.
Context {extra : list Values.ptr} (svc : OpaqueService.service) (L : LinkedIR.links).

(** A named library response adds no opaque event, even when the image
    enables opaque services elsewhere. Both callers can therefore spend
    the same response under the old and the extended effect. *)
Lemma named ge s xs m o t : L ge (site_name s) = None -> E_roots extra ge s xs m o t ->
  (forall log, ServiceLink.linked extra svc L log ge s xs m o t <-> log = []) /\
  LinkedIR.accepted (ServiceBoundary.effect extra svc L) ge s xs m o t /\
  LinkedIR.accepted (LinkedIR.E_link_roots extra L) ge s xs m o t.
Proof.
  intros Link Effect.
  assert (Trace : forall log, ServiceLink.linked extra svc L log ge s xs m o t <-> log = []).
  { intro log. rewrite ServiceLink.unfold_link. unfold ServiceLink.extend. rewrite Link.
    split; [exact (@proj1 _ _)|intro Eq; exact (conj Eq Effect)]. }
  pose proof (LinkedIR.E_safe_boundary _ _ _ _ _ _ (PrivateHeap.effect_arguments _ _ _ _ _ _ _ Effect)) as Boundary.
  pose proof (proj2 (Trace []) eq_refl) as Empty.
  split; [exact Trace|]. split; split; try exact Boundary.
  - now exists [].
  - exact (proj1 (ServiceOld.empty_link extra svc L _ _ _ _ _ _) Empty).
Qed.

Lemma resume ge cfg s xs o t e : checked_indirect_site ge cfg s ->
  map_option (arg_x ge (fr_env (c_frame cfg))) (site_args s) = Some xs ->
  L ge (site_name s) = None -> E_roots extra ge s xs (c_mem cfg) o t ->
  returned_env (site_result s) o (fr_env (c_frame cfg)) = Some e ->
  let next := resume_external cfg s e t in
  ServiceLink.edge extra svc (ServiceLink.linked extra svc L) ge [] cfg next /\
  open_step (ServiceBoundary.effect extra svc L) ge cfg next /\
  open_step (LinkedIR.E_link_roots extra L) ge cfg next.
Proof.
  intros Site Args Link Effect Result next.
  destruct (named _ _ _ _ _ _ Link Effect) as (Trace & [New _] & [Old _]).
  split; [eapply ServiceLink.call; [now right|exact Args|exact (proj2 (Trace []) eq_refl)|exact Result]|].
  split; eapply open_return; [now right|exact Args|exact New|exact Result|now right|exact Args|exact Old|exact Result].
Qed.

Context {count:nat} (files : Fin.t count -> file) (locate : Z -> option (Fin.t count * nat))
  (i : Fin.t count) (w : world) (shared : Z -> option string) (relocate : Fin.t count -> string -> option Z).
Let A := files i.
Let ge := env A.
Let md := program A.
Let lo := layout_of md.
Let E := ServiceBoundary.effect extra svc L.

(** A helper sees the converted parameters. The source effect instead
    uses the caller's arguments and its view of the result width. A stop
    requires an actual terminal reason and promises no continuation. *)
Definition reply (cold:bool) := if cold then ColdProduce.leaf extra else E_roots extra.
Definition execution (cold:bool) := if cold then ColdLinked.framed extra L else E.
Definition history (cold:bool) := if cold then LinkedIR.E_link_roots extra L else E.
Definition service_by cold how (c:function_call) l call xs g tag x key pc v :=
  let b := Binding key g ge in let m := lc_mem l in let k := address_of (addr A) (S pc) in
  forall ys F thread D, let inner := SelectImport.invoke b ys m v k in
  OutsideFast.bind files locate i w call = Some (g,tag,(x,key)) ->
  OutsideEntry.restrict files locate shared i x = Some key ->
  function_lower w (site_name call) = Some (get_reg S64 RSI v) -> represents_memory w v m ->
  indirect_site ge (config_of lo l) call ->
  map_option (arg_x ge (fr_env (c_frame (config_of lo l)))) (site_args call) = Some xs ->
  indirect_call_conv g (site_result call) (site_args call) xs = Some (Converted ys None) ->
  continuation F = k -> (S pc < length (code A))%nat -> valid_context w F inner ->
  BufferedOrigin.fast w md c how F inner -> nth_error (code A) pc = Some fast_line ->
  wire F = args_of g -> entered F w inner -> registered_at w thread inner F D ->
  match call_helper (rt A) key v with
  | Some t => exists o m', SelectIndirectExit.returned_at F (rebind w D) inner k t call o m' true /\
      reply cold ge call xs m (observed (site_result call) o) m'
  | None => exists why, helper_stop (rt A) key v = Some why /\ SelectFile.runtime_exception (RuntimeStop key why) v
  end.

Definition service := service_by false.
Definition framed := service_by true.

(** Each caller supplies its own stack permission and provenance. Both
    receive the same named effect, without an opaque event, and use the
    ordinary library payment rule for the returned memory. *)
Theorem invoke_by cold (step:OpenIR.effect) how c l call xs g sig x key pc v ys F thread D
    (owned : function_call -> Memory.mem -> machine -> Z -> Z -> rights -> Prop)
    (result : FileCall.exit_contract) cut inv :
  honest w (rt A) -> OutsideFast.bind files locate i w call = Some (g,sig,(x,key)) ->
  OutsideEntry.restrict files locate shared i x = Some key -> service_by cold how c l call xs g sig x key pc v ->
  function_lower w (site_name call) = Some (get_reg S64 RSI v) -> represents_memory w v (lc_mem l) ->
  indirect_site ge (config_of lo l) call -> L ge (site_name call) = None ->
  map_option (arg_x ge (fr_env (c_frame (config_of lo l)))) (site_args call) = Some xs ->
  indirect_call_conv g (site_result call) (site_args call) xs = Some (Converted ys None) ->
  8 <= stack v -> owned c (lc_mem l) v (stack v-8) 8 Write ->
  forall os (a:addresses (rt A) (output_lines os)) (route:routing a),
  A = File md (output_lines os) (rt A) a ge (table A) ->
  (forall z t, SelectRun.leaves (policy_of route) z t = ImagePolicy.leaves files locate relocate i z t) ->
  let k := address_of a (S pc) in let inner := SelectImport.invoke (Binding key g ge) ys (lc_mem l) v k in
  continuation F = k -> (S pc < length (output_lines os))%nat -> valid_context w F inner ->
  BufferedOrigin.fast w md c how F inner -> nth_error (output_lines os) pc = Some fast_line ->
  wire F = args_of g -> entered F w inner -> registered_at w thread inner F D ->
  (forall t o m, SelectIndirectExit.returned_at F (rebind w D) inner k t call o m true ->
    LinkedIR.accepted (execution cold) ge call xs (lc_mem l) (observed (site_result call) o) m ->
    LinkedIR.accepted (LinkedIR.E_link_roots extra L) ge call xs (lc_mem l) (observed (site_result call) o) m ->
    exists next, open_lstep step ge lo l next /\
      run_by route (OutsideStep:=step) owned result ge lo cut inv c (cut (S pc)) next (S pc) t) ->
  run_by route (OutsideStep:=step) owned result ge lo cut inv c false l pc v.
Proof.
  intros Honest Bind Shared Service Lower Hist Site Link Args Conv Low Push os a route Listing Policy k inner
    Cont Bound Valid Source Line Wire Enter Registered Resume.
  specialize (Service ys F thread D Bind Shared Lower Hist Site Args Conv).
  pose proof (fun (r:routing (addr A)) accept => OutsideFast.step files locate i w r relocate owned result step
    cut inv c l call g sig x key pc v accept Honest Bind Lower Hist) as Step.
  fold A in Step. rewrite Listing in Step,Service.
  specialize (Service Cont Bound Valid Source Line Wire Enter Registered).
  refine (Step route (fun t => exists o m, SelectIndirectExit.returned_at F (rebind w D) inner k t call o m true /\
    reply cold ge call xs (lc_mem l) (observed (site_result call) o) m) Line Policy Low Push _ _).
  - cbn [rt] in Service |- *. destruct (call_helper (rt A) key v).
    + exact Service.
    + destruct Service as (why & Stop & Reason). exists why. split; [exact Stop|now left].
  - intros t _ (o & m & Delivery & Effect).
    assert (Base : E_roots extra ge call xs (lc_mem l) (observed (site_result call) o) m).
    { destruct cold; [exact (proj1 Effect)|exact Effect]. }
    destruct (named _ _ _ _ _ _ Link Base) as (_ & Safe & Old).
    refine (Resume t o m Delivery _ Old). destruct cold; [|exact Safe].
    exact (ColdProduce.accept extra L _ _ _ _ _ _ Link (conj Effect (proj2 Old))).
Qed.

Definition invoke_at := invoke_by false.

(** The caller reads the result at its own width. A returned pointer
    also needs its lower bound in RCX until the pending move saves it. *)
Lemma read inner call rc dest t o m K ro k :
  compatible_result (fn_ret (call_function inner)) (Abi.result_ret (site_result call)) ->
  site_result call = binding_of rc dest -> SelectFramed.words_on w K m ro inner k t o ->
  caller_registers m t K ro (type_of rc dest) k (observed (site_result call) o) /\
  (forall p, observed (site_result call) o = Ret (WPtr p) -> home_lower w K m ro t (get_reg S64 RCX t) (ptr_cap p)).
Proof.
  intros Match Res [Words Root]. split.
  - assert (Regs : FileCall.registers K ro m (fn_ret (call_function inner)) k t o).
    { unfold FileCall.returned_words in Words.
      destruct Match as [Eq|[[Eq _]|[Eq _]]]; rewrite Eq in Words |- *; try exact Words.
      destruct (site_result call); exact Words. }
    replace (type_of rc dest) with (Abi.result_ret (site_result call)) by
      (rewrite Res; destruct dest as [[[d|]|d]|p d|]; reflexivity).
    exact (SelectIndirectRun.read_fast K ro m _ _ k t o Match Regs).
  - intros p Eq. assert (o = Ret (WPtr p)).
    { destruct (site_result call) as [|d ty|]; try exact Eq. destruct ty; try exact Eq.
      destruct o as [[bits| |]| | | | | | | |]; exact Eq || discriminate. }
    subst o. exact Root.
Qed.

Definition recorded_by cold (state : function_call -> lconfig -> nat -> machine -> Prop) c l p u :=
  ExitHistory.trace w (history cold) (call_memory c) (lc_mem l) /\ state c l p u.
Definition recorded := recorded_by false.

(** The external key resolves at the fast address of the named object.
    The service uses no opaque event. A successful call restores the
    suspended caller at the next cut, including any pending pointer lower. *)
Theorem run_with cold {result:FileCall.exit_contract} os (a : addresses (rt A) (output_lines os)) (route:routing a)
    c l call base sig pc v x key g parent u pl rc dest xs zs :
  let outer := call_machine c in let lf := lc_frame l in let f := lf_fn lf in
  let pm := lo_place lo f in let args := site_args call in let n := site_name call in
  let code := output_lines os in let k := address_of a (S pc) in let entry := push_address v k in
  let resume := resume_frame_at call lf (lf_store lf) in
  let R := fun lw cap => forall K ro, active_demands w md c l u K ro -> home_lower w K (lc_mem l) ro u lw cap in
  A = File md code (rt A) a ge (table A) ->
  (forall z t, SelectRun.leaves (policy_of route) z t = ImagePolicy.leaves files locate relocate i z t) ->
  balance w true c lf (lc_callers l) (lc_mem l) -> ExitHistory.trace w (history cold) (call_memory c) (lc_mem l) ->
  (forall d, saved_row (waiting_calls l call) d -> InitialCaps.sources_ok ge (map Values.WPtr extra ++ xs)%list (lc_mem l)) ->
  (local_objects f <> [] -> 2^47 <= fst (local_space w) /\ stable w) ->
  program_ok md ge -> ready w md c -> honest w (rt A) -> open_reached LinkedIR.E_boundary md ge c l -> open_replay LinkedIR.E_boundary md ge c l ->
  returns_outside a c /\ services route w md c -> (exists start, label_pc code (call_label c) = Some start) ->
  active_frame w md os a c parent l u -> backed c u -> resident w md c l u -> frame_ready l ->
  SelectLocalState.live w md c l u -> In (IFunc f) md -> SelectSuspended.call_suffix resume ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> SelectRep.depth rc mod 16 = 0 -> dynamic_home pm rc dest -> site_result call = binding_of rc dest ->
  indirect_site ge (config_of lo l) call -> L ge n = None -> function_lower w n = Some base ->
  OutsideFast.bind files locate i w call = Some (g,sig,(x,key)) ->
  OutsideEntry.restrict files locate shared i x = Some key -> Hit.good call g ->
  service_by cold BufferedOrigin.ordinary c l call xs g sig x key pc v ->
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
  run_by route (OutsideStep:=execution cold) FileCall.owned result ge lo (cuts os md)
    (rep os md (recorded_by cold (inv_at_by w md os a ge true route (SelectIndirectRun.pending_names true dest)))) c false l pc v.
Proof.
  intros outer lf f pm args n code k entry resume R Listing Policy Reserve Trace Sources Laws Program Ready Honest Reach Replay Outside Origin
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
  destruct (SelectIndirectFrame.protect w md os a ge c l call b pl rc parent u ls K ro arrays v k key ys true Program Ready Honest Reach
    (SelectFreeLocated.invocation _ _ _ _ Site) State LocalState Homes Member Suffix Plan Ctx Framed Depth Chain Count Heap Active Older Back Slots Lock
    Room ltac:(fold entry inner; now rewrite Amount) Map
    ltac:(fold entry inner; now rewrite Amount) Thread Bytes BP Regs)
    as (Saved & Child & Pos & Align & Low & Back' & Prior & Clear & Context & [thread Reg]
      & Typed & Apart & Meta & Away & Strict & Past & Rows & Pages & Frames & All & Live).
  fold entry in Saved,Child,Pos,Align,Low,Back',Prior,Clear,Context,Reg,Typed,Meta,Away,Live.
  fold inner in Pos.
  pose proof (SelectMixed.mixed_values _ _ _ _ _ _ _ _ ge Given) as Args.
  set (J := SelectCrossMap.live w K entry (lc_mem l)) in Live.
  assert (Packet : SelectMixed.mixed rc parent u (view pm (lf_store lf)) (home_lower w J (lc_mem l) ro u) args xs zs).
  { clear -Given Live. induction Given; [constructor|now apply SelectMixed.scalar|]. apply SelectMixed.pointer; auto. }
  assert (Adapted : SelectGenericRead.adapted (home_lower w J (lc_mem l) ro u) (fn_params g) ys zs).
  { clear -Sent Live. induction Sent; constructor; auto. }
  assert (Nonnegative : 0 <= stack entry) by (apply (proj1 (get_reg_range S64 RSP entry))).
  pose proof (proj1 (chain_bounds _ _ _ _ _ _ Chain)) as High. fold outer in High,Low.
  destruct (here _ _ _ _ _ _ _ _ State) as (p & z & P0 & A0 & Body).
  change (Abi.lower_function (Abi.module_symbols md) f = Some p) in P0. rewrite Plan in P0. injection P0 as <-.
  change (allocated_context (Abi.module_symbols md) f pl = Some z) in A0. rewrite Ctx in A0. injection A0 as <-.
  destruct (SelectLocal.call_space _ _ _ _ _ _ _ _ Ready Back Chain (body_frame _ _ _ _ _ Body)
    (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) Framed (entry_aligned _ _ _ _ _ _ _ _ State) Depth) as (Range & Floor & _).
  assert (Fit : stack entry + 8 + SelectRelease.packet_bytes inner <= stack outer) by lia.
  destruct (admit_indirect w md ge a c l call b pc (frame_link rc parent::ls) K ro arrays v key ys thread _
    rc parent u _ zs true Program Ready Reach Replay Bound Line (ex_intro _ xs Packet)
    (conj Params (conj Adapted (conj Send Fit))) Child Low Align Back' Prior Clear Context Reg Typed Apart Meta Strict Past Rows Pages)
    as [(Cont & _ & Valid & Provenance & _ & Wire & Enter) Registered].
  pose proof (proj2 (BufferedOrigin.fast_fixed _ _ _ _ _ (BufferedEvent.fixed _ _ _ Ready)) Provenance) as Source.
  assert (Lower : function_lower w (site_name call) = Some (get_reg S64 RSI v)) by now rewrite Base.
  set (links := frame_link rc parent :: ls).
  set (F := import_context md c l call b k entry links K ro arrays).
  set (D := snapshot md (waiting_calls l call) links c inner (registered_frame w) (lent inner) K).
  refine (invoke_by cold (execution cold) BufferedOrigin.ordinary c l call xs g sig x key pc v ys F thread D FileCall.owned result (cuts os md) _
    Honest Bind Shared Service Lower Hist Site Link Args Conv ltac:(lia) _ os a route Listing Policy
    Cont Bound Valid Source Line Wire Enter Registered _).
  - pose proof Saved as (_ & _ & [Above _] & _). left. fold outer. intuition lia.
  - intros t o m Delivery Safe Library.
    destruct (OutsidePaid.paid (extra:=extra) w c L ge l call xs (observed (site_result call) o) m Link
      (conj (proj1 Replay) (proj1 (proj2 Replay))) (fun _ => Sources)
      ltac:(now rewrite Ordinary))
      as (Paid & Keep & OldKeep & Bank & _ & Stacks & SpaceAfter).
    destruct (SelectIndirectExit.restore_with_room w md os a c l call b ys o m parent u pl rc ls K ro arrays k entry key t true
      Ready Plan Ctx Framed State Back Saved Pos Child Prior Away Frames (SelectFreeLocated.invocation _ _ _ _ Site) LocalState
      (fun _ => Keep) (fun H _ => SpaceAfter (proj1 (Laws H)) (proj2 (Laws H))) OldKeep Context Delivery Stacks)
      as (Current & Map' & Old & K' & ro' & arrays' & Waiting & Saved' & Restored & World & Scan & Lock' & Space & Words & Root).
    assert (OpenSite : open_site ge (config_of lo l) call).
    { right. apply ordinary_site. exact (conj Site Ordinary). }
    destruct (read inner call rc dest t o m K' ro' k Match Res (conj Words Root)) as [Read Held].
    destruct (CallerPending.resume_fast w md os a route ge c l call xs (observed (site_result call) o) m t entry parent pl rc ls K' ro' arrays' dest k (S pc) (SelectRelease.packet_bytes inner) (Bank Reserve) Program Ready
      Reach Replay Outside Origin Control Restored OpenSite Args Safe Plan Ctx Framed Home Res Room Current Map' Old Waiting
      Saved' World Scan Lock' (linked_origins _ _ Honest) Read Held Return ltac:(fold inner; rewrite Amount; exact (fun st => Window st m))) as (next & Memory & Step0 & Point & Inv).
    exists next. split; [exact Step0|]. apply as_tree.
    destruct Return as (y & Y & InR & _).
    assert (Stop : cuts os md (S pc) = true).
    { apply existsb_exists. exists y. split; [exact Y|]. apply existsb_exists. exists (S pc). split; [now right|apply Nat.eqb_refl]. }
    rewrite Stop. apply SelectRun.leaf. split; [exact Point|]. split; [|exact Inv].
    rewrite Memory. refine (ExitHistory.returned w (history cold) _ _ ge call xs (observed (site_result call) o) _ Trace _ Paid).
    destruct cold; [exact Library|exact Safe].
Qed.
Definition run {result} := @run_with false result.
Definition run_framed {result} := @run_with true result.
End Run.
