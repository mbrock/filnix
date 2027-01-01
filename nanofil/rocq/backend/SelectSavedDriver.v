(** A child enters with a shifted argument packet and returns inside
    the caller's instruction. Neither cut needs an ordinary source
    site. The call and return supply a finite run from each such cut
    to the next ordinary site or to a checked exit. *)
From Stdlib Require Import List ZArith Bool Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Abi Layout EmitObject Emit Regs Fuse Amd64Word Amd64Machine
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Amd64LoopGuard Amd64AuditWorld Amd64AuditInterface
  Amd64AuditCompiler Amd64Compiled Amd64Survives Amd64StaticUsesLines Amd64AllocatedHome Amd64Labels
  Amd64EmitListing Located LocatedAllocation LocatedTyped Gimso SelectRep SelectFile SelectFragment
  SelectStack SelectCall SelectReturn SelectEntry SelectInstall SelectHomes SelectDriver SelectInv
  SelectRetained ResultArea ResultExit SelectBuffer SelectCopy SelectWindows SelectLayout SelectTerms
  SelectRouting SelectTrack SelectLiveness.
From Backend Require SelectSavedFirst SelectSavedAdmission SelectSavedSuspend SelectSavedSend SelectSavedBuffer
  SelectSavedBody SelectFamilies SelectMapEntry SelectLocalPrefix SelectLibraryRoom SelectLocalStart
  SelectRuntime SelectScope SelectRun SelectFileExit SelectWire OpenLocated.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Module F := SelectFamilies.

Section File.
Context {rt os} (a : addresses rt (output_lines os)) (hs : nat -> nat -> havoc)
  (E : OpenIR.effect) (w : SelectRuntime.world) (md : Syntax.module) (ge : genv) (allow enabled : bool)
  (allowed : function_call -> Prop) (s : func -> bool).
Let mode := FileRun a hs.
Let result := SelectFileExit.file_result E w ge.
Let lo := layout_of md.
Let current := inv_by w md os a ge allow mode.
Let state := rep os md current.
Let run := run_by mode (OutsideStep:=E) FileCall.owned result ge lo (cuts os md).
Let boundary := SelectSavedAdmission.boundary a mode result E w md ge allow.
Let settled := rep os md (F.settled_by w md os a ge allow (services mode w md)).
Definition point c l pc u := settled c l pc u \/ run state c false l pc u.

Hypothesis Built : force_pieces (module_code_allocated md) = Some os.
Hypothesis Unique : unique_labels (output_lines os) = true.
Hypothesis Honest : SelectRuntime.honest w rt.
Hypothesis Valid : validated md.
Hypothesis Typed : forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands lo l.
Let Origins := SelectRuntime.linked_origins _ _ Honest.

(** We normalize only genuine source sites. The second alternative
    already carries the next run, whose leaves have ordinary sites. *)
Lemma normalize c l pc u : run boundary c false l pc u -> run point c false l pc u.
Proof.
  eapply settle_by. intros last j v _ [State|More].
  - destruct (F.run_silent_by w md os a ge allow Built Typed Valid (services mode w md) Origins c last j v State)
      as (next & Path & End). exists next. split; [exact Path|now left].
  - exists last. split; [apply rt_refl|now right].
Qed.

Lemma ordinary c l pc u : run state c false l pc u -> run point c false l pc u.
Proof. intro Steps. apply normalize. now apply SelectSavedAdmission.lift. Qed.

(** A call certificate identifies the source group, the actual child
    and its checked entry image. It supplies no machine steps. *)
Inductive packet (x : plan_item) (outer : function_call) : lconfig -> nat -> machine -> Prop :=
| packet_at_site parent st locals cs b pre lead rs g args rest m fuel u eb idx payload reads tag n ks :
    let call := Call (CTuple rs) (Global (fn_name g)) args in let sy := module_symbols md in
    let l := at_inst (fn x) st locals cs (b_label b) (lead ++ call::rest) (b_jump b) m fuel in
    let saved := mkLFrame (fn x) st locals None (Exec (b_label b) rest (b_jump b)) in
    let rc := context x in let ws := fast_args args in let pc := start os x in
    let lines := SelectSavedSend.setup rc n ws ++ [area_call (fn_name g) tag] in
    let actions := SelectSavedSuspend.actions g tag n args (ChSlots ks) in
    In (IFunc g) md -> setjmp_func g = false -> In b (fn_blocks (fn x)) ->
    b_insts b = pre ++ lead ++ call::rest -> prepared_insts lead = [] ->
    In eb (allocated_blocks (lowered x)) -> In (EPlain idx (PAbi actions)) (eb_insts eb) ->
    lower_inst sy payload reads (FPlain call) = Some (PAbi actions) ->
    placed_at (output_lines os) pc (flat_map (raction_lines rc (eb_label eb) (Text.decimal idx)) actions) ->
    buffered_site md x g n args rs saved l -> rc_framed rc = true ->
    local_objects g = [] -> (allow = false -> local_objects (fn x) = []) ->
    (fn x = call_function outer -> SelectLocalPrefix.declarations rest <> [] -> SelectLibraryRoom.nesting md = true) ->
    (forall first bs, fn_blocks g = first::bs -> b_phis first = []) ->
    (forall p r, lower_function sy g = Some p -> allocated_context sy g p = Some r ->
      buffer_bytes n + ResultArea.packet n ws + 16 + Z.max 0 (depth r) <= stack_slack /\
      exists im, SelectSavedBuffer.image_for g p r = Some im /\
        parameters im (allocated_placement g p r) (SelectSavedBody.actual g n) (incoming_registers p) = true /\
        fits_signed S32 (depth r) = true /\ SelectSavedBuffer.checked r im = true /\ origin_image g r im = true /\
        free_homes r (allocated_placement g p r) = true /\ SelectMapEntry.check_entry_slots r p im (SelectSavedBody.actual g n) = true) ->
    borrowed outer parent -> frame_ready l -> active_frame w md os a outer (call_machine parent) l u ->
    placed_at (output_lines os) pc lines -> (forall j, (pc < j < pc + List.length lines)%nat -> cuts os md j = false) ->
    packet x outer l pc u.

Lemma send x c l pc u : In x (items md) -> packet x c l pc u -> current c l pc u -> run point c false l pc u.
Proof.
  intros X Packet. destruct Packet as [parent st locals cs b pre lead rs g args rest m fuel u eb idx payload reads tag n ks
    call sy l saved rc ws pc lines actions G Plain B Split Skip EB At Lower Here Site Framed Free Caller Nest Phis Check
    Borrow Frame Active Placed Interior]. intro Inv.
  pose proof (SelectSavedFirst.send a mode result E w md ge allow x c parent st locals cs b pre lead rs g args rest m fuel u
    eb idx payload reads tag n ks Built Unique Honest G Plain X B Split Skip EB At Lower Here Site Framed Free Caller Nest Phis
    Check Borrow Inv Frame Active) as Steps.
  apply normalize. refine (placed_local mode c ge lo (cuts os md) boundary _ _ l _ lines pc l u
    (file_stays a hs lines) (rt_refl _ _ _) Placed eq_refl Interior Steps).
  intros dst next raw j _ [-> (target & Label & Cut & More)] AtTarget.
  cbn [destination] in AtTarget. rewrite Label in AtTarget. injection AtTarget as <-.
  rewrite Cut. apply local_leaf. right. now apply forget_regions_from in More.
Qed.

(** An ordinary nested arrival requires a register seed. We exclude
    that image explicitly. The shifted image belongs to the run
    carried by the call, so it does not need this seed. *)
Definition shifted x := (action x = Entry \/ action x = PrivateEntry) /\
  (exists n, pl_return (lowered x) = Buffer n) /\ variadic_func (fn x) = false /\
  (forall im, SelectWire.direct_image (fn x) (lowered x) (context x) = Some im ->
    SelectWire.direct_check md (fn x) (lowered x) (context x) im = false).

Lemma no_arrival x c l pc u : shifted x -> site os md x l pc -> current c l pc u -> False.
Proof.
  intros (Kind & [n Buf] & Fixed & Reject) (X & Fn & _ & Match)
    [Ready _ _ _ _ _ Phase _ _ _ _].
  destruct (item_facts _ _ X) as (_ & _ & Plan & Ctx & _).
  assert (EnterAt : exists name, lf_at (lc_frame l) = Enter name None).
  { unfold matches in Match. destruct Kind as [Act|Act]; rewrite Act in Match;
      destruct (lf_at (lc_frame l)) as [|name [pred|]|]; try contradiction; eauto. }
  destruct Phase as [inner fr st cs fuel pc u Fr _ Seed [_ Incoming] _|l pc u (_ & _ & _ & Away) _ _|
    l pc u r d _ _ Away|inner f first st cs fuel pc u (_ & _ & Var & _)].
  - unfold call_frame in Fr. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks _); [discriminate|].
    injection Fr as <-. change (call_function inner = fn x) in Fn.
    destruct cs as [|p cs].
    + destruct Incoming as [[-> _]|(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Absurd & _)]; [|contradiction].
      destruct (SelectRuntime.ready_at _ _ _ Ready) as [[_ (spec & env & Interface & _)] _].
      unfold function_interface in Interface. rewrite Fn,Plan,Buf in Interface. discriminate.
    + destruct Seed as (pl & rc & im & P & R & Image & Ok & _). rewrite Fn,Plan in P. injection P as <-.
      rewrite Fn,Ctx in R. injection R as <-. rewrite Fn in Image,Ok. rewrite (Reject im Image) in Ok. discriminate.
  - destruct EnterAt as [name Eq]. exact (Away _ _ Eq).
  - destruct EnterAt as [name Eq]. exact (Away _ _ Eq).
  - change (f = fn x) in Fn. congruence.
Qed.

(** A scope must justify every item in each selected function. Only
    the allocated buffer call needs a source decomposition at the
    reached site. The terminator proof recovers its own operands. *)
Definition covered x := F.family_with allow enabled md x = true \/ shifted x \/
  (exists block eb sent, action x = Terminator block eb /\ eb_jump eb = EJumpPlain (PReturnBuffer sent)) \/
  ((exists block eb off idx g tag n args ks, action x = Instruction block eb off
      (EPlain idx (PAbi (SelectSavedSuspend.actions g tag n args (ChSlots ks))))) /\
    forall c l pc u, allowed c -> OpenLocated.open_reached E md ge c l -> site os md x l pc ->
      current c l pc u -> packet x c l pc u).

Hypothesis Checks : forall x, In x (items md) -> s (fn x) = true -> covered x.
Hypothesis Bound : SelectScope.confined E md ge allowed s.
Hypothesis Channels : F.channel_on (OutsideStep:=E) w md os a ge allow mode allowed s.
Hypothesis Rows : Forall (F.row (OutsideStep:=E) w md os a ge allow mode allowed) (F.ordinary_tests md allow enabled).

Lemma dispatch c l pc u : cuts os md pc = true -> reaches mode c pc u -> allowed c ->
  OpenLocated.open_reached E md ge c l -> point c l pc u -> run point c false l pc u.
Proof.
  intros Cut Machine Link Actual [[_ [[Inv [x [Site Active]]]|[[d Pending]|Bridge]]]|More].
  4: { now apply ordinary. }
  3: { apply ordinary. apply (forget_regions mode). exact (F.bridge_run w md os a ge allow Built mode c l pc u Bridge). }
  2: { apply ordinary. apply (forget_regions mode). exact (finish_pointer_by w md os a ge allow mode c l pc u d Origins Pending). }
  pose proof (F.site_selected _ _ _ _ _ _ _ _ _ Bound Link Actual Site) as Selected.
  destruct (Checks x (proj1 Site) Selected) as [Family|[Shift|[(block & eb & sent & Act & Jump)|[_ Call]]]].
  4: { exact (send x c l pc u (proj1 Site) (Call c l pc u Link Actual Site Inv) Inv). }
  3: { apply normalize. exact (SelectSavedAdmission.routed a mode result E w md ge allow c x l pc u block eb sent
      Built Origins Site Act Jump Inv). }
  2: { exact (False_rect _ (no_arrival x c l pc u Shift Site Inv)). }
  destruct (F.fam_return x || F.fam_dynamic_for allow md x) eqn:Channel.
  - destruct (Channels x c l pc u Link Actual Selected Channel Site Cut Machine Inv) as [Normal|[d Pair]].
    + eapply settle_by; [|exact Normal]. intros last j v _ [At [State|B]].
      * destruct (F.run_silent_by w md os a ge allow Built Typed Valid (services mode w md) Origins c last j v
          (conj At State)) as (next & Path & Done). exists next. split; [exact Path|now left].
      * exists last. split; [apply rt_refl|]. left. split; [exact At|]. right. now right.
    + eapply settle_by; [|exact Pair]. intros last j v _ [At State]. exists last. split; [apply rt_refl|].
      left. split; [exact At|]. right. left. now exists d.
  - destruct (F.ordinary_item md allow enabled x Family Active Channel) as (test & Member & Ok).
    apply ordinary. exact (proj1 (Forall_forall _ _) Rows test Member x c l pc u Link Actual Ok Site Cut Machine Inv).
Qed.

(** The public interface requires register results. We need the
    ordinary check only at this entry, even when a later instruction
    calls a child with a result buffer. *)
Lemma seed c pc : program_ok md ge -> SelectRuntime.ready w md c -> s (call_function c) = true ->
  setjmp_func (call_function c) = false -> returns_outside a c /\ services mode w md c ->
  label_pc (output_lines os) (call_label c) = Some pc ->
  exists fr st, call_frame (call_function c) (call_arguments c) = Some fr /\
    loaded (lo_place lo (call_function c)) (fr_env fr) st /\ cuts os md pc = true /\
    point c (mkLConfig (placed fr st) [] (call_memory c) (-1)) pc (call_machine c).
Proof.
  intros Program Ready Selected Plain Outside At.
  destruct (SelectRuntime.ready_at _ _ _ Ready) as [(Member & spec & world & Spec & Name & Mem & Machine & Call & Fixed) _].
  apply In_nth_error in Member as [i Index].
  unfold function_interface,Amd64AuditOperand.selected_emitter in Spec.
  destruct (lower_function _ _) as [pl|] eqn:P; [|discriminate].
  destruct (pl_return pl) eqn:Ret; [|discriminate].
  destruct (allocated_context _ _ _) as [rc|] eqn:R; [|discriminate]. injection Spec as <-.
  set (f := call_function c) in *. set (x := Item i f pl rc Entry).
  assert (X : In x (items md)).
  { apply item_origin. exists i,f,pl,rc. repeat split; try assumption. now left. }
  assert (Ok : F.entry_ok f pl rc = true).
  { destruct (Checks x X Selected) as [Test|[(_ & [n Buf] & _)|[(k & e & sent & A & _)|[(k & e & off & idx & g & tag & n & args & ks & A) _]]]];
      try discriminate.
    - exact (F.checked_entry md allow enabled i f pl rc Entry Test (or_introl eq_refl) Fixed).
    - change (pl_return pl = Buffer n) in Buf. congruence. }
  destruct (emitted_listing _ _ _ _ Built Index Plain) as (p & r & Lower & Ctx & List).
  rewrite P in Lower. injection Lower as <-. rewrite R in Ctx. injection Ctx as <-.
  assert (Start : pc = start os x).
  { rewrite Name in At. change (label_pc (output_lines os) (impl_symbol (pl_sig pl) (cx_name (rc_cx rc))) = Some pc) in At.
    rewrite (SelectCallee.public_target _ _ _ _ _ List Unique) in At. unfold x. congruence. }
  destruct (F.entry_spec _ _ _ Ok) as (b & bs & im & Blocks & _ & _ & _ & _ & Var & _ & _ & _ & _ & Image & _ & _ & _ & Params).
  pose proof (F.call_start _ _ _ _ _ (SelectRuntime.ready_at _ _ _ Ready) eq_refl Blocks Var) as Frame.
  set (fr := Semantics.mkFrame f (bindings f (call_arguments c)) (SelectLocalStart.pending f) None (Enter (b_label b) None)).
  set (st := initial_store rt (module_symbols md) c (fr_env fr)).
  assert (Load : loaded (lo_place lo f) (fr_env fr) st).
  { change (loaded (function_placement (module_symbols md) f) (fr_env fr) st).
    unfold st,initial_store,function_placement. fold f. rewrite P,R,Image.
    destruct (SelectRuntime.initial_packet _ _ _ Ready) as (K & ro & Packet).
    exact (seed_loaded rt c im _ _ _ _ (bounds (from_plan pl (rc_cx rc))) (eq_sym Machine) _
      (SelectRetained.public_pair _ _ _ _ _ (eq_sym Machine) Packet) Params). }
  assert (Site : site os md x (mkLConfig (placed fr st) [] (call_memory c) (-1)) pc).
  { split; [exact X|]. split; [reflexivity|]. split; [exact List|]. split; [exact Start|]. now exists b,bs. }
  destruct (seed_at_by w md os a ge allow mode c pc fr st x Program Ready Outside At Frame Load eq_refl eq_refl Start Site)
    as (Cut & Point & State).
  exists fr,st. split; [exact Frame|]. split; [exact Load|]. split; [exact Cut|]. left.
  split; [exact Point|]. left. split; [exact State|]. now exists x.
Qed.

(** Machine reachability and the path of the IR extend across both
    kinds of cut. A saved run can stop only at a regular site or an
    exit, so the driver never assumes its own conclusion. *)
Theorem select (admit : function_call -> Prop) (target : FileCall.exit_contract) :
  program_ok md ge -> (forall c, admit c -> SelectRuntime.ready w md c /\ allowed c /\
    s (call_function c) = true /\ setjmp_func (call_function c) = false) ->
  (forall c why v o m, result c why v o m -> target c why v o m) ->
  inhabited (SelectFile.selected (OutsideStep:=E) (fun c => admit c /\ returns_outside a c /\ services mode w md c)
    FileCall.owned target a hs ge lo).
Proof.
  intros Program Policy Project. constructor.
  apply (compose _ _ _ _ _ _ lo (cuts os md)
    (fun c l pc u => tracking E md ge allowed point c l pc u /\ amd64_reaches a c pc u)).
  - intros c l pc u Cut [[Point [Link Actual]] Machine]. apply reached_segment; [|exact Machine].
    pose proof (dispatch c l pc u Cut Machine Link Actual Point) as Steps. apply as_tree in Steps.
    apply (as_tree mode). refine (SelectRun.carry_path a E E _ _ _ _ _ _ _ _ _ _ l _ _ _ _
      (fun _ _ _ _ _ e => e) _ _ Steps (rt_refl _ _ _)).
    + intros last j v Path End. split; [exact End|]. split; [exact Link|]. eapply extend_run; eassumption.
    + intros last why v o _ Exit. now apply Project.
  - intros c pc [Admit Outside] At. destruct (Policy c Admit) as (Ready & Link & Selected & Plain).
    destruct (seed c pc Program Ready Selected Plain Outside At) as (fr & st & Frame & Load & Cut & Point).
    exists fr,st,(-1). split; [exact Frame|]. split; [lia|]. split; [exact Load|]. split; [exact Cut|]. split.
    + split; [exact Point|]. split; [exact Link|].
      exists (-1),(mkConfig fr [] (call_memory c) (-1)),(mkLConfig (placed fr st) [] (call_memory c) (-1)).
      split; [lia|]. split; [exists fr,st; auto|apply rt_refl].
    + exists hs,0%nat. now apply at_entry.
Qed.
End File.
