(** When a function returns an integer, it leaves the result in RDX.
    The caller still has to copy it to the register that
    will hold it. We use the program counter to tell when that copy
    is pending and when the caller can use the result.

    The ordinary check lets only the active [[frame]] hold local objects.
    The recursive check also tracks the objects in each suspended caller
    so that a callee cannot reuse their space. *)

From Stdlib Require Import String List Bool ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps.
From Backend Require Import Asm Amd64Step Plan Layout Regs Amd64Memory Amd64Word Amd64Machine Amd64AllocatedHome Amd64Flow Amd64ProcedureLoop
  Amd64StaticUsesLines Amd64AuditCompiler Amd64Compiled Amd64File Located LocatedAllocation Gimso
  SelectLayout SelectFile SelectRep SelectFragment SelectEntry SelectCall SelectDriver
  SelectStack SelectReturn SelectMoves SelectReservation SelectRelease SelectMap SelectMapFlow SelectMapMove SelectMapLocal.
From Backend Require SelectMapOrigin SelectMapKeep SelectAuxPrivate SelectAuxRow.
From Backend Require Import SelectImportLane.
From Backend Require SelectSuspended SelectRuntime SelectHomes SelectInstall SelectWire SelectRetained SelectPoll LocatedNeed LocatedReplay SelectResult.
From Backend Require Export SelectLiveness SelectFlow SelectAdapterFrame.
From Backend Require SelectForwardWindow SelectForwardTrace SelectLocalState SelectLocalKeep SelectLocalHomes LocatedMemory.
From Backend Require Import SelectRouting Amd64Procedure Amd64LoopGuard.
From Backend Require SelectRun OpenLocated.
From Backend Require SelectBank SelectReleaseLocals SelectRest.
From Backend Require ResultArea SelectWindows.
From Nanofil Require Identity.
Import ListNotations.
Local Open Scope Z_scope.

(** Only cuts require an active frame. A getter may temporarily put
    its stack pointer sixteen bytes below the limit inside a segment.
    The caller's return word and every older frame lie above the
    private slots that a local instruction can change. *)
Definition callers_linked w outer s u :=
  let head := top_link s s in
  forall p o, SelectRuntime.frame_chain u head (SelectRuntime.word_at u (head+8)) p o ->
    stack s + 8 <= p /\ (p+16 <= tls s \/ tls s+24 <= p) /\ SelectRuntime.listed w o (SelectRuntime.word_at u o) /\
    (p+16 <= stack outer \/ SelectRuntime.linked_frame outer (SelectRuntime.saved_origin outer) p o) /\
    (SelectRuntime.word_at u p <> 0 -> p+16 <= SelectRuntime.word_at u p \/ stack outer+8 <= SelectRuntime.word_at u p).

Lemma higher_chain md outer cs s u ls v : chain md outer cs s u ls ->
  (forall p, stack s <= p -> bytes v p = bytes u p) -> chain md outer cs s v ls.
Proof.
  intro Chain. induction Chain as [u|lf pd cs parent before t addr u ls pl rc sy f
    Chain IH Plan Ctx Body Range Order TLS Limit Top Regs Keep Args Bounds Link]; [constructor|].
  rewrite pushed_stack by lia. intro Same. eapply chain_cons; try eassumption.
  - apply IH. intros. apply Same. lia.
  - intros p Word i I. specialize (Keep p Word i I). specialize (Bounds p Word). rewrite Same by lia. exact Keep.
  - intros x X. rewrite Same by lia. now apply Args.
Qed.

(** The collector follows the same chain if each link keeps its two
    words and the table describing each frame stays intact. *)
Lemma keep_nodes_metadata w c s u v : SelectRuntime.metadata_kept w u v ->
  callers_linked w (call_machine c) s u ->
  (forall p o x, SelectRuntime.frame_chain u (top_link s s) (SelectRuntime.word_at u (top_link s s+8)) p o ->
    p <= x < p+16 -> bytes v x = bytes u x) -> callers_linked w (call_machine c) s v.
Proof.
  intros Metadata Old Same. unfold callers_linked in *. set (head := top_link s s) in *.
  assert (Word : forall p o, SelectRuntime.frame_chain u head (SelectRuntime.word_at u (head+8)) p o ->
    SelectRuntime.word_at v p = SelectRuntime.word_at u p /\ SelectRuntime.word_at v (p+8) = SelectRuntime.word_at u (p+8)).
  { intros p o C. split; apply read_at_agree; intros i I; cbn in I; apply (Same p o _ C); lia. }
  assert (Lift : forall p o, SelectRuntime.frame_chain v head (SelectRuntime.word_at v (head+8)) p o ->
    SelectRuntime.frame_chain u head (SelectRuntime.word_at u (head+8)) p o).
  { intros p o C. induction C as [Nonzero|p o C IH Nonzero].
    - pose proof (SelectRuntime.current u head (SelectRuntime.word_at u (head+8)) Nonzero) as First.
      rewrite (proj2 (Word _ _ First)). exact First.
    - rewrite (proj1 (Word _ _ IH)) in Nonzero.
      pose proof (SelectRuntime.parent _ _ _ _ _ IH Nonzero) as Next.
      rewrite (proj1 (Word _ _ IH)),(proj2 (Word _ _ Next)). exact Next. }
  intros p o C. destruct (Old _ _ (Lift _ _ C)) as (Above & Sep & Listed & Node). split; [exact Above|]. split; [exact Sep|]. split; [|rewrite (proj1 (Word _ _ (Lift _ _ C))); exact Node].
  replace (SelectRuntime.word_at v o) with (SelectRuntime.word_at u o); [exact Listed|].
  symmetry. apply read_at_agree. intros i I. cbn in I.
  assert (Meta : SelectRuntime.metadata w (o+i)) by (right; left; exists o,(SelectRuntime.word_at u o); split; [exact Listed|left; lia]).
  exact (proj1 (Metadata _ Meta)).
Qed.

Lemma keep_nodes w md c s u v : SelectRuntime.ready w md c ->
  callers_linked w (call_machine c) s u -> private_change (call_machine c) u v ->
  (forall p o x, SelectRuntime.frame_chain u (top_link s s) (SelectRuntime.word_at u (top_link s s+8)) p o ->
    p <= x < p+16 -> bytes v x = bytes u x) -> callers_linked w (call_machine c) s v.
Proof.
  intros Ready Old Private.
  exact (keep_nodes_metadata _ _ _ _ _ (SelectRetained.private_metadata _ _ _ _ _ Ready Private) Old).
Qed.

Lemma keep_links w md c s u v : SelectRuntime.ready w md c ->
  callers_linked w (call_machine c) s u -> private_change (call_machine c) u v ->
  (forall p, stack s + 8 <= p -> p < tls s+16 \/ tls s+24 <= p -> bytes v p = bytes u p) -> callers_linked w (call_machine c) s v.
Proof.
  intros Ready Old Private Same. apply (keep_nodes _ _ _ _ _ _ Ready Old Private).
  intros p o x Node X. destruct (Old _ _ Node) as (Hi & Sep & _). apply Same; lia.
Qed.

(** Writing the result must leave the collector free to walk the stack.
    The buffer lies outside the stack and the caller keeps older
    frame links outside the buffer too. *)
Lemma inline_links w md c s u v : SelectRuntime.ready w md c ->
  callers_linked w (call_machine c) s u -> private_change (call_machine c) u v ->
  limit (call_machine c) - stack_slack <= stack s + 8 ->
  (forall x, (x < tls s+16 \/ tls s+24 <= x) -> ~ cc (call_machine c) x -> bytes v x = bytes u x) ->
  callers_linked w (call_machine c) s v.
Proof.
  intros Ready Old Private Low Same. apply (keep_nodes _ _ _ _ _ _ Ready Old Private).
  intros p o x Node X. destruct (Old _ _ Node) as (Hi & Sep & _ & Where & _).
  apply Same; [lia|]. destruct Where as [Inside|Outside].
  - intro In. exact (proj2 (proj2 (SelectRuntime.initial_cc _ _ _ Ready) x In) ltac:(lia)).
  - destruct (SelectRuntime.initial_call _ _ _ Ready) as
      [[_ (spec & world & _ & _ & _ & _ & (_ & (K & _ & _ & _ & (_ & Links & _) & _) & _) & _)] _].
    destruct (Links p o Outside) as (_ & _ & _ & _ & _ & _ & [[_ Away] _] & _). exact (Away x X).
Qed.

Lemma outer_links w md c : SelectRuntime.ready w md c -> callers_linked w (call_machine c) (call_machine c) (call_machine c).
Proof.
  intro Ready. destruct (SelectRuntime.initial_call _ _ _ Ready) as
    [[_ (spec & world & _ & _ & _ & _ & (_ & (K & _ & _ & _ & (_ & Links & _) & _) & _) & _)] _].
  set (s := call_machine c) in *. intros p o C.
  change (SelectRuntime.frame_chain s (SelectRuntime.top s) (SelectRuntime.word_at s (SelectRuntime.top s+8)) p o) in C.
  unfold SelectRuntime.saved_origin in Links. destruct (SelectRuntime.top s =? 0) eqn:E.
  - apply Z.eqb_eq in E. exfalso. clear Links. induction C; auto.
  - destruct (Links p o C) as (_ & _ & _ & _ & Listed & Above & [[Sep _] _] & _). split; [exact Above|]. split; [exact Sep|]. split; [exact Listed|].
    split; [right; unfold SelectRuntime.saved_origin; now rewrite E|]. intro NZ. right.
    destruct (Links _ _ (SelectRuntime.parent _ _ _ _ _ C NZ)) as (_ & _ & _ & _ & _ & Hi & _). exact Hi.
Qed.

Lemma limit_apart w md c s u cs ls : SelectRuntime.ready w md c ->
  chain md (call_machine c) cs s u ls ->
  tls s + 24 <= limit s - stack_slack \/ stack s + 8 <= tls s.
Proof.
  intros Ready Chain. destruct (chain_bounds _ _ _ _ _ _ Chain) as (Hi & Lo & TLS).
  destruct (SelectRuntime.ready_at _ _ _ Ready) as
    [[_ (spec & world & _ & _ & _ & Init & (_ & _ & _ & _ & Apart & _) & _)] _].
  change (tls (Amd64AuditWorld.initial world) + 24 <= limit (Amd64AuditWorld.initial world) - stack_slack \/
    stack (Amd64AuditWorld.initial world) + 8 <= tls (Amd64AuditWorld.initial world)) in Apart.
  rewrite <- Init in Apart. lia.
Qed.

(** The collector can release heap pages, but the caller still
    needs its stack and thread record. We check that the caller
    can still read and write them when the helper returns. *)
Lemma frame_mapping c s u v rc : backed c u -> backed c v -> stack s <= stack (call_machine c) ->
  limit s = limit (call_machine c) -> tls s = tls (call_machine c) -> exit_area rc s u ->
  exit_area rc s v /\ forall d, slot_ok rc s u d -> slot_ok rc s v d.
Proof.
  intros Before After Hi Low TLS Area. destruct Area as [A B C D E F Read H I].
  assert (Mapped : forall p, at_slot s (depth rc) <= p <= stack s \/ p = tls s + 16 -> accessible S64 p v = true).
  { intros p Range. specialize (Read p Range). unfold accessible in Read |- *. rewrite all_mapped_spec in Read |- *.
    intros i R. change (0 <= i < 8) in R. assert (L : lent c (p+i)).
    { destruct Range; [apply SelectPoll.lent_stack; unfold stack_slack; lia|right; lia]. }
    rewrite After, <- Before by exact L. now apply Read. }
  split; [now constructor|]. intros d [Range Align Disp Pos Bound Map Clear].
  constructor; try assumption. apply Mapped. left. unfold at_slot. lia.
Qed.

(** Returning removes one frame from the collector's list. The next
    link still points above the caller's own return address, even
    if a collection changed the origin stored there. *)
Lemma tail_links w outer s parent before v rc :
  callers_linked w outer s v -> callers_linked w outer parent before ->
  stack parent <= stack outer -> tls s = tls parent -> top_link parent s = top_link parent before ->
  rc_framed rc = true -> frame_link rc parent <> 0 -> frame rc parent before -> frame rc parent v ->
  callers_linked w outer parent v.
Proof.
  intros Child Old High TLS Top Framed NZ Before After.
  assert (H : top_link s s = frame_link rc parent).
  { unfold top_link at 1. rewrite TLS. rewrite (frame_top _ _ _ Before),Framed in Top. exact Top. }
  unfold callers_linked in *. rewrite H,TLS in Child.
  assert (Link : SelectRuntime.word_at v (frame_link rc parent) = top_link parent parent)
    by (apply frame_parent; assumption).
  intros p o Path. induction Path as [Nonzero|p o Path IH Nonzero].
  - pose proof (SelectRuntime.current v (frame_link rc parent) (SelectRuntime.word_at v (frame_link rc parent+8)) NZ) as First.
    pose proof (SelectRuntime.parent _ _ _ _ _ First ltac:(now rewrite Link)) as Node. rewrite Link in Node.
    split; [exact (proj1 (Old _ _ (SelectRuntime.current before _ _ Nonzero)))|exact (proj2 (Child _ _ Node))].
  - assert (Lift : forall q z, SelectRuntime.frame_chain v (top_link parent parent)
      (SelectRuntime.word_at v (top_link parent parent+8)) q z ->
      SelectRuntime.frame_chain v (frame_link rc parent) (SelectRuntime.word_at v (frame_link rc parent+8)) q z).
    { intros q z C. induction C as [N|q z C I N]; [|now apply (SelectRuntime.parent _ _ _ _ _ I)].
      rewrite <- Link. apply SelectRuntime.parent with (o:=SelectRuntime.word_at v (frame_link rc parent+8));
        [now apply SelectRuntime.current|now rewrite Link]. }
    split; [|exact (proj2 (Child _ _ (SelectRuntime.parent _ _ _ _ _ (Lift _ _ Path) Nonzero)))].
    destruct IH as (Above & _ & _ & _ & Next). specialize (Next Nonzero). lia.
Qed.

Local Open Scope nat_scope.

(** ## Following a local instruction *)

(** If the instruction cannot call another file, every step belongs
    to the original located program. We keep that path so that the
    next cut can reuse the facts it established about the frame. *)
Section LocalPlacement.
Context {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract}
  {rt code} {a : addresses rt code} (mode : routing a) (c : function_call) (ge : genv) (lo : layout)
  (cut : nat -> bool) (inv : function_call -> lconfig -> nat -> machine -> Prop).
Let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut inv c.

Lemma local_leaf l pc u : inv c l pc u -> run true l pc u.
Proof. intro State. apply as_tree, SelectRun.leaf. exact State. Qed.

Context (post : option target -> lconfig -> machine -> Prop) (last : nat) (start : lconfig).

Lemma placed_local
  (exit_at : forall dst l v j, lreachable ge lo start l -> post dst l v -> SelectFragment.destination code last dst j ->
    run (cut j) l j v)
  lines pc l u : stays_on mode lines -> lreachable ge lo start l -> placed_at code pc lines -> pc + List.length lines = last ->
  (forall j, pc < j < last -> cut j = false) -> fragment result a c ge lo post lines pc l u ->
  run (match lines with [] => cut pc | _ => false end) l pc u.
Proof.
  intros Local Path Here Size Interior Run.
  refine (placed_by mode FileCall.owned result ge lo cut inv c
    (fun dst m v => lreachable ge lo start m /\ post dst m v) last start _ lines pc l u
    (OpenLocated.lift_run _ _ _ _ _ Path) Here Size Interior _).
  - intros dst m v j _ [Steps End]. exact (exit_at dst m v j Steps End).
  - apply SelectRun.local_fragment_lift; [apply Forall_forall; exact Local|].
    clear Local Here Size Interior. revert pc l u Path Run.
    induction lines as [|[[z|n]|x|op suf args|d] tail IH]; intros pc l u Path Run; try contradiction.
    + now split.
    + exact (IH (S pc) l u Path Run).
    + destruct Run as [Access Step]. split; [exact Access|]. intro h. specialize (Step h).
      destruct (file_step a h pc (Ins op suf args) u) as [[[j|why] v]|]; try exact Step.
      destruct Step as (m & Next & [[Same Rest]|(name & Target & End)]); exists m; split; [exact Next| |exact Next|].
      * left. split; [exact Same|]. apply IH; [eapply rt_trans; eassumption|exact Rest].
      * right. exists name. split; [exact Target|]. split; [eapply rt_trans; eassumption|exact End].
Qed.

Lemma segment_local
  (exit_at : forall dst l v j, lreachable ge lo start l -> post dst l v -> SelectFragment.destination code last dst j ->
    cut j = true /\ inv c l j v)
  lines pc l u : stays_on mode lines -> lreachable ge lo start l -> placed_at code pc lines -> pc + List.length lines = last ->
  (forall j, pc < j < last -> cut j = false) -> fragment result a c ge lo post lines pc l u ->
  run (match lines with [] => cut pc | _ => false end) l pc u.
Proof.
  apply placed_local. intros dst m v j Path End Target.
  destruct (exit_at dst m v j Path End Target) as [Cut State]. rewrite Cut. now apply local_leaf.
Qed.
End LocalPlacement.

(** After a return the caller can reclaim its argument area, test the
    exception flag and save the result. None of these instructions
    calls another function. *)
Lemma result_stays {rt code} {a : addresses rt code} (mode : routing a) rc pop dest :
  stays_on mode (release pop ++ rfast_result rc Plan.Registers (channels_of dest)).
Proof.
  intros x InX u. apply in_app_iff in InX as [Pop|Result].
  - unfold release in Pop. destruct (pop >? 0)%Z; [destruct Pop as [<-|[]]|contradiction].
    apply ordinary_here. discriminate.
  - destruct dest as [[ [d|] |d ]|[|] d|x' y'];
      cbn [channels_of SelectResult.result_slots SelectCall.channel SelectResult.pointer_channel rfast_result rreg_slot_stores_acc
        lane_class from_xmm rstore_key slot_store with_slot] in Result;
      repeat match type of Result with context [match ?y with Some _ => _ | None => _ end] => destruct y end;
      unfold slot_store,with_slot in Result;
      repeat match type of Result with context [slot ?cx ?k] => destruct (slot cx k) end;
      repeat (destruct Result as [<-|Result]; [apply ordinary_here; discriminate|]); contradiction.
Qed.

(** A store can change bytes without changing the set of objects that
    the caller must reserve. We keep the region table at the next cut
    so a caller can carry its reservations across the instruction. *)
Definition region_post (m : Memory.mem) (state : function_call -> lconfig -> nat -> machine -> Prop) c l pc u :=
  m_regions (lc_mem l) = m_regions m /\ state c l pc u.

(** Ordinary dispatch needs only the state at the next cut. The same
    projection works for runs within a file and across an image. *)
Lemma forget_regions_from {rt code} {a : addresses rt code} (mode : routing a) m
    {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {ge lo cut state c stop l pc u} :
  run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut (region_post m state) c stop l pc u ->
  run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut state c stop l pc u.
Proof.
  intro Run. apply as_tree in Run. apply as_tree.
  refine (SelectRun.carry_path a OutsideStep OutsideStep _ _ _ _ _ _ _ _ _ _ l _ _ _ _
    (fun _ _ _ _ _ e => e) _ (fun _ _ _ _ _ e => e) Run (rt_refl _ _ _)).
  intros z j v _ [_ R]. exact R.
Qed.

Lemma forget_regions {rt code} {a : addresses rt code} (mode : routing a)
    {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {ge lo cut state c l pc u} :
  run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut (region_post (lc_mem l) state) c false l pc u ->
  run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut state c false l pc u.
Proof. apply (forget_regions_from mode (lc_mem l)). Qed.

Section File.
Context (w : SelectRuntime.world) (md : Syntax.module) (outputs : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines outputs)) (ge : genv).
Let lo := layout_of md.

(** A pending result needs at least one more line in the call item.
    A return directly to the next item must already supply its homes. *)
Definition resume_suffix pc := exists x, In x (items md) /\ In pc (resumes outputs md x) /\
  pc < start outputs x + List.length (emitted x).

(** A prologue or jump takes the located block entry step before
    handing control to the next item. Negative fuel stays negative
    when the step subtracts one. *)
Definition frame_ready l :=
  let fr := lc_frame l in let f := lf_fn fr in
  lf_doomed fr = None /\ (local_objects f = [] -> lf_locals fr = []) /\
  (lc_fuel l < 0)%Z /\ (forall name pred, lf_at fr <> Enter name pred).

(** The call instruction determines the return address and the home
    of the result. The caller's store supplies the [[lower]] words
    that must still name retained objects when execution resumes. *)
Definition channel_window lf cs caller ch pop resume :=
  let lines := (release pop ++ rfast_result caller Plan.Registers ch)%list in
  let last := resume + List.length lines in
  Amd64LoopGuard.placed_at (output_lines outputs) resume lines /\
  (forall j, resume < j < last -> cuts outputs md j = false) /\ channel_exit md outputs lf cs last.

Definition result_window lf cs caller d := channel_window lf cs caller (channel d).

Definition long_home pm caller n :=
  temp_is_w caller n = false /\ In (n,L) (pm_temps pm) /\
  (forall t, In (n,t) (pm_temps pm) -> t = L) /\
  match nm_find n (rc_reg caller) with
  | Some r => pm_home pm n = HReg r /\ (In r callee_saved_hregs -> exists e, In (r,e) (rc_saves caller))
  | None => exists e, slot (rc_cx caller) (KTmp n) = Some e /\ pm_home pm n = HSlot e end.

Definition saved_continuation s outgoing lf cs m fuel caller d resume :=
  let sy := Abi.module_symbols md in
  let pm := lo_place lo (lf_fn lf) in
  SelectRetained.empty_ok lf /\
  resume_suffix resume /\ channel_window lf cs caller (channels_of d) outgoing resume /\
  (exists x, site outputs md x (mkLConfig lf cs m fuel) resume) /\
  (forall name pred, lf_at lf <> Enter name pred) /\
  line_at a (caller_pc s) = Some resume /\
  (0 <= outgoing <= stack_slack - 16)%Z /\
  (stack s + 8 + outgoing = get_reg S64 RBP s - depth caller)%Z /\
  exists pl, Abi.lower_function sy (lf_fn lf) = Some pl /\ allocated_context sy (lf_fn lf) pl = Some caller /\
  match d with
  | Longs x y => long_home pm caller x /\ long_home pm caller y /\ pm_home pm x <> pm_home pm y
  | Lane p n => temp_is_w caller n = false /\ In (n,lane_class p) (pm_temps pm) /\
    (forall t, In (n,t) (pm_temps pm) -> t = lane_class p) /\
    match nm_find n (rc_reg caller) with
    | Some r => pm_home pm n = HReg r /\ (In r callee_saved_hregs -> exists e, In (r,e) (rc_saves caller))
    | None => exists e, slot (rc_cx caller) (KTmp n) = Some e /\ pm_home pm n = HSlot e end
  | General (SelectResult.Pair n) => exists off, temp_is_w caller n = false /\
    slot (rc_cx caller) (KLower (KTmp n)) = Some off /\ pm_lower pm n = HSlot off /\
    In (n,P) (pm_temps pm) /\ (forall t, In (n,t) (pm_temps pm) -> t = P) /\
    ((exists r, nm_find n (rc_reg caller) = Some r /\ pm_home pm n = HReg r /\
      (In r callee_saved_hregs -> exists e, In (r,e) (rc_saves caller))) \/
     (exists e, nm_find n (rc_reg caller) = None /\ slot (rc_cx caller) (KTmp n) = Some e /\ pm_home pm n = HSlot e /\ e <> off))
  | General (SelectResult.Plain None) => True | General (SelectResult.Plain (Some d)) => let k := if temp_is_w caller d then W else L in
    In (d,k) (pm_temps pm) /\ (forall t, In (d,t) (pm_temps pm) -> t = k) /\
    ((exists r, nm_find d (rc_reg caller) = Some r /\ pm_home pm d = HReg r /\
      (In r callee_saved_hregs -> exists off, In (r,off) (rc_saves caller))) \/
     (exists e, nm_find d (rc_reg caller) = None /\ slot (rc_cx caller) (KTmp d) = Some e /\ pm_home pm d = HSlot e)) end.

(** A direct call may leave location marks before the instruction
    that reads the result. The return still restores the original frame.
    Only the window for copying the result uses the later frame. *)
Inductive scalar_shift : lframe -> lframe -> Prop :=
| scalar_same lf : scalar_shift lf lf
| scalar_cross f st locals b marks rest j : Fuse.prepared_insts marks = [] ->
    scalar_shift (mkLFrame f st locals None (Exec b (marks ++ rest)%list j))
                 (mkLFrame f st locals None (Exec b rest j)).

Definition direct_saved s pop lf cs m fuel rc d pc := match d with
  | General dest =>
      (exists x, site outputs md x (mkLConfig lf cs m fuel) pc) /\
      exists nf, scalar_shift lf nf /\
        saved_continuation s pop nf cs m fuel rc (General dest) pc
  | _ => saved_continuation s pop lf cs m fuel rc d pc end.

Lemma direct_exact s pop lf cs m fuel rc d pc :
  saved_continuation s pop lf cs m fuel rc d pc -> direct_saved s pop lf cs m fuel rc d pc.
Proof.
  intro Old. destruct d as [dest|p n|x y]; try exact Old.
  split; [exact (proj1 (proj2 (proj2 (proj2 Old))))|]. exists lf. exact (conj (scalar_same lf) Old).
Qed.

Lemma direct_window s pop lf cs m fuel rc d pc : direct_saved s pop lf cs m fuel rc d pc ->
  exists nf, lf_fn nf = lf_fn lf /\ (forall n p, lf_at lf <> Enter n p) /\
    saved_continuation s pop nf cs m fuel rc d pc.
Proof.
  intro H. destruct d as [dest|p n|x y];
    try solve [exists lf; exact (conj eq_refl (conj (proj1 (proj2 (proj2 (proj2 (proj2 H))))) H))].
  destruct H as (_ & nf & Move & Saved). exists nf. destruct Move.
  - exact (conj eq_refl (conj (proj1 (proj2 (proj2 (proj2 (proj2 Saved))))) Saved)).
  - split; [reflexivity|]. split; [intros; discriminate|exact Saved].
Qed.

Record frame_at (cont : Prop) c s l u : Prop := {
  here : active md s l u;
  paid : SelectLocalState.body_credit w md c s (lf_fn (lc_frame l)) (lc_callers l);
  area : forall pl rc, Abi.lower_function (Abi.module_symbols md) (lf_fn (lc_frame l)) = Some pl ->
    allocated_context (Abi.module_symbols md) (lf_fn (lc_frame l)) pl = Some rc -> exit_area rc s u;
  slots : forall pl rc n k d, let f := lf_fn (lc_frame l) in let pm := allocated_placement f pl rc in
    Abi.lower_function (Abi.module_symbols md) f = Some pl ->
    allocated_context (Abi.module_symbols md) f pl = Some rc ->
    In (n,k) (pm_temps pm) -> occupies pm n k (HSlot d) -> slot_ok rc s u d;
  suspended_at : exists ls, chain md (call_machine c) (lc_callers l) s u ls /\
    Forall2 (SelectSuspended.caller md rt u) (lc_callers l) ls;
  links : callers_linked w (call_machine c) s u;
  continuation : cont;
  entry_aligned : (stack s mod 16 = 8)%Z;
  current_limit : SelectRuntime.word_at u (tls s) = limit s;
  current_origin : forall pl rc, let f := lf_fn (lc_frame l) in
    Abi.lower_function (Abi.module_symbols md) f = Some pl ->
    allocated_context (Abi.module_symbols md) f pl = Some rc -> rc_framed rc = true ->
    exists which, In which ["n"%string;"c"%string] /\
      symbol_address rt (origin_label (name_text (fn_name f)) which) = Some (SelectRuntime.word_at u (frame_link rc s + 8))
}.

Arguments here {cont}.
Arguments paid {cont}.
Arguments area {cont}.
Arguments slots {cont}.
Arguments suspended_at {cont}.
Arguments links {cont}.
Arguments continuation {cont}.
Arguments entry_aligned {cont}.
Arguments current_limit {cont}.
Arguments current_origin {cont}.

(** A suspended caller keeps its share of the stack, including space
    for objects it will declare after the call. In ordinary mode the
    caller has no locals. *)
Definition saved_locals c lf (rest : list (lframe * Semantics.pending)) := SelectRest.saved_at md c lf rest /\
  (local_objects (lf_fn lf) <> [] ->
    (lf_fn lf = call_function c \/ SelectRuntime.nested md) /\
    (rest <> [] -> SelectLocalState.nested_kind md (lf_fn lf))).

(** The adapter borrows the thread's argument buffer. Its return
    restores the caller's RBX before the caller reads the result. *)
Definition adapter_case c s f lf pd rest (prior : machine -> Prop) :=
  exists inner caller d resume parent before ls,
    s = call_machine inner /\ borrowed c inner /\
    (stack (call_machine c) + 8 <= tls s \/ tls s + 24 <= stack s)%Z /\
    pd = converted_pending (binding_of caller d) (fn_ret f) /\
    (exists pl, Abi.lower_function (Abi.module_symbols md) (lf_fn lf) = Some pl /\
      allocated_context (Abi.module_symbols md) (lf_fn lf) pl = Some caller) /\
    dynamic_home (lo_place lo (lf_fn lf)) caller d /\
    adapter_window md outputs a lf rest caller (binding_of caller d) f s resume /\
    adapter_link md (call_machine c) rest parent before ls caller s (Layout.stack_bytes (SelectHomes.stack_words f)) /\
    rc_framed caller = true /\ frame_link caller parent <> 0%Z /\ backed c before /\
    lf_doomed lf = None /\ saved_locals c lf rest /\ (forall name pred, lf_at lf <> Enter name pred) /\
    forall m fuel, frame_at (prior parent) c parent (mkLConfig lf rest m fuel) before.

(** The caller passes every argument to the thunk. Only the fixed
    arguments and the snapshot pointer reach the private body, so
    its packet size cannot tell the caller how much to release. *)
Definition thunk_case c s f lf pd rest (prior : machine -> Prop) :=
  exists inner caller d resume parent before ls entry mid outgoing alloc pop,
    s = call_machine inner /\ borrowed c inner /\
    (stack (call_machine c) + 8 <= tls s \/ tls s + 24 <= stack s)%Z /\
    pd = mkPending (SelectResult.result_binding caller d) None /\ fn_ret f = SelectResult.result_type caller d /\
    variadic_func f = true /\
    (forall m fuel, saved_continuation entry outgoing lf rest m fuel caller (General d) resume) /\
    thunk_link md (call_machine c) rest parent before ls caller entry mid s outgoing alloc pop /\
    thunk_window md outputs a caller d f mid s pop /\
    rc_framed caller = true /\ frame_link caller parent <> 0%Z /\
    backed c before /\ lf_doomed lf = None /\ saved_locals c lf rest /\
    forall m fuel, frame_at (prior parent) c parent (mkLConfig lf rest m fuel) before.

(** The adapter saves the caller's registers before it asks the runtime
    to copy the arguments. The private body returns to that adapter,
    which restores the registers before the caller reads its result. *)
Definition promoted_case c s f lf pd rest (prior : machine -> Prop) :=
  exists inner caller d resume parent before ls,
    let pop := stack_bytes (Z.of_nat (List.length (Abi.fast_params (fn_params f)) - 2)) in
    let restore := set_reg S64 RBX (get_reg S64 RBX before) (set_reg S64 R12 (get_reg S64 R12 before)
      (set_reg S64 R13 (get_reg S64 R13 before) s)) in
    s = call_machine inner /\ borrowed c inner /\
    (stack (call_machine c) + 8 <= tls s \/ tls s + 24 <= stack s)%Z /\
    variadic_func f = true /\
    pd = converted_pending (binding_of caller d) (fn_ret f) /\
    (exists pl, Abi.lower_function (Abi.module_symbols md) (lf_fn lf) = Some pl /\
      allocated_context (Abi.module_symbols md) (lf_fn lf) pl = Some caller) /\
    dynamic_home (lo_place lo (lf_fn lf)) caller d /\
    promoted_window md outputs a lf rest caller (binding_of caller d) f s resume pop /\
    suspended md (call_machine c) rest parent before ls caller restore s /\
    (0 <= pop <= 496)%Z /\ (pop mod 16 = 0)%Z /\ (stack s + pop + 40 = stack before)%Z /\
    get_reg S64 RBX s = tls parent /\
    read_at S64 (bytes s) (stack s+pop+8) = get_reg S64 R13 before /\
    read_at S64 (bytes s) (stack s+pop+16) = get_reg S64 R12 before /\
    read_at S64 (bytes s) (stack s+pop+24) = get_reg S64 RBX before /\
    rc_framed caller = true /\ frame_link caller parent <> 0%Z /\ backed c before /\
    lf_doomed lf = None /\ saved_locals c lf rest /\
    (forall name pred, lf_at lf <> Enter name pred) /\
    forall m fuel, frame_at (prior parent) c parent (mkLConfig lf rest m fuel) before.

(** A buffered caller reserves a result area before it sends the
    arguments. The saved call identifies the emitted copy instructions.
    The parent frame supplies the older continuation and the bounds
    needed to recover the loan. *)
Definition buffered_site x g n args rs lf l :=
  exists idx tag ch payload reads block eb b pre group post off,
    let ws := Abi.fast_args args in let sy := Abi.module_symbols md in
    let tail := (flat_map source post ++ residual b (pre ++ group :: post))%list in
    let actions := [AOrigin; AReserveResult (Buffer n); AInvoke (TImplementation (fn_name g) tag) (Buffer n) ws;
      AResult (Buffer n) ch; AReleaseResult (Buffer n)] in
    let op := EPlain idx (PAbi actions) in
    lf = mkLFrame (fn x) (lf_store (lc_frame l)) (lf_locals (lc_frame l)) None (Exec (b_label b) tail (b_jump b)) /\
    In x (items md) /\ action x = Instruction block eb off op /\ nth_error (fn_blocks (fn x)) block = Some b /\
    nth_error (Amd64Survives.allocated_blocks (lowered x)) block = Some eb /\ aligned (lowered x) b eb (pre ++ group :: post) /\
    flat_map chosen pre = firstn off (eb_insts eb) /\ chosen group = [op] /\ SelectWindows.real_head tail /\
    In (Call (CTuple rs) (Global (fn_name g)) args) (source group) /\
    Abi.lower_inst sy payload reads (FPlain (Call (CTuple rs) (Global (fn_name g)) args)) = Some (PAbi actions).

(** The callee moves the result address into RAX and restores the
    thread pointer to RDI before it opens its frame. *)
Definition buffer_shift v := set_reg S64 RDI (get_reg S64 RSI v) (set_reg S64 RAX (get_reg S64 RDI v) v).

Definition buffered_case c s f lf pd cs (prior : machine -> Prop) :=
  exists n,
    Abi.return_protocol (fn_ret f) = Some (Buffer n) /\
  exists inner pc parent before l x v ls args rs,
    let rc := context x in let ws := Abi.fast_args args in let sy := Abi.module_symbols md in
    let addr := address_of a pc in let g := call_function inner in
    line_at a (caller_pc s) = Some pc /\
    borrowed c (mkFunctionCall (call_label inner) f (call_arguments inner) (call_memory inner) s) /\
    Abi.lower_function sy (lf_fn lf) = Some (lowered x) /\ allocated_context sy (lf_fn lf) (lowered x) = Some rc /\
    (stack s + 8 + stack_bytes (SelectHomes.stack_words f) < stack (call_machine parent) - 8 - depth rc)%Z /\
    frame_at (prior (call_machine parent)) c (call_machine parent) l before /\
    g = f /\ pd = mkPending (CTuple rs) None /\ lc_callers l = cs /\ lf_fn (lc_frame l) = fn x /\
    borrowed c parent /\ backed c before /\ SelectLocalState.live w md c l before /\ rc_framed rc = true /\
    (0 <= n /\ buffer_bytes n + ResultArea.packet n ws + 8 <= stack_slack)%Z /\
    ResultArea.packet n ws = ResultArea.packet n (Abi.fast_params (fn_params g)) /\
    ResultArea.area_passed rc n ws before v /\ call_machine inner = push_address v addr /\ s = push_address (buffer_shift v) addr /\
    (8 <= stack v)%Z /\
    suspended md (call_machine c) cs (call_machine parent) before ls rc (buffer_shift (call_machine inner)) (buffer_shift (call_machine inner)) /\
    pc = S (start outputs x + S (List.length (ResultArea.area_setup rc n ws))) /\
    (local_objects (lf_fn lf) <> [] -> SelectLocalState.remaining (lf_at lf) <> [] -> SelectRuntime.nested md) /\
    buffered_site x g n args rs lf l.

(** The callee saves the caller's entry machine and the state just
    before the call. Its return restores this particular frame, so
    the caller can in turn use its own saved return address. *)
Fixpoint returns_to c s f cs := match cs with
  | [] => s = call_machine c
  | (lf,pd)::rest => (exists inner caller d resume,
      s = call_machine inner /\ borrowed c inner /\
      (stack (call_machine c) + 8 <= tls s \/ tls s + 24 <= stack s)%Z /\
      pd = mkPending (binding_of caller d) None /\
      SelectResult.compatible_result (fn_ret f) (type_of caller d) /\
      (forall m fuel, direct_saved (call_machine inner) (packet_bytes inner) lf rest m fuel caller d resume) /\
      variadic_func f = false /\
      call_function inner = f /\
      exists parent before ls,
        suspended md (call_machine c) rest parent before ls caller s s /\
        rc_framed caller = true /\ frame_link caller parent <> 0%Z /\
        backed c before /\ lf_doomed lf = None /\ saved_locals c lf rest /\
        forall m fuel, frame_at (returns_to c parent (lf_fn lf) rest) c parent (mkLConfig lf rest m fuel) before)
    \/ (variadic_func f = false /\ adapter_case c s f lf pd rest (fun parent => returns_to c parent (lf_fn lf) rest))
    \/ thunk_case c s f lf pd rest (fun parent => returns_to c parent (lf_fn lf) rest)
    \/ promoted_case c s f lf pd rest (fun parent => returns_to c parent (lf_fn lf) rest)
    \/ buffered_case c s f lf pd rest (fun parent => returns_to c parent (lf_fn lf) rest)
  end.

(** Each nested entry borrows stack space from the same outer call.
    Its first return address belongs to this file even when the
    caller reaches it through a thunk and an adapter. *)
Lemma nested_address c s f cs : returns_to c s f cs -> cs <> [] ->
  exists inner pc, s = call_machine inner /\ borrowed c inner /\
    line_at a (caller_pc s) = Some pc.
Proof.
  destruct cs as [|[lf pd] rest]; [contradiction|]. intros [Direct|[Adapter|[Thunk|[Promoted|Buffered]]]] _.
  - destruct Direct as (inner & caller & d & pc & -> & Loan & _ & _ & _ & Saved & _).
    destruct (direct_window _ _ _ _ _ _ _ _ _ (Saved (call_memory c) 0%Z))
      as (nf & _ & _ & _ & _ & _ & _ & _ & PC & _).
    exists inner,pc. auto.
  - destruct Adapter as (_ & inner & caller & d & pc & parent & before & ls & Eq & Loan & _ & _ & _ & _ & Window & _).
    unfold adapter_window in Window. destruct (Abi.generic_result _) in Window.
    destruct Window as (_ & _ & res & done & ok & exc & finish & last & _ & _ & _ & PC & _).
    exists inner,pc. auto.
  - destruct Thunk as (inner & caller & d & resume & parent & before & ls & entry & mid & outgoing & alloc & pop &
      Eq & Loan & _ & _ & _ & _ & _ & _ & Window & _).
    destruct Window as (res & srcs & done & out & ok & exc & pc & last & exit & _ & _ & _ & _ & PC & _).
    exists inner,pc. auto.
  - destruct Promoted as (inner & caller & d & pc & parent & before & ls & Eq & Loan & _ & _ & _ & _ & _ & Window & _).
    unfold promoted_window in Window. destruct (Abi.generic_result _) in Window.
    destruct Window as (res & done & ok & exc & finish & last & _ & _ & _ & PC & _).
    exists inner,pc. auto.
  - destruct Buffered as (n & _ & inner & pc & parent & before & l & x & v & ls & args & rs & PC & Loan & _).
    exists (mkFunctionCall (call_label inner) f (call_arguments inner) (call_memory inner) s),pc. auto.
Qed.

Definition active_frame c s l u := frame_at (returns_to c s (lf_fn (lc_frame l)) (lc_callers l)) c s l u.

Lemma bounds_at c s l u : active_frame c s l u -> within c s.
Proof.
  intros [_ _ _ _ [ls [Chain _]] _ _]. destruct (chain_bounds _ _ _ _ _ _ Chain) as (A & B & _). now split.
Qed.

Lemma outer_change c s u v : within c s -> mapped v = mapped u -> local_bytes s u v ->
  private_change (call_machine c) u v.
Proof. intros [Hi Lo] Map Bytes p Away. split; [apply Bytes; lia|now rewrite Map]. Qed.

(** A pointer load may introduce a new [[capability]]. Preserving the
    frame requires only that the processor leave the caller's bytes
    and the memory map alone. *)
Lemma keep_frame_metadata c s l u next v : SelectRuntime.metadata_kept w u v ->
  (tls s + 24 <= limit s - stack_slack \/ stack s + 8 <= tls s)%Z -> active_frame c s l u ->
  active md s next v -> lc_callers next = lc_callers l -> mapped v = mapped u ->
  lf_fn (lc_frame next) = lf_fn (lc_frame l) -> local_bytes s u v -> active_frame c s next v.
Proof.
  intros Metadata Apart State Active CS Map Fn Bytes.
  destruct State as [(pl0 & rc0 & Plan & Ctx & Body) Paid Area Slots [ls [Chain Callers]] Links Cont Align Limit Origin].
  constructor; try assumption.
  - now rewrite Fn,CS.
  - rewrite Fn. intros pl rc P C. destruct (Area pl rc P C) as [A B D E F G Access H I].
    constructor; try assumption. intros p Hx. unfold accessible. rewrite Map. now apply Access.
  - rewrite Fn. intros pl rc n k d f pm P C InT Occ. destruct (Slots pl rc n k d P C InT Occ).
    constructor; try assumption. unfold accessible. now rewrite Map.
  - rewrite CS. exists ls. split.
    + eapply higher_chain; [exact Chain|]. intros. apply Bytes. lia.
    + eapply SelectSuspended.keep_callers; [exact Chain|exact Callers|]. intros. apply Bytes. lia.
  - apply (keep_nodes_metadata _ _ _ _ _ Metadata Links).
    intros p o x Node X. destruct (Links _ _ Node) as (Hi & _). apply Bytes. lia.
  - now rewrite Fn,CS.
  - rewrite <- Limit. apply read_at_agree. intros i I. cbn in I. apply Bytes.
    lia.
  - rewrite Fn. intros pl rc f P C Frame. unfold f in *. rewrite Plan in P. injection P as <-.
    rewrite Ctx in C. injection C as <-. destruct (Origin _ _ Plan Ctx Frame) as (which & Kind & At).
    exists which. split; [exact Kind|]. rewrite At. f_equal. symmetry. apply read_at_agree. intros i I. cbn in I.
    apply Bytes. right. right. rewrite (frame_top _ _ _ (body_frame _ _ _ _ _ Body)),Frame.
    pose proof (Area _ _ Plan Ctx) as Room. pose proof (proj1 (exit_link _ _ _ Room Frame)) as Range.
    pose proof (exit_low _ _ _ Room) as Low. split; [|lia]. intro Eq.
    assert (NZ : top_link s s <> 0%Z) by (unfold frame_link,at_slot in Eq; lia).
    pose proof (proj1 (Links _ _ (SelectRuntime.current u _ _ NZ))). unfold frame_link,at_slot in Eq. lia.
Qed.

Lemma keep_frame_local c s l u next v : SelectRuntime.ready w md c -> active_frame c s l u ->
  active md s next v -> lc_callers next = lc_callers l -> mapped v = mapped u ->
  lf_fn (lc_frame next) = lf_fn (lc_frame l) -> local_bytes s u v -> active_frame c s next v.
Proof.
  intros Ready State Active CS Map Fn Bytes.
  destruct (suspended_at _ _ _ _ State) as (ls & Chain & _).
  apply (keep_frame_metadata c s l u next v); try assumption.
  - apply (SelectRetained.private_metadata _ _ _ _ _ Ready).
    exact (outer_change c s u v (bounds_at _ _ _ _ State) Map Bytes).
  - exact (limit_apart _ _ _ _ _ _ _ Ready Chain).
Qed.

Lemma keep_frame c s l u next v : SelectRuntime.ready w md c -> active_frame c s l u ->
  active md s next v -> private_effect s l u next v -> active_frame c s next v.
Proof.
  intros Ready State Active (_ & CS & _ & Map & Fn & Bytes).
  eapply keep_frame_local; eassumption.
Qed.

Lemma keep_locals c s l u next v : active_frame c s l u -> active md s next v -> SelectLocalState.live w md c l u ->
  (forall b, lf_at (lc_frame l) <> Enter b None) -> (forall b, lf_at (lc_frame next) <> Enter b None) ->
  private_effect s l u next v -> preserves_locals lo s l u next v -> SelectLocalState.live w md c next v.
Proof.
  intros State After Live First Last Effect Keep.
  eapply SelectLocalKeep.private_live; [exact Live|exact (here _ _ _ _ State)|exact After|exact (area _ _ _ _ State)|exact First|exact Last|exact (proj1 Effect)|exact (proj1 (proj2 Effect))|exact (proj1 (proj2 (proj2 (proj2 (proj2 Effect)))))|exact Keep].
Qed.

(** An internal call pushes a return address and leaves its caller
    on the stack. All calls share the memory map and thread record
    that the outer caller supplied. *)
Definition incoming_frame c inner cs fuel :=
  let s := call_machine inner in let f := call_function inner in
  SelectLocalState.entry_credit w md c s f cs /\
  ((inner = c /\ cs = [] /\ fuel = (-1)%Z) \/
  ((fuel < 0)%Z /\ borrowed c inner /\ (exists pc, line_at a (caller_pc s) = Some pc) /\
    (exists ls, chain md (call_machine c) cs s s ls /\ Forall2 (SelectSuspended.caller md rt s) cs ls) /\
    callers_linked w (call_machine c) s s /\ returns_to c s f cs /\
    (limit s - stack_slack + 8 <= stack s)%Z /\ (stack s mod 16 = 8)%Z /\
    ((forall i, In (LocStack i) (inputs f) -> (0 <= i)%Z) /\
     (forall pl rc, Abi.lower_function (Abi.module_symbols md) f = Some pl ->
       allocated_context (Abi.module_symbols md) f pl = Some rc -> (depth rc + 8 <= stack s)%Z)) /\
    packet_at f (call_arguments inner) (SelectWire.direct_args md f) s /\
    cs <> [] /\ List.length (call_arguments inner) = List.length (fn_params f))).

Definition spill_pending c l rc d pop u :=
  SelectForwardWindow.vacant (lf_fn (lc_frame l)) (lf_at (lc_frame l)) /\
  exists n pl s e, d = Some n /\ Abi.lower_function (Abi.module_symbols md) (lf_fn (lc_frame l)) = Some pl /\
    allocated_context (Abi.module_symbols md) (lf_fn (lc_frame l)) pl = Some rc /\
    nm_find n (rc_reg rc) = None /\ slot (rc_cx rc) (KTmp n) = Some e /\
    (exists k, In (n,k) (pm_temps (lo_place lo (lf_fn (lc_frame l)))) /\ pm_home (lo_place lo (lf_fn (lc_frame l))) n = HSlot e) /\
    (forall cap, lf_store (lc_frame l) (HSlot e) <> CCap cap) /\ within c s /\
    forall h, let t := released pop h u in get_reg S64 RAX t = 0%Z /\ frame rc s t /\ slot_ok rc s t e /\
      forall g, active_frame c s l (SelectResult.install_slot s e g t).

(** A variadic function receives one pointer that the caller did
    not write in the source program. The adapter adds a pointer to
    the [[snapshot]] after the last named argument. *)
Definition promoted_entry c inner f first st cs fuel pc u :=
  let body := SelectHomes.private_body f in
  let xs := call_arguments inner in let s := call_machine inner in
  let src := SelectRetained.body_sources f in let e := bindings body xs in
  SelectLocalState.entry_credit w md c s f cs /\
  call_function inner = body /\ variadic_func f = true /\ cs <> [] /\ (fuel < 0)%Z /\
  (exists bs, fn_blocks f = first::bs) /\ (local_objects f <> [] -> SelectRuntime.nested md) /\
  Forall2 (fun p x => word_at_class (fst p) x = Some x) (Abi.body_params f) xs /\
  loaded (lo_place lo f) e st /\ packet_at body xs src s /\ borrowed c inner /\
  (exists ls, chain md (call_machine c) cs s s ls /\ Forall2 (SelectSuspended.caller md rt s) cs ls) /\
  callers_linked w (call_machine c) s s /\ returns_to c s f cs /\
  (limit s - stack_slack + 8 <= stack s)%Z /\ (stack s mod 16 = 8)%Z /\
  (forall i, In (LocStack i) (inputs body) -> (0 <= i)%Z) /\
  exists x im, In x (items md) /\ fn x = f /\ pc = start outputs x /\
    (depth (context x) + 8 <= stack s)%Z /\
    SelectHomes.body_image f (lowered x) (context x) = Some im /\
    st = SelectHomes.seed rt inner im (lo_place lo f) src e /\
    ((action x = Entry /\ u = s) \/
     (action x = PrivateEntry /\ exists rs,
       SelectInstall.shim_regs body SelectInstall.Original (shim f (lowered x) (context x)) = Some rs /\
       SelectInstall.before_setup rt inner rs u)).

Definition pending_moves c l u rc pop d := match d with
  | General (SelectResult.Plain dest) =>
      (forall h, pending_result (fun v => exists s, active_frame c s l v) rc dest (released pop h u)) \/
      spill_pending c l rc dest pop u
  | General (SelectResult.Pair _) => False
  | Longs x y => forall h, let t := released pop h u in get_reg S64 RAX t = 0%Z /\
    forall g, exists mid v, moves a c lo l (SelectCall.tested g t) (rstore_key rc "rdx" (KTmp x)) mid /\
      get_reg S64 RCX mid = get_reg S64 RCX t /\
      moves a c lo l mid (rstore_key rc "rcx" (KTmp y)) v /\
      backed c v /\ (exists s, active_frame c s l v) /\ SelectRetained.resident w md c l v /\ SelectLocalState.live w md c l v
  | Lane p n => forall h, let t := released pop h u in get_reg S64 RAX t = 0%Z /\
    forall g, exists v, moves a c lo l (extracted p g t) (rstore_key rc "rax" (KTmp n)) v /\
      backed c v /\ (exists s, active_frame c s l v) /\ SelectRetained.resident w md c l v /\ SelectLocalState.live w md c l v
  end.

(** At a nested private entry, the shim may load RSI and RAX after
    the call pushes its return address. We compare the resulting
    machine with one that received those words before the push.
    [SelectInstall.before_setup] with [SelectInstall.Original] fixes
    the bytes, mapping, XMM bits and every 64-bit register value.
    It leaves flags, the x87 stack and bits above the low 64 bits of
    each integer register unconstrained. The site fixes the program
    counter separately. *)
Inductive phase c : lconfig -> nat -> machine -> Prop :=
| arriving inner fr st cs fuel pc u : call_frame (call_function inner) (call_arguments inner) = Some fr ->
    loaded (lo_place lo (call_function inner)) (fr_env fr) st ->
    (match cs with
     | [] => st = SelectHomes.initial_store rt (Abi.module_symbols md) inner (fr_env fr)
     | _::_ => SelectWire.direct_seed rt md inner (fr_env fr) st end) ->
    incoming_frame c inner cs fuel ->
    (exists x, In x (items md) /\ pc = start outputs x /\
      match action x with
      | Entry => u = call_machine inner /\ (has_private_entry (Amd64Survives.entry_plan (fn x) (lowered x)) = true ->
          (inner = c /\ cs = [] /\ fuel = (-1)%Z) \/
          (cs <> [] /\ shim (fn x) (lowered x) (context x) = [label (private_label (cx_name (rc_cx (context x))))]))
      | PrivateEntry => match cs with
        | [] => exists rs, SelectInstall.shim_regs (fn x) SelectInstall.Original
          (shim (fn x) (lowered x) (context x)) = Some rs /\ SelectInstall.before_setup rt inner rs u
        | _::_ => SelectInstall.before_setup rt inner SelectInstall.Original u end
      | _ => False end) ->
    phase c (mkLConfig (placed fr st) cs (call_memory inner) fuel) pc u
| running l pc u : frame_ready l -> (exists s, active_frame c s l u) -> item_start outputs md pc -> phase c l pc u
| resuming l pc u rc d : resume_suffix pc ->
    (frame_ready l /\ exists pop, (0 <= pop <= stack_slack - 16)%Z /\
      channel_window (lc_frame l) (lc_callers l) rc (channels_of d) pop pc /\
      pending_moves c l u rc pop d) ->
    (forall name pred, lf_at (lc_frame l) <> Enter name pred) -> phase c l pc u
| promoted inner f first st cs fuel pc u : promoted_entry c inner f first st cs fuel pc u ->
    phase c (entry_state f st first cs (call_memory inner) fuel) pc u.

Definition program_ok := validated md /\ plain_module md /\ no_dropped_reads md /\ program_environment md ge.

Definition pair_pending c l rc d pop u :=
  In (d,P) (pm_temps (lo_place lo (lf_fn (lc_frame l)))) /\ (
  (forall h, SelectResult.pending_pointer (fun s off v => active_frame c s l v /\
    pm_lower (lo_place lo (lf_fn (lc_frame l))) d = HSlot off) c rc d (released pop h u)) \/
  exists s e off, nm_find d (rc_reg rc) = None /\ slot (rc_cx rc) (KTmp d) = Some e /\
    slot (rc_cx rc) (KLower (KTmp d)) = Some off /\ pm_lower (lo_place lo (lf_fn (lc_frame l))) d = HSlot off /\
    pm_home (lo_place lo (lf_fn (lc_frame l))) d = HSlot e /\
    (forall cap, lf_store (lc_frame l) (HSlot e) <> CCap cap) /\ within c s /\
    forall h, let t := released pop h u in get_reg S64 RAX t = 0%Z /\ frame rc s t /\ slot_ok rc s t e /\ slot_ok rc s t off /\
      forall g, active_frame c s l (SelectResult.install_pair s e off g t)).

Lemma pair_local rc s t e off g : frame rc s t -> slot_ok rc s t e -> slot_ok rc s t off ->
  local_bytes s t (SelectResult.install_pair s e off g t).
Proof.
  intros Frame First [Range _ _ _ Limit _ _ Sep] p Away.
  rewrite <- (private_slot _ _ _ _ (get_reg S64 RDX t) First Frame p Away).
  rewrite (frame_top _ _ _ Frame) in Away. apply write_bytes_outside. cbn.
  unfold stack_slack in Away. destruct (rc_framed rc); unfold at_slot in *; [specialize (Sep eq_refl)|]; lia.
Qed.

(** Only a pointer return can leave a lower in RCX. The caller must
    install it before it reaches an ordinary instruction boundary. *)
Inductive pointer_phase c l pc u d : Prop :=
| resuming_pointer rc pop :
    resume_suffix pc -> frame_ready l -> (0 <= pop <= stack_slack - 16)%Z ->
    SelectForwardWindow.vacant (lf_fn (lc_frame l)) (lf_at (lc_frame l)) ->
    channel_window (lc_frame l) (lc_callers l) rc (SelectResult.pointer_channel d) pop pc ->
    (exists pl, Abi.lower_function (Abi.module_symbols md) (lf_fn (lc_frame l)) = Some pl /\
      allocated_context (Abi.module_symbols md) (lf_fn (lc_frame l)) pl = Some rc) ->
    pair_pending c l rc d pop u -> pointer_phase c l pc u d.

Definition phase_at skip c l pc u := match skip with
  | [] => phase c l pc u
  | [d] => pointer_phase c l pc u d
  | _ => False end.

Context (allow_locals : bool).
(** With [allow_locals] set to false, only the active frame can use the
    reserved space. With it set to true, we account for every frame's
    local objects by identity. The rest of the reservation stays free. *)
Definition balance c fr (cs : list (lframe * Semantics.pending)) m :=
  if allow_locals then SelectBank.spare w c (lf_locals fr ++ flat_map (fun p => lf_locals (fst p)) cs) m
  else Forall (fun p => local_objects (lf_fn (fst p)) = [] /\ lf_locals (fst p) = []) cs /\
    SelectBank.base_spare w c (lf_locals fr) m.

Lemma balance_base c fr cs m : balance c fr cs m ->
  SelectBank.base_spare w c (lf_locals fr ++ flat_map (fun p => lf_locals (fst p)) cs) m.
Proof.
  unfold balance. destruct allow_locals; intros Bank H S n N Free.
  - apply (Bank H S _ n (Z.le_refl _) N). now destruct (SelectRuntime.local_space w).
  - destruct (proj2 Bank H S n N Free) as (Pos & Mod & End & Bound & Clear).
    repeat split; try assumption. intros x X i r At Life. destruct (Clear x X i r At Life) as [Member|Outside]; [|now right].
    left. rewrite map_app. apply in_or_app. now left.
Qed.

(** A cut needs both the execution that arrived there and the facts
    that let the validator replay it. A service call changes both
    predicates, but leaves the machine and stack fields alone. *)
Record inv_using (paths : lconfig -> lconfig -> Prop) (replayed : function_call -> lconfig -> Prop)
    (sites : function_call -> Prop) skip c l pc u : Prop := {
  prepared_using : SelectRuntime.ready w md c;
  external_using : returns_outside a c /\ sites c;
  origin_using : exists entry, label_pc (output_lines outputs) (call_label c) = Some entry;
  path_using : SelectLiveness.reached_by paths md c l;
  replay_state_using : replayed c l;
  mapping_using : backed c u;
  state_using : phase_at skip c l pc u;
  roots_using : SelectRetained.resident_with skip w md c l u;
  checked_program_using : program_ok;
  local_state_using : SelectLocalState.live w md c l u;
  bank_using : balance c (lc_frame l) (lc_callers l) (lc_mem l)
}.

Local Abbreviation ordinary := (OpenLocated.open_lreachable LinkedIR.E_boundary ge lo).
Definition inv_with := inv_using ordinary (LocatedReplay.replay md ge).
Definition Build_inv_with := Build_inv_using ordinary (LocatedReplay.replay md ge).
Definition prepared_with := prepared_using ordinary (LocatedReplay.replay md ge).
Definition external_with := external_using ordinary (LocatedReplay.replay md ge).
Definition origin_with := origin_using ordinary (LocatedReplay.replay md ge).
Definition path_with := path_using ordinary (LocatedReplay.replay md ge).
Definition replay_state_with := replay_state_using ordinary (LocatedReplay.replay md ge).
Definition mapping_with := mapping_using ordinary (LocatedReplay.replay md ge).
Definition state_with := state_using ordinary (LocatedReplay.replay md ge).
Definition roots_with := roots_using ordinary (LocatedReplay.replay md ge).
Definition checked_program_with := checked_program_using ordinary (LocatedReplay.replay md ge).
Definition local_state_with := local_state_using ordinary (LocatedReplay.replay md ge).
Definition bank_with := bank_using ordinary (LocatedReplay.replay md ge).

(** For a single file the runtime answers each call whose target
    lies outside that file. The file proofs use this test throughout. *)
Definition inv_at := inv_with (fun c => SelectRuntime.sites_for w md c a).
Definition Build_inv_at := Build_inv_with (fun c => SelectRuntime.sites_for w md c a).
Definition prepared := prepared_with (fun c => SelectRuntime.sites_for w md c a).
Definition external := external_with (fun c => SelectRuntime.sites_for w md c a).
Definition origin := origin_with (fun c => SelectRuntime.sites_for w md c a).
Definition path := path_with (fun c => SelectRuntime.sites_for w md c a).
Definition replay_state := replay_state_with (fun c => SelectRuntime.sites_for w md c a).
Definition mapping := mapping_with (fun c => SelectRuntime.sites_for w md c a).
Definition state := state_with (fun c => SelectRuntime.sites_for w md c a).
Definition roots := roots_with (fun c => SelectRuntime.sites_for w md c a).
Definition checked_program := checked_program_with (fun c => SelectRuntime.sites_for w md c a).
Definition local_state := local_state_with (fun c => SelectRuntime.sites_for w md c a).
Arguments path {skip} c l pc u _.
Definition inv := inv_at [].
Definition inv_at_by (mode : routing a) := inv_with (services mode w md).
Definition inv_by (mode : routing a) := inv_at_by mode [].

(** A fused instruction can include several IR steps. Each step can
    change bytes, but leaves every object's identity and bounds intact. *)
Lemma replay_one c l next : program_ok -> SelectRuntime.ready w md c -> LocatedReplay.replay md ge c l ->
  lstep ge lo l next -> m_regions (lc_mem next) = m_regions (lc_mem l) -> LocatedReplay.replay md ge c next.
Proof.
  intros (V & Plain & Reads & Env) Ready Replay Step Same.
  exact (proj1 (LocatedReplay.replay_same _ _ _ _ _ _ V Plain Reads Env Ready Replay Step Same)).
Qed.

Lemma replay_pop c l next K locals : program_ok -> SelectRuntime.ready w md c -> LocatedReplay.replay md ge c l ->
  lstep ge lo l next -> invalidate_locals locals (lc_mem l) = Some (lc_mem next) ->
  SelectReleaseLocals.released_locals K (lc_mem l) (lc_mem next) -> LocatedReplay.replay md ge c next.
Proof.
  intros (Valid & Plain & Keep & Env) Ready Before Step Pop Gone.
  eapply LocatedReplay.replay_step; [exact Valid|exact Plain|exact Keep|exact Env|exact Ready|exact Before|exact Step| | |].
  - exact (Identity.region_ids_persists _ _ (proj1 (Machine.invalidate_locals_kept _ _ _ Pop)) (Identity.invalidate_locals_ids _ _ _ Pop)).
  - exact (SelectReleaseLocals.fit_after _ _ _ Gone (proj1 Before)).
  - intros i r Found. destruct (proj1 (Machine.invalidate_locals_kept _ _ _ Pop) _ _ Found) as (o & Was & [->|[_ ->]]);
      [exact (proj1 (proj2 Before) _ _ Was)|reflexivity].
Qed.

Lemma replay_local c l next results : program_ok -> SelectRuntime.ready w md c -> LocatedReplay.replay md ge c l ->
  local_path ge lo results l next -> LocatedReplay.replay md ge c next.
Proof.
  intros Program Ready Replay Path. revert Replay.
  induction Path as [x y (Step & _ & Same & _)|x|x y z _ A _ B]; auto.
  intro Old. exact (replay_one _ _ _ Program Ready Old Step Same).
Qed.

Local Open Scope Z_scope.
(** A private instruction can only change words in the youngest row.
    The return sequence uses this fact too, with the stack pointer
    restored before the caller writes its result. *)
Lemma local_map_by c inner s l u v t pl rc K :
  let f := lf_fn (lc_frame l) in let sy := Abi.module_symbols md in
  stack (call_machine inner) <= stack (call_machine c) -> tls (call_machine inner) = tls (call_machine c) ->
  callers_linked w (call_machine inner) s u -> SelectRetained.preservation w md c ->
  SelectRuntime.origin_links w rt -> validated md -> In (IFunc f) md ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  active_frame inner s l v -> frame rc s t -> bytes t = bytes u -> local_bytes s u v -> mapped v = mapped u ->
  SelectRuntime.metadata_kept w (call_machine c) u -> SelectRuntime.metadata_kept w u v ->
  SelectAuxPrivate.preserves_arrays w (call_machine c) K (lc_mem l) s f pl rc u v ->
  keeps_ordinary w K (lc_mem l) rc s u v (Amd64Survives.entry_plan f pl) -> mapped_slots w (call_machine c) K (lc_mem l) u ->
  mapped_slots w (call_machine c) K (lc_mem l) v.
Proof.
  intros f sy Low Thread Links Preserve Origins Valid Fn Plan Ctx State Frame Bytes Local Map Init Meta Arrays Update (Outer & Words & Scan).
  destruct (suspended_at _ _ _ _ State) as (ls & Chain & _).
  pose proof (eq_trans (proj2 (proj2 (chain_bounds _ _ _ _ _ _ Chain))) Thread) as TLS.
  destruct (here _ _ _ _ State) as (q & r & Lower & Alloc & Body).
  unfold f,sy in *. rewrite Plan in Lower. injection Lower as <-. rewrite Ctx in Alloc. injection Alloc as <-.
  pose proof (body_frame _ _ _ _ _ Body) as After. pose proof (area _ _ _ _ State _ _ Plan Ctx) as Area.
  assert (NZ : rc_framed rc = true -> frame_link rc s <> 0).
  { intro H. pose proof (proj1 (exit_link _ _ _ Area H)). pose proof (exit_low _ _ _ Area). unfold frame_link,at_slot. lia. }
  apply (frame_words _ _ _ _ _ _ _ _ TLS Frame Bytes NZ) in Words as [Row Tail].
  apply (SelectAuxRow.frame_arrays _ _ _ _ _ _ _ _ TLS Frame Bytes NZ) in Scan as [Young Older].
  assert (Same : rc_framed rc = true -> SelectRuntime.word_at v (frame_link rc s+8) = SelectRuntime.word_at u (frame_link rc s+8)).
    { intro H. apply read_at_agree. intros i I. cbn in I. apply Local. right. right.
      replace (top_link s u) with (top_link s t) by (unfold top_link; now rewrite Bytes).
      rewrite (frame_top _ _ _ Frame),H. split; [|lia]. intro Eq.
      assert (Nonzero : top_link s s <> 0) by (rewrite <- Eq; exact (NZ H)).
      pose proof (proj1 (Links _ _ (SelectRuntime.current u _ _ Nonzero))).
      pose proof (proj1 (exit_link _ _ _ Area H)). unfold frame_link,at_slot in Eq. lia. }
  assert (Loaded : rc_framed rc = true -> SelectMapOrigin.loaded w u (SelectRuntime.word_at u (frame_link rc s+8))
    (Amd64Survives.entry_plan (lf_fn (lc_frame l)) pl)).
  { intro H. destruct (current_origin _ _ _ _ State _ _ Plan Ctx H) as (which & Kind & Addr).
    rewrite (Same H) in Addr. eapply SelectMapOrigin.loaded_origin_by; eassumption. }
  split; [unfold outer_mapped; now rewrite Map|]. split.
  2: { apply (SelectAuxRow.frame_arrays _ _ _ _ _ _ _ _ TLS After eq_refl NZ). split.
       - intro H. rewrite (Same H). exact (Arrays H _ (Loaded H) (Young H)).
       - eapply SelectAuxRow.arrays_above with (floor:=stack s+8); [|exact Older| |intros; apply Local; lia|exact Map|exact Meta].
         + pose proof (proj1 (chain_bounds _ _ _ _ _ _ Chain)). lia.
         + intros p o Path. destruct (Links _ _ Path) as (Lo & _ & List & _). auto. }
  apply (frame_words _ _ _ _ _ _ _ _ TLS After eq_refl NZ). split.
  - intro H. unfold row_words. rewrite (Same H).
    exact (private_row _ _ _ _ _ _ _ _ _ _ _ Valid Fn Plan Ctx (Loaded H) Meta Update (Row H)).
  - eapply words_above with (floor:=stack s+8); [exact Tail| |intros; apply Local; lia|exact Meta| |auto].
    + intros p o Path. destruct (Links _ _ Path) as (Lo & _ & List & _). auto.
    + intros x obj Keep At. split; [exact Keep|now exists obj].
Qed.

(** A fixed call uses the same machine for the public and private entries.
    Its entry contract lets us recover the links before the write. *)
Lemma local_map c s l u v t pl rc K :
  let f := lf_fn (lc_frame l) in let sy := Abi.module_symbols md in
  SelectRuntime.ready w md c -> SelectRuntime.origin_links w rt -> validated md -> In (IFunc f) md ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  active_frame c s l v -> frame rc s t -> bytes t = bytes u -> local_bytes s u v -> mapped v = mapped u ->
  SelectRuntime.metadata_kept w (call_machine c) u -> SelectRuntime.metadata_kept w u v ->
  SelectAuxPrivate.preserves_arrays w (call_machine c) K (lc_mem l) s f pl rc u v ->
  keeps_ordinary w K (lc_mem l) rc s u v (Amd64Survives.entry_plan f pl) -> mapped_slots w (call_machine c) K (lc_mem l) u ->
  mapped_slots w (call_machine c) K (lc_mem l) v.
Proof.
  intros f sy Ready Origins Valid Fn Plan Ctx State Frame Bytes Local Map.
  refine (local_map_by c c s l u v t pl rc K (Z.le_refl _) eq_refl _
    (SelectRetained.fixed_preservation _ _ _ Ready) Origins Valid Fn Plan Ctx State Frame Bytes Local Map).
  eapply keep_links; [exact Ready|exact (links _ _ _ _ State)| |intros; symmetry; apply Local; lia].
  intros x Away. destruct (outer_change _ _ _ _ (bounds_at _ _ _ _ State) Map Local x Away). now split.
Qed.

Local Close Scope Z_scope.

(** A private write cannot change the heap or the free singleton.
    The instruction proof shows which slots hold the pointers that
    the next instruction and the suspended callers will need. *)
Lemma change_roots skip c l u next v : SelectRuntime.ready w md c ->
  SelectRetained.resident_with skip w md c l u -> lc_mem next = lc_mem l -> mapped v = mapped u -> private_change (call_machine c) u v ->
  lf_fn (lc_frame next) = lf_fn (lc_frame l) -> lf_locals (lc_frame next) = lf_locals (lc_frame l) ->
  (forall K ro, SelectRuntime.metadata_kept w u v -> SelectLocalHomes.local_homes w md c l u K ro ->
    SelectLocalHomes.local_homes w md c next v K ro) ->
  (forall K ro, SelectRuntime.metadata_kept w u v -> SelectRetained.current_demands skip w md c l u K ro ->
    SelectRetained.caller_demands w md c l u K ro -> SelectRuntime.metadata_kept w (call_machine c) u ->
    mapped_slots w (call_machine c) K (lc_mem l) u -> mapped_slots w (call_machine c) K (lc_mem next) v /\
    SelectRetained.current_demands [] w md c next v K ro /\ SelectRetained.caller_demands w md c next v K ro) ->
  SelectRetained.resident w md c next v.
Proof.
  intros Ready (K & ro & arrays & Old & [Apart Homes] & Cells & Parents & Words & Free) Mem Map Private Fn Locals Local Update.
  destruct (SelectRetained.retained_change _ _ _ _ _ _ _ _ _ Ready Old Map Private)
    as [Hist Locks Caches Heap Data Meta Shadows Saved].
  assert (Keep : SelectRuntime.metadata_kept w u v).
  { exact (SelectRetained.private_metadata _ _ _ _ _ Ready Private). }
  destruct (Update K ro Keep Cells Parents (SelectRetained.metadata_at _ _ _ _ _ _ _ _ Old) Words) as (Next & Current & Waiting).
  exists K,ro,arrays. split; [constructor; try rewrite Mem; try assumption|].
  split; [split; [unfold SelectRetained.excludes_locals; now rewrite Fn,Locals|now apply Local]|].
  split; [exact Current|]. split; [exact Waiting|]. split; [exact Next|].
  exact (eq_trans (proj2 (SelectRuntime.private_stable _ _ _ Ready _ _ _ (SelectRetained.history_at _ _ _ _ _ _ _ _ Old) Private)) Free).
Qed.

Lemma in_body c l v K ro : (forall b, lf_at (lc_frame l) <> Enter b None) ->
  (SelectRetained.active_demands w md c l v K ro <->
    SelectRetained.demands w md K (lc_mem l) ro v (lc_frame l) (get_reg S64 RBP v) []) /\
  (SelectRetained.caller_demands w md c l v K ro <-> SelectRetained.suspended_demands w md c l v K ro).
Proof.
  intro Body. unfold SelectRetained.active_demands,SelectRetained.caller_demands.
  destruct (lf_at _) as [|b [p|]|]; try tauto. now elim (Body b eq_refl).
Qed.

(** The frame layout depends on which function owns the slot. A caller
    can establish that fact even after an unnamed service returns. *)
Lemma private_roots_except_aux_member c s l u next v : SelectRuntime.ready w md c -> active_frame c s l u -> active md s next v ->
  SelectRetained.resident w md c l u -> private_effect s l u next v ->
  lf_locals (lc_frame next) = lf_locals (lc_frame l) ->
  (forall b, lf_at (lc_frame l) <> Enter b None) -> (forall b, lf_at (lc_frame next) <> Enter b None) ->
  SelectRuntime.origin_links w rt -> program_ok -> In (IFunc (lf_fn (lc_frame l))) md ->
  SelectLocalState.live w md c l u ->
  (forall pl rc, let f := lf_fn (lc_frame l) in Abi.lower_function (Abi.module_symbols md) f = Some pl ->
    allocated_context (Abi.module_symbols md) f pl = Some rc -> SelectLocalKeep.local_words rc (allocated_placement f pl rc) s u v) ->
  (forall K ro pl rc, let f := lf_fn (lc_frame l) in
    Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
    SelectRuntime.metadata_kept w u v -> get_reg S64 RBP u = (stack s-8)%Z -> SelectRetained.body_demands w md l u K ro ->
    keeps_row w K (lc_mem l) rc s u v) ->
  (forall K ro, SelectRuntime.metadata_kept w u v ->
    SelectRetained.body_demands w md l u K ro -> SelectRetained.body_demands w md next v K ro) ->
  SelectRetained.resident w md c next v.
Proof.
  intros Ready State After Roots (Mem & CS & _ & Map & Fn & Bytes) Locals First Last Origins (Valid & Plain & Reads & Env) Member Alive Kept Row Update.
  eapply change_roots; [exact Ready|exact Roots|exact Mem|exact Map|exact (outer_change _ _ _ _ (bounds_at _ _ _ _ State) Map Bytes)|exact Fn|exact Locals| |].
  { intros K ro Meta Homes. destruct (local_objects (lf_fn (lc_frame l))) eqn:Empty.
    - apply SelectLocalHomes.absent. now rewrite Fn.
    - refine (SelectLocalHomes.keep_homes _ _ _ _ _ _ _ _ _ _ _ s (SelectLocalState.active_base _ _ _ _ (here _ _ _ _ State))
        (SelectLocalState.active_base _ _ _ _ After) Homes Fn Locals _ _ _).
      + intros pl rc P C _.
        exact (conj (area _ _ _ _ State _ _ P C) (Kept _ _ P C)).
      + intros. now rewrite Mem.
      + intros lw cap Old. rewrite Mem. eapply SelectRetained.home_change; [exact Old|reflexivity|auto|auto|auto|exact Meta]. }
  intros K ro Meta [Active Forward] Waiting Init Words. destruct (in_body c l u K ro First) as [A B]. destruct (in_body c next v K ro Last) as [C D].
  split.
  { destruct (here _ _ _ _ State) as (pl & rc & Plan & Ctx & Body).
    pose proof (body_frame _ _ _ _ _ Body) as Before.
    pose proof (keep_frame_local _ _ _ _ _ _ Ready State After CS Map Fn Bytes) as New.
    refine (local_map _ _ _ _ _ _ pl rc _ Ready Origins Valid _ _ _ New Before eq_refl Bytes Map Init Meta _ _ _).
    - now rewrite Fn.
    - now rewrite Fn.
    - now rewrite Fn.
    - rewrite Fn. eapply SelectAuxPrivate.private_arrays; [exact Valid|exact Member|exact Plan|exact Ctx|exact Meta|exact Map| |exact (area _ _ _ _ State _ _ Plan Ctx)|].
      + eapply SelectAuxPrivate.live_headers; [exact Alive|exact (here _ _ _ _ State)|exact First|exact Plan|exact Ctx].
      + exact (Kept pl rc Plan Ctx).
    - rewrite Mem. intros d _. exact (Row K ro _ _ Plan Ctx Meta (proj1 Before) (conj (proj1 A Active) Forward) d).
    - now rewrite Mem. }
  destruct (Update K ro Meta (conj (proj1 A Active) Forward)) as [Live Saved].
  split; [exact (conj (proj2 C Live) Saved)|apply D].
  destruct (suspended_at _ _ _ _ State) as (ls & Chain & Count).
  eapply local_callers; [exact Chain|exact Count| |exact (here _ _ _ _ State)|exact After|exact CS|now rewrite Mem|rewrite Mem; apply SelectRetained.same_rows|exact Bytes|exact Meta|now apply B].
  eapply higher_chain; [exact Chain|]. intros. apply Bytes. lia.
Qed.

Lemma private_roots_except_aux c s l u next v : SelectRuntime.ready w md c -> active_frame c s l u -> active md s next v ->
  SelectRetained.resident w md c l u -> private_effect s l u next v ->
  lf_locals (lc_frame next) = lf_locals (lc_frame l) ->
  (forall b, lf_at (lc_frame l) <> Enter b None) -> (forall b, lf_at (lc_frame next) <> Enter b None) ->
  SelectRuntime.origin_links w rt -> program_ok -> reached md ge c l ->
  SelectLocalState.live w md c l u ->
  (forall pl rc, let f := lf_fn (lc_frame l) in Abi.lower_function (Abi.module_symbols md) f = Some pl ->
    allocated_context (Abi.module_symbols md) f pl = Some rc -> SelectLocalKeep.local_words rc (allocated_placement f pl rc) s u v) ->
  (forall K ro pl rc, let f := lf_fn (lc_frame l) in
    Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
    SelectRuntime.metadata_kept w u v -> get_reg S64 RBP u = (stack s-8)%Z -> SelectRetained.body_demands w md l u K ro ->
    keeps_row w K (lc_mem l) rc s u v) ->
  (forall K ro, SelectRuntime.metadata_kept w u v ->
    SelectRetained.body_demands w md l u K ro -> SelectRetained.body_demands w md next v K ro) ->
  SelectRetained.resident w md c next v.
Proof.
  intros Ready State After Roots Effect Locals First Last Origins Program Path.
  refine (private_roots_except_aux_member _ _ _ _ _ _ Ready State After Roots Effect Locals First Last Origins Program _).
  destruct Program as (V & Plain & Reads & Env). exact (proj1 (reached_ready _ _ _ _ _ V Plain Reads Env Ready Path)).
Qed.

Lemma private_roots c s l u next v : SelectRuntime.ready w md c -> active_frame c s l u -> active md s next v ->
  SelectRetained.resident w md c l u -> private_effect s l u next v ->
  lf_locals (lc_frame next) = lf_locals (lc_frame l) ->
  (forall b, lf_at (lc_frame l) <> Enter b None) -> (forall b, lf_at (lc_frame next) <> Enter b None) ->
  SelectRuntime.origin_links w rt -> program_ok -> reached md ge c l ->
  SelectLocalState.live w md c l u -> untouched_words (lo_place lo (lf_fn (lc_frame l))) s u v ->
  (forall K ro pl rc, let f := lf_fn (lc_frame l) in
    Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
    SelectRuntime.metadata_kept w u v -> get_reg S64 RBP u = (stack s-8)%Z -> SelectRetained.body_demands w md l u K ro ->
    keeps_row w K (lc_mem l) rc s u v) ->
  (forall K ro, SelectRuntime.metadata_kept w u v ->
    SelectRetained.body_demands w md l u K ro -> SelectRetained.body_demands w md next v K ro) ->
  SelectRetained.resident w md c next v.
Proof.
  intros Ready State After Roots Effect Locals First Last Origins Program Path Alive Kept.
  refine (private_roots_except_aux _ _ _ _ _ _ Ready State After Roots Effect Locals First Last Origins Program Path Alive _).
  intros pl rc f Plan Ctx. unfold lo,layout_of in Kept. cbn [allocated_layout lo_place] in Kept.
  unfold function_placement in Kept. fold f in Kept. rewrite Plan,Ctx in Kept.
  intros d Good Free _. exact (Kept _ (slot_align _ _ _ _ Good) Free).
Qed.

Section Starting.
Context (mode : routing a).
Lemma generation_released_by c l pc u : (inv_by mode) c l pc u ->
  SelectRuntime.lock_state w (bytes u) (tls (call_machine c)) = SelectRuntime.released.
Proof. intros [_ _ _ _ _ _ _ (K & ro & arrays & _ & _ & _ & _ & _ & Free)]. exact Free. Qed.

(** The first cut precedes the prologue. The entry item executes
    [SelectEntry.prologue] and establishes the first running frame. *)
Lemma seed_at_by c pc fr st x : program_ok -> SelectRuntime.ready w md c -> returns_outside a c /\ services mode w md c ->
  label_pc (output_lines outputs) (call_label c) = Some pc ->
  call_frame (call_function c) (call_arguments c) = Some fr ->
  loaded (lo_place lo (call_function c)) (fr_env fr) st ->
  st = SelectHomes.initial_store rt (Abi.module_symbols md) c (fr_env fr) ->
  action x = Entry -> pc = start outputs x -> site outputs md x (mkLConfig (placed fr st) [] (call_memory c) (-1)) pc ->
  cuts outputs md pc = true /\ rep outputs md (inv_by mode) c (mkLConfig (placed fr st) [] (call_memory c) (-1)) pc (call_machine c).
Proof.
  intros Program Ready Outside At Frame Load Seed Kind Start Site. split.
  - apply existsb_exists. exists x. split; [exact (proj1 Site)|]. apply existsb_exists. exists pc.
    split; [now left|apply Nat.eqb_refl].
  - split; [now exists x|]. constructor; try assumption.
    + now exists pc.
    + exists (-1)%Z, (mkConfig fr [] (call_memory c) (-1)), (mkLConfig (placed fr st) [] (call_memory c) (-1)).
      split; [lia|]. split; [exists fr,st; auto|apply rt_refl].
    + destruct Program as (V & Plain & Reads & _).
      exact (proj1 (LocatedReplay.replay_start w md ge c (-1) (mkConfig fr [] (call_memory c) (-1)) _
        V Plain Reads Ready ltac:(exists fr,st; auto))).
    + intros p _. reflexivity.
    + apply arriving; try assumption.
      * split; [|now left]. split; [contradiction|]. intros _. unfold SelectLocalState.paid_end,SelectRuntime.local_credit,SelectLocalState.cost. cbn [SelectLocalState.local_cursor]. lia.
      * exists x. split; [exact (proj1 Site)|]. split; [assumption|rewrite Kind; auto].
    + now apply SelectRetained.retained_entry.
    + destruct (SelectRuntime.ready_at _ _ _ Ready) as [[_ (spec & world & _ & _ & _ & _ & _ & NV)] _].
      unfold call_frame in Frame. destruct (_ <? _)%nat; [discriminate|].
      destruct (fn_blocks (call_function c)); [discriminate|]. rewrite NV in Frame.
      injection Frame as <-. intros _. split; [intros Bad; now elim Bad|]. split; [now left|intros _; reflexivity].
    + unfold balance. destruct allow_locals; [|split; [constructor|apply SelectBank.start]].
      intros _ _ lo' n _ _ (P & A & B & H & Clear). repeat split; auto.
Qed.

End Starting.
Definition generation_released := generation_released_by (FileRun a (fun _ _ _ => false)).
Definition seed_at := seed_at_by (FileRun a (fun _ _ _ => false)).

Section Families.
Context {result : FileCall.exit_contract}.
Context {OutsideStep : OpenIR.effect}.
Context (hs : nat -> nat -> havoc).

(** The callee preserves the bytes above its return address. These
    bytes recover the older frames and the caller's origin. We use
    the current heap mapping and thread record after the return. *)
Lemma restore_frame c s parent before lf cs m fuel rc pl ls u v st pd links entry :
  chain md (call_machine c) ((lf,pd)::cs) s u links ->
  callers_linked w (call_machine c) s v -> SelectRuntime.word_at v (tls s) = limit s ->
  suspended md (call_machine c) cs parent before ls rc entry s ->
  (stack s <= stack entry)%Z -> top_link parent s = top_link parent entry ->
  (forall p, (stack before <= p < stack (call_machine c) + 8)%Z -> bytes s p = bytes entry p) ->
  Abi.lower_function (Abi.module_symbols md) (lf_fn lf) = Some pl ->
  allocated_context (Abi.module_symbols md) (lf_fn lf) pl = Some rc ->
  rc_framed rc = true -> frame_link rc parent <> 0%Z ->
  backed c before -> backed c v ->
  (forall p, (stack s + 8 <= p < stack (call_machine c) + 8)%Z -> bytes v p = bytes u p) ->
  active_frame c parent (mkLConfig lf cs m fuel) before ->
  active md parent (mkLConfig (with_store lf st) cs m fuel) v ->
  active_frame c parent (mkLConfig (with_store lf st) cs m fuel) v.
Proof.
  intros Chain Child Limit (Tail & Keep & Low & Snapshot & Bounds & _ & OldTop & _) SP Head Mem Plan Ctx Framed NZ
    Map Back Same [(p & r & P & R & Body) Paid Area Slots [rest [Older Callers]] Old Cont Align _ Origin] Active.
  pose proof (eq_trans Head OldTop) as Top.
  pose proof Active as (p' & r' & P' & R' & Body').
  cbn [lc_frame lc_callers lf_fn with_store] in *. rewrite Plan in P,P'. injection P as <-. injection P' as <-.
  rewrite Ctx in R,R'. injection R as <-. injection R' as <-.
  destruct (chain_bounds _ _ _ _ _ _ Tail) as (Hi & Lim & Thread).
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (_ & Lim' & Thread').
  assert (TLS : tls s = tls parent) by congruence.
  pose proof (suspended_floor _ _ _ (body_frame _ _ _ _ _ Body) Bounds) as Floor.
  assert (Bytes : forall x, (stack before <= x < stack (call_machine c) + 8)%Z -> bytes v x = bytes before x).
  { intros x X. rewrite Same by lia. rewrite (suspended_stack _ _ _ _ _ _ _ _ Chain x ltac:(lia)),Mem by lia. now apply Snapshot. }
  constructor; try assumption.
  - intros pl0 rc0 A B. exact (proj1 (frame_mapping c parent before v rc0 Map Back Hi Lim Thread (Area _ _ A B))).
  - intros pl0 rc0 n k d f pm A B Member Home. eapply (proj2 (frame_mapping c parent before v rc0 Map Back Hi Lim Thread (Area _ _ A B))).
    exact (Slots _ _ _ _ _ A B Member Home).
  - exists rest. split; [eapply chain_above; [exact Older|]|eapply SelectSuspended.keep_callers; [exact Older|exact Callers|]];
      intros; apply Bytes; lia.
  - eapply tail_links with (rc:=rc) (s:=s); try eassumption; try exact (body_frame _ _ _ _ _ Body); try exact (body_frame _ _ _ _ _ Body').
  - now rewrite <- TLS,Lim,<- Lim'.
  - intros pl0 rc0 f A B F. unfold f in *. cbn [lc_frame with_store lf_fn] in A,B.
    rewrite Plan in A. injection A as <-. rewrite Ctx in B. injection B as <-.
    destruct (Origin _ _ Plan Ctx F) as (which & Kind & Address). exists which. split; [exact Kind|].
    cbn [lc_frame lf_fn with_store]. rewrite Address. f_equal. symmetry. apply read_at_agree. intros i I. cbn in I. apply Bytes.
    specialize (Bounds _ (or_intror (or_intror (conj Framed eq_refl)))). lia.
Qed.

Lemma restore_parent c s parent before lf cs m fuel rc pl ls u v st pd links :
  SelectRuntime.ready w md c -> chain md (call_machine c) ((lf,pd)::cs) s u links ->
  callers_linked w (call_machine c) s u -> SelectRuntime.word_at u (tls s) = limit s ->
  (stack (call_machine c) + 8 <= tls s \/ tls s + 24 <= stack s)%Z ->
  suspended md (call_machine c) cs parent before ls rc s s ->
  Abi.lower_function (Abi.module_symbols md) (lf_fn lf) = Some pl ->
  allocated_context (Abi.module_symbols md) (lf_fn lf) pl = Some rc ->
  rc_framed rc = true -> frame_link rc parent <> 0%Z ->
  backed c before -> backed c v -> private_change (call_machine c) u v ->
  (forall p, (p < tls s + 16 \/ tls s + 24 <= p)%Z -> bytes v p = bytes u p) ->
  active_frame c parent (mkLConfig lf cs m fuel) before ->
  active md parent (mkLConfig (with_store lf st) cs m fuel) v ->
  active_frame c parent (mkLConfig (with_store lf st) cs m fuel) v.
Proof.
  intros Ready Chain Child Limit Apart Susp Plan Ctx Framed NZ Map Back Private Same.
  refine (restore_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Chain _ _ Susp (Z.le_refl _) eq_refl (fun _ _ => eq_refl) Plan Ctx Framed NZ Map Back _).
  - eapply keep_links; [exact Ready|exact Child|exact Private|]. intros; now apply Same.
  - rewrite <- Limit. apply read_at_agree. intros i I. cbn in I. apply Same. lia.
  - intros. apply Same. lia.
Qed.

(** The caller has just become active. Its saved link identifies the
    stack slots that the collector visited during the call. The older
    callers still use the rest of the same list. *)
Lemma return_roots c s parent u v caller pl pd skip lf cs m fuel st fr K ro arrays links {prior : Memory.mem} :
  let l := mkLConfig fr ((lf,pd)::cs) prior fuel in let next := mkLConfig (with_store lf st) cs m fuel in
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  SelectRuntime.ready w md c -> reached md ge c l -> lstep ge lo l next ->
  chain md (call_machine c) ((lf,pd)::cs) s u links ->
  SelectRetained.waiting_all w md K m ro u ((lf,pd)::cs) links ->
  SelectRetained.retained_on w md c (mkLConfig fr ((lf,pd)::cs) m fuel) u K ro arrays ->
  (top_link (call_machine c) v = top_link s s -> SelectRuntime.metadata_kept w u v ->
    mapped_slots w (call_machine c) K m v) ->
  SelectRuntime.lock_state w (bytes u) (tls (call_machine c)) = SelectRuntime.released ->
  saved_locals c lf cs -> balance c lf cs m ->
  Abi.lower_function (Abi.module_symbols md) (lf_fn lf) = Some pl ->
  allocated_context (Abi.module_symbols md) (lf_fn lf) pl = Some caller -> rc_framed caller = true ->
  (forall n, In (n,P) (pm_temps (lo_place lo (lf_fn lf))) -> ~ In n skip -> ~ In n (Single.result_names (pd_res pd))) ->
  (forall name pred, lf_at lf <> Enter name pred) ->
  top_link s s = frame_link caller parent -> tls parent = tls (call_machine c) ->
  (stack (call_machine c) + 8 <= tls s \/ tls s + 24 <= stack s)%Z ->
  mapped v = mapped u -> private_change (call_machine c) u v ->
  (forall p, (stack s + 8 <= p < stack (call_machine c) + 8)%Z -> bytes v p = bytes u p) ->
  (exists t, frame caller parent t /\ bytes t = bytes v /\ get_reg S64 RBP t = get_reg S64 RBP v) ->
  (SelectRuntime.metadata_kept w u v -> SelectRetained.demands w md K m ro v (with_store lf st) (get_reg S64 RBP v) skip ->
    SelectRetained.current_demands skip w md c next v K ro) -> SelectRetained.resident_with skip w md c next v /\ SelectLocalState.live w md c next v.
Proof.
  intros l next Valid Plain Keep Env Ready Path Step Chain Waiting Roots Slots Free Objects Bank Plan Ctx Framed Unique Point Head TLS
    Apart Map Private Same (t & Frame & SameBytes & SameBP) Finish.
  assert (BP : get_reg S64 RBP v = (stack parent - 8)%Z) by (rewrite <- SameBP; exact (proj1 Frame)).
  assert (Top : top_link (call_machine c) v = frame_link caller parent).
  { pose proof (frame_top _ _ _ Frame) as T. rewrite Framed in T. unfold top_link in *. now rewrite <- TLS,<- SameBytes. }
  assert (Meta : SelectRuntime.metadata_kept w u v).
  { exact (SelectRetained.private_metadata _ _ _ _ _ Ready Private). }
  pose proof (SelectRetained.waiting_change _ _ _ _ _ _ _ _ _ _ _ m Chain Waiting eq_refl (SelectRetained.same_rows _ _) Meta Same) as Updated.
  pose proof (chain_links _ _ _ _ _ _ (SelectPoll.suspended_bytes _ _ _ _ _ _ _ Chain Same)) as Prefix.
  destruct links as [|link tail]; [contradiction|]. destruct Updated as [Saved Rest].
  destruct Prefix as [Eq [_ Prefix]]. rewrite Head in Eq. subst link.
  assert (Base : SelectRest.linked_bp md (lf_fn lf) v (frame_link caller parent)).
  { intros p r P C. rewrite Plan in P. injection P as <-. rewrite Ctx in C. injection C as <-.
    split; [exact Framed|unfold frame_link,at_slot; lia]. }
  pose proof (SelectRest.resume_room w md c K m ro u lf pd cs _ _ _ _ _ pl caller
    (SelectRuntime.initial_locals _ _ _ Ready) (proj1 Objects) (balance_base _ _ _ _ Bank) Chain Waiting Plan Ctx) as Room.
  destruct (SelectRest.resume_local w md c next v K ro pd _ lf Point eq_refl eq_refl eq_refl
    Room (proj2 Objects) Base Saved) as (Live & Homes & Excluded).
  split; [|exact Live]. pose proof (proj1 Saved) as First.
  exists K,ro,arrays. split.
  - destruct (SelectRetained.retained_change _ _ _ _ _ _ _ _ _ Ready Roots Map Private). constructor; assumption.
  - split; [exact (conj Excluded Homes)|]. split; [|split].
    + apply (Finish Meta). intros n ptr Class Need Not Read off Low. cbn [lf_fn with_store lf_at lf_store] in Class,Need,Read,Low.
        rewrite <- (LocatedNeed.allocated_inventory (Abi.module_symbols md) (lf_fn lf)) in Class.
        pose proof (Unique _ Class Not) as Old.
        rewrite (LocatedNeed.allocated_inventory (Abi.module_symbols md) (lf_fn lf)) in Class.
        rewrite BP. replace (stack parent - 8)%Z with (frame_link caller parent + cx_base (rc_cx caller))%Z by (unfold frame_link,at_slot; lia).
        pose proof (return_pointer w md ge c l next Valid Plain Keep Env Ready Path Step lf pd eq_refl n Need Class Old) as ReadEq.
        unfold next in ReadEq. cbn [lf_store lc_frame with_store] in ReadEq. rewrite ReadEq in Read.
        exact (First _ _ Plan Ctx n ptr Class Need Old Read off Low).
    + unfold SelectRetained.caller_demands,next. cbn [lc_frame with_store lf_at].
      destruct (lf_at lf) as [|name pred|] eqn:E; [|now elim (Point _ _ eq_refl)|];
        exists tail; split; [exact Rest| |exact Rest|]; intros _ p q P Q; cbn [lc_frame lf_fn with_store] in P,Q;
        rewrite Plan in P; injection P as <-; rewrite Ctx in Q; injection Q as <-; rewrite Framed,Top; exact Prefix.
    + split; [exact (Slots (eq_trans Top (eq_sym Head)) Meta)|].
      exact (eq_trans (proj2 (SelectRuntime.private_stable _ _ _ Ready _ _ _ (SelectRetained.history_at _ _ _ _ _ _ _ _ Roots) Private)) Free).
Qed.

Lemma result_post c lines pc l u (P Q : option target -> lconfig -> machine -> Prop) :
  fragment result a c ge lo P lines pc l u ->
  (forall dst next v, P dst next v -> Q dst next v) ->
  fragment result a c ge lo Q lines pc l u.
Proof.
  revert pc l u. induction lines as [|line tail IH]; intros pc l u Run Imp; [now apply Imp|].
  destruct line as [[|name]| |op suf args|]; try contradiction; [now apply IH|].
  destruct Run as [Safe Run]. split; [exact Safe|]. intro h. specialize (Run h).
  destruct (file_step a h pc (Ins op suf args) u) as [[[j|why] v]|]; [|exact Run|contradiction].
  destruct Run as (l' & Reach & [[-> Rest]|(dst & At & End)]); exists l'; split; try assumption.
  - left. split; [reflexivity|now apply IH].
  - right. exists dst. split; [exact At|now apply Imp].
Qed.

Definition scalar_returned c parent next caller d pop v :=
  (forall h, pending_result (active md parent next) caller d (released pop h v)) \/
  (frame caller parent (released pop (hs 0 0) v) /\ spill_pending c next caller d pop v).

Section Routed.
Context (mode : routing a).
(** The caller's saved store supplies every lower that survives the
    return. Older callers still need the same objects. *)
Lemma resume_segment_by c pc u line tail resume fr lf pd cs prior m fuel caller d s parent ret pop (LocalLines : stays_on mode (line :: tail)) :
  let l := mkLConfig fr ((lf,pd)::cs) prior fuel in
  program_ok -> SelectRuntime.ready w md c -> returns_outside a c /\ services mode w md c ->
  (exists entry, label_pc (output_lines outputs) (call_label c) = Some entry) ->
  reached md ge c l -> (forall st, let next := mkLConfig (with_store lf st) cs m fuel in
    lstep ge lo ret next -> LocatedReplay.replay md ge c next) -> backed c u ->
  balance c lf cs m ->
  (forall st v, let next := mkLConfig (with_store lf st) cs m fuel in
    lstep ge lo ret next -> mapped v = mapped u -> private_change (call_machine c) u v ->
    (forall p, (p < tls s + 16 \/ tls s + 24 <= p)%Z -> bytes v p = bytes u p) ->
    scalar_returned c parent next caller d pop v -> SelectRetained.resident w md c next v /\ SelectLocalState.live w md c next v) ->
  resume_suffix resume -> (0 <= pop <= stack_slack - 16)%Z -> result_window lf cs caller d pop resume -> frame_ready (mkLConfig lf cs m fuel) ->
  (forall st v, backed c v -> private_change (call_machine c) u v ->
    (forall p, (p < tls s + 16 \/ tls s + 24 <= p)%Z -> bytes v p = bytes u p) ->
    active md parent (mkLConfig (with_store lf st) cs m fuel) v ->
    active_frame c parent (mkLConfig (with_store lf st) cs m fuel) v) ->
  (forall name pred, lf_at lf <> Enter name pred) ->
  (exists x, site outputs md x (mkLConfig lf cs m fuel) resume) ->
  Amd64LoopGuard.placed_at (output_lines outputs) pc (line :: tail) ->
  (forall j, pc < j < pc + List.length (line :: tail) -> cuts outputs md j = false) ->
  fragment result a c ge lo (fun dst next v => dst = Some (Resume resume) /\
    (exists st', next = mkLConfig (with_store lf st') cs m fuel /\ lstep ge lo ret next) /\
    mapped v = mapped u /\ private_change (call_machine c) u v /\
    (forall p, (p < tls s + 16 \/ tls s + 24 <= p)%Z -> bytes v p = bytes u p) /\
    scalar_returned c parent next caller d pop v)
    (line :: tail) pc l u ->
  run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts outputs md) (region_post m (rep outputs md (inv_by mode))) c false l pc u.
Proof.
  intros l Program Ready External Origin (n & init & first & Neg & Start & Path) Replay Map Bank Roots Suffix
    Room Window Control Restore Point' (x & Site) Here Interior Run.
  refine (segment_local mode c ge lo (cuts outputs md) (region_post m (rep outputs md (inv_by mode)))
    _ _ l _ _ _ _ _ LocalLines (rt_refl _ _ _) Here eq_refl Interior Run).
  intros dst next v j Reach (-> & (st' & -> & Step) & Same & Private & Bytes & Pending) Dst.
  change (j = resume) in Dst. subst j. split.
  - destruct Suffix as (y & Y & InR & _). apply existsb_exists. exists y. split; [exact Y|].
    apply existsb_exists. exists resume. split; [now right|apply Nat.eqb_refl].
  - split; [reflexivity|]. split; [now exists x|]. constructor; try assumption.
    + exists n,init,first. split; [exact Neg|]. split; [exact Start|eapply append_core; eassumption].
    + exact (Replay st' Step).
    + unfold backed. now rewrite Same.
    + refine (resuming c (mkLConfig (with_store lf st') cs m fuel) resume v caller (General (SelectResult.Plain d)) Suffix _ Point').
      split; [exact Control|]. exists pop. split; [exact Room|]. split; [exact Window|].
      destruct Pending as [Pending|[_ Pending]]; [left|now right].
      intro h0. specialize (Pending h0). unfold released in Pending |- *.
      destruct (pop >? 0)%Z; destruct d as [d|].
      1,3: destruct Pending as [Clear [r [Home Write]]]; split; [exact Clear|]; exists r; split; [exact Home|].
      all: try (destruct Pending as [Clear Write]; split; [exact Clear|]).
      all: intro h; exists parent; apply Restore; [|exact Private|exact Bytes|apply Write];
        intros p L; change (mapped v p = mapped (call_machine c) p); rewrite Same; now apply Map.
    + exact (proj1 (Roots st' v Step Same Private Bytes Pending)).
    + exact (proj2 (Roots st' v Step Same Private Bytes Pending)).
Qed.

(** The physical epilogue returns to the exact saved frame. The caller
    then decides where to resume, using the source marks in its window.
    Both stages use the same return instruction and the same heap. *)
Definition direct_segment := forall c pc u line tail resume fr lf pd cs prior m fuel caller d s parent ret pop,
  let l := mkLConfig fr ((lf,pd)::cs) prior fuel in
  let point out := mkLConfig (with_store lf out) cs m fuel in
  stays_on mode (line :: tail) -> program_ok -> SelectRuntime.ready w md c ->
  returns_outside a c /\ services mode w md c ->
  (exists origin, label_pc (output_lines outputs) (call_label c) = Some origin) ->
  reached md ge c l -> local_path ge lo [] l ret ->
  (forall out, let next := point out in lstep ge lo ret next -> LocatedReplay.replay md ge c next) ->
  backed c u -> balance c lf cs m ->
  (forall out v, let next := point out in lstep ge lo ret next -> mapped v = mapped u -> private_change (call_machine c) u v ->
    (forall p, (p < tls s + 16 \/ tls s + 24 <= p)%Z -> bytes v p = bytes u p) ->
    scalar_returned c parent next caller d pop v -> SelectRetained.resident w md c next v /\ SelectLocalState.live w md c next v) ->
  direct_saved s pop lf cs m fuel caller (General (SelectResult.Plain d)) resume -> frame_ready (mkLConfig lf cs m fuel) ->
  (forall out v, backed c v -> private_change (call_machine c) u v ->
    (forall p, (p < tls s + 16 \/ tls s + 24 <= p)%Z -> bytes v p = bytes u p) ->
    active md parent (point out) v -> active_frame c parent (point out) v) ->
  placed_at (output_lines outputs) pc (line :: tail) ->
  (forall k, pc < k < pc + List.length (line :: tail) -> cuts outputs md k = false) ->
  fragment result a c ge lo (fun dst next v => dst = Some (Resume resume) /\
    (exists out, next = point out /\ lstep ge lo ret next) /\ mapped v = mapped u /\ private_change (call_machine c) u v /\
    (forall p, (p < tls s + 16 \/ tls s + 24 <= p)%Z -> bytes v p = bytes u p) /\
    scalar_returned c parent next caller d pop v) (line :: tail) pc l u ->
  run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts outputs md)
    (region_post m (rep outputs md (inv_by mode))) c false l pc u.

(** The callee pops the numeric address and takes the IR return step
    at the same time. The next cut belongs to the caller, even when
    the machine still holds an integer result in RDX. *)
Theorem nested_return_by (ResumeAt : direct_segment) (LocalExit : SelectCall.local_exit result) c inner pc u resume f st locals b jump prefix lf cs prior m fuel caller d rc links op K ro arrays :
  let s := call_machine inner in let pd := mkPending (destination_result caller d) None in
  let fr := mkLFrame f st locals None (Exec b prefix jump) in
  let l := mkLConfig fr ((lf,pd)::cs) prior fuel in
  let ret := mkLConfig (mkLFrame f st locals None (Exec b [] jump)) ((lf,pd)::cs) prior fuel in
  let lines := rejump_lines rc b None (EJumpPlain op) in
  stays_on mode lines -> validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  local_path ge lo [] l ret -> invalidate_locals locals prior = Some m ->
  SelectReleaseLocals.released_locals K prior m ->
  (forall v, mapped_slots w (call_machine c) K prior v -> mapped_slots w (call_machine c) K m v) ->
  balance c lf cs m -> saved_locals c lf cs ->
  SelectRuntime.ready w md c -> returns_outside a c /\ services mode w md c ->
  (exists entry, label_pc (output_lines outputs) (call_label c) = Some entry) ->
  reached md ge c l -> LocatedReplay.replay md ge c l -> backed c u -> SelectRetained.retained_on w md c (mkLConfig fr ((lf,pd)::cs) m fuel) u K ro arrays ->
  SelectRetained.waiting_all w md K m ro u ((lf,pd)::cs) links ->
  return_map w K prior (call_machine c) s u ->
  SelectRuntime.lock_state w (bytes u) (tls (call_machine c)) = SelectRuntime.released ->
  direct_saved (call_machine inner) (packet_bytes inner) lf cs m fuel caller (General (SelectResult.Plain d)) resume ->
  frame_ready (mkLConfig lf cs m fuel) ->
  (exists parent before rest, suspended md (call_machine c) cs parent before rest caller s s /\
    rc_framed caller = true /\ frame_link caller parent <> 0%Z /\ backed c before /\
    active_frame c parent (mkLConfig lf cs m fuel) before) ->
  callers_linked w (call_machine c) s u -> SelectRuntime.word_at u (tls s) = limit s ->
  chain md (call_machine c) ((lf,pd)::cs) s u links -> borrowed c inner ->
  frame rc s u -> exit_area rc s u -> (stack (call_machine c) + 8 <= tls s \/ tls s + 24 <= stack s)%Z ->
  (match d with
   | Some _ => exists (half : bool) src x, jump = JRet src /\ op = PReturnValue (RClass (if half then W else L)) src Plan.Registers /\
       fn_ret f = RClass (if half then W else L) /\ input_word half rc s u (view (lo_place lo f) st) src x
   | None => jump = JRetVoid /\ op = PReturnVoid Plan.Registers /\ fn_ret f = RVoid end) -> lines <> [] ->
  Amd64LoopGuard.placed_at (output_lines outputs) pc lines ->
  (forall j, pc < j < pc + List.length lines -> cuts outputs md j = false) ->
  run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts outputs md) (region_post m (rep outputs md (inv_by mode))) c false l pc u.
Proof.
  intros s pd fr l ret lines LocalLines Valid Plain Keep Env Local Pop Gone Grow Bank SavedLF Ready External Origin Path Replay Map Roots Parents Slots Free
    SavedFrame
    Control (parent & before & rest & Suspended & Framed & NZ & Back & Old) Child Limit Chain Borrow Frame Area Apart Input Nonempty Here Interior.
  destruct (direct_window _ _ _ _ _ _ _ _ _ SavedFrame)
    as (nf & Fn & Point & _ & _ & _ & _ & _ & Address & Room & Stack & pl & Plan & Ctx & Result).
  rewrite Fn in Plan,Ctx,Result.
  destruct (here _ _ _ _ Old) as (p & q & P & Q & Body). cbn [lc_frame lf_fn] in P,Q.
  rewrite Plan in P. injection P as <-. rewrite Ctx in Q. injection Q as <-.
  pose proof (local_run _ _ _ _ _ Local) as Skip.
  assert (Unique : forall n, In (n,Syntax.P) (pm_temps (lo_place lo (lf_fn lf))) -> ~ In n (Single.result_names (pd_res pd))).
  { destruct d as [n|]; [|intros ? ? []]. destruct Result as (_ & Only & _).
    intros t Class [Eq|[]]. subst t. specialize (Only _ Class). destruct (temp_is_w _ _); discriminate. }
  assert (Run : fragment result a inner ge lo (fun dst next v => dst = Some (Resume resume) /\
    (exists st', next = mkLConfig (with_store lf st') cs m fuel /\ lstep ge lo ret next) /\
    mapped v = mapped u /\ private_change (call_machine c) u v /\
    (forall p, (p < tls s + 16 \/ tls s + 24 <= p)%Z -> bytes v p = bytes u p) /\
    scalar_returned c parent next caller d (packet_bytes inner) v) lines pc l u).
  { destruct d as [d|].
    - destruct Input as (half & src & x & -> & -> & Ret & Word). destruct Result as (Member & Only & [(r & Dest & Home & Saved)|(e & Dest & At & Home)]).
      + eapply result_post; [exact (return_register md c a inner ge pc resume f st locals b src l lf cs prior m fuel rc u links x pl caller d r
          parent before rest half Skip Chain Frame Area Suspended Body Apart Ret Word Address (proj1 Room) Stack Plan Ctx Pop Dest Home Member Only Saved)|].
        intros dst next v (A & B & C & D & E & F). exact (conj A (conj B (conj C (conj D (conj E (or_introl F)))))).
      + refine (return_scalar a inner ge lo pc resume f st locals b src l lf pd cs prior fuel rc u x half _ Skip Frame Area Word Address _).
        intros v (Bytes & Same & Clear & Value & SP & BP & Top & Regs). fold s in Bytes.
        set (t := released (packet_bytes inner) (hs 0 0) v).
        pose proof (released_body md (call_machine c) lf cs s v parent rest pl caller before (packet_bytes inner) (hs 0 0)
          Suspended ltac:(intros p Range; rewrite Bytes by lia; exact (suspended_stack _ _ _ _ _ _ _ _ Chain p Range))
          Plan Ctx Body BP Top Regs SP (proj1 Room) Stack) as Fresh. fold t in Fresh.
        pose proof (body_frame _ _ _ _ _ Fresh) as Restored.
        assert (Private : private_change (call_machine c) u v).
        { intros p Away. split; [|now rewrite Same]. destruct (chain_bounds _ _ _ _ _ _ Chain) as (_ & _ & TLS). apply Bytes. rewrite TLS. lia. }
        pose proof (restore_parent c s parent before lf cs m fuel caller pl rest u t (refresh (lf_store lf) t) pd links
          Ready Chain Child Limit Apart Suspended Plan Ctx Framed NZ Back
          ltac:(unfold backed,t; rewrite released_map,Same; exact Map)
          ltac:(unfold private_change,t; rewrite released_bytes,released_map; exact Private)
          ltac:(unfold t; rewrite released_bytes; exact Bytes) Old
          (ex_intro _ pl (ex_intro _ caller (conj Plan (conj Ctx Fresh))))) as Current.
        assert (Good : slot_ok caller parent t e).
        { assert (Eq : lo_place lo (lf_fn lf) = allocated_placement (lf_fn lf) pl caller).
          { unfold lo,layout_of. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
          rewrite Eq in Member,Home. exact (slots _ _ _ _ Current pl caller d _ e Plan Ctx Member (or_introl (eq_sym Home))). }
        destruct (SelectResult.bind_spilled md ge t parent pl caller f st b src lf cs m fuel d e _ locals prior Pop Plan Ctx Fresh Ret
          ltac:(unfold t; rewrite released_reg by discriminate; exact Value) Home Good Member Only) as (out & Step & Cell & Write).
        eexists. split; [apply rt_step; exact Step|]. split; [reflexivity|]. split; [exists out; auto|].
        split; [exact Same|]. split; [exact Private|]. split; [exact Bytes|]. right. split; [exact Restored|]. split.
        * exact (SelectForwardTrace.caller_cut _ _ _ _ _ _ _ _ _ _ Valid Plain Keep Env Ready Path).
        * exists d,pl,parent,e. split; [reflexivity|]. split; [exact Plan|]. split; [exact Ctx|]. split; [exact Dest|]. split; [exact At|].
          split; [eexists; exact (conj Member Home)|].
          split; [change (forall k, out (HSlot e) <> CCap k); rewrite Cell; destruct (temp_is_w _ _); discriminate|].
          split; [exact (bounds_at _ _ _ _ Current)|]. intro h0. split; [now rewrite released_reg by discriminate|].
          split; [unfold t,released in Restored |- *; destruct (packet_bytes inner >? 0)%Z; exact Restored|].
          split; [unfold t,released in Good |- *; destruct (packet_bytes inner >? 0)%Z; destruct Good; constructor; assumption|].
          intro h. eapply keep_frame_local; [exact Ready|exact Current| |reflexivity| |reflexivity|].
          -- destruct (Write h) as (p & q & P0 & Q0 & [Homes Frame0]). exists p,q. split; [exact P0|]. split; [exact Q0|].
             unfold t,released in Homes,Frame0 |- *. destruct (packet_bytes inner >? 0)%Z; constructor; assumption.
          -- unfold t,released. destruct (packet_bytes inner >? 0)%Z; reflexivity.
          -- pose proof (private_slot _ _ _ _ (get_reg S64 RDX t) Good Restored) as Safe. unfold t,released in Safe |- *.
             destruct (packet_bytes inner >? 0)%Z; exact Safe.
    - destruct Input as (-> & -> & Ret). eapply result_post; [exact (return_empty md c a inner ge pc resume f st locals b l lf cs prior m fuel rc u links pl caller
        parent before rest Skip Pop Chain Frame Area Suspended Body Apart Ret Address (proj1 Room) Stack Plan Ctx)|].
      intros dst next v (A & B & C & D & E & F). exact (conj A (conj B (conj C (conj D (conj E (or_introl F)))))). }
  pose proof (nested_fragment LocalExit md c inner _ _ _ a ge lo _ lines pc l u resume Chain Borrow
    Address Run) as Whole.
  destruct lines; [contradiction|].
  refine (ResumeAt c pc u _ _ resume fr lf pd cs prior m fuel caller d s parent ret (packet_bytes inner) LocalLines (conj Valid (conj Plain (conj Keep Env))) Ready External Origin Path Local _
    Map Bank _ SavedFrame Control _ Here Interior Whole).
  - intros out next Step. pose proof (replay_local _ _ _ _ (conj Valid (conj Plain (conj Keep Env))) Ready Replay Local) as Before.
    exact (replay_pop _ _ _ _ _ (conj Valid (conj Plain (conj Keep Env))) Ready Before Step Pop Gone).
  - intros st' v next Step. pose proof Suspended as (Tail & _ & _ & _ & _ & TLS & Top & _).
    assert (Head : top_link s s = frame_link caller parent).
    { unfold top_link at 1. rewrite TLS. rewrite (frame_top _ _ _ (body_frame _ _ _ _ _ Body)),Framed in Top. exact Top. }
    intros Same Private Bytes Pending.
    refine (return_roots c s parent u v caller pl pd [] lf cs m fuel st' (mkLFrame f st locals None (Exec b [] jump)) K ro arrays links
      Valid Plain Keep Env Ready _ Step Chain Parents ltac:(destruct Roots; constructor; assumption)
      (fun Top Meta => Grow v (unlink_map _ _ _ _ _ _ _ Slots Top Meta Same Bytes)) Free SavedLF Bank Plan Ctx Framed (fun n C _ => Unique n C) Point Head
      (proj2 (proj2 (chain_bounds _ _ _ _ _ _ Tail))) Apart Same Private ltac:(intros; apply Bytes; lia) _ _).
    + destruct Path as (z & init & first & Neg & Start & Reach). exists z,init,first. split; [exact Neg|].
      split; [exact Start|eapply append_core; eassumption].
    + destruct Pending as [Pending|[Before _]].
      2: { eexists. exact (conj Before (conj (released_bytes _ _ _) (released_reg _ _ _ S64 RBP ltac:(discriminate)))). }
      assert (After : exists t, active md parent next t /\ bytes t = bytes v /\ get_reg S64 RBP t = get_reg S64 RBP v).
      { specialize (Pending (hs 0 0)). unfold released in Pending. destruct (packet_bytes inner >? 0)%Z; destruct d as [d|].
        1,3: destruct Pending as [_ [r [_ Post]]]; eexists; split; [exact (Post (hs 0 0))|]; destruct r; split; reflexivity.
        all: destruct Pending as [_ Post]; eexists; split; [exact (Post (hs 0 0))|]; split; reflexivity. }
      destruct After as (t & (p & q & A & B & Body') & Rest). unfold next in A,B. cbn [lc_frame lf_fn with_store] in A,B.
      rewrite Plan in A. injection A as <-. rewrite Ctx in B. injection B as <-. exists t. exact (conj (body_frame _ _ _ _ _ Body') Rest).
    + intros _ Active. apply SelectRetained.at_cut.
      * exact (SelectForwardTrace.caller_cut _ _ _ _ _ _ _ _ _ _ Valid Plain Keep Env Ready Path).
      * apply (in_body c next v K ro (fun n => Point n None)). exact Active.
  - intros st' v Maps Private Bytes. exact (restore_parent c s parent before lf cs m fuel caller pl rest u v st' pd links
      Ready Chain Child Limit Apart Suspended Plan Ctx Framed NZ Back Maps Private Bytes Old).
Qed.

(** The return binds the pointer in the saved frame. Only the result
    window and its site refer to the point after the source marks. *)
Definition pair_resume := forall c lf nf cs m fuel out caller d pop pc v,
  let raw := mkLConfig (with_store lf out) cs m fuel in
  let next := mkLConfig (with_store nf out) cs m fuel in
  scalar_shift lf nf -> program_ok -> SelectRuntime.ready w md c ->
  returns_outside a c /\ services mode w md c ->
  (exists entry, label_pc (output_lines outputs) (call_label c) = Some entry) ->
  reached md ge c raw -> LocatedReplay.replay md ge c raw -> backed c v ->
  frame_ready raw -> SelectForwardWindow.vacant (lf_fn lf) (lf_at lf) ->
  (exists pl, Abi.lower_function (Abi.module_symbols md) (lf_fn lf) = Some pl /\
    allocated_context (Abi.module_symbols md) (lf_fn lf) pl = Some caller) ->
  pair_pending c raw caller d pop v -> SelectRetained.resident_with [d] w md c raw v ->
  SelectLocalState.live w md c raw v -> balance c lf cs m -> resume_suffix pc ->
  (0 <= pop <= stack_slack - 16)%Z -> channel_window nf cs caller (SelectResult.result_slots (SelectResult.Pair d)) pop pc ->
  (exists x, site outputs md x (mkLConfig nf cs m fuel) pc) ->
  lreachable ge lo raw next /\ rep outputs md (inv_at_by mode [d]) c next pc v.

(** When a function returns a pointer, the caller first finds its
    [[lower]] word in RCX. The caller's saved frame still holds the
    other pointers that the collector must follow. *)
Theorem nested_pair_by (ResumeAt : pair_resume) (LocalExit : SelectCall.local_exit result) c inner pc u resume f st b src prefix lf cs m fuel caller d rc links K ro arrays x lw cap :
  let s := call_machine inner in let pd := mkPending (CResult d P) None in
  let fr := mkLFrame f st [] None (Exec b prefix (JRet src)) in
  let l := mkLConfig fr ((lf,pd)::cs) m fuel in
  let ret := mkLConfig (mkLFrame f st [] None (Exec b [] (JRet src))) ((lf,pd)::cs) m fuel in
  let lines := rejump_lines rc b None (EJumpPlain (PReturnValue (RClass P) src Plan.Registers)) in
  stays_on mode lines -> program_ok -> local_path ge lo [] l ret -> SelectRuntime.ready w md c -> returns_outside a c /\ services mode w md c ->
  balance c lf cs m -> saved_locals c lf cs ->
  (exists entry, label_pc (output_lines outputs) (call_label c) = Some entry) ->
  reached md ge c l -> LocatedReplay.replay md ge c l -> backed c u -> SelectRetained.retained_on w md c l u K ro arrays ->
  SelectRetained.waiting_all w md K m ro u ((lf,pd)::cs) links ->
  return_map w K m (call_machine c) s u ->
  SelectRuntime.lock_state w (bytes u) (tls (call_machine c)) = SelectRuntime.released ->
  direct_saved (call_machine inner) (packet_bytes inner) lf cs m fuel caller (General (SelectResult.Pair d)) resume ->
  frame_ready (mkLConfig lf cs m fuel) ->
  (exists parent before rest, suspended md (call_machine c) cs parent before rest caller s s /\
    rc_framed caller = true /\ frame_link caller parent <> 0%Z /\ backed c before /\
    active_frame c parent (mkLConfig lf cs m fuel) before) ->
  callers_linked w (call_machine c) s u -> SelectRuntime.word_at u (tls s) = limit s ->
  chain md (call_machine c) ((lf,pd)::cs) s u links -> borrowed c inner ->
  frame rc s u -> exit_area rc s u -> (stack (call_machine c) + 8 <= tls s \/ tls s + 24 <= stack s)%Z ->
  fn_ret f = RClass P -> pair_input rc s u src x lw ->
  value_x ge (view (lo_place lo f) st) P src = Some (WPtr (mkPtr (wrap S64 x) cap)) ->
  SelectRuntime.home_lower w K m ro u lw cap -> lines <> [] ->
  Amd64LoopGuard.placed_at (output_lines outputs) pc lines ->
  (forall j, pc < j < pc + List.length lines -> cuts outputs md j = false) ->
  run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts outputs md) (region_post m (rep outputs md (inv_at_by mode [d]))) c false l pc u.
Proof.
  intros s pd fr l ret lines LocalLines Program Local Ready External Bank SavedLF Origin Path Replay Map Roots Parents Slots Free
    (_ & nf & Shift & Objects & Suffix & Window & Site & _ & Address & Room & Stack & pl & Plan & Ctx & off & Wide & Low & Lower & Member & Only & Place)
    Control (parent & before & rest & Suspended & Framed & NZ & Back & Old) Child Limit Chain Borrow Frame Area Apart Ret Input Value Root Nonempty Here Interior.
  assert (Fn : lf_fn nf = lf_fn lf) by (destruct Shift; reflexivity).
  rewrite Fn in Plan,Ctx,Lower,Member,Only,Place.
  pose proof (proj2 (proj2 (proj2 Control))) as Point.
  pose proof (local_run _ _ _ _ _ Local) as Skip.
  destruct (here _ _ _ _ Old) as (p & q & A & B & Body). cbn [lc_frame lf_fn] in A,B.
  rewrite Plan in A. injection A as <-. rewrite Ctx in B. injection B as <-.
  assert (Run : fragment result a inner ge lo (fun dst next v => dst = Some (Resume resume) /\
    region_post m (rep outputs md (inv_at_by mode [d])) c next resume v) lines pc l u).
  { refine (SelectResult.numeric_pair a inner ge lo pc resume rc b src u x lw l ret _ Skip Frame Area Input Address _).
    intros v Same Bytes Clear D C SP BP Top Regs. fold s in Bytes.
    set (t0 := released (packet_bytes inner) (hs 0 0) v).
    pose proof (released_body md (call_machine c) lf cs s v parent rest pl caller before (packet_bytes inner) (hs 0 0)
      Suspended ltac:(intros p Range; rewrite Bytes by lia; exact (suspended_stack _ _ _ _ _ _ _ _ Chain p Range))
      Plan Ctx Body BP Top Regs SP (proj1 Room) Stack) as Fresh.
    fold t0 in Fresh. pose proof (body_frame _ _ _ _ _ Fresh) as Restored.
    assert (Private : private_change (call_machine c) u v).
    { intros p Away. split; [|now rewrite Same]. destruct (chain_bounds _ _ _ _ _ _ Chain) as (_ & _ & TLS). apply Bytes. rewrite TLS. lia. }
    assert (Mapped : backed c v) by (unfold backed; rewrite Same; exact Map).
    set (pm := lo_place lo (lf_fn lf)) in *.
    pose proof (restore_parent c s parent before lf cs m fuel caller pl rest u t0 (refresh (lf_store lf) t0) pd links
      Ready Chain Child Limit Apart Suspended Plan Ctx Framed NZ Back
      ltac:(unfold backed,t0; rewrite released_map; exact Mapped)
      ltac:(unfold private_change,t0; rewrite released_bytes,released_map; exact Private)
      ltac:(unfold t0; rewrite released_bytes; exact Bytes) Old
      (ex_intro _ pl (ex_intro _ caller (conj Plan (conj Ctx Fresh))))) as Current.
    assert (Slot : slot_ok caller parent t0 off).
    { assert (Eq : pm = allocated_placement (lf_fn lf) pl caller).
      { change (function_placement (Abi.module_symbols md) (lf_fn lf) = allocated_placement (lf_fn lf) pl caller).
        unfold function_placement. now rewrite Plan,Ctx. }
      rewrite Eq in Member,Lower. exact (slots _ _ _ _ Current pl caller d P off Plan Ctx Member (or_intror (conj eq_refl (eq_sym Lower)))). }
    rewrite <- D in Value.
    assert (Bind : exists out, let next := mkLConfig (with_store lf out) cs m fuel in
      lstep ge lo ret next /\ read_temp pm out d P = Some (WPtr (mkPtr (get_reg S64 RDX t0) cap)) /\
      pair_pending c next caller d (packet_bytes inner) v).
    { destruct Place as [(r & Dest & Home & Saved)|(e & Dest & At & Home & Distinct)].
      2: { assert (Eq : pm = allocated_placement (lf_fn lf) pl caller).
           { unfold pm,lo,layout_of. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
           assert (Good : slot_ok caller parent t0 e).
           { rewrite Eq in Member,Home. exact (slots _ _ _ _ Current pl caller d P e Plan Ctx Member (or_introl (eq_sym Home))). }
           destruct (SelectResult.bind_spilled_pointer md ge t0 parent pl caller f st b src lf cs m fuel d e off cap
             Plan Ctx Fresh Ret ltac:(unfold t0; rewrite released_reg by discriminate; exact Value)
             Home Lower Distinct Good Slot Member Only) as (out & Step & Read & Write).
           exists out. split; [exact Step|]. split; [exact Read|]. split; [exact Member|]. right. exists parent,e,off.
           split; [exact Dest|]. split; [exact At|]. split; [exact Low|]. split; [exact Lower|]. split; [exact Home|]. split.
           { change (forall k, out (HSlot e) <> CCap k).
             change (read_temp pm out d P = Some (WPtr (mkPtr (get_reg S64 RDX t0) cap))) in Read.
             unfold read_temp in Read. rewrite Home in Read.
             intros k E. now rewrite E in Read. }
           split; [exact (bounds_at _ _ _ _ Current)|]. intro h0. split; [now rewrite released_reg by discriminate|].
           split; [unfold t0,released in Restored |- *; destruct (packet_bytes inner >? 0)%Z; exact Restored|].
           split; [unfold t0,released in Good |- *; destruct (packet_bytes inner >? 0)%Z; destruct Good; constructor; assumption|].
           split; [unfold t0,released in Slot |- *; destruct (packet_bytes inner >? 0)%Z; destruct Slot; constructor; assumption|].
           intro h. eapply keep_frame_local; [exact Ready|exact Current| |reflexivity| |reflexivity|].
           - destruct (Write h) as (p & q & P0 & Q0 & [Homes Frame0]). exists p,q. split; [exact P0|]. split; [exact Q0|].
             unfold t0,released in Homes,Frame0 |- *. destruct (packet_bytes inner >? 0)%Z; constructor; assumption.
           - unfold t0,released. destruct (packet_bytes inner >? 0)%Z; reflexivity.
           - pose proof (pair_local _ _ _ _ _ h Restored Good Slot) as Safe. unfold t0,released in Safe |- *.
             destruct (packet_bytes inner >? 0)%Z; exact Safe. }
      destruct (SelectResult.bind_pointer md ge t0 parent pl caller f st b src lf cs m fuel d r off cap
      Plan Ctx Fresh Ret ltac:(unfold t0; rewrite released_reg by discriminate; exact Value)
      Home Lower Slot Member Only Saved) as (out & Step & Read & Write).
      exists out. split; [exact Step|]. split; [exact Read|]. split; [exact Member|]. left.
      intro h0. split; [now rewrite released_reg by discriminate|]. exists parent,r,off.
      split; [exact (bounds_at _ _ _ _ Current)|]. split; [exact Dest|]. split; [exact Wide|]. split; [exact Low|].
      split; [unfold t0,released in Slot; unfold released; destruct (packet_bytes inner >? 0)%Z; destruct Slot; constructor; assumption|].
      split; [unfold t0,released in Restored; unfold released; destruct (packet_bytes inner >? 0)%Z; exact Restored|].
      intro h. split; [|exact Lower]. eapply keep_frame_local; [exact Ready|exact Current| |reflexivity| |reflexivity|].
      + destruct (Write h) as (p & q & P0 & Q0 & [Homes Frame0]). exists p,q. split; [exact P0|]. split; [exact Q0|].
        unfold t0,released in Homes,Frame0. unfold released. destruct (packet_bytes inner >? 0)%Z; constructor; assumption.
      + unfold t0,released. destruct (packet_bytes inner >? 0)%Z; reflexivity.
      + pose proof (private_slot _ _ _ _ (get_reg S64 RCX t0) Slot Restored) as Safe.
        unfold t0,released in Safe |- *. destruct (packet_bytes inner >? 0)%Z; exact Safe. }
    destruct Bind as (out & Step & Read & Pending).
    set (next := mkLConfig (with_store lf out) cs m fuel).
    assert (Reach : reached md ge c ret).
    { destruct Path as (t & init & first & Neg & Start & Reach). exists t,init,first. split; [exact Neg|]. split; [exact Start|eapply append_core; eassumption]. }
    assert (Resumed : SelectRetained.resident_with [d] w md c next v /\ SelectLocalState.live w md c next v).
    2: { destruct Resumed as [Resident Alive].
    assert (PathNext : reached md ge c next).
    { destruct Reach as (t & init & first & Neg & Start & Reach). exists t,init,first. split; [exact Neg|].
      split; [exact Start|eapply append_core; [exact Reach|now apply rt_step]]. }
    pose proof Program as (V & Plain & Keep & Env).
    pose proof (SelectForwardTrace.caller_cut _ _ _ _ _ _ _ _ _ _ V Plain Keep Env Ready Reach) as Vac.
    destruct (ResumeAt c lf nf cs m fuel out caller d (packet_bytes inner) resume v Shift Program Ready External Origin PathNext
      (replay_one _ _ _ Program Ready (replay_local _ _ _ _ Program Ready Replay Local) Step eq_refl) Mapped Control Vac
      (ex_intro _ pl (conj Plan Ctx)) Pending Resident Alive Bank Suffix Room Window Site) as [Move State].
    eexists. split; [eapply rt_trans; [exact (rt_step _ _ _ _ Step)|exact Move]|]. split; [reflexivity|now split]. }
    destruct Program as (Valid & Plain & Keep & Env). pose proof Suspended as (Tail & _ & _ & _ & _ & TLS & Link & _).
      assert (Head : top_link s s = frame_link caller parent).
      { unfold top_link at 1. rewrite TLS. rewrite (frame_top _ _ _ (body_frame _ _ _ _ _ Body)),Framed in Link. exact Link. }
      refine (return_roots c s parent u v caller pl pd [d] lf cs m fuel out (mkLFrame f st [] None (Exec b [] (JRet src))) K ro arrays links
        Valid Plain Keep Env Ready Reach Step Chain Parents ltac:(destruct Roots; constructor; assumption)
        (fun Top Meta => unlink_map _ _ _ _ _ _ _ Slots Top Meta Same Bytes) Free SavedLF Bank Plan Ctx Framed
        (fun _ _ notin => notin) Point Head (proj2 (proj2 (chain_bounds _ _ _ _ _ _ Tail))) Apart Same Private ltac:(intros; apply Bytes; lia)
        (ex_intro _ t0 (conj Restored (conj (released_bytes _ _ _) (released_reg _ _ _ S64 RBP ltac:(discriminate))))) _).
      intros Meta Active. split; [exact Active|]. eexists. split; [exact Read|]. rewrite C.
      eapply SelectRetained.home_change; [exact Root|reflexivity|auto|auto|auto|exact Meta]. }
  pose proof (nested_fragment LocalExit md c inner _ _ _ a ge lo _ lines pc l u resume Chain Borrow
    Address Run) as Whole.
  destruct lines; [contradiction|]. refine (segment_local mode c ge lo (cuts outputs md)
    (region_post m (rep outputs md (inv_at_by mode [d]))) _ _ l _ _ _ _ _ LocalLines (rt_refl _ _ _) Here eq_refl Interior Whole).
  intros dst next v j _ [-> State] Dst. change (j = resume) in Dst. subst j. split; [|exact State].
  destruct Suffix as (y & Y & InR & _). apply existsb_exists. exists y. split; [exact Y|].
  apply existsb_exists. exists resume. split; [now right|apply Nat.eqb_refl].
Qed.

(** The caller can test the exception flag or copy a result without
    changing its stack slots. At a nested entry, we also check that
    the shim preserves the incoming [[lower]] of every pointer. *)
Lemma register_roots c l u v : SelectRuntime.ready w md c -> SelectRetained.resident w md c l u ->
  (forall b, lf_at (lc_frame l) = Enter b None -> lc_callers l = [] \/
    forall K ro, SelectRuntime.metadata_kept w u v ->
      SelectRetained.incoming_roots w md K (lc_mem l) ro u (lc_frame l) ->
      SelectRetained.incoming_roots w md K (lc_mem l) ro v (lc_frame l)) ->
  bytes v = bytes u -> mapped v = mapped u -> get_reg S64 RBP v = get_reg S64 RBP u ->
  SelectRetained.resident w md c l v.
Proof.
  intros Ready Roots Outside Bytes Map BP. eapply change_roots; [exact Ready|exact Roots|reflexivity|exact Map|intros x _; now rewrite Bytes,Map|reflexivity|reflexivity| |].
  { intros K ro Meta Homes pl rc P C F x n b obj root Member At Test X i I. rewrite Bytes,BP.
    eapply SelectRetained.home_change; [exact (Homes _ _ P C F _ _ _ _ _ Member At Test X i I)|reflexivity|auto|auto|auto|exact Meta]. }
  intros K ro Meta [Current Forward] Parents _ Words. split; [exact (same_words _ _ _ _ _ _ Bytes Map Words)|].
  assert (Move : forall fr bp skip, SelectRetained.demands w md K (lc_mem l) ro u fr bp skip ->
    SelectRetained.demands w md K (lc_mem l) ro v fr bp skip).
  { intros fr bp skip Old n p Class Need Not Read off Slot. unfold SelectRuntime.word_at. rewrite Bytes.
    eapply SelectRetained.home_change; [exact (Old n p Class Need Not Read off Slot)|reflexivity|auto|auto|auto|exact Meta]. }
  assert (Links : forall ls tail head, linked_prefix u tail head ls -> linked_prefix v tail head ls).
  { induction ls; intros tail head H; [exact H|]. simpl in *. rewrite Bytes. intuition. }
  enough (SelectRetained.active_demands w md c l v K ro /\ SelectRetained.caller_demands w md c l v K ro)
    as [Live Older] by (split; [split; [exact Live|unfold SelectForwardWindow.forward_roots; now rewrite Bytes,BP]|exact Older]).
  unfold SelectRetained.active_demands,SelectRetained.caller_demands,SelectRetained.suspended_demands in *.
  rewrite BP. unfold top_link,SelectRuntime.word_at in *. rewrite Bytes.
  destruct (lf_at _) as [|b [p|]|]; split; try assumption; try now apply Move.
  all: try solve [destruct (Outside b eq_refl) as [Empty|Keep];
    [rewrite Empty in Current |- *; exact Current|destruct (lc_callers l); [exact Current|now apply Keep]]].
  all: destruct Parents as (ls & All & Tail); exists ls; split; [exact (SelectRest.waiting_bytes _ _ _ _ _ _ _ _ _ Bytes Meta All)|].
  all: try exact (Links _ _ _ Tail); intros; apply Links; eauto.
Qed.

(** Saving a result must leave every pointer that an older caller
    needs intact. The caller writes only to its own frame, so neither
    word of a pointer result can overwrite those pointers. *)
Lemma result_roots_by skip c l u v s pl rc t :
  SelectLocalState.live w md c l u ->
  (local_objects (lf_fn (lc_frame l)) <> [] -> get_reg S64 RBP t = get_reg S64 RBP u /\
    SelectLocalKeep.local_words rc (allocated_placement (lf_fn (lc_frame l)) pl rc) s u v) ->
  SelectRuntime.ready w md c -> frame_ready l -> SelectForwardWindow.vacant (lf_fn (lc_frame l)) (lf_at (lc_frame l)) ->
  SelectRetained.resident_with skip w md c l u ->
  Abi.lower_function (Abi.module_symbols md) (lf_fn (lc_frame l)) = Some pl ->
  allocated_context (Abi.module_symbols md) (lf_fn (lc_frame l)) pl = Some rc ->
  active_frame c s l v -> frame rc s t -> bytes t = bytes u -> local_bytes s u v -> mapped v = mapped u ->
  SelectRuntime.origin_links w rt -> program_ok -> In (IFunc (lf_fn (lc_frame l))) md ->
  (forall K ro, SelectRuntime.metadata_kept w u v -> SelectRetained.current_demands skip w md c l u K ro ->
    keeps_row w K (lc_mem l) rc s u v) ->
  (forall K ro, SelectRuntime.metadata_kept w u v -> SelectRetained.current_demands skip w md c l u K ro ->
    SelectRetained.demands w md K (lc_mem l) ro v (lc_frame l) (get_reg S64 RBP v) []) ->
  SelectRetained.resident w md c l v /\ SelectLocalState.live w md c l v.
Proof.
  intros Live Kept Ready (_ & _ & _ & Point) Empty Roots Plan Ctx State Before Same Local Map Origins [V _] Member Row Update.
  assert (Base : local_objects (lf_fn (lc_frame l)) <> [] -> get_reg S64 RBP u = (stack s - 8)%Z)
    by (intro Has; rewrite <- (proj1 (Kept Has)); exact (proj1 Before)).
  pose proof (SelectLocalState.active_base _ _ _ _ (here _ _ _ _ State)) as After.
  assert (Area : exit_area rc s u).
  { destruct (area _ _ _ _ State _ _ Plan Ctx) as [A B C D E F Access G H].
    constructor; try assumption. intros p Range. unfold accessible. rewrite <- Map. now apply Access. }
  split.
  2: { intro Has. specialize (Base Has). pose proof (proj2 (Kept Has)) as Words.
       refine (SelectLocalState.carry w md c l u l v s Live eq_refl eq_refl eq_refl (fun b => Point b None) (fun b => Point b None) eq_refl (fun _ _ H => H) Base After _ Has).
       intros p r f P R x n Test. unfold f in *. rewrite Plan in P. injection P as <-. rewrite Ctx in R. injection R as <-.
       exact (SelectLocalKeep.kept_binding _ _ _ _ _ _ _ _ _ _ Test Area Words). }
  eapply change_roots; [exact Ready|exact Roots|reflexivity|exact Map|exact (outer_change _ _ _ _ (bounds_at _ _ _ _ State) Map Local)|reflexivity|reflexivity| |].
  { intros K ro Meta Homes. destruct (local_objects (lf_fn (lc_frame l))) eqn:Objs; [now apply SelectLocalHomes.absent|].
    specialize (Base ltac:(discriminate)). specialize (Kept ltac:(discriminate)) as [_ Keep].
    eapply SelectLocalHomes.keep_homes; [exact Base|exact After|exact Homes|reflexivity|reflexivity| |intros; reflexivity|].
    - intros plan ctx P R _. rewrite Plan in P. injection P as <-. rewrite Ctx in R. injection R as <-. now split.
    - intros. eapply SelectRetained.home_change; eauto. }
  intros K ro Meta Old Waiting Init Words. split.
  { refine (local_map _ _ _ _ _ _ _ _ _ Ready Origins V Member
      Plan Ctx State Before Same Local Map Init Meta _ (fun d _ => Row _ _ Meta Old d) Words).
    destruct (local_objects (lf_fn (lc_frame l))) eqn:Objs.
    - intros F o Loaded Young. pose proof Loaded as (_ & _ & List & _).
      eapply SelectAuxRow.update_row; [exact Meta|exact List|exact Young|].
      intros i I. destruct (SelectAuxPrivate.array_name _ _ _ _ _ s _ _ _ V Member Plan Ctx
        ltac:(intros _ x n H; now rewrite Objs in H) F Loaded I) as (x & n & obj & root & H & _).
      now rewrite Objs in H.
    - exact (SelectAuxPrivate.private_arrays _ _ _ _ _ _ _ _ _ _ _ V Member Plan Ctx Meta Map
        (SelectAuxPrivate.headers_at _ _ _ _ _ _ _ _ Live (Base ltac:(discriminate)) (fun b => Point b None) Plan Ctx) Area (proj2 (Kept ltac:(discriminate)))). }
  destruct (in_body c l v K ro (fun b => Point b None)) as [Now Parents]. split.
  - apply SelectRetained.at_cut; [exact Empty|]. apply Now. now apply Update.
  - apply Parents. destruct (suspended_at _ _ _ _ State) as (ls & Chain & Count).
    assert (Prior : chain md (call_machine c) (lc_callers l) s u ls) by (eapply higher_chain; [exact Chain|intros; symmetry; apply Local; lia]).
    eapply SelectRetained.waiting_intro; [exact Chain|exact (here _ _ _ _ State)|].
    eapply SelectRetained.waiting_change; [exact Prior| |reflexivity|apply SelectRetained.same_rows|exact Meta|intros; apply Local; lia].
    apply (proj1 (proj2 (in_body c l u K ro (fun b => Point b None)))) in Waiting.
    destruct Waiting as (nodes & All & Prefix). destruct (lc_callers l) as [|x xs]; [inversion Count; constructor|].
    specialize (Prefix ltac:(discriminate) pl rc Plan Ctx).
    assert (Restored : chain md (call_machine c) (x::xs) s t ls) by (eapply higher_chain; [exact Prior|intros; now rewrite Same]).
    pose proof (suspended_prefix _ _ _ _ _ _ _ Restored Before) as Seen.
    unfold top_link in *. rewrite Same,(proj2 (proj2 (chain_bounds _ _ _ _ _ _ Prior))) in Seen.
    assert (Move : forall ls tail head, linked_prefix t tail head ls -> linked_prefix u tail head ls).
    { induction ls0; intros tail head H; [exact H|]. simpl in *. rewrite Same in H. intuition. }
    apply Move in Seen.
    rewrite (SelectRetained.prefix_unique _ _ _ _ _ Seen Prefix (eq_trans (eq_sym (Forall2_length Count)) (Forall2_length (SelectRetained.waiting_all_temps _ _ _ _ _ _ _ _ All)))). exact All.
Qed.

Lemma result_roots skip c l u v s pl rc t :
  SelectLocalState.live w md c l u -> get_reg S64 RBP t = get_reg S64 RBP u ->
  SelectLocalKeep.local_words rc (allocated_placement (lf_fn (lc_frame l)) pl rc) s u v ->
  SelectRuntime.ready w md c -> frame_ready l -> SelectForwardWindow.vacant (lf_fn (lc_frame l)) (lf_at (lc_frame l)) ->
  SelectRetained.resident_with skip w md c l u ->
  Abi.lower_function (Abi.module_symbols md) (lf_fn (lc_frame l)) = Some pl ->
  allocated_context (Abi.module_symbols md) (lf_fn (lc_frame l)) pl = Some rc ->
  active_frame c s l v -> frame rc s t -> bytes t = bytes u -> local_bytes s u v -> mapped v = mapped u ->
  SelectRuntime.origin_links w rt -> program_ok -> In (IFunc (lf_fn (lc_frame l))) md ->
  (forall K ro, SelectRuntime.metadata_kept w u v -> SelectRetained.current_demands skip w md c l u K ro ->
    keeps_row w K (lc_mem l) rc s u v) ->
  (forall K ro, SelectRuntime.metadata_kept w u v -> SelectRetained.current_demands skip w md c l u K ro ->
    SelectRetained.demands w md K (lc_mem l) ro v (lc_frame l) (get_reg S64 RBP v) []) ->
  SelectRetained.resident w md c l v /\ SelectLocalState.live w md c l v.
Proof.
  intros Live BP Kept. exact (result_roots_by skip c l u v s pl rc t Live (fun _ => conj BP Kept)).
Qed.

Lemma empty_result_roots skip c l u v s pl rc t :
  local_objects (lf_fn (lc_frame l)) = [] ->
  SelectRuntime.ready w md c -> frame_ready l -> SelectForwardWindow.vacant (lf_fn (lc_frame l)) (lf_at (lc_frame l)) ->
  SelectRetained.resident_with skip w md c l u ->
  Abi.lower_function (Abi.module_symbols md) (lf_fn (lc_frame l)) = Some pl ->
  allocated_context (Abi.module_symbols md) (lf_fn (lc_frame l)) pl = Some rc ->
  active_frame c s l v -> frame rc s t -> bytes t = bytes u -> local_bytes s u v -> mapped v = mapped u ->
  SelectRuntime.origin_links w rt -> program_ok -> In (IFunc (lf_fn (lc_frame l))) md ->
  (forall K ro, SelectRuntime.metadata_kept w u v -> SelectRetained.current_demands skip w md c l u K ro ->
    keeps_row w K (lc_mem l) rc s u v) ->
  (forall K ro, SelectRuntime.metadata_kept w u v -> SelectRetained.current_demands skip w md c l u K ro ->
    SelectRetained.demands w md K (lc_mem l) ro v (lc_frame l) (get_reg S64 RBP v) []) ->
  SelectRetained.resident w md c l v.
Proof.
  intros Nil Ready Frame Empty Roots Plan Ctx State Before Same Local Map Origins Program Member Row Update.
  exact (proj1 (result_roots_by skip c l u v s pl rc t (fun H => False_rect _ (H Nil)) (fun H => False_rect _ (H Nil))
    Ready Frame Empty Roots Plan Ctx State Before Same Local Map Origins Program Member Row Update)).
Qed.

(** The IR has already bound the result when the processor starts
    copying it. Keeping the exact cursor lets a caller retain its
    execution history even if two histories have identical regions. *)
Definition cursor_post l c next j v := next = l /\ rep outputs md (inv_by mode) c next j v.

Lemma cursor_regions c stop l pc u :
  run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts outputs md) (cursor_post l) c stop l pc u ->
  run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts outputs md)
    (region_post (lc_mem l) (rep outputs md (inv_by mode))) c stop l pc u.
Proof.
  intro Run. apply as_tree in Run. apply as_tree.
  refine (SelectRun.carry_path a OutsideStep OutsideStep _ _ _ _ _ _ _ _ _ _ l _ _ _ _
    (fun _ _ _ _ _ e => e) _ (fun _ _ _ _ _ e => e) Run (rt_refl _ _ _)).
  intros z j v _ [-> Point]. now split.
Qed.

(** An indirect call jumps over the generic adapter after copying
    the result. That jump changes only the program counter. *)
Lemma finish_channel_exact c l last v : channel_exit md outputs (lc_frame l) (lc_callers l) last ->
  (forall j, item_start outputs md j -> inv_by mode c l j v) ->
  run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts outputs md)
    (cursor_post l) c (cuts outputs md last) l last v.
Proof.
  intros [([Cut Start] & Site)|(name & dst & At & Open & Label & [Cut Start] & Site)] Restore.
  - rewrite Cut. apply local_leaf. split; [reflexivity|]. split; [destruct l as [[] cs m fuel]; apply Site|now apply Restore].
  - rewrite Open. eapply routed_line; [exact At|apply ordinary_here; discriminate| |].
    + exists (Basic (Amd64AuditDecode.Jump None name)). split; [reflexivity|].
      intros addr size need Touch. rewrite file_attempted_basic in Touch. discriminate.
    + intro h. assert (GoTo : file_step a h last (ins0 "jmp"%string [sym name]) v = Some (Go dst,v)).
      { change (option_map (fun k => (Go k,v)) (label_pc (output_lines outputs) name) = Some (Go dst,v)). now rewrite Label. }
      unfold ins0 in GoTo. rewrite GoTo. exists l. split; [apply rt_refl|]. rewrite Cut. apply local_leaf.
      split; [reflexivity|]. split; [destruct l as [[] cs m fuel]; apply Site|now apply Restore].
Qed.

Lemma finish_channel_by c l last v : channel_exit md outputs (lc_frame l) (lc_callers l) last ->
  (forall j, item_start outputs md j -> inv_by mode c l j v) ->
  run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts outputs md)
    (region_post (lc_mem l) (rep outputs md (inv_by mode))) c (cuts outputs md last) l last v.
Proof. intros Exit Restore. apply cursor_regions. now apply finish_channel_exact. Qed.

(** A result slot cannot also hold the [[lower]] of a readable
    pointer. The located store distinguishes integers from bounds,
    even if the two words have the same bits. *)
Lemma result_word l s rc t u e n x k off :
  let pm := lo_place lo (lf_fn (lc_frame l)) in
  slot_ok rc s t e -> (forall cap, lf_store (lc_frame l) (HSlot e) <> CCap cap) ->
  read_temp pm (lf_store (lc_frame l)) n P = Some (WPtr (mkPtr x k)) ->
  pm_lower pm n = HSlot off -> (off mod 8 = 0)%Z ->
  contents s (SelectResult.install_slot s e u t) off = contents s t off.
Proof.
  intros pm Good Cell Read Slot Align. refine (spill_other s t e (get_reg S64 RDX t) off _ Align (slot_align _ _ _ _ Good)).
  intros ->. apply (Cell k). rewrite <- Slot. exact (LocatedLive.lower_read pm _ n x k Read).
Qed.

(** If two names share the result slot, the located store gives both
    pointers the same capability. Every other root keeps its word,
    even if the caller first spills the address. *)
Lemma pointer_roots_by c l u v d s off pl rc t mid :
  let pm := lo_place lo (lf_fn (lc_frame l)) in
  SelectLocalState.live w md c l u -> (local_objects (lf_fn (lc_frame l)) <> [] -> In (d,P) (pm_temps pm)) ->
  SelectRuntime.ready w md c -> frame_ready l -> SelectForwardWindow.vacant (lf_fn (lc_frame l)) (lf_at (lc_frame l)) ->
  SelectRetained.resident_with [d] w md c l u ->
  Abi.lower_function (Abi.module_symbols md) (lf_fn (lc_frame l)) = Some pl ->
  allocated_context (Abi.module_symbols md) (lf_fn (lc_frame l)) pl = Some rc ->
  active_frame c s l v -> pm_lower pm d = HSlot off ->
  frame rc s t -> slot_ok rc s t off -> bytes t = bytes u -> get_reg S64 RBP t = get_reg S64 RBP u ->
  local_bytes s u v -> bytes v = write_at S64 (bytes mid) (at_slot s off) (get_reg S64 RCX u) -> mapped v = mapped u ->
  SelectRuntime.origin_links w rt -> program_ok -> In (IFunc (lf_fn (lc_frame l))) md ->
  (local_objects (lf_fn (lc_frame l)) <> [] -> forall e, (e mod 8 = 0)%Z -> pm_home pm d <> HSlot e -> contents s mid e = contents s t e) ->
  (forall e, (e mod 8 = 0)%Z -> (forall n, slot (rc_cx rc) (KTmp n) <> Some e) -> contents s mid e = contents s t e) ->
  (forall n x k e, read_temp pm (lf_store (lc_frame l)) n P = Some (WPtr (mkPtr x k)) ->
    pm_lower pm n = HSlot e -> (e mod 8 = 0)%Z -> contents s mid e = contents s t e) ->
  SelectRetained.resident w md c l v /\ SelectLocalState.live w md c l v.
Proof.
  intros pm Live Temp Ready Frame Empty Roots Plan Ctx State Dest Before Slot Same BP Local Bytes Map Origins Program Fn AwayHome Payload Other.
  refine (result_roots_by [d] _ _ _ _ _ _ _ _ Live _ Ready Frame Empty Roots Plan Ctx State Before Same Local Map Origins Program Fn _ _).
  { intro Has. specialize (Temp Has). specialize (AwayHome Has). split; [exact BP|].
    intros i Good Free _. assert (Eq : pm = allocated_placement (lf_fn (lc_frame l)) pl rc).
    { unfold pm,lo,layout_of. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
    rewrite <- Eq in Free. specialize (Free d P Temp).
    assert (Ne : i <> off) by (intros ->; apply Free; right; auto).
    pose proof (spill_other s mid off (get_reg S64 RCX u) i Ne (slot_align _ _ _ _ Good) (slot_align _ _ _ _ Slot)) as Kept.
    rewrite (AwayHome i (slot_align _ _ _ _ Good) ltac:(intro E; apply Free; left; auto)) in Kept.
    unfold contents in Kept |- *. cbn [set_bytes bytes] in Kept. now rewrite Bytes,Kept,Same. }
  { intros K ro Meta [_ [ptr [_ Root]]] e Al Away Old. unfold contents. rewrite Bytes.
    eapply SelectMapKeep.classified_more with (K:=K) (m:=lc_mem l); [exact Meta| |auto|].
    - intros x obj Keep At. split; [exact Keep|now exists obj].
    - destruct (Z.eq_dec e off) as [->|Ne].
      + rewrite read_write_at_same. unfold get_reg in *. rewrite wrap_wrap. exact (classify_home _ _ _ _ _ _ _ Root).
      + pose proof (spill_other s mid off (get_reg S64 RCX u) e Ne Al (slot_align _ _ _ _ Slot)) as Kept.
        rewrite (Payload e Al (fun n => Away (KTmp n) (or_intror (ex_intro _ n eq_refl)))) in Kept. unfold contents in Kept. cbn [set_bytes bytes] in Kept. now rewrite Kept,Same. }
  intros K ro Meta [Old [[addr cap] [Value Root]]] n [x k] Class Need _ Read e Low.
  destruct (here _ _ _ _ State) as (p & q & A & B & Body). rewrite Plan in A. injection A as <-. rewrite Ctx in B. injection B as <-.
  change (pm_lower pm n = HSlot e) in Low.
  rewrite (proj1 (body_frame _ _ _ _ _ Body)). unfold SelectRuntime.word_at. rewrite Bytes.
  destruct (Z.eq_dec e off) as [->|Ne].
  - pose proof (LocatedLive.lower_read pm _ n x k Read) as N.
    pose proof (LocatedLive.lower_read pm _ d addr cap Value) as D. rewrite Low in N. rewrite Dest in D.
    rewrite D in N. injection N as <-. unfold at_slot. rewrite read_write_at_same.
    unfold get_reg in *. rewrite wrap_wrap. eapply SelectRetained.home_change; [exact Root|reflexivity|auto|auto|auto|exact Meta].
  - specialize (Old n (mkPtr x k) Class Need ltac:(intros [->|[]]; congruence) Read e Low).
    assert (Member : In (n,P) (pm_temps pm)) by (unfold pm,lo,layout_of; now rewrite LocatedNeed.allocated_inventory).
    destruct (body_homes _ _ _ _ _ Body n P (HSlot e) Member (or_intror (conj eq_refl (eq_sym Low)))) as (_ & _ & Align & _).
    rewrite <- BP,(proj1 Before) in Old. rewrite read_write_at_apart.
    + specialize (Other n x k e Read Low Align). unfold contents,at_slot in Other. rewrite Other,Same.
      eapply SelectRetained.home_change; [exact Old|reflexivity|auto|auto|auto|exact Meta].
    + pose proof (slot_align _ _ _ _ Slot). unfold at_slot. cbn. pose proof (Z.div_mod e 8 ltac:(lia)). pose proof (Z.div_mod off 8 ltac:(lia)). lia.
Qed.

Lemma pointer_roots c l u v d s off pl rc t mid :
  let pm := lo_place lo (lf_fn (lc_frame l)) in
  SelectLocalState.live w md c l u -> In (d,P) (pm_temps pm) ->
  SelectRuntime.ready w md c -> frame_ready l -> SelectForwardWindow.vacant (lf_fn (lc_frame l)) (lf_at (lc_frame l)) ->
  SelectRetained.resident_with [d] w md c l u ->
  Abi.lower_function (Abi.module_symbols md) (lf_fn (lc_frame l)) = Some pl ->
  allocated_context (Abi.module_symbols md) (lf_fn (lc_frame l)) pl = Some rc ->
  active_frame c s l v -> pm_lower pm d = HSlot off ->
  frame rc s t -> slot_ok rc s t off -> bytes t = bytes u -> get_reg S64 RBP t = get_reg S64 RBP u ->
  local_bytes s u v -> bytes v = write_at S64 (bytes mid) (at_slot s off) (get_reg S64 RCX u) -> mapped v = mapped u ->
  SelectRuntime.origin_links w rt -> program_ok -> In (IFunc (lf_fn (lc_frame l))) md ->
  (forall e, (e mod 8 = 0)%Z -> pm_home pm d <> HSlot e -> contents s mid e = contents s t e) ->
  (forall e, (e mod 8 = 0)%Z -> (forall n, slot (rc_cx rc) (KTmp n) <> Some e) -> contents s mid e = contents s t e) ->
  (forall n x k e, read_temp pm (lf_store (lc_frame l)) n P = Some (WPtr (mkPtr x k)) ->
    pm_lower pm n = HSlot e -> (e mod 8 = 0)%Z -> contents s mid e = contents s t e) ->
  SelectRetained.resident w md c l v /\ SelectLocalState.live w md c l v.
Proof.
  intros pm Live Temp Ready Frame Empty Roots Plan Ctx State Dest Before Slot Same BP Local Bytes Map Origins Program Fn Away.
  exact (pointer_roots_by c l u v d s off pl rc t mid Live (fun _ => Temp) Ready Frame Empty Roots Plan Ctx State Dest
    Before Slot Same BP Local Bytes Map Origins Program Fn (fun _ => Away)).
Qed.

Lemma empty_pointer_roots c l u v d s off pl rc t mid :
  let pm := lo_place lo (lf_fn (lc_frame l)) in
  local_objects (lf_fn (lc_frame l)) = [] ->
  SelectRuntime.ready w md c -> frame_ready l -> SelectForwardWindow.vacant (lf_fn (lc_frame l)) (lf_at (lc_frame l)) ->
  SelectRetained.resident_with [d] w md c l u ->
  Abi.lower_function (Abi.module_symbols md) (lf_fn (lc_frame l)) = Some pl ->
  allocated_context (Abi.module_symbols md) (lf_fn (lc_frame l)) pl = Some rc ->
  active_frame c s l v -> pm_lower pm d = HSlot off ->
  frame rc s t -> slot_ok rc s t off -> bytes t = bytes u -> get_reg S64 RBP t = get_reg S64 RBP u ->
  local_bytes s u v -> bytes v = write_at S64 (bytes mid) (at_slot s off) (get_reg S64 RCX u) -> mapped v = mapped u ->
  SelectRuntime.origin_links w rt -> program_ok -> In (IFunc (lf_fn (lc_frame l))) md ->
  (forall e, (e mod 8 = 0)%Z -> (forall n, slot (rc_cx rc) (KTmp n) <> Some e) -> contents s mid e = contents s t e) ->
  (forall n x k e, read_temp pm (lf_store (lc_frame l)) n P = Some (WPtr (mkPtr x k)) ->
    pm_lower pm n = HSlot e -> (e mod 8 = 0)%Z -> contents s mid e = contents s t e) ->
  SelectRetained.resident w md c l v.
Proof.
  intros pm Nil Ready Frame Empty Roots Plan Ctx State Dest Before Slot Same BP Local Bytes Map Origins Program Fn Payload Other.
  exact (proj1 (pointer_roots_by c l u v d s off pl rc t mid (fun H => False_rect _ (H Nil)) (fun H => False_rect _ (H Nil))
    Ready Frame Empty Roots Plan Ctx State Dest Before Slot Same BP Local Bytes Map Origins Program Fn
    (fun H => False_rect _ (H Nil)) Payload Other)).
Qed.

Lemma finish_pointer_exact c l pc u d : SelectRuntime.origin_links w rt -> inv_at_by mode [d] c l pc u ->
  run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts outputs md) (cursor_post l) c false l pc u.
Proof.
  intros Origins [Ready External Origin Path Replay Map Phase Roots Program Live Bank].
  pose proof Program as (V & Plain & Reads & Env).
  pose proof (proj1 (reached_ready _ _ _ _ _ V Plain Reads Env Ready Path)) as Member.
  destruct Phase as [rc pop Suffix Frame Room Empty (Here & Interior & Exit) (pl & Plan & Ctx) Pending].
  set (lines := (release pop ++ rfast_result rc Plan.Registers (SelectResult.pointer_channel d))%list) in *.
  destruct Pending as [Temp [Pending|(s & e & off & Dest & Slot & Low & Lower & Home & Cell & Bounds & Pending)]].
  2: { assert (Run : fragment result a c ge lo (fun dst next v =>
         dst = None /\ next = l /\ exists h g, v = SelectResult.install_pair s e off g (released pop h u)) lines pc l u).
       { apply release_step; [exact Room|]. intro h. destruct (Pending h) as (Zero & Before & Good & Root & _).
         eapply SelectResult.resume_spilled_pointer; [exact Zero|exact Bounds|exact Before|exact Dest|exact Slot|exact Good|exact Low|exact Root|].
         intro g. now exists h,g. }
       set (last := pc + List.length lines) in *.
       replace false with (match lines with [] => cuts outputs md pc | _ => false end) by
         (unfold lines,release; destruct (pop >? 0)%Z; reflexivity).
       refine (placed_local mode c ge lo (cuts outputs md) (cursor_post l)
         _ last l _ lines pc l u (result_stays mode rc pop (General (SelectResult.Pair d))) (rt_refl _ _ _) Here eq_refl Interior Run).
       intros dst next v j _ (-> & -> & h & g & ->) Dst. change (j = last) in Dst. subst j.
       destruct (Pending h) as (_ & Before & Good & Root & Write). specialize (Write g).
       assert (New : let v := SelectResult.install_pair s e off g (released pop h u) in
         SelectRetained.resident w md c l v /\ SelectLocalState.live w md c l v).
       2: { destruct New. apply finish_channel_exact; [exact Exit|]. intros j Start. constructor; try assumption.
            - change (backed c (released pop h u)). unfold backed. rewrite released_map. exact Map.
            - apply running; eauto. }
       refine (pointer_roots _ _ _ _ _ _ _ _ _ _ (SelectResult.install_slot s e g (released pop h u)) Live Temp Ready Frame Empty Roots
           Plan Ctx Write Lower Before Root (released_bytes _ _ _) _ _ _ (released_map pop h u) Origins Program Member _ _ _).
         + apply released_reg. discriminate.
         + intros p Away. rewrite <- (released_bytes pop h u). apply (pair_local _ _ _ _ _ g Before Good Root).
           unfold top_link. now rewrite released_bytes.
         + unfold SelectResult.install_pair. cbn [set_bytes bytes]. now rewrite released_reg by discriminate.
         + intros i Al Away. refine (spill_other s (released pop h u) e (get_reg S64 RDX (released pop h u)) i _ Al (slot_align _ _ _ _ Good)). congruence.
         + intros i Al Away. refine (spill_other s (released pop h u) e (get_reg S64 RDX (released pop h u)) i _ Al (slot_align _ _ _ _ Good)).
           intros ->. now apply (Away d).
         + intros. eapply result_word; eassumption. }
  set (flags := fun _ : flag => false).
  set (t := released pop flags u).
  assert (Run : fragment result a c ge lo (fun dst next v =>
    dst = None /\ next = l /\ (exists s off, (active_frame c s l v /\ pm_lower (lo_place lo (lf_fn (lc_frame l))) d = HSlot off) /\
      frame rc s t /\ slot_ok rc s t off /\ bytes v = write_at S64 (bytes u) (at_slot s off) (get_reg S64 RCX u)) /\ mapped v = mapped u)
    lines pc l u).
  { apply release_step; [exact Room|]. intro h.
    pose proof (SelectResult.resume_pointer (result:=result) _ a c ge lo
      (pc + List.length (release pop)) _ rc d l (Pending h)) as Run.
    eapply result_post; [exact Run|]. intros dst next v (-> & -> & (s & off & Done & Before & Slot & Bytes) & Map').
    split; [reflexivity|]. split; [reflexivity|]. split; [|now rewrite Map',released_map].
    exists s,off. split; [exact Done|]. rewrite released_bytes,released_reg in Bytes by discriminate.
    unfold t,released in *. destruct (pop >? 0)%Z.
    all: split; [exact Before|]; split; [destruct Slot; constructor; assumption|exact Bytes]. }
  set (last := pc + List.length lines) in *.
  replace false with (match lines with [] => cuts outputs md pc | _ => false end) by
    (unfold lines,release; destruct (pop >? 0)%Z; reflexivity).
  refine (placed_local mode c ge lo (cuts outputs md) (cursor_post l)
    _ last l _ lines pc l u (result_stays mode rc pop (General (SelectResult.Pair d))) (rt_refl _ _ _) Here eq_refl Interior Run).
  intros dst next v j _ (-> & -> & (s & off & [Body Dest] & Before & Slot & Bytes) & Effect) Dst. change (j = last) in Dst. subst j.
  assert (New : SelectRetained.resident w md c l v /\ SelectLocalState.live w md c l v).
  2: { destruct New. apply finish_channel_exact; [exact Exit|]. intros j Start. constructor; try assumption.
       - unfold backed. rewrite Effect. exact Map.
       - apply running; eauto. }
  refine (pointer_roots _ _ _ _ _ _ _ _ _ _ t Live Temp Ready Frame Empty Roots Plan Ctx Body Dest Before Slot
      (released_bytes _ _ _) _ _ _ Effect Origins Program Member ltac:(reflexivity) ltac:(reflexivity) ltac:(reflexivity)).
    + apply released_reg. discriminate.
    + intros p Away. rewrite Bytes,<- (released_bytes pop flags u). apply (private_slot _ _ _ _ (get_reg S64 RCX u) Slot Before).
      unfold top_link,t. now rewrite released_bytes.
    + unfold t. now rewrite released_bytes.
Qed.

Lemma finish_pointer_by c l pc u d : SelectRuntime.origin_links w rt -> inv_at_by mode [d] c l pc u ->
  run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts outputs md) (region_post (lc_mem l) (rep outputs md (inv_by mode))) c false l pc u.
Proof. intros Origins Inv. apply cursor_regions. exact (finish_pointer_exact _ _ _ _ d Origins Inv). Qed.

Lemma finish_register_exact c l pc u rc d pop :
  let lines := (release pop ++ rfast_result rc Plan.Registers (channel d))%list in
  let last := pc + List.length lines in
  inv_by mode c l pc u -> frame_ready l -> (0 <= pop <= stack_slack - 16)%Z -> result_window (lc_frame l) (lc_callers l) rc d pop pc ->
  (forall h, pending_result (fun v => exists s, active_frame c s l v) rc d (released pop h u)) ->
  run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts outputs md) (cursor_post l) c false l pc u.
Proof.
  intros lines last [Ready External Origin Path Replay Map _ Roots Program Live Bank] Frame Room (Here & Interior & Exit) Pending.
  assert (Run : fragment result a c ge lo (fun dst next v =>
    dst = None /\ next = l /\ (exists s, active_frame c s l v) /\ bytes v = bytes u /\ mapped v = mapped u /\
    get_reg S64 RBP v = get_reg S64 RBP u) lines pc l u).
  { apply release_step; [exact Room|]. intro h.
    pose proof (resume_register (result:=result) _ a c ge lo
      (pc + List.length (release pop)) _ rc d l (Pending h)) as Run.
    unfold released in *. destruct (pop >? 0)%Z; exact Run. }
  replace false with (match lines with [] => cuts outputs md pc | _ => false end) by
    (unfold lines,release; destruct (pop >? 0)%Z; reflexivity).
  refine (placed_local mode c ge lo (cuts outputs md) (cursor_post l)
    _ last l _ lines pc l u (result_stays mode rc pop (General (SelectResult.Plain d))) (rt_refl _ _ _) Here eq_refl Interior Run).
  intros dst next v j _ (-> & -> & Body & Effect) Dst. change (j = last) in Dst. subst j.
  apply finish_channel_exact; [exact Exit|]. intros j Start. constructor; try assumption.
  - unfold backed. rewrite (proj1 (proj2 Effect)). exact Map.
  - apply running; auto.
  - destruct Effect as (Bytes & Same & BP). eapply register_roots; try eassumption.
    intros b E. now elim (proj2 (proj2 (proj2 Frame)) b None).
  - destruct Effect as (Bytes & Same & BP). unfold SelectLocalState.live,SelectLocalState.installed_at,SelectLocalState.uninstalled_at.
    now rewrite Bytes,BP.
Qed.
(** A caller may release an argument packet before it saves a result.
    Neither operation changes the words that hold live bounds. *)
Definition keeps_bounds rc s st u v := forall i, (i mod 8 = 0)%Z ->
  ((forall n, slot (rc_cx rc) (KTmp n) <> Some i) \/ exists cap, st (HSlot i) = CCap cap) ->
  contents s v i = contents s u i.

Lemma numeric_roots c l u s pl rc t v :
  SelectLocalState.live w md c l u -> SelectLocalKeep.local_words rc (allocated_placement (lf_fn (lc_frame l)) pl rc) s u v ->
  SelectRuntime.ready w md c -> frame_ready l -> SelectForwardWindow.vacant (lf_fn (lc_frame l)) (lf_at (lc_frame l)) ->
  SelectRetained.resident w md c l u ->
  Abi.lower_function (Abi.module_symbols md) (lf_fn (lc_frame l)) = Some pl ->
  allocated_context (Abi.module_symbols md) (lf_fn (lc_frame l)) pl = Some rc ->
  active_frame c s l v -> frame rc s t -> local_bytes s u v ->
  bytes t = bytes u -> mapped v = mapped u -> get_reg S64 RBP t = get_reg S64 RBP u ->
  SelectRuntime.origin_links w rt -> program_ok -> In (IFunc (lf_fn (lc_frame l))) md ->
  keeps_bounds rc s (lf_store (lc_frame l)) u v ->
  SelectRetained.resident w md c l v /\ SelectLocalState.live w md c l v.
Proof.
  intros Live Kept Ready Frame Empty Roots Plan Ctx Write Before Local Bytes Map BP Origins Program Fn Stable.
  refine (result_roots [] _ _ _ _ _ _ _ _ Live BP Kept Ready Frame Empty Roots Plan Ctx Write Before Bytes Local Map Origins Program Fn _ _).
  - intros K ro Meta _ i Al Away Old.
    rewrite (Stable i Al (or_introl (fun n => Away (KTmp n) (or_intror (ex_intro _ n eq_refl))))).
    eapply SelectMapKeep.classified_more; [exact Meta| |intros k0 i0 h0; exact h0|exact Old].
    intros x obj Keep At. split; [exact Keep|now exists obj].
  - intros K ro Meta [Old _] name [x k] Class Need Not Read off Low.
    apply (proj1 (proj1 (in_body c l u K ro (fun b => proj2 (proj2 (proj2 Frame)) b None)))) in Old.
    destruct (here _ _ _ _ Write) as (p & q & A & B & Body). rewrite Plan in A. injection A as <-. rewrite Ctx in B. injection B as <-.
    assert (Member : In (name,P) (pm_temps (lo_place lo (lf_fn (lc_frame l))))) by
      (unfold lo,layout_of; now rewrite LocatedNeed.allocated_inventory).
    destruct (body_homes _ _ _ _ _ Body name P (HSlot off) Member (or_intror (conj eq_refl (eq_sym Low)))) as (_ & _ & Al & _).
    specialize (Old name (mkPtr x k) Class Need Not Read off Low).
    rewrite <- BP,(proj1 Before) in Old.
    rewrite (proj1 (body_frame _ _ _ _ _ Body)). unfold SelectRuntime.word_at.
    assert (Cell : lf_store (lc_frame l) (HSlot off) = CCap k).
    { rewrite <- Low. exact (LocatedLive.lower_read _ _ name x k Read). }
    pose proof (Stable off Al (or_intror (ex_intro _ k Cell))) as Same.
    unfold contents,at_slot in Same. rewrite Same.
    eapply SelectRetained.home_change; [exact Old|reflexivity|auto|auto|auto|exact Meta].
Qed.

Lemma scalar_roots c l u s pl rc t e v z :
  SelectLocalState.live w md c l u ->
  SelectRuntime.ready w md c -> frame_ready l -> SelectForwardWindow.vacant (lf_fn (lc_frame l)) (lf_at (lc_frame l)) ->
  SelectRetained.resident w md c l u ->
  Abi.lower_function (Abi.module_symbols md) (lf_fn (lc_frame l)) = Some pl ->
  allocated_context (Abi.module_symbols md) (lf_fn (lc_frame l)) pl = Some rc ->
  active_frame c s l v -> frame rc s t -> slot_ok rc s t e ->
  (forall cap, lf_store (lc_frame l) (HSlot e) <> CCap cap) ->
  bytes t = bytes u -> mapped v = mapped u -> get_reg S64 RBP t = get_reg S64 RBP u ->
  bytes v = write_at S64 (bytes t) (at_slot s e) z ->
  SelectRuntime.origin_links w rt -> program_ok -> In (IFunc (lf_fn (lc_frame l))) md ->
  (exists n k, slot (rc_cx rc) (KTmp n) = Some e /\ In (n,k) (pm_temps (lo_place lo (lf_fn (lc_frame l)))) /\
     pm_home (lo_place lo (lf_fn (lc_frame l))) n = HSlot e) ->
  SelectRetained.resident w md c l v /\ SelectLocalState.live w md c l v.
Proof.
  intros Live Ready Frame Empty Roots Plan Ctx Write Before Good Cell Bytes Map BP Stored Origins Program Fn (n & kind & Slot & Temp & Home).
  refine (numeric_roots _ _ _ _ _ _ _ _ Live _ Ready Frame Empty Roots Plan Ctx Write Before _ Bytes Map BP Origins Program Fn _).
  - intros i Safe Free _. unfold lo,layout_of in Temp,Home. cbn [allocated_layout lo_place] in Temp,Home.
    unfold function_placement in Temp,Home. rewrite Plan,Ctx in Temp,Home.
    assert (Ne : i <> e) by (intros ->; apply (Free n kind Temp); left; auto).
    pose proof (spill_other s t e z i Ne (slot_align _ _ _ _ Safe) (slot_align _ _ _ _ Good)) as Kept.
    unfold contents in Kept |- *. cbn [set_bytes bytes] in Kept. now rewrite Stored,Kept,Bytes.
  - intros p Away. rewrite Stored, <- Bytes. apply (private_slot _ _ _ _ z Good Before).
    unfold top_link. now rewrite Bytes.
  - intros i Al Away. assert (Ne : i <> e).
    { intros ->. destruct Away as [Free|[k Eq]]; [exact (Free n Slot)|exact (Cell k Eq)]. }
    pose proof (spill_other s t e z i Ne Al (slot_align _ _ _ _ Good)) as Kept.
    unfold contents in Kept |- *. cbn [set_bytes bytes] in Kept. now rewrite Stored,Kept,Bytes.
Qed.


Lemma finish_register_by c l pc u rc d pop :
  let lines := (release pop ++ rfast_result rc Plan.Registers (channel d))%list in
  let last := pc + List.length lines in
  inv_by mode c l pc u -> frame_ready l -> (0 <= pop <= stack_slack - 16)%Z -> result_window (lc_frame l) (lc_callers l) rc d pop pc ->
  (forall h, pending_result (fun v => exists s, active_frame c s l v) rc d (released pop h u)) ->
  run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts outputs md) (region_post (lc_mem l) (rep outputs md (inv_by mode))) c false l pc u.
Proof. intros lines last Inv Frame Room Window Pending. apply cursor_regions.
  exact (finish_register_exact _ _ _ _ _ _ _ Inv Frame Room Window Pending). Qed.

Lemma finish_spilled_exact c l pc u rc d pop :
  SelectRuntime.origin_links w rt ->
  let lines := (release pop ++ rfast_result rc Plan.Registers (channel d))%list in
  let last := pc + List.length lines in
  inv_by mode c l pc u -> frame_ready l -> (0 <= pop <= stack_slack - 16)%Z -> result_window (lc_frame l) (lc_callers l) rc d pop pc ->
  spill_pending c l rc d pop u ->
  run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts outputs md) (cursor_post l) c false l pc u.
Proof.
  intros Origins lines last [Ready External Origin Path Replay Map _ Roots Program Live Bank] Frame Room (Here & Interior & Exit)
    (Empty & n & pl & s & e & -> & Plan & Ctx & Dest & Slot & [kind [Temp Home]] & Cell & Bounds & Pending).
  assert (Run : fragment result a c ge lo (fun dst next v =>
    dst = None /\ next = l /\ exists h g, v = SelectResult.install_slot s e g (released pop h u)) lines pc l u).
  { apply release_step; [exact Room|]. intro h. destruct (Pending h) as (Zero & Before & Good & _).
    eapply SelectResult.resume_spilled; [exact Zero|exact Bounds|exact Before|exact Dest|exact Slot|exact Good|].
    intro g. now exists h,g. }
  replace false with (match lines with [] => cuts outputs md pc | _ => false end) by
    (unfold lines,release; destruct (pop >? 0)%Z; reflexivity).
  refine (placed_local mode c ge lo (cuts outputs md) (cursor_post l)
    _ last l _ lines pc l u (result_stays mode rc pop (General (SelectResult.Plain (Some n)))) (rt_refl _ _ _) Here eq_refl Interior Run).
  intros dst next v j _ (-> & -> & h & g & ->) Dst. change (j = last) in Dst. subst j.
  destruct (Pending h) as (_ & Before & Good & Write). specialize (Write g).
  pose proof Program as (V & Plain & Reads & Env).
  pose proof (proj1 (reached_ready _ _ _ _ _ V Plain Reads Env Ready Path)) as Fn.
  destruct (scalar_roots _ _ _ _ _ _ _ _ _ (get_reg S64 RDX (released pop h u)) Live Ready Frame Empty Roots Plan Ctx Write Before Good Cell
    (released_bytes pop h u) (released_map pop h u) (released_reg pop h u S64 RBP ltac:(discriminate)) eq_refl
    Origins Program Fn (ex_intro _ n (ex_intro _ kind (conj Slot (conj Temp Home))))) as [Kept Alive].
  apply finish_channel_exact; [exact Exit|]. intros j Start. constructor; try assumption.
  - change (backed c (released pop h u)). unfold backed. rewrite released_map. exact Map.
  - apply running; eauto.
Qed.

(** The caller releases any stack arguments and checks the exception flag.
    When two integers arrive together, the caller must save RDX before
    RCX, even though the IR binds both results in one step. *)
Lemma finish_pending_exact c l pc u rc d pop :
  SelectRuntime.origin_links w rt ->
  let lines := (release pop ++ rfast_result rc Plan.Registers (channels_of d))%list in
  let last := pc + List.length lines in
  inv_by mode c l pc u -> frame_ready l -> (0 <= pop <= stack_slack - 16)%Z ->
  channel_window (lc_frame l) (lc_callers l) rc (channels_of d) pop pc ->
  pending_moves c l u rc pop d ->
  run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts outputs md) (cursor_post l) c false l pc u.
Proof.
  intros Origins lines last Inv Frame Room Window Pending.
  destruct (match d with General _ => true | _ => false end) eqn:Plain.
  { destruct d as [[n|n]| | ]; try discriminate; [|contradiction].
    destruct Pending as [Reg|Spill].
    - exact (finish_register_exact _ _ _ _ _ _ _ Inv Frame Room Window Reg).
    - exact (finish_spilled_exact _ _ _ _ _ _ _ Origins Inv Frame Room Window Spill). }
  destruct Inv as [Ready External Origin Path Replay Map _ Roots Program Live Bank].
  destruct Window as (Here & Interior & Exit).
  assert (Run : fragment result a c ge lo (fun dst next v =>
    dst = None /\ next = l /\ backed c v /\ (exists s, active_frame c s l v) /\ SelectRetained.resident w md c l v /\ SelectLocalState.live w md c l v) lines pc l u).
  { apply release_step; [exact Room|]. intro h. destruct d as [|p n|x y]; [discriminate| |];
      destruct (Pending h) as [Clear Save].
    - exact (resume_lane a c ge lo _ _ rc n p l _ Clear Save).
    - cbn [channels_of rfast_result rreg_slot_stores_acc]. apply result_test; [now apply clear_bit|]. intro g.
      destruct (Save g) as (mid & v & (op & suf & args & First & Safe & Step) & _ & Second & Done).
      pose proof Second as (op' & suf' & args' & Last & _). rewrite First,Last. rewrite Last in Second.
      split; [exact Safe|]. intro k. rewrite Step. exists l. split; [apply rt_refl|]. left. split; [reflexivity|].
      eapply complete_move; [exact Second|apply rt_refl|exact (conj eq_refl (conj eq_refl Done))]. }
  replace false with (match lines with [] => cuts outputs md pc | _ => false end) by
    (unfold lines,release; destruct (pop >? 0)%Z,d as [[[n|]|n]| | ]; reflexivity).
  refine (placed_local mode c ge lo (cuts outputs md) (cursor_post l)
    _ last l _ lines pc l u (result_stays mode rc pop d) (rt_refl _ _ _) Here eq_refl Interior Run).
  intros dst next v j _ (-> & -> & Back & State & Kept & Alive) Dst. change (j = last) in Dst. subst j.
  apply finish_channel_exact; [exact Exit|]. intros j Start. constructor; try assumption.
  - apply running; auto.
Qed.

Lemma finish_spilled_by c l pc u rc d pop :
  SelectRuntime.origin_links w rt ->
  let lines := (release pop ++ rfast_result rc Plan.Registers (channel d))%list in
  let last := pc + List.length lines in
  inv_by mode c l pc u -> frame_ready l -> (0 <= pop <= stack_slack - 16)%Z -> result_window (lc_frame l) (lc_callers l) rc d pop pc ->
  spill_pending c l rc d pop u ->
  run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts outputs md) (region_post (lc_mem l) (rep outputs md (inv_by mode))) c false l pc u.
Proof. intros Origins lines last Inv Frame Room Window Pending. apply cursor_regions.
  exact (finish_spilled_exact _ _ _ _ _ _ _ Origins Inv Frame Room Window Pending). Qed.

Lemma finish_pending_preserving c l pc u rc d pop :
  SelectRuntime.origin_links w rt ->
  let lines := (release pop ++ rfast_result rc Plan.Registers (channels_of d))%list in
  let last := pc + List.length lines in
  inv_by mode c l pc u -> frame_ready l -> (0 <= pop <= stack_slack - 16)%Z ->
  channel_window (lc_frame l) (lc_callers l) rc (channels_of d) pop pc ->
  pending_moves c l u rc pop d ->
  run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts outputs md) (region_post (lc_mem l) (rep outputs md (inv_by mode))) c false l pc u.
Proof. intros Origins lines last Inv Frame Room Window Pending. apply cursor_regions.
  exact (finish_pending_exact _ _ _ _ _ _ _ Origins Inv Frame Room Window Pending). Qed.

Lemma finish_pending_by c l pc u rc d pop :
  SelectRuntime.origin_links w rt -> inv_by mode c l pc u -> frame_ready l -> (0 <= pop <= stack_slack - 16)%Z ->
  channel_window (lc_frame l) (lc_callers l) rc (channels_of d) pop pc -> pending_moves c l u rc pop d ->
  run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts outputs md) (rep outputs md (inv_by mode)) c false l pc u.
Proof.
  intros Origins Inv Frame Room Window Pending. apply (forget_regions mode).
  exact (finish_pending_preserving c l pc u rc d pop Origins Inv Frame Room Window Pending).
Qed.

(** Each instruction proof starts at a cut that the machine reached.
    It uses the same routing rules to reach the next cut or to pass
    control to another file. *)
Definition family_post_by (post : Memory.mem -> function_call -> lconfig -> nat -> machine -> Prop)
    (fam : plan_item -> bool) := forall x c l pc u,
  fam x = true -> site outputs md x l pc -> cuts outputs md pc = true -> reaches mode c pc u -> inv_by mode c l pc u ->
  run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts outputs md) (post (lc_mem l)) c false l pc u.

Definition run_family_by := family_post_by (fun _ => rep outputs md (inv_by mode)).
Definition preserving_by := family_post_by (fun m => region_post m (rep outputs md (inv_by mode))).

(** A private instruction may write a frame slot. The loader tells us
    which origin describes the row that the collector scans. *)
Definition linked_family_by fam := SelectRuntime.origin_links w rt -> run_family_by fam.
Definition linked_preserving_by fam := SelectRuntime.origin_links w rt -> preserving_by fam.

(** Each proof identifies the next instruction and its address.
    We show that the machine can reach that address without losing
    any memory that the caller mapped. *)
Lemma run_position_by x c s l pc u lines successor (LocalLines : stays_on mode lines) :
  SelectRuntime.origin_links w rt ->
  site outputs md x l pc -> inv_by mode c l pc u ->
  position outputs (index x) (fn x) (lowered x) (context x) (lf_at (lc_frame l)) pc lines ->
  lines <> [] -> active_frame c s l u ->
  (forall b, lf_at (lc_frame l) <> Enter b None) ->
  private_impl result md c s a ge lo lines l u successor ->
  (forall j, pc < j < pc + List.length lines -> cuts outputs md j = false) ->
  (forall dst next j, lreachable ge lo l next -> successor dst next ->
    destination (output_lines outputs) (pc + List.length lines) dst j ->
    ordinary_cut outputs md j /\ (exists y, site outputs md y next j) /\ frame_ready next) ->
  run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts outputs md)
    (region_post (lc_mem l) (rep outputs md (inv_by mode))) c false l pc u.
Proof.
  intros Origins (_ & _ & Listing & _) [Ready Outside Origin Path Replay Map _ Roots Program Live Bank]
    Pos Nonempty State First Impl Interior Exit.
  pose proof Path as (fuel & initial & first & Neg & Start & Steps).
  pose proof (position_lines _ _ _ _ _ Listing _ _ _ Pos) as Here.
  specialize (Impl (bounds_at _ _ _ _ State) (here _ _ _ _ State)). destruct lines as [|line lines]; [contradiction|].
  refine (segment_local mode c ge lo (cuts outputs md) (region_post (lc_mem l) (rep outputs md (inv_by mode)))
    _ _ l _ _ _ _ _ LocalLines (rt_refl _ _ _) Here eq_refl Interior (Impl pc Here)).
  intros dst next v j Reach [[Next Rep] [Effect Flow]] Dst.
  destruct (Exit dst next j Reach Next Dst) as ([Cut Begin] & Site & Frame).
  split; [exact Cut|]. split; [now rewrite (proj1 Effect)|]. split; [exact Site|]. constructor; try assumption.
  - exists fuel,initial,first. split; [exact Neg|]. split; [exact Start|eapply append_core; eassumption].
  - destruct Flow as (results & Local & _). exact (replay_local _ _ _ _ Program Ready Replay Local).
  - unfold backed. rewrite (proj1 (proj2 (proj2 (proj2 Effect)))). exact Map.
  - apply running; [exact Frame|exists s; eapply keep_frame; eassumption|exact Begin].
  - eapply private_roots; [exact Ready|exact State|exact Rep|exact Roots|exact Effect| |exact First|exact (fun b => proj2 (proj2 (proj2 Frame)) b None)|exact Origins|exact Program|exact Path|exact Live| | |].
    { destruct Flow as (results & Local & [Same _] & _). exact Same. }
    { destruct Flow as (results & Local & (_ & _ & Words) & _). exact Words. }
    { intros K ro pl rc f Lower Ctx Meta BP [Current _]. destruct Flow as (results & Local & _ & Slots).
      rewrite BP in Current.
      eapply flow_row; eassumption. }
    intros K ro Meta Old. destruct Flow as (results & Local & _ & Slots). destruct Program as (V & Plain & Reads & Env).
    eapply local_demands; [exact V|exact Plain|exact Reads|exact Env|exact Ready|exact Path|exact Local|exact Slots|
      exact (here _ _ _ _ State)|exact Rep|exact Meta|exact (proj1 Effect)|exact Old].
  - destruct Flow as (results & Local & Keep & Slots).
    eapply keep_locals; [exact State|exact Rep|exact Live|exact First|exact (fun b => proj2 (proj2 (proj2 Frame)) b None)|exact Effect|exact Keep].
  - destruct Flow as (results & Local & [Same _] & _). unfold balance in *. now rewrite Same,(proj1 Effect),(proj1 (proj2 Effect)).
Qed.
End Routed.

Definition resume_segment c pc u line tail resume fr lf pd cs prior m fuel caller d s parent ret pop :=
  resume_segment_by (FileRun a hs) c pc u line tail resume fr lf pd cs prior m fuel caller d s parent ret pop (file_stays a hs _).
Definition nested_return ResumeAt LocalExit c inner pc u resume f st locals b jump prefix lf cs prior m fuel caller d rc links op K ro arrays :=
  nested_return_by (FileRun a hs) ResumeAt LocalExit c inner pc u resume f st locals b jump prefix lf cs prior m fuel caller d rc links op K ro arrays (file_stays a hs _).
Definition nested_pair ResumeAt LocalExit c inner pc u resume f st b src prefix lf cs m fuel caller d rc links K ro arrays x lw cap :=
  nested_pair_by (FileRun a hs) ResumeAt LocalExit c inner pc u resume f st b src prefix lf cs m fuel caller d rc links K ro arrays x lw cap (file_stays a hs _).
Lemma finish_channel c l last v : channel_exit md outputs (lc_frame l) (lc_callers l) last ->
  (forall j, item_start outputs md j -> inv c l j v) ->
  segment FileCall.owned result a hs (OutsideStep:=OutsideStep) ge lo (cuts outputs md)
    (rep outputs md inv) c (cuts outputs md last) l last v.
Proof.
  intros Exit Restore. apply (forget_regions_from (FileRun a hs) (lc_mem l)).
  exact (finish_channel_by (FileRun a hs) c l last v Exit Restore).
Qed.
Definition finish_pointer := finish_pointer_by (FileRun a hs).
Definition finish_register := finish_register_by (FileRun a hs).
Definition finish_spilled := finish_spilled_by (FileRun a hs).
Definition finish_pending := finish_pending_by (FileRun a hs).
Definition run_family := run_family_by (FileRun a hs).
Definition linked_family := linked_family_by (FileRun a hs).
Definition preserving := preserving_by (FileRun a hs).
Definition linked_preserving := linked_preserving_by (FileRun a hs).
Definition run_position x c s l pc u lines successor :=
  run_position_by (FileRun a hs) x c s l pc u lines successor (file_stays a hs _).
End Families.
End File.

(** A load from a stack [[frame]] reads bytes between zero and 255.
    Both IR instructions and external calls preserve the bounds that
    the caller supplied. *)
Lemma reached_bytes w md ge c l : program_ok md ge -> SelectRuntime.ready w md c -> reached md ge c l ->
  LocatedMemory.canonical_memory (lc_mem l).
Proof.
  intros (V & Plain & Reads & Env) Ready Path.
  destruct (reached_live _ _ _ _ _ V Plain Reads Env Ready Path)
    as (state & Inv & _ & fuel & init & first & (fr & st & Frame & Load & -> & _) & Steps).
  assert (Eq : lc_mem l = c_mem state) by (now destruct Inv).
  rewrite Eq. pose proof (SelectRuntime.initial_bytes _ _ _ Ready) as Bytes. destruct Env as [_ Env].
  change (LocatedMemory.canonical_memory (c_mem (mkConfig fr [] (call_memory c) fuel))) in Bytes.
  clear -Steps Bytes Env. induction Steps; auto. destruct H as [src dst S|src site xs o m e Site Args Safe Bind].
  - eapply LocatedMemory.memory_step; eassumption.
  - exact (LinkedIR.bytes_ok _ _ _ _ Safe).
Qed.

Arguments path w md outputs {rt} a ge {allow_locals skip} c l pc u _.
Arguments paid : clear implicits.
Arguments here : clear implicits.
Arguments area : clear implicits.
Arguments slots : clear implicits.
Arguments suspended_at : clear implicits.
Arguments links : clear implicits.
Arguments continuation : clear implicits.
Arguments entry_aligned : clear implicits.
Arguments current_limit : clear implicits.
Arguments current_origin : clear implicits.
