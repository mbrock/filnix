(** A nested call returns a single or double in XMM0. The callee
    loads the value through RAX and clears the exception flag there.
    The caller reads the low lane only after it checks that flag. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps.
From Backend Require Import Asm Plan Layout Emit Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AllocatedHome
  Amd64StaticUsesLines Amd64AuditCompiler Amd64Compiled Amd64Xmm Amd64File Located LocatedAllocation
  Gimso SelectRep SelectFile SelectFragment SelectMoves SelectReturn SelectCall SelectStack SelectResult
  SelectImportLane SelectDriver SelectInv SelectRelease SelectReservation SelectSpill SelectLanes.
From Backend Require SelectRuntime SelectRetained SelectForwardTrace LocatedReplay SelectMapLocal.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section CallerMode.
Context {allow_locals : bool}.

Lemma return_lane {result : FileCall.exit_contract} {rt code} (a : addresses rt code) c ge lo pc resume f st locals b src first
    lf pd cs m fuel rc u x p (post : option target -> lconfig -> machine -> Prop) :
  let s := call_machine c in let k := lane_class p in let pm := lo_place lo f in
  let l := mkLConfig (mkLFrame f st locals None (Exec b [] (JRet src))) ((lf,pd)::cs) m fuel in
  lreachable ge lo first l -> frame rc s u -> exit_area rc s u -> input_word (short p) rc s u (view pm st) src x ->
  (resume < List.length code)%nat -> caller_pc s = address_of a resume ->
  (forall v, (forall q, q < tls s + 16 \/ tls s + 24 <= q -> bytes v q = bytes u q) ->
    mapped v = mapped u -> get_reg S64 RAX v = 0 ->
    value_x ge (view pm st) k src = Some (WInt (read_lane p XMM0 v)) ->
    stack v = wrap S64 (stack s + 8) -> get_reg S64 RBP v = get_reg S64 RBP s -> top_link s v = top_link s s ->
    (forall r, In r callee_saved_hregs -> get_reg S64 (home_register r) v = get_reg S64 (home_register r) s) ->
    exists next, lreachable ge lo l next /\ post (Some (Resume resume)) next v) ->
  fragment result a c ge lo post
    (rejump_lines rc b None (EJumpPlain (PReturnValue (RClass k) src Plan.Registers))) pc first u.
Proof.
  intros s k pm l Skip Frame Area Input Bound Address Finish.
  set (z := lane p). set (y := wrap z x). set (v := set_reg S64 RAX y u).
  assert (Value : value_x ge (view pm st) k src = Some (WInt y)).
  { pose proof (input_value _ _ _ ge _ _ _ (short p) Input) as Read. unfold value_x in *.
    destruct src as [n| |]; [destruct (lookup n (view pm st)) as [[i| |]|]| |contradiction]; destruct p; discriminate || exact Read. }
  destruct (return_load a c lo first rc u _ src x (short p) "a" RAX (or_intror (or_intror (conj eq_refl eq_refl))) Input (proj1 Frame))
    as (op & suf & args & Load & Safe & Step).
  set (line := ins0 (Layout.xmm_move k) [reg (reg_name "a" (short p));reg "xmm0"]).
  assert (Decode : file_decode code line = Some (Extra (Scalar (ToXmm z RAX XMM0)))) by (destruct p; reflexivity).
  assert (Lines : rejump_lines rc b None (EJumpPlain (PReturnValue (RClass k) src Plan.Registers)) =
    rload rc src (if short p then W else L) "a" ++ line :: (rframe_pop rc ++ rsuccess rc Plan.Registers))
    by (destruct p; cbn [k lane_class rejump_lines rpjump_lines rret_value]; rewrite <- app_assoc; reflexivity).
  rewrite Lines,Load. split; [exact Safe|]. intro h. rewrite Step. exists l.
  split; [exact Skip|]. left. split; [reflexivity|]. split.
  - exists (Extra (Scalar (ToXmm z RAX XMM0))). split; [exact Decode|]. intros; discriminate.
  - intro h'. replace (width (short p)) with z by (destruct p; reflexivity).
    fold y v. rewrite (proj1 (scalar_progress a h' (S pc) _ _ v Decode)).
    exists l. split; [apply rt_refl|]. left. split; [reflexivity|].
    eapply numeric_exit; [| |exact Bound|exact Address|].
    + destruct Frame as (BP & SP & TP & Regs & Words). split; [exact BP|]. split; [exact SP|]. split; [exact TP|].
      split; [|exact Words]. intros r CS Miss. specialize (Regs r CS Miss). destruct r; exact Regs.
    + destruct Area. constructor; assumption.
    + intros t Map Bytes Clear D C X. apply Finish; [exact Bytes|exact Map|exact Clear|].
      unfold read_lane. rewrite X,Value. unfold v,y,z. destruct p; cbn [xmm_step set_xmm xmm_bits lane];
        rewrite get_set_reg_same by (cbn; lia); destruct (xmm_eq XMM0 XMM0); try contradiction;
        rewrite !wrap_wrap; try reflexivity; repeat rewrite wrap_narrower by (cbn; lia); reflexivity.
Qed.

Section Return.
Context {result : FileCall.exit_contract}.
Context {OutsideStep : OpenIR.effect}.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv).
Let lo := layout_of md.

(** The exception test and the copy from XMM0 preserve the caller's
    homes. A spill can overwrite a word, so we also prove that the
    destination slot holds no live [[capability]]. *)
Lemma save_lane c lf cs m fuel parent caller pl v t p d out :
  let pm := lo_place lo (lf_fn lf) in let next := mkLConfig (with_store lf out) cs m fuel in
  let fresh := mkLConfig (with_store lf (refresh (lf_store lf) t)) cs m fuel in
  SelectLocalState.live w md c next v -> program_ok md ge -> SelectRuntime.ready w md c -> SelectRuntime.origin_links w rt ->
  In (IFunc (lf_fn lf)) md -> frame_ready next -> SelectForwardWindow.vacant (lf_fn lf) (lf_at lf) ->
  Abi.lower_function (Abi.module_symbols md) (lf_fn lf) = Some pl -> allocated_context (Abi.module_symbols md) (lf_fn lf) pl = Some caller ->
  active_frame w md os a c parent fresh t -> backed c t -> SelectRetained.resident w md c next v ->
  bytes t = bytes v -> mapped t = mapped v -> get_reg S64 RBP t = get_reg S64 RBP v ->
  temp_is_w caller d = false -> In (d,lane_class p) (pm_temps pm) ->
  (match nm_find d (rc_reg caller) with
   | Some r => pm_home pm d = HReg r /\ (In r callee_saved_hregs -> exists e, In (r,e) (rc_saves caller))
   | None => exists e, slot (rc_cx caller) (KTmp d) = Some e /\ pm_home pm d = HSlot e end) ->
  changes (refresh (lf_store lf) t) out (pm_home pm d) -> out (pm_home pm d) = CWord (WInt (read_lane p XMM0 t)) ->
  forall g, exists u, moves a c lo next (extracted p g t) (rstore_key caller "rax" (KTmp d)) u /\
    backed c u /\ (exists s, active_frame w md os a c s next u) /\ SelectRetained.resident w md c next u /\ SelectLocalState.live w md c next u.
Proof.
  intros pm next fresh Alive Program Ready Origins Member Control Empty Plan Ctx State Back Roots Bytes Map BP Wide Class Home Other Cell g.
  destruct (here _ _ _ _ _ _ _ _ State) as (q & r & A & B & Body). cbn [fresh lc_frame with_store lf_fn lf_store] in A,B,Body.
  rewrite Plan in A. injection A as <-. rewrite Ctx in B. injection B as <-.
  pose proof (body_frame _ _ _ _ _ Body) as Frame.
  assert (Body' : body pm caller parent (refresh (lf_store lf) t) (extracted p g t)).
  { eapply preserve_body; [|exact Body]. split; [reflexivity|]. split; [reflexivity|].
    intros r _ Ne. unfold extracted. now rewrite get_set_reg_other. }
  unfold rstore_key. destruct (nm_find d (rc_reg caller)) as [r|] eqn:Dest.
  - destruct Home as [Home Saved]. rewrite Home in Other,Cell. rewrite Wide. eexists. split.
    + eapply decoded_move with (i:=IMov S64 (SReg RAX) (home_register r));
        [auto|destruct r; reflexivity|intros; discriminate|reflexivity].
    + split; [exact Back|]. split.
      * exists parent. eapply keep_frame_local; [exact Ready|exact State| |reflexivity|reflexivity|reflexivity|intros x Away; reflexivity].
        exists pl,caller. split; [exact Plan|]. split; [exact Ctx|].
        refine (register_write pm caller parent _ _ out r (get_reg S64 RAX (extracted p g t)) Body' Other _ Saved).
        rewrite Cell,wrap_small by apply get_reg_range. now rewrite extracted_word.
      * split.
        -- eapply register_roots; [exact Ready|exact Roots|intros b E; now elim (proj2 (proj2 (proj2 Control)) b None)|exact Bytes|exact Map|destruct r,p; exact BP].
        -- unfold SelectLocalState.live,SelectLocalState.installed_at,SelectLocalState.uninstalled_at.
           match goal with |- context[get_reg S64 RBP ?machine] =>
             assert (Base : get_reg S64 RBP machine = get_reg S64 RBP v) by (destruct r,p; exact BP);
             assert (Same : bytes machine = bytes v) by exact Bytes; now rewrite Base,Same end.
  - destruct Home as (e & At & Home). rewrite Home in Other,Cell.
    assert (Good : slot_ok caller parent t e).
    { assert (Eq : pm = allocated_placement (lf_fn lf) pl caller).
      { unfold pm,lo,layout_of. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
      rewrite Eq in Class,Home. exact (slots _ _ _ _ _ _ _ _ State pl caller d _ e Plan Ctx Class (or_introl (eq_sym Home))). }
    unfold slot_store,with_slot. rewrite At. eexists. split.
    + exact (save_slot a c lo next parent (bounds_at _ _ _ _ _ _ _ _ State) caller (extracted p g t) e "rax" RAX eq_refl
        ltac:(destruct Good; constructor; assumption) ltac:(destruct p; exact (proj1 Frame))).
    + split; [exact Back|].
      assert (Current : active_frame w md os a c parent next
        (set_bytes (write_at S64 (bytes t) (at_slot parent e) (get_reg S64 RAX (extracted p g t))) (extracted p g t))).
      { eapply keep_frame_local; [exact Ready|exact State| |reflexivity|reflexivity|reflexivity|exact (private_slot _ _ _ _ _ Good Frame)].
        exists pl,caller. split; [exact Plan|]. split; [exact Ctx|].
        refine (spill pm caller parent _ _ out e (get_reg S64 RAX (extracted p g t)) Body' Other _
          (slot_range _ _ _ _ Good) (slot_align _ _ _ _ Good) (slot_clear _ _ _ _ Good)).
        rewrite Cell,wrap_small by apply get_reg_range. now rewrite extracted_word. }
      split; [now exists parent|]. eapply scalar_roots with (z:=get_reg S64 RAX (extracted p g t));
        [exact Alive|exact Ready|exact Control|exact Empty|exact Roots|exact Plan|exact Ctx|exact Current|exact Frame|exact Good| |exact Bytes|exact Map|exact BP|reflexivity|exact Origins|exact Program|exact Member|exists d,(lane_class p); auto].
      change (forall cap, out (HSlot e) <> CCap cap). rewrite Cell. discriminate.
Qed.

(** When the callee returns, the IR has assigned the result to the
    caller's temporary. The machine still holds it in XMM0. We show
    that the caller saves the same value regardless of which flags
    change when it discards the stack arguments. *)
Theorem nested_lane_by (route : routing a) (LocalExit : SelectCall.local_exit result) c inner pc u resume f st b src prefix lf cs m fuel caller p d rc links K ro arrays x :
  let s := call_machine inner in let pd := mkPending (binding_of caller (Lane p d)) None in
  let fr := mkLFrame f st [] None (Exec b prefix (JRet src)) in
  let l := mkLConfig fr ((lf,pd)::cs) m fuel in
  let ret := mkLConfig (mkLFrame f st [] None (Exec b [] (JRet src))) ((lf,pd)::cs) m fuel in
  let lines := rejump_lines rc b None (EJumpPlain (PReturnValue (RClass (lane_class p)) src Plan.Registers)) in
  stays_on route lines -> program_ok md ge -> local_path ge lo [] l ret ->
  balance w allow_locals c lf cs m -> saved_locals md c lf cs ->
  SelectRuntime.ready w md c -> returns_outside a c /\ services route w md c ->
  (exists entry, label_pc (output_lines os) (call_label c) = Some entry) ->
  reached md ge c l -> LocatedReplay.replay md ge c l -> backed c u -> SelectRetained.retained_on w md c l u K ro arrays ->
  SelectRetained.waiting_all w md K m ro u ((lf,pd)::cs) links ->
  SelectRuntime.origin_links w rt -> SelectMapLocal.return_map w K m (call_machine c) s u ->
  SelectRuntime.lock_state w (bytes u) (tls (call_machine c)) = SelectRuntime.released ->
  saved_continuation md os a (call_machine inner) (packet_bytes inner) lf cs m fuel caller (Lane p d) resume -> frame_ready (mkLConfig lf cs m fuel) ->
  (exists parent before rest, suspended md (call_machine c) cs parent before rest caller s s /\
    rc_framed caller = true /\ frame_link caller parent <> 0 /\ backed c before /\
    active_frame w md os a c parent (mkLConfig lf cs m fuel) before) ->
  callers_linked w (call_machine c) s u -> SelectRuntime.word_at u (tls s) = limit s ->
  chain md (call_machine c) ((lf,pd)::cs) s u links -> borrowed c inner ->
  frame rc s u -> exit_area rc s u -> (stack (call_machine c) + 8 <= tls s \/ tls s + 24 <= stack s) ->
  fn_ret f = RClass (lane_class p) -> input_word (short p) rc s u (view (lo_place lo f) st) src x ->
  lines <> [] -> Amd64LoopGuard.placed_at (output_lines os) pc lines ->
  (forall j, (pc < j < pc + List.length lines)%nat -> cuts os md j = false) ->
  run_by route (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts os md) (rep os md (inv_by w md os a ge allow_locals route)) c false l pc u.
Proof.
  intros s pd fr l ret lines Stay Program Local Bank SavedLF Ready External Origin Path Replay Map Roots Parents Origins Slots Free
    (Objects & Suffix & Window & Site & Point & Bound & Address & Room & Stack & pl & Plan & Ctx & Wide & Class & Only & Home)
    Control (parent & before & rest & Suspended & Framed & NZ & Back & Old) Child Limit Chain Borrow Frame Area Apart Ret Word Nonempty Here Interior.
  pose proof Program as (Valid & Plain & Keep & Env).
  destruct (here _ _ _ _ _ _ _ _ Old) as (q & r & A & B & Body). cbn [lc_frame lf_fn] in A,B.
  rewrite Plan in A. injection A as <-. rewrite Ctx in B. injection B as <-.
  pose proof (local_run _ _ _ _ _ Local) as Skip.
  assert (At : reached md ge c ret).
  { destruct Path as (z & init & first & Neg & Start & Reach). exists z,init,first. split; [exact Neg|].
    split; [exact Start|eapply append_core; eassumption]. }
  assert (Run : fragment result a inner ge lo
      (fun dst next v => dst = Some (Resume resume) /\ rep os md (inv_by w md os a ge allow_locals route) c next resume v) lines pc l u).
  { refine (return_lane a inner ge lo pc resume f st [] b src l lf pd cs m fuel rc u x p _ Skip Frame Area Word Bound Address _).
    intros v Bytes Same Clear Value SP BP Top Regs. fold s in Bytes.
    set (pm := lo_place lo (lf_fn lf)). set (z := read_lane p XMM0 v).
    destruct (replace_cell (refresh (lf_store lf) v) (pm_home pm d) (CWord (WInt z))) as (out & Other & Cell).
    set (next := mkLConfig (with_store lf out) cs m fuel).
    assert (Step : lstep ge lo ret next).
    { refine (bind_result ge (Abi.module_symbols md) f st [] b src lf cs m m fuel d (lane_class p) (lane_class p) _ (WInt z) v out
        Ret Value eq_refl _ Class Only _ _).
      - transitivity (Some (WInt (wrap (lane p) z))); [destruct p; reflexivity|]. unfold z,read_lane. now rewrite wrap_wrap.
      - change (read_temp pm out d (lane_class p) = Some (WInt z)). destruct p; unfold read_temp; now rewrite Cell.
      - intros h H. apply Other. intro Eq. apply H. now left. }
    assert (Live : reached md ge c next).
    { destruct At as (n & init & first & Neg & Start & Reach). exists n,init,first. split; [exact Neg|].
      split; [exact Start|eapply append_core; [exact Reach|now apply rt_step]]. }
    assert (Private : private_change (call_machine c) u v).
    { intros q Away. split; [|now rewrite Same]. destruct (chain_bounds _ _ _ _ _ _ Chain) as (_ & _ & TLS). apply Bytes. rewrite TLS. lia. }
    assert (Fresh : forall h, let t := released (packet_bytes inner) h v in
      active_frame w md os a c parent (mkLConfig (with_store lf (refresh (lf_store lf) t)) cs m fuel) t).
    { intros h t. refine (restore_parent w md os a c s parent before lf cs m fuel caller pl rest u t _ pd links
        Ready Chain Child Limit Apart Suspended Plan Ctx Framed NZ Back _ _ _ Old _).
      - unfold backed,t. rewrite released_map,Same. exact Map.
      - unfold private_change,t. rewrite released_bytes,released_map. exact Private.
      - unfold t. rewrite released_bytes. exact Bytes.
      - exists pl,caller. split; [exact Plan|]. split; [exact Ctx|].
        exact (released_body md (call_machine c) lf cs s v parent rest pl caller before (packet_bytes inner) h
          Suspended ltac:(intros q Range; rewrite Bytes by lia; exact (suspended_stack _ _ _ _ _ _ _ _ Chain q Range))
          Plan Ctx Body BP Top Regs SP (proj1 Room) Stack). }
    pose proof (SelectForwardTrace.caller_cut _ _ _ _ _ _ _ _ _ _ Valid Plain Keep Env Ready Path) as Empty.
    assert (Restored : SelectRetained.resident w md c next v /\ SelectLocalState.live w md c next v).
    { pose proof Suspended as (Tail & _ & _ & _ & _ & TLS & Link & _).
      assert (Head : top_link s s = frame_link caller parent).
      { unfold top_link at 1. rewrite TLS. rewrite (frame_top _ _ _ (body_frame _ _ _ _ _ Body)),Framed in Link. exact Link. }
      refine (return_roots w md ge c s parent u v caller pl pd [] lf cs m fuel out (mkLFrame f st [] None (Exec b [] (JRet src))) K ro arrays links
        Valid Plain Keep Env Ready At Step Chain Parents ltac:(destruct Roots; constructor; assumption)
        (fun Top' Meta => SelectMapLocal.unlink_map _ _ _ _ _ _ _ Slots Top' Meta Same Bytes) Free SavedLF Plan Ctx Framed _ Point Head
        (proj2 (proj2 (chain_bounds _ _ _ _ _ _ Tail))) Apart Same Private ltac:(intros; apply Bytes; lia) _ _).
      - intros n C _ [Eq|[]]. subst n. specialize (Only _ C). destruct p; discriminate.
      - exists (released (packet_bytes inner) (fun _ => false) v). split; [|split; [apply released_bytes|apply released_reg; discriminate]].
        destruct (here _ _ _ _ _ _ _ _ (Fresh (fun _ => false))) as (q & r & P & Q & Body').
        cbn [lc_frame with_store lf_fn] in P,Q. rewrite Plan in P. injection P as <-. rewrite Ctx in Q. injection Q as <-.
        exact (body_frame _ _ _ _ _ Body').
      - intros _ Active. apply SelectRetained.at_cut; [exact Empty|]. eapply in_body; [exact (fun n => Point n None)|exact Active]. }
    destruct Restored as [Resident Alive].
    exists next. split; [now apply rt_step|]. split; [reflexivity|]. split; [exact Site|].
    constructor; try assumption.
    - exact (replay_one _ _ _ _ _ _ Program Ready (replay_local _ _ _ _ _ _ _ Program Ready Replay Local) Step eq_refl).
    - unfold backed. now rewrite Same.
    - refine (resuming w md os a c next resume v caller (Lane p d) Suffix _ Point). split; [exact Control|].
      exists (packet_bytes inner). split; [exact Room|]. split; [exact Window|]. intro h. split; [now rewrite released_reg by discriminate|].
      refine (save_lane c lf cs m fuel parent caller pl v _ p d out Alive Program Ready Origins
        (proj1 (reached_ready _ _ _ _ _ Valid Plain Keep Env Ready Live)) Control Empty Plan Ctx (Fresh h) _ Resident
        (released_bytes _ _ _) (released_map _ _ _) (released_reg _ _ _ S64 RBP ltac:(discriminate)) Wide Class Home _ _).
      + unfold backed. now rewrite released_map,Same.
      + unfold released. destruct (packet_bytes inner >? 0); exact Other.
      + unfold released. destruct (packet_bytes inner >? 0); exact Cell.
    all: exact Bank. }
  pose proof (nested_fragment LocalExit md c inner _ _ _ a ge lo _ lines pc l u resume Chain Borrow
    ltac:(apply (resolve _ _ a); auto) Run) as Whole.
  destruct lines; [contradiction|].
  refine (segment_local route c ge lo (cuts os md) (rep os md (inv_by w md os a ge allow_locals route))
    _ _ l _ _ _ _ _ Stay (rt_refl _ _ _) Here eq_refl Interior Whole).
  intros dst next v j Reach (-> & Done) Dst. change (j = resume) in Dst. subst j. split; [|exact Done].
  destruct Suffix as (y & Y & InR & _). apply existsb_exists. exists y. split; [exact Y|].
  apply existsb_exists. exists resume. split; [now right|apply Nat.eqb_refl].
Qed.
End Return.
End CallerMode.
