(** A wide return can leave either a floating-point value in XMM0 or
    two words in RDX and RCX. The private caller must account for
    these pending moves before another instruction can run. *)
From Backend Require BufferedDirectWide BufferedLane BufferedTuple.
From Backend Require BufferedInvoke BufferedEntryFunction BufferedLoan BufferedPins BufferedLet BufferedScan BufferedBase BufferedSegment BufferedAdvance FixedSender FixedAnchor BufferedFrame BufferedCut BufferedSaved.
From Backend Require BufferedOrigin.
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
From Backend Require Import SelectLiveness SelectTrack.
From Backend Require RootLocalReturn RootSaved RootCut RootKind RootCarry RootPush RootDelivery
  PacketRoot OpenReplay OpenLocated ColdOrigin ImageOrigin Ledger History SelectReserved SelectReleaseLocals.
From Backend Require RootResume RootLane RootTuple SelectFramed AdapterCases RootDirectWide RootSegment
  AdapterExit BufferEntry ProviderDelivery SelectLaneReturn SelectNumericReturn SelectTuple.
From Backend Require Import Amd64LoopGuard.
Section Return.
Context {how : BufferedOrigin.binding}.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv).
Let lo := layout_of md.
Context (E : OpenIR.effect) (mode : routing a) (c root inner : function_call).
Let s := call_machine inner.
Let pop := packet_bytes inner.
Let inv := BufferedInvoke.indexed (how:=how) w md os a ge root E mode c.
Let leaf := BufferedBase.either w md os a how E ge mode c.
Let run := run_by mode (OutsideStep:=E) BufferEntry.owned (BufferedBase.result E w ge) ge lo (cuts os md) leaf c false.

(** The return address identifies a cut inside the caller’s code. *)
Lemma place l pc u cs links lines resume :
  BufferedOrigin.buffered c = true -> inv l pc u -> chain md (call_machine root) cs s u links -> borrowed root inner ->
  line_at a (caller_pc s) = Some resume -> resume_suffix md os resume ->
  stays_on mode lines -> lines <> [] -> placed_at (output_lines os) pc lines ->
  (forall j, (pc < j < pc + List.length lines)%nat -> cuts os md j = false) ->
  fragment (BufferedBase.checked E w ge) a inner ge lo (fun dst next v => dst = Some (Resume resume) /\ leaf c next resume v)
    lines pc l u -> run l pc u.
Proof.
  intros Test [[Facts _ _ _ _ _ _ Exit _ _ _ _ _] _] Chain Borrow Addr (item & Y & InR & _) Stay NE Here Interior Run.
  pose proof (BufferedBase.start _ _ _ _ how _ _ _ Test Facts Exit) as Ready.
  destruct (BufferedBase.lookup _ _ _ _ how _ _ _ Exit) as (apc & Address & Lookup).
  pose proof (nested_fragment (BufferedBase.local E w ge) md root inner _ _ _ a ge lo _ lines pc l u resume Chain Borrow Addr Run) as Whole.
  pose proof (BufferedSegment.adapter_fragment (BufferedBase.local E w ge) c root a ge lo _ lines pc l u apc
    (BufferedBase.private_root _ _ _ _ Ready) (eq_trans (f_equal (line_at a) Address) Lookup) Whole) as Both.
  unfold run. apply BufferedSegment.provider. destruct lines; [contradiction|].
  refine (RootSegment.segment_local mode c ge lo (cuts os md) leaf _ _ l _ _ _ _ _ Stay (rt_refl _ _ _) Here eq_refl Interior Both).
  intros dst next v j Reach (-> & Done) Target. change (j = resume) in Target. subst j. split; [|exact Done].
  apply existsb_exists. exists item. split; [exact Y|].
  apply existsb_exists. exists resume. split; [now right|apply Nat.eqb_refl].
Qed.

(** The caller takes its result from XMM0 after the exception test. *)
Theorem lane pc u resume f st b src prefix lf cs m fuel caller p d rc links K ro arrays x :
  let pd := mkPending (binding_of caller (Lane p d)) None in
  let fr := mkLFrame f st [] None (Exec b prefix (JRet src)) in
  let l := mkLConfig fr ((lf,pd)::cs) m fuel in
  let ret := mkLConfig (mkLFrame f st [] None (Exec b [] (JRet src))) ((lf,pd)::cs) m fuel in
  let lines := rejump_lines rc b None (EJumpPlain (PReturnValue (RClass (lane_class p)) src Plan.Registers)) in
  BufferedOrigin.buffered c = true -> inv l pc u -> stays_on mode lines -> local_path ge lo [] l ret ->
  balance w true c lf cs m -> saved_locals md c lf cs ->
  SelectRetained.retained_on w md c l u K ro arrays -> SelectRetained.waiting_all w md K m ro u ((lf,pd)::cs) links ->
  SelectRuntime.origin_links w rt -> SelectMapLocal.return_map w K m (call_machine c) s u ->
  SelectRuntime.lock_state w (bytes u) (tls (call_machine c)) = SelectRuntime.released ->
  saved_continuation md os a s pop lf cs m fuel caller (Lane p d) resume -> frame_ready (mkLConfig lf cs m fuel) ->
  (exists parent before rest, suspended md (call_machine root) cs parent before rest caller s s /\
    rc_framed caller = true /\ frame_link caller parent <> 0 /\ backed root before /\
    active_frame w md os a root parent (mkLConfig lf cs m fuel) before) ->
  callers_linked w (call_machine root) s u -> SelectRuntime.word_at u (tls s) = limit s ->
  chain md (call_machine root) ((lf,pd)::cs) s u links -> borrowed root inner ->
  frame rc s u -> exit_area rc s u -> (stack (call_machine root) + 8 <= tls s \/ tls s + 24 <= stack s) ->
  fn_ret f = RClass (lane_class p) -> input_word (short p) rc s u (view (lo_place lo f) st) src x ->
  lines <> [] -> placed_at (output_lines os) pc lines ->
  (forall j, (pc < j < pc + List.length lines)%nat -> cuts os md j = false) -> run l pc u.
Proof.
  intros pd fr l ret lines Test Now Stay Local Bank Saved Roots Parents Origins Slots Free Save Control
    (parent & before & rest & Susp & Framed & NZ & Back & Old) Child Limit Chain Borrow Frame Area Apart Ret Word NE Here Interior.
  pose proof Save as (_ & Suffix & _ & _ & _ & Address & _ & _ & pl & Plan & Ctx & Wide & Class & Only & Home).
  refine (place l pc u _ _ lines resume Test Now Chain Borrow Address Suffix Stay NE Here Interior _).
  refine (SelectLaneReturn.return_lane a inner ge lo pc resume f st [] b src l lf pd cs m fuel rc u x p _
    (local_run _ _ _ _ _ Local) Frame Area Word Address _).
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
  exists next. split; [now apply rt_step|]. split; [reflexivity|].
  refine (BufferedDirectWide.restored w md os a ge E mode c root inner l pc u _ lf pd cs m fuel caller pl parent before rest links K ro arrays v resume out (Lane p d)
    Test Now Local Step Bank Saved ltac:(destruct Roots;constructor;assumption) Parents Slots Free Save Control Plan Ctx Susp Framed NZ Back Old
    Child Limit Chain Apart Bytes Same Clear (conj eq_refl (conj SP (conj BP (conj Regs Top)))) _ _).
  - intros n C [Eq|[]]. subst n. specialize (Only _ C). destruct p; discriminate.
  - intros Ready Program Member Empty Alive Resident Mapped Fresh h. split; [now rewrite released_reg by discriminate|].
    refine (BufferedLane.save_lane w md os a ge c root lf cs m fuel parent caller pl v _ p d out Alive Program Ready Origins
      Member Control Empty Plan Ctx (Fresh h) _ Resident (released_bytes _ _ _) (released_map _ _ _)
      (released_reg _ _ _ S64 RBP ltac:(discriminate)) Wide Class Home _ _).
    + unfold FixedSender.backed. now rewrite released_map.
    + unfold released. destruct (packet_bytes inner >? 0); exact Other.
    + unfold released. destruct (packet_bytes inner >? 0); exact Cell.
Qed.

(** Both result words enter the IR store in one return step. *)
Theorem longs pc u resume f st b src arg prefix lf cs m fuel caller d e rc links K ro arrays x y :
  let pd := mkPending (binding_of caller (Longs d e)) None in
  let fr := mkLFrame f st [] None (Exec b prefix (JRets [src;arg])) in
  let l := mkLConfig fr ((lf,pd)::cs) m fuel in
  let ret := mkLConfig (mkLFrame f st [] None (Exec b [] (JRets [src;arg]))) ((lf,pd)::cs) m fuel in
  let lines := rejump_lines rc b None (EJumpPlain (PReturnTyped [L;L] [src;arg])) in
  BufferedOrigin.buffered c = true -> inv l pc u -> stays_on mode lines -> local_path ge lo [] l ret ->
  balance w true c lf cs m -> saved_locals md c lf cs ->
  SelectRetained.retained_on w md c l u K ro arrays -> SelectRetained.waiting_all w md K m ro u ((lf,pd)::cs) links ->
  SelectRuntime.origin_links w rt -> SelectMapLocal.return_map w K m (call_machine c) s u ->
  SelectRuntime.lock_state w (bytes u) (tls (call_machine c)) = SelectRuntime.released ->
  saved_continuation md os a s pop lf cs m fuel caller (Longs d e) resume -> frame_ready (mkLConfig lf cs m fuel) ->
  (exists parent before rest, suspended md (call_machine root) cs parent before rest caller s s /\
    rc_framed caller = true /\ frame_link caller parent <> 0 /\ backed root before /\
    active_frame w md os a root parent (mkLConfig lf cs m fuel) before) ->
  callers_linked w (call_machine root) s u -> SelectRuntime.word_at u (tls s) = limit s ->
  chain md (call_machine root) ((lf,pd)::cs) s u links -> borrowed root inner ->
  frame rc s u -> exit_area rc s u -> (stack (call_machine root) + 8 <= tls s \/ tls s + 24 <= stack s) ->
  fn_ret f = RTuple [L;L] -> input_word false rc s u (view (lo_place lo f) st) src x ->
  input_word false rc s u (view (lo_place lo f) st) arg y ->
  lines <> [] -> placed_at (output_lines os) pc lines ->
  (forall j, (pc < j < pc + List.length lines)%nat -> cuts os md j = false) -> run l pc u.
Proof.
  intros pd fr l ret lines Test Now Stay Local Bank Saved Roots Parents Origins Slots Free Save Control
    (parent & before & rest & Susp & Framed & NZ & Back & Old) Child Limit Chain Borrow Frame Area Apart Ret Word Word' NE Here Interior.
  pose proof Save as (_ & Suffix & _ & _ & _ & Address & _ & _ & pl & Plan & Ctx & Dst & Dst' & Ne).
  refine (place l pc u _ _ lines resume Test Now Chain Borrow Address Suffix Stay NE Here Interior _).
  pose proof (local_run _ _ _ _ _ Local) as Skip.
  unfold lines. rewrite SelectNumericReturn.emitted by reflexivity.
    refine (SelectNumericReturn.move_number inner a ge lo rc f st _ l l pc L src x false false u _ eq_refl Word (proj1 Frame) (rt_refl _ _ _) _).
    intro i. refine (SelectNumericReturn.move_number inner a ge lo rc f st _ l ret i L arg y true false _ _ eq_refl
      (SelectNumericReturn.still_readable _ _ _ _ _ _ _ L x eq_refl Word') (proj1 Frame) Skip _).
    intro j. eapply numeric_exit; [apply SelectNumericReturn.intact,SelectNumericReturn.intact; exact Frame|destruct Area; constructor; assumption|exact Address|].
    intros v Same Bytes Clear D C _ SP BP Top Regs. fold s in Bytes.
    change (mapped v = mapped u) in Same.
    change (forall q, q < tls s + 16 \/ tls s + 24 <= q -> bytes v q = bytes u q) in Bytes.
    set (pm := lo_place lo (lf_fn lf)).
    destruct (replace_cell (refresh (lf_store lf) v) (pm_home pm d) (CWord (WInt (get_reg S64 RDX v)))) as (mid & Other & Cell).
    destruct (replace_cell mid (pm_home pm e) (CWord (WInt (get_reg S64 RCX v)))) as (out & Other' & Cell').
    pose proof Dst as (_ & Class & Only & _). pose proof Dst' as (_ & Class' & Only' & _).
    set (next := mkLConfig (with_store lf out) cs m fuel).
    assert (Step : lstep ge lo ret next).
    { refine (SelectTuple.bind_two ge (Abi.module_symbols md) f st b src arg lf cs m fuel d e L L
        (WInt (get_reg S64 RDX v)) (WInt (get_reg S64 RCX v)) v out Ret _ _ _ _ Class Only Class' Only' _ _ _).
      - change (get_reg S64 RDX v = wrap S64 (wrap S64 (wrap S64 x))) in D.
        rewrite D,!wrap_wrap. exact (input_value _ _ _ ge _ _ _ false Word).
      - change (get_reg S64 RCX v = wrap S64 (wrap S64 (wrap S64 y))) in C.
        rewrite C,!wrap_wrap. exact (input_value _ _ _ ge _ _ _ false Word').
      - cbn [word_at_class]. rewrite Z.mod_small by apply (get_reg_range S64). reflexivity.
      - cbn [word_at_class]. rewrite Z.mod_small by apply (get_reg_range S64). reflexivity.
      - change (read_temp pm out d L = Some (WInt (get_reg S64 RDX v))). unfold read_temp. rewrite Other' by exact Ne. now rewrite Cell.
      - change (read_temp pm out e L = Some (WInt (get_reg S64 RCX v))). unfold read_temp. now rewrite Cell'.
      - intros h Hd He. now rewrite Other',Other. }
  exists next. split; [now apply rt_step|]. split; [reflexivity|].
  refine (BufferedDirectWide.restored w md os a ge E mode c root inner l pc u _ lf pd cs m fuel caller pl parent before rest links K ro arrays v resume out (Longs d e)
    Test Now Local Step Bank Saved ltac:(destruct Roots;constructor;assumption) Parents Slots Free Save Control Plan Ctx Susp Framed NZ Back Old
    Child Limit Chain Apart Bytes Same Clear (conj eq_refl (conj SP (conj BP (conj Regs Top)))) _ _).
  - intros n Cl [Eq|[Eq|[]]]; subst n; [specialize (Only _ Cl)|specialize (Only' _ Cl)]; discriminate.
  - intros Ready Program Member Empty Alive Resident Mapped Fresh h. split; [now rewrite released_reg by discriminate|].
      refine (BufferedTuple.save_both w md os a ge c root lf cs m fuel parent caller pl v _ d e mid out Alive Program Ready Origins
        Member Control Empty Plan Ctx (Fresh h) _ Resident
        (released_bytes _ _ _) (released_map _ _ _) (released_reg _ _ _ S64 RBP ltac:(discriminate)) Dst Dst' Ne _ _ Other' _).
      + unfold FixedSender.backed. now rewrite released_map.
      + unfold released. destruct (packet_bytes inner >? 0); exact Other.
      + rewrite released_reg by discriminate. exact Cell.
      + rewrite released_reg by discriminate. exact Cell'.
Qed.
End Return.
