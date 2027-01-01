(** A fixed child returns a word to the converted caller. The distance
    between the two frames identifies a direct call. The adapter could
    not have saved its two extra words in that space. *)
From Stdlib Require Import List String Bool ZArith Relations Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Fuse Amd64Word Amd64Machine Amd64Flow Amd64Procedure
  Amd64ProcedureLoop Amd64LoopGuard Amd64File Amd64Compiled Amd64AuditCompiler Amd64StaticUsesLines
  Located LocatedAllocation Gimso SelectTerms SelectRep SelectFile SelectLayout SelectFragment SelectCopy
  SelectMoves SelectJump SelectReturn SelectDriver SelectInv SelectWindows SelectTrack SelectRouting
  SelectFamilies SelectLiveness SelectCall SelectStack SelectRelease SelectImportLane SelectAdapterFrame
  Amd64AllocatedHome Amd64Memory SelectEntry SelectEdges LocatedTyped.
From Backend Require BufferedAccess BufferedScan BufferedPlainExit BufferedSegment FixedSender BufferEntry
  ConvertedInvoke ConvertedChild ConvertedLive ConvertedDelivery ConvertedCut MissEntry RemoteReplay RemoteSnapshot
  RootOuter RootLeave RootReturn RootPosition SelectRuntime SelectRetained SelectResult SelectMapLocal SelectAuxRow
  SelectLocalState SelectRun LinkedIR Ledger SelectBank.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section Return.
Context (E : OpenIR.effect) (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (mode : routing a) (ge : genv)
  (c : function_call) (ys : list Values.word) (call : ExternalMachine.call_site).
Let result := ConvertedDelivery.returned E w ge call.
Let leaf := ConvertedChild.combined E w md os a mode ge c ys call.
Let lo := layout_of md.
Let run := run_by mode (OutsideStep:=E) BufferEntry.owned result ge lo (cuts os md) leaf c false.

(** The epilogue changes the thread link, but it leaves the public
    return address and the adapter's saved registers alone. Both IR
    replays take the return step before the machine moves the word. *)
Lemma unwind before flags words ctx root inner pc u resume f st b src prefix lf m fuel caller dest rc links z K ro arrays :
  let s := call_machine inner in let pd := mkPending (destination_result caller (Some dest)) None in
  let l := at_inst f st [] [(lf,pd)] b prefix (JRet src) m fuel in
  let ret := at_inst f st [] [(lf,pd)] b [] (JRet src) m fuel in
  let lines := rejump_lines rc b None (EJumpPlain (PReturnValue (RClass W) src Plan.Registers)) in
  program_ok md ge -> MissEntry.entry w md c before flags call ys words ctx ->
  ConvertedCut.anchor w md os a c ys root u -> FixedSender.backed c u ->
  RemoteReplay.replay E md ge c ys l -> RemoteReplay.replay LinkedIR.E_boundary md ge c ys l ->
  Ledger.account w (call_memory c) m -> SelectBank.spare w c (lf_locals lf) m -> lf_fn lf = call_function c ->
  local_path ge lo [] l ret -> SelectRetained.retained_on w md c l u K ro arrays ->
  SelectRetained.waiting_all w md K m ro u [(lf,pd)] links -> SelectMapLocal.return_map w K m (call_machine c) s u ->
  SelectRuntime.lock_state w (bytes u) (tls (call_machine c)) = SelectRuntime.released ->
  saved_continuation md os a s (packet_bytes inner) lf [] m fuel caller (General (SelectResult.Plain (Some dest))) resume ->
  frame_ready (mkLConfig lf [] m fuel) ->
  (exists parent old rest, suspended md (call_machine root) [] parent old rest caller s s /\
    rc_framed caller = true /\ frame_link caller parent <> 0 /\ backed root old /\
    active_frame w md os a root parent (mkLConfig lf [] m fuel) old) ->
  callers_linked w (call_machine root) s u -> SelectRuntime.word_at u (tls s) = limit s ->
  chain md (call_machine root) [(lf,pd)] s u links -> borrowed root inner -> frame rc s u -> exit_area rc s u ->
  (stack (call_machine root) + 8 <= tls s \/ tls s + 24 <= stack s) -> fn_ret f = RClass W ->
  input_word true rc s u (view (lo_place lo f) st) src z -> stays_on mode lines -> lines <> [] ->
  placed_at (output_lines os) pc lines -> (forall j, (pc < j < pc + List.length lines)%nat -> cuts os md j = false) ->
  run l pc u.
Proof.
  intros s pd l ret lines Program Entry Anchor Map Actual Replay Account Spare Name Local Roots Waiting Slots Free Saved
    Control Parent Child Limit Chain Borrow Frame Area Apart Ret Input Stay Nonempty Here Quiet.
  pose proof Entry as ((Member & _ & _ & _ & _ & _) & _ & _ & _ & _ & No & _).
  destruct (ConvertedChild.setup w md os a c ys call _ _ _ _ _ _ Entry Anchor) as (Ready & apc & Addr & Lookup).
  pose proof Saved as (Done & Suffix & Window & Site & Point & Address & Room & _).
  pose proof (RemoteReplay.local _ _ _ _ _ _ _ _ Program Member Replay Local) as End.
  pose proof (proj1 (RemoteSnapshot.pointers _ _ _ _ _ _ _ _ _ _ _ Program Entry End)) as History.
  assert (Objects : saved_locals md c lf []).
  { split; [exact Done|]. intro Has. elim Has. now rewrite Name. }
  pose proof (BufferedPlainExit.plain_access w md os a ge c root inner result pc u resume f st [] b (JRet src)
    prefix lf [] m m fuel caller (Some dest) rc links (PReturnValue (RClass W) src Plan.Registers) K ro arrays
    Program Ready Map History Local eq_refl (fun _ H => H) Objects Roots Waiting Slots Free Saved Parent Child Limit Chain Frame Area Apart
    (ex_intro _ true (ex_intro _ src (ex_intro _ z (conj eq_refl (conj eq_refl (conj Ret Input))))))) as Run.
  pose proof (ConvertedChild.local_exit E w ge call) as Exit.
  pose proof (nested_fragment Exit md root inner _ _ _ a ge lo _ lines pc l u resume Chain Borrow Address Run) as Whole.
  pose proof (BufferedSegment.adapter_fragment Exit c root a ge lo _ lines pc l u apc (BufferedAccess.private_root _ _ _ _ Ready)
    (eq_trans (f_equal (line_at a) Addr) Lookup) Whole) as Both.
  refine (RootPosition.segment E md os a mode ge c result leaf _ lines pc l u Nonempty Here Stay Quiet Both _).
  intros dst next v j (-> & (out & -> & Step) & Same & Private & Bytes & Back & Pending & New & Alive) Target.
  change (j = resume) in Target. subst j.
  assert (Cut : cuts os md resume = true).
  { destruct Suffix as (item & Y & InR & _). apply existsb_exists. exists item. split; [exact Y|].
    apply existsb_exists. exists resume. split; [now right|apply Nat.eqb_refl]. }
  rewrite Cut. apply as_tree,SelectRun.leaf. right. right.
  split; [reflexivity|]. split; [reflexivity|]. split; [exact Name|]. split; [exact Control|].
  split; [exact (ConvertedInvoke.suspend _ _ _ _ _ _ _ _ Program Member Actual Local Step eq_refl)|].
  split; [exact (ConvertedInvoke.suspend _ _ _ _ _ _ _ _ Program Member Replay Local Step eq_refl)|].
  split; [exact Account|]. split; [exact Spare|]. split.
  - intros p H. rewrite Same. apply Map. unfold BufferedOrigin.lent. rewrite (proj1 (BufferedAccess.public _ _ _ _ Ready)).
    destruct Anchor as (pl & base & addr & _ & _ & _ & _ & [Test _] & _). exact (proj1 (PacketTransfer.physical_loan _ _ Test) H).
  - split; [exact New|]. exists root,caller,(Some dest),(packet_bytes inner). split; [|exact (conj Room (conj Window Pending))].
    eapply ConvertedChild.keep; [exact Anchor|]. intros p Range. apply Bytes.
    destruct (BufferedAccess.limits _ _ _ (BufferedAccess.public _ _ _ _ Ready)) as (_ & Sep & _).
    destruct (BufferedAccess.private_root _ _ _ _ Ready) as (_ & Floor & TLS & _).
    destruct (chain_bounds _ _ _ _ _ _ Chain) as (_ & _ & Thread). fold s. rewrite Thread,TLS. lia.
Qed.

(** The return instruction supplies the word. The public root map
    supplies the caller's suspended pointers, including every lower
    that the caller will need after installing the result. *)
Theorem leave before flags words ctx x l pc u : force_pieces (module_code_allocated md) = Some os ->
  SelectRuntime.origin_links w rt -> program_ok md ge -> MissEntry.entry w md c before flags call ys words ctx ->
  site os md x l pc -> fam_return x = true -> stays_on mode (emitted x) ->
  fn_ret (fn x) = RClass W -> local_objects (fn x) = [] ->
  ConvertedInvoke.nested E w md os a ge c ys c l pc u -> run l pc u.
Proof.
  intros Built Origins Program Entry (X & Fn & List & Match) Ok Stay Width No
    (_ & NE & Actual & Replay & Account & Bank & Map & Roots & Live & Start & root & Anchor & Phase & Direct).
  destruct (ConvertedChild.setup w md os a c ys call _ _ _ _ _ _ Entry Anchor) as [Setup Lookup].
  pose proof (BufferedAccess.public _ _ _ _ Setup) as Ready.
  pose proof (BufferedAccess.private_root _ _ _ _ Setup) as (_ & _ & Thread & BaseLimit & Head & _).
  destruct (exit_spec x Ok) as (n & eb & q & Act & Jump & Form).
  unfold matches in Match. rewrite Act in Match.
  destruct Phase as [inner fr st cs fuel pc u Fr _ _ _ _|l pc u Control [base State] _|l pc u r d Resume _ _|].
  { unfold call_frame in Fr. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks _); [discriminate|].
    injection Fr as <-. cbn [lc_frame placed lf_at fr_at] in Match. now destruct (variadic_func _). }
  2: { destruct Start as (y & Y & Eq). rewrite Eq in Resume. now elim (fresh_cut md os Built y Y). }
  2: { contradiction. }
  destruct Control as (Doom & Locals & Negative & _).
  destruct Direct as (lf & pd & cp & cr & Callers & Name & Lower & Alloc & Fixed & _ & Gap).
  destruct l as [[f st locals doom pt] cs m fuel].
  cbn [lc_frame lc_callers lf_doomed lf_locals lf_fn lf_at] in Fn,Match,Doom,Locals,Callers,Fixed.
  subst f doom cs. specialize (Locals No). subst locals. destruct pt as [|name [pred|]|]; try contradiction.
  destruct Match as (-> & b & pre & post & B & E0 & Aligned & Prefix & Empty & Point).
  injection Point as -> -> ->.
  pose proof Aligned as (Lab & _ & _ & Body & _ & End & Groups).
  unfold ending in End. rewrite Jump in End. destruct End as [J Tail].
  apply Forall_app in Groups as [_ Groups]. apply intervals_cover in Groups. rewrite Empty in Groups.
  assert (Erased : prepared_insts (flat_map source post ++ residual b (pre ++ post)) = []).
  { unfold prepared_insts in *. rewrite flat_map_app,Tail,app_nil_r. inversion Groups. reflexivity. }
  pose proof (executing os (index x) (fn x) (lowered x) (context x) n b eb (pre ++ post) [] B E0) as Pos.
  rewrite app_nil_r in Pos. specialize (Pos Aligned). cbn [flat_map app] in Pos.
  unfold group_lines,jump_lines in Pos. rewrite <- Body,Jump,length_app in Pos.
  cbn [List.length] in Pos. rewrite Nat.add_succ_r in Pos.
  assert (Here : placed_at (output_lines os) (start os x) (emitted x)).
  { unfold start,emitted. rewrite Act,Jump, <- Lab. exact (position_lines _ _ _ _ _ List _ _ _ Pos). }
  set (xs := flat_map source post ++ residual b (pre ++ post)) in *.
  pose proof (local_locations ge lo [] (fn x) st [] [(lf,pd)] (b_label b) xs [] (b_jump b) m fuel Erased) as Skip.
  rewrite app_nil_r in Skip.
  destruct (RootOuter.narrow x _ _ _ _ (eb_label eb) (SelectEdges.following (lowered x) n)
    ltac:(rewrite Width; right; now left) J Form) as [Input Code].
  assert (Lines : emitted x = RootReturn.loads (context x) (fn_ret (fn x)) (b_jump b) ++ rframe_pop (context x) ++ rsuccess (context x) Plan.Registers)
    by (unfold emitted;now rewrite Act,Jump).
  destruct (RootLeave.uninterrupted md os x _ Input Lines) as [Clear Nonempty].
  pose proof (straight md os Built _ _ X eq_refl Clear) as Quiet.
  unfold RootReturn.checked in Input. rewrite Width in Input,Lines.
  destruct (b_jump b) as [| |src| | |] eqn:Jump0 in Input; try contradiction.
  rewrite Jump0 in Skip,Actual,Replay,Roots,State,Lines |- *.
  pose proof State as [Active _ Areas Slots [ls [Chain Count]] Links Cont _ Limit _].
  destruct (item_facts _ _ X) as (_ & _ & P & R & _).
  pose proof (Areas _ _ P R) as Area.
  pose proof (RemoteReplay.local _ _ _ _ _ _ _ _ Program (proj1 (proj1 Entry)) Replay Skip) as Last.
  destruct (integer_at md x base st [] [(lf,pd)] (b_label b) [] (JRet src) m fuel u true src X Input
    (fun t k off InT Home => Slots _ _ t k off P R InT (or_introl (eq_sym Home))) ltac:(intros v ->; now left) Active
    (proj1 (ConvertedLive.typed _ _ _ _ _ _ _ _ _ _ _ Program Entry Last))) as [z Word].
  pose proof Active as (pl & r & Plan & Ctx & Running). cbn [lc_frame lf_fn] in Plan,Ctx.
  rewrite P in Plan. injection Plan as <-. rewrite R in Ctx. injection Ctx as <-.
  pose proof (body_frame _ _ _ _ _ Running) as Frame.
  cbn [BufferedAccess.level lc_frame lf_at lf_fn] in Gap. rewrite (proj1 Frame) in Gap.
  cbn [lc_frame lf_fn lc_callers] in Cont.
  destruct Cont as [Direct|[[_ Adapter]|[Thunk|Promoted]]].
  2: { destruct Adapter as (i & caller & d & resume & parent & old & rest & _ & _ & _ & _ &
          (p & Low & C) & _ & _ & (_ & _ & _ & Distance & _) & _ & _ & _ & _ & _ & _ & Saved).
       rewrite Lower in Low. injection Low as <-. rewrite Alloc in C. injection C as <-.
       destruct (Saved m fuel) as [(p & r & Low & C & Old) _ _ _ _ _ Parent _ _ _].
       change (parent = call_machine root) in Parent. subst parent. cbn [lc_frame lf_fn] in Low,C.
       rewrite Lower in Low. injection Low as <-. rewrite Alloc in C. injection C as <-.
       rewrite (proj1 (proj2 (body_frame _ _ _ _ _ Old))) in Distance. lia. }
  2: { destruct Thunk as (i & r & d & j & p & o & ls0 & t & mid & outgoing & alloc & pop & _ & _ & _ & _ & _ & Var & _). congruence. }
  2: { destruct Promoted as (i & r & d & j & p & o & ls0 & _ & _ & _ & Var & _). congruence. }
  destruct Direct as (inner & caller & d & resume & Eq & Borrow & Apart & Pending & Return & Saved & _ &
    parent & old & rest & Suspended & Framed & NZ & Back & Normal & Objects & Old).
  rewrite Width in Return. destruct d as [[[dest|]|dest]|lane dest|d e];
    try solve [destruct Return as [Bad|[[_ Bad]|[_ Bad]]]; try destruct lane; discriminate].
  subst base pd.
  destruct Roots as (K & ro & arrays & Kept & _ & _ & Parents & (Pages & Scan & Aux) & Released).
  set (s := call_machine inner) in *.
  set (l := at_inst (fn x) st [] [(lf,mkPending (destination_result caller (Some dest)) None)] (b_label b) xs (JRet src) m fuel).
  assert (Older : SelectRetained.suspended_demands w md root l u K ro).
  { change (SelectRetained.suspended_demands w md c l u K ro) in Parents.
    unfold SelectRetained.suspended_demands in *. cbn zeta in Parents |- *. unfold top_link in Head,Parents |- *. now rewrite Thread,Head. }
  pose proof (SelectRetained.waiting_at w md root l u K ro s ls Chain Active Count Older) as Waiting.
  assert (SavedMap : SelectMapLocal.return_map w K m (call_machine c) s u).
  { destruct (chain_bounds _ _ _ _ _ _ Chain) as (_ & Lim & TLS). rewrite Thread in TLS. rewrite BaseLimit in Lim.
    assert (Nonzero : rc_framed (context x) = true -> frame_link (context x) s <> 0).
    { intro Linked. pose proof (proj1 (exit_link _ _ _ Area Linked)). pose proof (exit_low _ _ _ Area). unfold frame_link,at_slot. lia. }
    split; [exact Pages|]. split; [exact TLS|]. split; [split|].
    - rewrite TLS. refine (proj1 (BufferedScan.suspended_shape_access w md rt root c _ _ _ _ (stack s+8) (proj1 Program) Setup Origins Map
        (SelectRetained.links_held _ _ _ _ _ _ _ _ (SelectRetained.outside_at _ _ _ _ _ _ _ _ Kept)) Pages
        (SelectRetained.metadata_at _ _ _ _ _ _ _ _ Kept) Chain Count _ _)).
      all: pose proof (BufferedAccess.limits _ _ _ Ready) as (_ & Sep & _); unfold SelectMap.thread_reserve.
      all: pose proof (exit_limit _ _ _ Area); pose proof (exit_nonneg _ _ _ Area); unfold at_slot,stack_slack in *; lia.
    - exact (proj2 (proj1 (SelectMapLocal.frame_words w K m (call_machine c) s u u (context x) TLS Frame eq_refl Nonzero) Scan)).
    - exact (proj2 (proj1 (SelectAuxRow.frame_arrays _ _ _ _ _ _ _ _ TLS Frame eq_refl Nonzero) Aux)). }
  rewrite Lines in Here,Stay,Nonempty,Quiet.
  refine (unwind before flags words ctx root inner _ u resume (fn x) st (b_label b) src xs lf m fuel caller dest (context x) ls z K ro arrays
    Program Entry Anchor Map Actual Replay Account _ Name Skip Kept Waiting SavedMap Released (Saved m fuel) _ _ Links Limit Chain Borrow Frame Area Apart Width Word Stay Nonempty Here Quiet).
  - change (SelectBank.spare w c (lf_locals lf ++ []) m) in Bank. now rewrite app_nil_r in Bank.
  - destruct (Saved m fuel) as (_ & _ & _ & _ & At & _). exact (conj Normal (conj (proj1 (proj1 Objects)) (conj Negative At))).
  - exists parent,old,rest. exact (conj Suspended (conj Framed (conj NZ (conj Back (Old m fuel))))).
Qed.
End Return.
