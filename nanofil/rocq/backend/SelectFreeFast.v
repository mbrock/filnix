(** When a program calls free through a function pointer, it must
    still find its saved pointers after the call. We show that pushing
    the return address leaves every saved pointer in place. *)

From Stdlib Require Import String List ZArith Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps Dominance Single ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Amd64AuditCompiler Amd64AuditRegisters Amd64AuditTransfer
  Amd64AllocatedHome Amd64StaticUsesLines Located LocatedAllocation Gimso SelectRep SelectFile SelectStack
  SelectCall SelectDriver SelectRuntime SelectInv SelectRetained SelectProjection SelectResult SelectFlight
  OpenIR OpenLocated OpenReplay SelectImport SelectImportRoots SelectImportResult SelectImportFrame
  SelectFree SelectFreeHeap SelectFreeExit SelectImportLane SelectFragment SelectMoves SelectInvoke
  SelectPacket Amd64AuditDecode Amd64AuditEffect SelectTerms.
From Backend Require SelectFreeLocated SelectMap SelectMixedWire SelectMixed.
Import ListNotations.
Local Open Scope Z_scope.

Lemma free_room p m t lo hi n : free_res p m = Some (ok,t) ->
  SelectLocalSpace.room (lo,hi) m n -> SelectLocalSpace.room (lo,hi) t n.
Proof.
  intros Free (Pos & Align & End & Limit & Clear). repeat split; try assumption.
  intros x Range i r Found Life.
  destruct (Runtime.free_res_lifetime _ _ _ _ Free _ _ Found) as (old & Was & [->|(_ & _ & ->)]);
    [exact (Clear x Range i old Was Life)|discriminate].
Qed.

Section CallerMode.
Context {allow_locals : bool}.

Theorem resume {E : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge c l site p t k parent before u pl rc ls K ro arrays pc :
  let base := call_machine c in let lf := lc_frame l in let f := lf_fn lf in let pm := lo_place (layout_of md) f in
  let entry := push_address u k in let links := frame_link rc parent :: ls in let cs := waiting_calls l site in
  balance w allow_locals c (lc_frame l) (lc_callers l) (lc_mem l) -> program_ok md ge -> ready w md c -> open_reached LinkedIR.E_boundary md ge c l -> open_replay LinkedIR.E_boundary md ge c l ->
  returns_outside a c /\ sites_for w md c a -> (exists start, label_pc (output_lines os) (call_label c) = Some start) ->
  frame_ready l -> (allow_locals = false -> local_objects f = []) ->
  SelectLocalState.live w md c l before -> local_roots w md c l before K ro ->
  indirect_site ge (config_of (layout_of md) l) site -> site_result site = CVoid ->
  map_option (arg_x ge (view pm (lf_store lf))) (site_args site) = Some [WPtr p] ->
  is_free_name (site_name site) = true -> external_target ge (site_name site) = true ->
  indirect_call_conv (free_signature (site_name site)) (site_result site) (site_args site) [WPtr p] = Some (Converted [WPtr p] None) ->
  ge_free ge (WPtr p) (lc_mem l) = free_res (WPtr p) (lc_mem l) ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> active_frame w md os a c parent l before -> backed c before ->
  suspended md base (lc_callers l) parent before ls rc entry entry -> stack entry + 8 = stack before ->
  chain md base cs entry entry links -> callers_linked w base entry entry ->
  SelectLibraryLocals.prior_frames w md c l parent before ls K ro -> Forall2 (waiting w md K (lc_mem l) ro entry) cs links -> retained_on w md c l entry K ro arrays ->
  retained_on w md c l u K ro arrays -> backed c u -> bytes u = bytes before -> stack u = stack before ->
  SelectMap.mapped_slots w base K (lc_mem l) u -> lock_state w (bytes u) (tls base) = released ->
  offered w c K (lc_mem l) ro arrays u p -> returns w c K (lc_mem l) ro arrays u p t ->
  resume_suffix md os pc -> (forall st m, let next := resume_at l site m st in
    channel_window md os (lc_frame next) (lc_callers next) rc (result_slots (Plain None)) 0 pc /\ exists x, SelectDriver.site os md x next pc) ->
  exists next, open_lstep E ge (layout_of md) l next /\ rep os md (inv_at w md os a ge allow_locals []) c next pc t.
Proof.
  intros base lf f pm entry links cs Reserve Program Ready Reach Replay Outside Origin Control Objects Live Homes Site Void Args Name External Conv Linked
    Plan Ctx Framed State Map Saved Pos Child Old Frames All Prior Heap Back Same SP [Pages Words] Lock Offer
    (m & Free & [Call Top] & Clear & Map' & Writes & Loan & Held & Hist & Kept) Suffix Window.
  pose proof Offer as (Range & _ & Thread & Limit & _ & _ & _ & Home & _ & Image & _).
  pose proof Loan as (_ & Private & _ & _ & Meta & Storage & Bound & _).
  pose proof Saved as (Tail & _ & Order & Intact & Bounds & TLS & Link & BP & _).
  destruct (chain_bounds _ _ _ _ _ _ Tail) as (High & _ & Parent).
  destruct (chain_links _ _ _ _ _ _ Child) as (Head & NZ & _).
  change (top_link entry entry = frame_link rc parent) in Head.
  change (tls u = tls base) in Thread. fold base in Range,Limit.
  assert (Eq : top_link u u = top_link entry entry).
  { unfold top_link. rewrite Same,TLS,Thread,<- Parent. now symmetry. }
  assert (Nonneg : 0 <= stack entry) by apply (proj1 (get_reg_range S64 RSP entry)).
  assert (OutsidePush : forall x, x < stack entry \/ stack u <= x -> bytes entry x = bytes u x).
  { intros x X. unfold entry,push_address. cbn [bytes set_reg set_bytes]. unfold write_at.
    rewrite wrap_small by (pose proof (get_reg_range S64 RSP u); unfold stack in *; lia).
    rewrite write_bytes_outside by (cbn; lia). reflexivity. }
  assert (Before : callers_linked w base entry u).
  { eapply keep_links; [exact Ready|exact Old| |intros; symmetry; apply OutsidePush; lia].
    intros x X. split; [symmetry; apply OutsidePush; fold base in X; lia|reflexivity]. }
  assert (ThreadHead : top_link base u = top_link u u) by (unfold top_link; now rewrite Thread).
  rewrite ThreadHead in Words.
  destruct (free_callers w c entry u t K _ _ _ Thread ltac:(lia) Eq Before Storage Meta Free ltac:(fold base; lia) Words) as [New Scan].
  change (top_link u t = top_link u u) in Top.
  assert (Slots : SelectMap.mapped_slots w base K m t).
  { split; [unfold SelectMap.outer_mapped; now rewrite Map'|].
    assert (HeadT : top_link base t = top_link u u) by (unfold top_link; rewrite <- Thread; exact Top).
    now rewrite HeadT. }
  assert (Bytes : forall x, stack entry+8 <= x < stack base+8 -> bytes t x = bytes entry x).
  { intros x X. rewrite OutsidePush by lia. apply Private.
    - apply lent_stack. fold base. lia.
    - fold base. pose proof (limit_apart _ _ _ _ _ _ _ Ready (chain_nil md base base)) as Apart. fold base in Apart. lia.
    - unfold private_byte. rewrite no_hole. change (stack u + 0 <= x /\ True /\ True). split; [lia|auto]. }
  pose proof (registers_kept _ _ _ _ Call) as Regs.
  assert (Mapped : backed c t) by (unfold backed; now rewrite Map').
  destruct (here _ _ _ _ _ _ _ _ State) as (q & r & A & B & Body).
  change (Abi.lower_function (Abi.module_symbols md) f = Some q) in A. rewrite Plan in A. injection A as <-.
  change (allocated_context (Abi.module_symbols md) f pl = Some r) in B. rewrite Ctx in B. injection B as <-.
  pose proof (body_frame _ _ _ _ _ Body) as Frame.
  assert (Prefix : helper_prefix c u).
  { unfold helper_prefix. fold base. rewrite ThreadHead,Eq,Head.
    pose proof (Bounds (frame_link rc parent+8) (or_intror (or_intror (conj Framed eq_refl)))).
    split; [lia|]. split; [exact NZ|]. split; [lia|]. exists ls. unfold word_at. rewrite Same,(frame_parent _ _ _ Frame Framed).
    refine (chain_links md base (lc_callers l) parent u ls _). eapply chain_above; [exact Tail|]. intros x X. rewrite Same. symmetry. apply Intact. lia. }
  assert (BPt : get_reg S64 RBP t = get_reg S64 RBP entry) by (apply (Regs RBP); clear; simpl; intuition discriminate).
  assert (Stack : stack t = get_reg S64 RBP t - depth rc).
  { rewrite BPt,BP,(proj1 Frame). unfold stack at 1. rewrite Regs by (clear; simpl; intuition discriminate).
    rewrite <- SP in Pos. exact (eq_trans SP (proj1 (proj2 Frame))). }
  pose proof (restored_frame w md os a c l parent before ls pl rc entry entry t State Map Mapped Plan Ctx Framed NZ Saved
    ltac:(intros; apply Bytes; unfold base in *; lia) BPt
    ltac:(rewrite <- Eq; unfold top_link; rewrite TLS,Parent,<- Thread; exact Top)
    ltac:(intros r InR; destruct r; apply Regs; clear -InR; simpl in *; intuition discriminate) Stack New TLS Link
    ltac:(unfold limit at 1 in Limit; rewrite Thread in Limit; exact (eq_trans Bound Limit))) as Restored.
  assert (Older : chain md base (lc_callers l) parent t ls) by (eapply chain_above; [exact Tail|intros; apply Bytes; lia]).
  set (st := refresh (lf_store lf) t). set (next := resume_at l site m st).
  destruct (retained_after w md c l next K ro arrays u t p Ready Heap Prefix Free Loan Held Hist Kept) as [After Unlocked].
  pose proof (SelectFreeLocated.invocation _ _ _ _ Site) as At.
  assert (ToEntry : metadata_kept w before entry).
  { intros x X. destruct (metadata_at _ _ _ _ _ _ _ _ Prior x X) as [A0 C], (proj2 (proj2 Frames) x X) as [D E0].
    exact (conj (eq_trans A0 (eq_sym D)) (eq_trans C (eq_sym E0))). }
  destruct (SelectLibraryLocals.save_locals w md os rt a c l site parent before entry entry ls pl rc K ro State
    (fun _ => conj At (conj Live Homes)) Frames Plan Ctx Framed ltac:(lia) ToEntry Intact) as [Aux Rows].
  assert (Locals : SelectLocalState.live w md c next t /\ local_roots w md c next t K ro).
  { refine (SelectLibraryLocals.restore_locals w md os rt a c l site parent before t m st pl rc ls entry K ro
      State At Live Plan Ctx (eq_trans BPt (eq_trans BP (proj1 Frame))) _
      (fun _ => SelectLibraryLocals.free_rows _ _ _ _ _ Free) (fun _ _ low n _ => free_room _ _ _ low _ n Free) _ _).
    - pose proof (proj1 (proj2 Frame)) as Floor. intros d [Span] _ _. apply read_at_agree. intros i I.
      change (0 <= i < 8) in I. unfold at_slot,base in *. rewrite Bytes by lia. apply Intact. lia.
    - intros x cap Slot. assert (Word : stack entry+8 <= x <= stack base /\ home_lower w K (lc_mem l) ro entry (word_at entry x) cap).
      { destruct Slot as [Slot|Slot]; [exact (projected_words _ _ _ _ _ _ _ _ _ _ Child All x cap Slot)|].
        exact (conj (proj2 Rows _ _ Slot) (projected_aux _ _ _ _ _ _ _ _ Aux _ _ Slot)). }
      destruct Word as [Span Root]. replace (word_at t x) with (word_at entry x).
      + refine (lower_after _ _ _ _ _ entry t _ _ p Free _ Root). intros y Y.
        destruct (metadata_at _ _ _ _ _ _ _ _ Prior y Y) as [A0 C], (metadata_at _ _ _ _ _ _ _ _ After y Y) as [D E0]. now rewrite A0,C,D,E0.
      + symmetry. apply read_at_agree. intros i I. cbn in I. apply Bytes. lia.
    - intros d H. exact (proj1 (proj1 Rows _ H)). }
  destruct Frames as (Prev & Waiting & Images).
  assert (Size : waiting_all w md K m ro t (lc_callers l) ls).
  { refine (SelectPointerDemand.waiting_move _ _ _ _ _ _ _ _ _ _ _ _ _ _ Older (SelectLibraryLocals.free_rows _ _ _ _ _ Free) _ (fun _ _ _ H => H) _).
    - intros lw cap Root. exact (lower_after _ _ _ _ _ t t _ _ p Free ltac:(intros; now split) Root).
    - refine (waiting_change _ _ _ _ _ _ _ _ _ _ _ _ Prev Waiting eq_refl (same_rows _ _) _ _).
      + intros x X. destruct (metadata_at _ _ _ _ _ _ _ _ After x X) as [A C], (Images x X) as [Eq0 G]. now rewrite A,C,Eq0,G.
      + intros x X. fold base in X. rewrite Bytes by lia. apply Intact. pose proof (suspended_floor _ _ _ Frame Bounds). lia. }
  pose proof (bounds_after _ _ _ _ _ _ _ _ _ Home Image Free (proj1 Replay) (proj1 (proj2 Replay))) as Fit.
  assert (Success : SelectFreeLocated.success ge l site [WPtr p] m).
  { split; [exact Name|]. split; [exact External|]. split; [exists p,None; auto|exact Fit]. }
  destruct (SelectFreeLocated.replay (E:=E) w md ge c l site _ m t st Program Ready Reach Replay Site Args Success ltac:(now rewrite Void))
    as (Actual & Step & History & Keep).
  destruct (Window st m) as [Win Point].
  pose proof (import_cut _ _ _ _ _ _ site st m Program Ready Reach (SelectFreeLocated.invocation _ _ _ _ Site)) as Cut.
  exists next. split; [exact Actual|]. split; [exact Point|]. constructor; try assumption.
  - destruct Reach as (fuel & init & first & Neg & Start & Path). exists fuel,init,first. split; [exact Neg|].
    split; [exact Start|eapply rt_trans; [exact Path|now apply rt_step]].
  - refine (resuming w md os a c next pc t rc (General (Plain None)) Suffix _ ltac:(intros; discriminate)).
    split; [destruct Control as (_ & Empty & Fuel & _); split; [reflexivity|]; split; [exact Empty|]; split; [exact Fuel|intros; discriminate]|].
    exists 0. split; [unfold stack_slack; lia|]. split; [exact Win|]. left. intro h. split; [exact Clear|]. intro g. exists parent.
    eapply keep_frame_local; [exact Ready|exact Restored| | | | | ].
    destruct (here _ _ _ _ _ _ _ _ Restored) as (q & r & Q & R & Current).
    exists q,r. split; [exact Q|]. split; [exact R|]. exact (flags_body _ _ _ _ _ _ _ Current).
    all: try reflexivity. intros x X. reflexivity.
  - destruct (here _ _ _ _ _ _ _ _ Restored) as (q & r & Q & R & Current).
    change (Abi.lower_function (Abi.module_symbols md) f = Some q) in Q. rewrite Plan in Q. injection Q as <-.
    change (allocated_context (Abi.module_symbols md) f pl = Some r) in R. rewrite Ctx in R. injection R as <-.
    refine (recover_roots w md c l site st m t entry parent pl rc ls K ro arrays [] 0 (fun n A B C => proj2 (Keep n A B C))
      (proj2 Locals) Plan Ctx Framed (body_frame _ _ _ _ _ Current) Older Size _ After Slots (eq_trans Unlocked Lock) _ (at_cut _ _ _ _ _ _ _ Cut)).
    + intros x cap Slot. destruct (projected_words _ _ _ _ _ _ _ _ _ _ Child All x cap Slot) as [X Root].
      replace (word_at t x) with (word_at entry x).
      * refine (lower_after _ _ _ _ _ entry t _ _ p Free _ Root). intros y Y.
        destruct (metadata_at _ _ _ _ _ _ _ _ Prior y Y) as [A B], (metadata_at _ _ _ _ _ _ _ _ After y Y) as [C D].
        now rewrite A,B,C,D.
      * symmetry. apply read_at_agree. intros i I. cbn in I. apply Bytes. lia.
    + intros. rewrite Void. easy.
  - exact (proj1 Locals).
  - change (balance w allow_locals c (lc_frame l) (lc_callers l) m). unfold balance in *. destruct allow_locals.
    + exact (SelectBank.free_spare _ _ _ _ _ Reserve (Runtime.free_res_lifetime _ _ _ _ Free)).
    + destruct Reserve as [No Spare]. split; [exact No|]. rewrite (proj1 (proj2 Control) (Objects eq_refl)) in Spare.
      apply SelectBank.resume. exact (SelectBank.chain _ _ _ _ (SelectBank.refund w c [] _ _ Spare eq_refl) (SelectBank.freeing _ _ _ (Runtime.free_res_lifetime _ _ _ _ Free))).
Qed.

Local Open Scope string_scope.

Lemma packet rc s u e (R : Z -> cap -> Prop) args xs zs v k :
  [P] = map arg_class args -> SelectMixed.mixed rc s u e R args xs zs ->
  SelectMixedWire.packet (Abi.fast_args args) zs (push_address v k) (stack (push_address v k)+8) ->
  exists p src, xs = [WPtr p] /\ args = [Arg P src] /\ get_reg S64 RDX v = ptr_addr p /\ R (get_reg S64 RCX v) (ptr_cap p).
Proof.
  intros Params Given Wire. destruct args as [|[ty src] [|a args]]; try discriminate.
  injection Params as <-. inversion Given; subst.
  - discriminate.
  - match goal with H : SelectMixed.mixed _ _ _ _ _ [] _ _ |- _ => inversion H; subst end.
    inversion Wire as [|? ? ? ? Data Tail]; subst. inversion Tail as [|? ? ? ? Lower _]; subst.
    destruct Data as (r & [D|[D|[D|[D|[]]]]] & Addr); inversion D; subst r.
    destruct Lower as (r & [C|[C|[C|[C|[]]]]] & Low); inversion C; subst r.
    change (get_reg S64 RCX v = lw) in Low. exists (mkPtr (wrap S64 x) cap),src.
    split; [reflexivity|]. split; [reflexivity|]. split; [exact Addr|now rewrite Low].
Qed.

(** The fast object and the direct call resolve to the same library
    entry. The library can stop with a diagnostic or return normally. *)
Lemma fast_step {result : FileCall.exit_contract} w md {rt code} (a : addresses rt code) ge c l site p pc u K ro arrays :
  let lo := layout_of md in let n := site_name site in
  ready w md c -> honest w rt -> free_library w a ge -> indirect_site ge (config_of lo l) site ->
  map_option (arg_x ge (fr_env (c_frame (config_of lo l)))) (site_args site) = Some [WPtr p] ->
  n = free_name -> indirect_call_conv (free_signature n) (site_result site) (site_args site) [WPtr p] = Some (Converted [WPtr p] None) ->
  offered w c K (lc_mem l) ro arrays u p ->
  fragment result a c ge lo (fun dst last t => dst = None /\ last = l /\ returns w c K (lc_mem l) ro arrays u p t) [fast_line] pc l u.
Proof.
  intros lo n Ready Honest (_ & External & Linked & _ & _ & (addr & Fast & Local & Target) & Library) Site Args Name Conv Offer.
  pose proof Offer as (Range & _ & _ & _ & _ & Row & _ & _ & Hist & _).
  destruct (linked_fast _ _ Honest _ _ _ Fast) as (b & aux & Lower & _ & _ & Read).
  rewrite Row in Lower. injection Lower as <-. destruct (Read _ _ Hist) as (Access & Word & _).
  pose proof (proj1 (linked_functions _ _ Honest _ _ Row)) as Symbol.
  assert (Addr : effective_address (mkAddress RSI 0) u = get_reg S64 RSI u).
  { unfold effective_address. cbn [address_base address_displacement]. rewrite Z.add_0_r. apply wrap_small,get_reg_range. }
  split.
  { exists (Extra (Indirect (mkAddress RSI 0))). split; [reflexivity|]. intros x z r [Op|[_ Write]].
    - injection Op as <- <- <-. right. left. right. right. right. split; [reflexivity|]. split; [reflexivity|].
      exists free_name,(get_reg S64 RSI u - 16). split; [exact Symbol|]. right. right. left. cbn [access_address]. lia.
    - change (Some (wrap S64 (stack u - 8),8,Syntax.Write) = Some (x,z,r)) in Write.
      destruct (ready_at _ _ _ Ready) as [[_ (spec & world & _ & _ & _ & Init & (_ & _ & _ & Low & _) & _)] _].
      rewrite Init in Range. pose proof (get_reg_range S64 RSP u) as Fit. fold (stack u) in Fit.
      rewrite wrap_small in Write by lia. injection Write as <- <- <-. left. left. rewrite Init. clear -Range. intuition lia. }
  intro h. unfold word_at,reg64_at in Word.
  rewrite (indirect_external a h pc fast_line (mkAddress RSI 0) u implementation eq_refl
    ltac:(now rewrite Addr) ltac:(now rewrite Addr,Word) ltac:(now rewrite Addr,Word)).
  assert (Check : reporter_reason implementation = None /\ String.eqb implementation "filc_optimized_access_check_fail" = false)
    by (vm_compute; now split).
  rewrite (proj1 Check),(proj2 Check). unfold helper_result. specialize (Library _ _ _ _ _ _ _ Offer).
  destruct (call_helper rt implementation u) as [v|].
  - exists l. split; [apply rt_refl|]. left. now repeat split; try reflexivity.
  - destruct Library as (why & Stop & Allowed). unfold without_return,runtime_stop. rewrite Stop.
    destruct (stopped _ _ _ _ Allowed) as [->|(reason & Trap & Match)]; [now left|].
    right. exists l,reason. split; [apply rt_refl|]. split; [|now left].
    refine (SelectFreeLocated.failed md ge l site _ p None Site Args _ _ Conv (Linked p _) reason Trap);
      fold n; now rewrite Name.
Qed.
End CallerMode.
