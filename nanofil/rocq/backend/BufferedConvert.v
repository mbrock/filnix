(** After the body returns, the adapter copies the result into the
    thread's buffer and restores the caller's register. The caller
    checks the size and copies the result before it can poll again. *)
From Backend Require BufferedBuffer BufferedLane BufferedResume BufferedReturnRoots BufferedTransport BufferedCopy.
From Backend Require BufferedInvoke BufferedEntryFunction BufferedLoan BufferedPins BufferedLet BufferedScan BufferedBase BufferedSegment BufferedAdvance FixedSender FixedAnchor BufferedFrame BufferedCut BufferedSaved.
From Backend Require BufferedOrigin.

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance Steps.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64AllocatedHome Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64Labels Amd64LoopGuard
  EmitObject Amd64StaticUsesLines Amd64File Amd64AuditCompiler Located LocatedAllocation Gimso SelectRep
  SelectStack SelectCall SelectReturn SelectDriver SelectInv SelectFile SelectFragment SelectWindows SelectInline SelectMoves
  SelectAdapterStep SelectAdapterExit SelectAdapterResume SelectAdapterCopy SelectAdapterRoots SelectRelease.
From Backend Require SelectResult SelectRetained SelectRuntime LocatedReplay.
From Backend Require SelectThunkFinish SelectReleaseLocals.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

From Backend Require RootBuffer RootResume RootLane RootCopy RootSavedWords RootSaved RootCarry RootTransport RootDelivery PacketRoot ProviderRoot ImageOrigin AdapterCases AdapterExit.
Section Finish.
Context {how : BufferedOrigin.binding}.
Context (E : OpenIR.effect).
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : Amd64Flow.linkage} (a : addresses rt (output_lines os)) (ge : genv) (route : routing a)
  (c root : function_call) (start : lconfig) (startpc : nat) (s parent before u : machine) (caller : rctx) (pl : plan)
  (lf : lframe) (cs : list (lframe * pending)) (prior m : Memory.mem) (locals : list (name * option oid)) (fuel : Z)
  (f : func) (st : store) (b : name) (j : jump) (dest : SelectImportLane.output) (links ls : list Z).
Let lo := layout_of md.
Let pm := lo_place lo (lf_fn lf).
Let pd := converted_pending (SelectImportLane.binding_of caller dest) (fn_ret f).
Let fr := mkLFrame f st locals None (Exec b [] j).
Let l := mkLConfig fr ((lf,pd)::cs) prior fuel.
Let outer := call_machine root.
Let code := output_lines os.
Let cut := cuts os md.
Let route0 := BufferedTransport.local route.
Let result := fun _ : function_call => BufferedBase.checked E w ge c.
Let leaf := fun _ : function_call => BufferedBase.either w md os a how E ge route c c.
Let run := run_by route0 (OutsideStep:=E) FileCall.owned result ge lo cut leaf root.

Theorem finish_adapter K ro arrays resume v x cap lw drop extra :
  invalidate_locals locals prior = Some m -> SelectReleaseLocals.released_locals K prior m -> SelectEndLocals.returned_rows w ((lf,pd)::cs) prior m -> SelectRuntime.represents_memory w u m ->
  balance w true c lf cs m ->
  unique_labels code = true -> BufferedOrigin.buffered c = true -> BufferedInvoke.indexed (how:=how) w md os a ge root E route c start startpc u ->
  local_path ge lo [] start l -> SelectRetained.retained_on w md c l u K ro arrays ->
  SelectRetained.waiting_all w md K prior ro u ((lf,pd)::cs) links ->
  SelectRuntime.origin_links w rt -> SelectMapLocal.return_map w K prior (call_machine c) s u ->
  SelectRuntime.lock_state w (bytes u) (tls (call_machine c)) = SelectRuntime.released ->
  chain md outer ((lf,pd)::cs) s u links -> callers_linked w outer s u -> SelectRuntime.word_at u (tls s) = limit s ->
  stack outer + 8 <= tls s \/ tls s + 24 <= stack s ->
  Abi.lower_function (Abi.module_symbols md) (lf_fn lf) = Some pl ->
  allocated_context (Abi.module_symbols md) (lf_fn lf) pl = Some caller ->
  saved_locals md c lf cs -> SelectImportLane.dynamic_home pm caller dest ->
  (let '(need,results) := Abi.generic_result (SelectImportLane.binding_of caller dest) in
   exists res done retok exc finish last,
     Abi.adapter_return (fn_ret f) = Some res /\ In (fn_ret f) [RVoid; RClass W; RClass L; RClass P; RClass Double] /\
     line_at a (read_at S64 (bytes s) (stack s+drop+save_size extra+16)) = Some last /\
     let body := tl (generic_entry_call res drop done) ++ extra_pops extra ++ [ins "pop" "q" [reg "rbx"]; ins0 "ret" []] in
     let tail := [ins "test" "b" [imm 1; reg "al"]; ins0 "jnz" [sym exc]] ++
       rgeneric_results caller need results retok ++ [label finish] in
     placed_at code resume body /\ placed_at code last tail /\
     (forall j, (resume <= j < resume + List.length body)%nat -> cut j = false) /\
     (forall j, (last <= j < last + List.length tail)%nat -> cut j = false) /\
     channel_exit md os lf cs (last + List.length tail)%nat) ->
  saved_link md outer cs parent before ls caller s drop extra -> rc_framed caller = true ->
  frame_link caller parent <> 0 -> backed root before -> frame_ready (mkLConfig lf cs m fuel) ->
  active_frame w md os a root parent (mkLConfig lf cs m fuel) before ->
  limit outer - stack_slack <= stack s + 8 ->
  body_value ge (view (lo_place lo f) st) f j x cap -> SelectRuntime.home_lower w K prior ro u lw cap ->
  (forall p, p < tls s + 16 \/ tls s + 24 <= p -> bytes v p = bytes u p) ->
  mapped v = mapped u -> get_reg S64 RAX v = 0 ->
  result_half false (clear_half (fn_ret f) false) (staged (fn_ret f) v) = x ->
  result_half true (clear_half (fn_ret f) true) (staged (fn_ret f) v) = lw ->
  stack v = wrap S64 (stack s + 8) -> get_reg S64 RBP v = get_reg S64 RBP s -> top_link s v = top_link s s ->
  (forall r, In r callee_saved_hregs -> get_reg S64 (home_register r) v = get_reg S64 (home_register r) s) ->
  run (cut resume) l resume v.
Proof.
  intros Pop Gone Rows History Bank Unique Test Now Prefix Roots Waiting Origins Slots Free Chain Child Limit Apart Plan Ctx Objects Home
    Window Link Framed NZ Back Control Old Low Value Root Bytes Same Clear Data Shadow SP BP Top Regs.
  pose proof (proj1 Now) as [Facts _ _ Program Path _ Map Anchor _ _ _ _ _].
  pose proof (BufferedBase.start _ _ _ _ how _ _ _ Test Facts Anchor) as Ready.
  pose proof (BufferedBase.private_root _ _ _ _ Ready) as Pair0.
  pose proof Pair0 as (_ & _ & TLS0 & _).
  pose proof (BufferedBase.prior _ _ _ _ Ready) as Survive.
  assert (Reach : reached md ge c l).
  { destruct Path as (n & init & first & Neg & Start & Path). exists n,init,first. split; [exact Neg|].
    split; [exact Start|eapply append_core; [exact Path|exact (local_run _ _ _ _ _ Prefix)]]. }
  pose proof (BufferedBase.member _ _ _ (BufferedBase.public _ _ _ _ Ready)) as Entry.
  assert (BackU : backed root u).
  { apply (BufferedPins.backing _ _ _ _ Ready). exact Map. }
  pose proof Program as (Valid & Plain & Keep & Env).
  pose proof (here w md rt _ _ _ _ _ Old) as (p & q & P0 & Q0 & Body).
  cbn [lc_frame lf_fn] in P0,Q0. rewrite Plan in P0. injection P0 as <-. rewrite Ctx in Q0. injection Q0 as <-.
  pose proof (body_frame _ _ _ _ _ Body) as Frame.
  pose proof (BufferedBuffer.space _ _ _ _ Ready) as Space.
  assert (BackV : backed root v) by (unfold backed; rewrite Same; exact BackU).
  pose proof (proj1 (proj2 Link)) as Amount.
  destruct (adapter_stack md root lf pd cs s u links parent before ls caller Chain drop extra Link Frame Apart v SP Bytes)
    as (Start & Gap & High & _).
  assert (Floor : limit outer - stack_slack <= stack v) by lia.
  destruct (RootSavedWords.adapter_saved_with md root lf pd cs s u links parent before ls caller Chain drop extra Link Frame Apart v SP Bytes Floor Regs (BufferedBuffer.word _ _ _ _ Ready _) BackV)
    as (BX & PagesV & Extra & Save & Addr).
  remember (Abi.generic_result (SelectImportLane.binding_of caller dest)) as pair eqn:Pair. destruct pair as [need cells].
  destruct Window as (res & done & retok & exc & finish & last & Res & Kind & Address & BodyAt & TailAt & Interior & Rest & Exit).
  rewrite <- Addr in Address.
  pose proof (exit_adapter a root ge lo l (result:=result) (fn_ret f) res done resume v before last drop extra
    Kind Res Space BackV BX Clear Amount Floor ltac:(lia) PagesV Extra Save Address) as Run.
  set (lines := tl (generic_entry_call res drop done) ++ extra_pops extra ++ [ins "pop" "q" [reg "rbx"];ins0 "ret" []]) in *.
  assert (Nonempty : lines <> []) by (unfold lines; intro Empty; apply app_eq_nil in Empty as [_ Empty]; destruct extra; discriminate).
  replace (cut resume) with (match lines with [] => cut resume | _ => false end)
    by (destruct lines; [reflexivity|symmetry; apply Interior; cbn [List.length]; lia]).
  refine (placed_by route0 FileCall.owned result ge lo cut
    leaf root _ (resume + List.length lines)%nat l _ lines resume l v (rt_refl _ _ _) BodyAt eq_refl ltac:(intros; apply Interior; lia)
    (routed_exit a root ge lo l route0 (fn_ret f) res done drop extra _ resume v Kind Res Run)).
  intros dst next t i _ (-> & -> & g & h & ->) Dst. change (i = last) in Dst. subst i.
  set (z := restored root (fn_ret f) (released drop g v) before extra h).
  pose proof (RootSavedWords.adapter_body_with md root lf pd cs s u links parent before ls caller Chain drop extra Link Frame Apart v SP Bytes Floor Regs pl (fn_ret f) g h Space Plan Ctx Body BP Top) as Fresh.
  assert (Pages : mapped z = mapped u) by (unfold z,restored,staged; destruct extra,(double_result (fn_ret f)); change (mapped (released drop g v) = mapped u); now rewrite released_map).
  assert (BackZ : backed root z) by (unfold backed; rewrite Pages; exact BackU).
  assert (Zero : get_reg S64 RAX z = 0) by (unfold z,restored,staged; destruct extra,(double_result (fn_ret f)); change (get_reg S64 RAX (released drop g v) = 0); now rewrite released_reg by easy).
  assert (Word : forall sh, read_at S64 (bytes z) (tls outer + offset sh 0) = result_half sh (clear_half (fn_ret f) sh) (staged (fn_ret f) v)).
  { intro sh. unfold z,outer. rewrite restored_word. unfold staged,released.
    destruct (double_result (fn_ret f)),(drop >? 0),sh; reflexivity. }
  pose proof (body_frame _ _ _ _ _ Fresh) as Before.
  pose proof (proj1 Link) as Susp. pose proof Susp as (Tail & _ & _ & _ & _ & TLS & Head & _).
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (_ & _ & Thread).
  destruct (chain_bounds _ _ _ _ _ _ Tail) as (_ & _ & Parent).
  assert (Agree : forall y, y < tls s + 16 \/ tls s + 24 <= y -> ~ cc outer y -> bytes z y = bytes u y).
  { intros y Away N. unfold z. rewrite restored_bytes by exact N. rewrite released_bytes. now apply Bytes. }
  assert (Private : private_change outer u z).
  { intros y Away. split; [apply Agree; [rewrite Thread; lia|tauto]|now rewrite Pages]. }
  assert (Stack : forall y, stack s + 8 <= y < stack outer + 8 -> bytes z y = bytes u y).
  { intros y Y. apply Agree; [lia|]. intro In. exact (proj2 (proj2 Space y In) ltac:(fold outer; lia)). }
  assert (Current : active_frame w md os a root parent (mkLConfig (with_store lf (refresh (lf_store lf) z)) cs m fuel) z).
  { refine (restore_frame w md os a root s parent before lf cs m fuel caller pl ls u z _ pd links _ Chain _ _ Susp
      ltac:(destruct extra; apply Z.le_refl) ltac:(destruct extra; reflexivity)
      ltac:(destruct extra; reflexivity) Plan Ctx Framed NZ Back BackZ Stack Old _).
    - exact (BufferedBuffer.links _ _ _ _ Ready _ _ _ Survive Child Private Low Agree).
    - rewrite <- Limit. apply read_at_agree. intros i I. cbn in I. apply Agree; [lia|unfold cc,cc_at; lia].
    - exists pl,caller. exact (conj Plan (conj Ctx Fresh)). }
  pose proof (channel_member _ _ _ _ _ Exit) as Member.
  assert (Size : forall sh, wrap S64 (result_half sh (clear_half (fn_ret f) sh) (staged (fn_ret f) v)) = result_half sh (clear_half (fn_ret f) sh) (staged (fn_ret f) v)).
  { intro sh. unfold result_half. destruct (clear_half (fn_ret f) sh); [reflexivity|apply wrap_small,get_reg_range]. }
  assert (LW : wrap S64 lw = lw) by (rewrite <- Shadow; apply Size).
  refine (copy_result a route0 root ge cut leaf result md l lf x lw cap
    parent z caller pl dest last exc retok finish Unique _ _ Valid Member Ctx Space BackZ (bounds_at w md os a _ _ _ _ Current) Parent
    Framed (area w md rt _ _ _ _ _ Current pl caller Plan Ctx) Fresh _ Home Zero ltac:(destruct extra; reflexivity) _ LW _ _ _).
  - unfold copy_lines. rewrite <- Pair. exact TailAt.
  - unfold copy_lines. rewrite <- Pair. exact Rest.
  - assert (Eq : pm = allocated_placement (lf_fn lf) pl caller).
    { unfold pm,lo,layout_of. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
    change (forall d k e, In (d,k) (pm_temps pm) -> occupies pm d k (HSlot e) -> slot_ok caller parent z e).
    rewrite Eq. intros. eapply (slots w md rt _ _ _ _ _ Current pl caller); eassumption.
  - rewrite <- Data. apply Size.
  - exact (eq_trans (Word false) Data).
  - exact (eq_trans (Word true) Shadow).
  - intros out t Copy Writes. pose proof Writes as (New & Local & Map' & _).
    set (next := mkLConfig (with_store lf out) cs m fuel).
    assert (Step : lstep ge lo l next).
    { apply (SelectThunkFinish.pop_step ge lo f st locals b j lf pd cs prior m fuel out x cap Pop Value).
      unfold pd. destruct (SelectImportLane.binding_of caller dest) as [|d k|ds]; try contradiction.
      - change (out = refresh (lf_store lf) z) in Copy. unfold next. rewrite Copy.
        exact (discard_converted ge _ f st b j lf cs m fuel x cap z Value).
      - destruct Copy as (Kind' & Temp & Only & Read & Other).
        exact (bind_converted ge _ f st b j lf cs m fuel x cap d k z out Value Kind' Temp Only Read Other). }
    exists next. split; [apply rt_step; now apply OpenLocated.located_core|].
    assert (State : active_frame w md os a root parent next t).
    { refine (BufferedLane.keep_private w md os a c root _ _ _ next t Ready Current _ eq_refl Map' eq_refl Local).
      exists pl,caller. exact (conj Plan (conj Ctx New)). }
    enough (Both : SelectRetained.resident w md c next t /\ SelectLocalState.live w md c next t).
    { assert (Changed : private_change outer u t).
      { intros p Away. destruct (Private p Away) as [Byte Page]. split; [|now rewrite Map']. rewrite <- Byte.
        apply Local. destruct (chain_bounds _ _ _ _ _ _ Tail) as (HighP & Lim & _). unfold outer in *. lia. }
      assert (End : forall idx, item_start os md idx -> (exists y, site os md y next idx) -> run true next idx t).
      { intros idx StartAt Site. apply as_tree, SelectRun.leaf. split; [reflexivity|]. split; [exact Site|]. left. exists root.
        refine (BufferedResume.resume w md os a ge E route c root start startpc u l lf cs m fuel out t idx [] locals K
          Test Now Prefix Step Pop Gone Bank Changed _ Control _ (proj1 Both) (proj2 Both)).
        - unfold FixedSender.backed. rewrite Map',Pages. exact Map.
        - left. split; [exact StartAt|]. apply running; [exact Control|now exists parent|exact StartAt]. }
      unfold copy_lines. rewrite <- Pair. unfold cut.
      destruct Exit as [([Cut StartAt] & Site)|(name & dst & At & Open & Label & [Cut StartAt] & Site)].
      - rewrite Cut. apply End; [exact StartAt|apply Site].
      - rewrite Open. eapply routed_line; [exact At|apply ordinary_here; discriminate| |].
        + exists (Basic (Amd64AuditDecode.Jump None name)). split; [reflexivity|].
          intros addr size access Touch. rewrite file_attempted_basic in Touch. discriminate.
        + intro flags. assert (GoTo : forall idx, file_step a flags idx (ins0 "jmp" [sym name]) t = Some (Go dst,t)).
          { intro idx. change (option_map (fun k => (Go k,t)) (label_pc (output_lines os) name) = Some (Go dst,t)). now rewrite Label. }
          unfold ins0 in GoTo. rewrite GoTo. exists next. split; [apply rt_refl|]. rewrite Cut. apply End; [exact StartAt|apply Site]. }
    + destruct (SelectThunkFinish.pop_roots w md c fr _ prior m fuel u K ro arrays links Gone Rows History Roots Waiting)
        as (Older & Held & Grow).
      refine (BufferedCopy.installed_roots w md os a ge c root s parent u z caller pl lf cs m fuel fr dest links prior K ro arrays x cap lw out t
        Valid Plain Keep Env Ready Reach Step Chain Older Held Origins _ Free Member Objects Bank Home Plan Ctx Framed Control _ (eq_trans Parent TLS0) Apart Pages (BufferedLoan.private _ _ _ _ Pair0 Private) Stack Before State (SelectReleaseLocals.home Gone _ _ _ _ _ Root) LW Writes).
      { intros NewHead Meta. apply Grow. exact (BufferedBuffer.slots _ _ _ _ Ready _ _ _ _ _ (proj1 (chain_bounds _ _ _ _ _ _ Chain)) Slots Pages Agree NewHead Meta). }
      assert (ThreadEq : tls s = tls parent) by (destruct extra; exact TLS).
      unfold top_link at 1. rewrite ThreadEq.
      rewrite (frame_top _ _ _ Frame),Framed in Head. destruct extra; exact Head.
Qed.
End Finish.
