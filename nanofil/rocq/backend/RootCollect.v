(** A [[getter]] may collect objects that the caller still retains
    but no longer needs. The stack map and the caller's local objects
    must remain valid when only the traced objects survive. *)

From Stdlib Require Import List Bool String ZArith Lia Relations.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Backend Require Import SelectFootprint Asm Plan Layout Regs EmitData Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64GetterLayout Amd64GetterCache Amd64GetterCold
  Amd64Checks Amd64NativeHeap Amd64File Amd64AuditDecode Amd64LoopGuard Amd64AuditTransfer
  Amd64AuditRegisters Amd64Labels Amd64AuditCompiler Amd64Compiled Amd64StaticUsesLines Located LocatedAllocation
  Gimso SelectTerms SelectRep SelectRuntime SelectRetained SelectFile SelectFragment SelectReturn SelectCall
  SelectDriver SelectStack SelectGetter SelectHelper SelectCold SelectGetterCall SelectGetterFrame
  SelectInv SelectCopy SelectRuntimePoll SelectCollect SelectPoll SelectFunctionGet SelectGetterForm SelectMap SelectMapHelper SelectMoves.
From Backend Require SelectTrace SelectPollFrame SelectSuspended SelectAuxGetter SelectAuxKeep SelectAuxOrigin SelectMapActive SelectMapOrigin SelectMapStack.
From Backend Require Import SelectRouting.
From Backend Require SelectAtomicFrame SelectAlias SelectWeak SelectImportSegment SelectRun OpenLocated.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
From Backend Require RootSaved PacketRoot RootScan ProviderRoot ColdOrigin.

Theorem entry w md os {rt} (a : addresses rt (output_lines os)) c inner s l u (K : tracked) ro arrays pl rc :
  let outer := call_machine c in let f := lf_fn (lc_frame l) in let m := lc_mem l in
  let sy := Abi.module_symbols md in let pm := function_placement sy f in
  let small := plain (fun x => K x /\ traced w K u (passed u) m x) in
  validated md -> honest w rt -> RootSaved.setup w md c inner -> In (IFunc f) md ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  SelectPollFrame.check pm rc = true -> active_frame w md os a inner s l u ->
  PacketRoot.backed c u -> retained_on w md c l u K ro arrays -> mapped_slots w outer K m u ->
  lock_state w (bytes u) (tls outer) = released -> tls u = tls s ->
  symbol_address rt (origin_label (name_text (fn_name f)) "c") = Some (reg64_at u RSI) ->
  limit outer <= stack u -> top u <> 0 -> top u + 16 <= stack s -> rooted w small u (passed u) m ->
  entry_roots w c l small u /\ mapped_slots w outer small m u /\
  ((forall b, lf_at (lc_frame l) <> Enter b None) -> SelectLocalState.live w md c l u ->
    local_roots w md c l u K ro -> local_roots w md c l u small ro).
Proof.
  intros outer f m sy pm small Valid H Setup Fn Plan Ctx Check State Map Heap Scanned Free TLS Symbol Range NZ End Roots.
  pose proof (RootSaved.ready _ _ _ _ Setup) as Ready.
  pose proof (ColdOrigin.source_preservation w md c (proj2 (ColdOrigin.source_entry _ _ _) (or_intror Ready))) as Preserve.
  pose proof (ProviderRoot.below _ _ (RootSaved.root _ _ _ _ Setup)) as Below.
  destruct (RootSaved.root _ _ _ _ Setup) as (_ & (_ & _ & _ & _ & T & Lim & Top & _) & _).
  destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & Parents).
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Limit & Thread).
  destruct (here _ _ _ _ _ _ _ _ State) as (pl' & rc' & P & C & Body).
  fold sy f in P,C. rewrite Plan in P. injection P as <-. rewrite Ctx in C. injection C as <-.
  pose proof (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) as Area.
  fold outer in Below,T,Lim,Top. pose proof (linked_origins _ _ H) as Origins.
  assert (Framed : rc_framed rc = true) by (unfold SelectPollFrame.check in Check; rewrite !andb_true_iff in Check; tauto).
  pose proof (body_frame _ _ _ _ _ Body) as Frame.
  assert (Low : stack u <= top u).
  { rewrite (proj1 (previous _ _ _ Frame Framed TLS)), (proj1 (proj2 Frame)).
    pose proof (proj1 (exit_link _ _ _ Area Framed)). unfold frame_link,at_slot. lia. }
  assert (Passed : passed u = reg64_at u RSI).
  { pose proof (RootScan.origins _ _ _ Ready) as Tables.
    destruct (proj1 Tables f Fn "c" ltac:(now left)) as (o & info & InTable & _).
    pose proof (proj1 (Origins _ _ _ _ InTable)) as Addr.
    rewrite Symbol in Addr. injection Addr as <-. unfold passed.
    assert (Listed : listed w (reg64_at u RSI) info) by (exists (Some (name_text (fn_name f),"c")); exact InTable).
    pose proof (proj1 (proj1 (proj2 Tables) _ _ Listed)) as Nonzero.
    apply Z.eqb_neq in Nonzero. now rewrite Nonzero. }
  rewrite <- Passed in Symbol.
  pose proof (proj1 (RootScan.active_shape w md os rt a inner c s l u K ro arrays Valid Setup Origins Map Fn State Heap (proj1 Scanned))) as Shape.
  assert (Head : top_link outer u = top u) by (unfold top_link; rewrite <- T,<- Thread,<- TLS; reflexivity).
  split.
  2: { exact (collect_map_by w md os rt a c inner s l u u K ro arrays pl rc "c" (passed u) Valid Preserve Origins T Shape Fn Plan Ctx Framed State Heap Scanned (eq_sym Head) eq_refl eq_refl ltac:(right;now left) Symbol). }
  assert (Entry : entry_roots w c l (plain (fun x => K x /\ traced w K u (passed u) m x)) u).
  { split; [exact (eq_trans TLS (eq_trans Thread T))|]. split; [exact Free|]. split; [exact Low|]. split.
    - unfold reg64_at. rewrite (proj1 Frame). split; [lia|].
      rewrite Z.sub_add. fold outer. lia.
    - split; [eapply bounds; [exact (links _ _ _ _ _ _ _ _ State)|exact High|exact Frame|exact Framed|exact TLS|exact Low|lia]|].
      split.
      { pose proof (active_prefix inner _ _ _ _ _ _ Chain Frame Framed (eq_trans TLS Thread) ltac:(lia) NZ ltac:(lia)) as Pre.
        assert (Saved : top (call_machine inner) = top outer).
        { change (top_link (call_machine inner) (call_machine inner) = top_link outer outer). unfold top_link. now rewrite T. }
        unfold helper_prefix in Pre |- *. cbv zeta in Pre |- *. fold outer.
        unfold top_link in Pre |- *. rewrite T,Saved in Pre. destruct Pre as (_ & Ne & Bound & Prefix).
        split; [lia|]. split; [exact Ne|]. split; [lia|exact Prefix]. }
      split; [|exact Roots].
      pose proof (metadata_at _ _ _ _ _ _ _ _ Heap) as Meta.
      destruct (current_origin _ _ _ _ _ _ _ _ State _ _ Plan Ctx Framed) as (old & Which & Addr).
      rewrite <- (proj1 (previous _ _ _ Frame Framed TLS)) in Addr.
      pose proof (RootScan.loaded_origin _ _ _ _ _ _ _ _ _ Ready Origins Meta Fn Plan Which Addr) as Old.
      pose proof (RootScan.loaded_origin _ _ _ _ _ _ _ "c"%string _ Ready Origins Meta Fn Plan (or_intror (or_introl eq_refl)) Symbol) as New.
      split; [exact (SelectAuxGetter.agree_loaded _ _ _ _ _ New Old)|].
      destruct Scanned as (_ & Words & Arrays). fold outer in Shape. rewrite Head in Shape,Words,Arrays.
      pose proof (proj1 (SelectAuxOrigin.switch_aux _ _ _ _ _ _ _ _ _ Old New Arrays)) as Rows.
      pose proof (proj2 (proj1 (SelectMapOrigin.switch_origin _ _ _ _ _ _ _ _ _ _ Old New (conj Shape Words)))) as Seen.
      intros p o Path. split.
      + apply SelectMapStack.split_chain in Path; [|exact NZ]. destruct Path as [[-> _]|Prior]; [lia|].
        unfold SelectMapStack.prior_origin in Prior. rewrite (proj2 (previous _ _ _ Frame Framed TLS)) in Prior.
        pose proof (proj1 (links _ _ _ _ _ _ _ _ State _ _ Prior)). lia.
      + destruct (Seen _ _ Path) as (_ & _ & _ & _ & _ & _ & Listed & _).
        split; [exact Listed|]. intros i I. destruct (proj2 (Rows _ _ Path) i I) as (Good & Apart & _).
        split; [exact Listed|]. split; [exact I|]. split; [eapply SelectAuxKeep.lower_floor; [|exact Good]; fold outer; lia|exact Apart]. }
  exact Entry.
Qed.
