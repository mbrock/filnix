(** While an import runs, the caller's live pointers appear in the
    callee's list of saved [[root]] words. On return we recover the
    caller's own slots from the first link and leave the older links
    for the suspended calls. *)
From Backend Require BufferedBase BufferedFrame FixedSender SelectRuntime.
From Stdlib Require Import List ZArith Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps Dominance Single ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64File Amd64AllocatedHome Amd64StaticUsesLines Located LocatedAllocation
  LocatedLive LocatedNeed Gimso SelectRep SelectFile SelectFragment SelectStack SelectCall SelectDriver SelectInv
  SelectRetained SelectFramed SelectProjection OpenIR OpenLocated OpenReplay SelectImportLive SelectImportResult.
Import ListNotations.
Local Open Scope Z_scope.
From Backend Require Import SelectImportRoots LocatedCuts LocatedCoverage LocatedSlots LocatedSharedCaps SelectLiveness.
Theorem recover_roots w md c root l site st m t entry parent pl rc ls K ro arrays skip pop :
  let base := call_machine c in let f := lf_fn (lc_frame l) in let next := resume_at l site m st in
  let links := frame_link rc parent :: ls in
  BufferedBase.root c root -> (forall n, needed f (lf_at (lc_frame next)) n -> In (n,P) (function_temps f) ->
    ~ In n (result_names (site_result site)) ->
    read_temp (lo_place (layout_of md) f) st n P = read_temp (lo_place (layout_of md) f) (lf_store (lc_frame l)) n P) ->
  local_roots w md c next t K ro ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> frame rc parent (SelectRelease.released pop (fun _ => false) t) -> chain md (call_machine root) (lc_callers l) parent t ls ->
  waiting_all w md K m ro t (lc_callers l) ls -> SelectRuntime.typed (projection md (waiting_calls l site) links base entry) w K m ro t ->
  retained_on w md c next t K ro arrays -> SelectMap.mapped_slots w base K m t ->
  SelectRuntime.lock_state w (bytes t) (tls base) = SelectRuntime.released ->
  (forall n, In (n,P) (function_temps f) -> ~ In n skip -> ~ In n (result_names (site_result site))) ->
  (demands w md K m ro t (lc_frame next) (get_reg S64 RBP t) skip -> current_demands skip w md c next t K ro) ->
  resident_with skip w md c next t.
Proof.
  intros base f next links (_ & _ & TLS0 & _ & Top0 & _) ReadBack Locals Plan Ctx Framed Frame Chain Older Saved Heap Slots Lock Unique Finish.
  assert (First : waiting w md K m ro t (hd (lc_frame l,mkPending (site_result site) None) (waiting_calls l site)) (frame_link rc parent)).
  { intros q r A C n p Class Need Skip Read d Low. apply Saved.
    exists O,(resume_frame_at site (lc_frame l) (lf_store (lc_frame l))),(mkPending (site_result site) None),(frame_link rc parent),q,r,n,p,d. repeat split; assumption. }
  exists K,ro,arrays. split; [exact Heap|]. split; [exact Locals|]. split; [|split; [|exact (conj Slots Lock)]].
  - apply Finish. intros n p Class Need Old Read off Low.
    pose proof (Unique n Class Old) as Other.
    pose proof (ReadBack n Need Class Other) as Eq.
    pose proof (eq_trans (eq_sym Eq) Read) as Prior. pose proof (proj1 Frame) as BP.
    rewrite SelectRelease.released_reg in BP by discriminate. rewrite BP.
    replace (stack parent - 8) with (frame_link rc parent + cx_base (rc_cx rc)) by (unfold frame_link,at_slot; lia).
    exact (First _ _ Plan Ctx n p Class Need Other Prior off Low).
  - exists ls. split; [exact Older|]. intros _ q r A B. change (Abi.lower_function (Abi.module_symbols md) f = Some q) in A.
    rewrite Plan in A. injection A as <-. change (allocated_context (Abi.module_symbols md) f pl = Some r) in B.
    rewrite Ctx in B. injection B as <-. rewrite Framed.
    pose proof (proj2 (proj2 (chain_bounds _ _ _ _ _ _ Chain))) as TLS.
    assert (Top : top_link base t = frame_link rc parent).
    { pose proof (frame_top _ _ _ Frame) as Top. rewrite Framed in Top. unfold top_link in *. fold base in TLS0. now rewrite TLS,TLS0,SelectRelease.released_bytes in Top. }
    pose proof (frame_parent _ _ _ Frame Framed) as Parent. rewrite SelectRelease.released_bytes in Parent.
    fold base. rewrite Top. unfold SelectRuntime.word_at. rewrite Parent. pose proof (chain_links _ _ _ _ _ _ Chain) as Prefix. replace (top_link (call_machine root) (call_machine root)) with (SelectRuntime.top base) in Prefix by (unfold top_link,base in *; rewrite TLS0; now symmetry). exact Prefix.
Qed.
From Backend Require Import Amd64AuditCompiler.
Section Resume.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (c root : function_call).
Definition resumed t parent next (dst : option target) last v := dst = None /\ last = next /\ (forall x, BufferedFrame.window c root x -> bytes v x = bytes t x) /\ FixedSender.backed c v /\
  active_frame w md os a root parent next v /\ resident w md c next v /\ SelectLocalState.live w md c next v.
End Resume.
