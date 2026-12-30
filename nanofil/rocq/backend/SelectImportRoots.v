(** While an import runs, the caller's live pointers appear in the
    callee's list of saved [[root]] words. On return we recover the
    caller's own slots from the first link and leave the older links
    for the suspended calls. *)

From Stdlib Require Import List ZArith Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps Dominance Single ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64File Amd64AllocatedHome Amd64StaticUsesLines Located LocatedAllocation
  LocatedLive LocatedNeed Gimso SelectRep SelectFile SelectFragment SelectStack SelectCall SelectDriver SelectInv
  SelectRetained SelectFramed SelectProjection OpenIR OpenLocated OpenReplay SelectImportLive SelectImportResult.
From Backend Require SelectRuntime SelectForwardWindow.
Import ListNotations.
Local Open Scope Z_scope.

Definition waiting_calls l site := (resume_frame_at site (lc_frame l) (lf_store (lc_frame l)),
  mkPending (site_result site) None) :: lc_callers l.

Lemma empty_waiting w md os rt (a : addresses rt (Amd64AuditCompiler.output_lines os)) c s l u site :
  active_frame w md os a c s l u -> lf_locals (lc_frame l) = [] -> forall b, ~ saved_row (waiting_calls l site) b.
Proof.
  intros State Empty b ([|k] & lf & pd & x & n & At & Decl & Get).
  - injection At as <- <-. cbn [resume_frame_at lf_locals] in Get. rewrite Empty in Get. discriminate.
  - apply (empty_callers _ _ _ _ _ _ _ _ _ (continuation _ _ _ _ _ _ _ _ State) b). exists k,lf,pd,x,n. auto.
Qed.

Definition call_at l site := lf_at (lc_frame l) = Exec (site_label site)
  (Call (site_result site) (Global (site_name site)) (site_args site) :: site_rest site) (site_jump site).

Definition invocation_at l site := exists i,
  lf_at (lc_frame l) = Exec (site_label site) (i :: site_rest site) (site_jump site) /\
  (i = Call (site_result site) (Global (site_name site)) (site_args site) \/
   exists q, i = RawCall (site_result site) (Tmp q) (site_args site)).

Lemma direct_at l site : call_at l site -> invocation_at l site.
Proof. intro At. eexists. split; [exact At|now left]. Qed.

Lemma import_cut E w md ge c l site st m :
  program_ok md ge -> SelectRuntime.ready w md c -> open_reached E md ge c l ->
  invocation_at l site ->
  let fr := lc_frame (resume_at l site m st) in SelectForwardWindow.vacant (lf_fn fr) (lf_at fr).
Proof.
  intros (V & Plain & Reads & Env) Ready Reach (i & At & Kind) fr.
  destruct (open_reached_live _ _ _ _ _ _ V Plain Reads Env Ready Reach) as (state & Inv & _).
  subst fr. destruct Inv as [g old src ls why pt cs ds mem fuel D M Stack R Cov A].
  cbn [config_of frame_of lc_frame c_frame lf_at fr_at] in At. subst pt.
  eapply SelectForwardWindow.helper_cut; [exact R|destruct Kind as [->|[q ->]]; discriminate].
Qed.

(** The caller can find its saved pointers before it releases the
    argument slots. Adding the packet size to RSP changes neither the
    frame pointer nor the saved links. *)
Theorem recover_roots w md c l site st m t entry parent pl rc ls K ro arrays skip pop :
  let base := call_machine c in let f := lf_fn (lc_frame l) in let next := resume_at l site m st in
  let links := frame_link rc parent :: ls in
  (forall n, needed f (lf_at (lc_frame next)) n -> In (n,P) (function_temps f) ->
    ~ In n (result_names (site_result site)) ->
    read_temp (lo_place (layout_of md) f) st n P = read_temp (lo_place (layout_of md) f) (lf_store (lc_frame l)) n P) ->
  local_roots w md c next t K ro ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> frame rc parent (SelectRelease.released pop (fun _ => false) t) -> chain md base (lc_callers l) parent t ls ->
  length (lc_callers l) = length ls -> SelectRuntime.typed (projection md (waiting_calls l site) links base entry) w K m ro t ->
  retained_on w md c next t K ro arrays -> SelectMap.mapped_slots w base K m t ->
  SelectRuntime.lock_state w (bytes t) (tls base) = SelectRuntime.released ->
  (forall n, In (n,P) (function_temps f) -> ~ In n skip -> ~ In n (result_names (site_result site))) ->
  (demands w md K m ro t (lc_frame next) (get_reg S64 RBP t) skip -> current_demands skip w md c next t K ro) ->
  resident_with skip w md c next t.
Proof.
  intros base f next links ReadBack Locals Plan Ctx Framed Frame Chain Size Saved Heap Slots Lock Unique Finish.
  pose proof (recover_words w md (waiting_calls l site) links K m ro t (f_equal S Size) Saved) as All.
  unfold waiting_calls,links in All. inversion All as [|? ? ? ? First Rest]; subst.
  exists K,ro,arrays. split; [exact Heap|]. split; [exact Locals|]. split; [|split; [|exact (conj Slots Lock)]].
  - apply Finish. intros n p Class Need Old Read off Low.
    pose proof (Unique n Class Old) as Other.
    pose proof (ReadBack n Need Class Other) as Eq.
    pose proof (eq_trans (eq_sym Eq) Read) as Prior. pose proof (proj1 Frame) as BP.
    rewrite SelectRelease.released_reg in BP by discriminate. rewrite BP.
    replace (stack parent - 8) with (frame_link rc parent + cx_base (rc_cx rc)) by (unfold frame_link,at_slot; lia).
    exact (First _ _ Plan Ctx n p Class Need Other Prior off Low).
  - exists ls. split; [exact Rest|]. intros _ q r A B. change (Abi.lower_function (Abi.module_symbols md) f = Some q) in A.
    rewrite Plan in A. injection A as <-. change (allocated_context (Abi.module_symbols md) f pl = Some r) in B.
    rewrite Ctx in B. injection B as <-. rewrite Framed.
    pose proof (proj2 (proj2 (chain_bounds _ _ _ _ _ _ Chain))) as TLS.
    assert (Top : top_link base t = frame_link rc parent).
    { pose proof (frame_top _ _ _ Frame) as Top. rewrite Framed in Top. unfold top_link in *. now rewrite TLS,SelectRelease.released_bytes in Top. }
    pose proof (frame_parent _ _ _ Frame Framed) as Parent. rewrite SelectRelease.released_bytes in Parent.
    fold base. rewrite Top. unfold SelectRuntime.word_at. rewrite Parent. now apply (chain_links _ _ _ _ _ _ Chain).
Qed.
