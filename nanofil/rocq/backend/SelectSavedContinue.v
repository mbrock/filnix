(** The return address points into the caller's call item. We run
    the remaining lines before we ask for the ordinary invariant.
    At that boundary both the IR and the machine have installed all
    results, so no register needs a pending result rule. *)
From Stdlib Require Import String List ZArith Relations Lia.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Abi Layout EmitObject Regs Fuse Amd64Machine
  Amd64Flow Amd64ProcedureLoop Amd64File Amd64AuditCompiler Amd64Compiled Amd64Survives
  Located LocatedAllocation Gimso SelectRep SelectFile SelectFragment SelectTerms SelectStack
  SelectCall SelectRelease SelectInv SelectRouting SelectLayout SelectDriver SelectWindows
  ResultArea SelectBuffer.
From Backend Require SelectRuntime SelectBufferRet SelectSavedSuspend SelectSavedReturn
  SelectSavedStatus SelectSavedCopies SelectSavedLayout SelectSavedSend SelectSavedResume
  SelectSavedWindow SelectRetained SelectLocalState SelectReleaseLocals LocatedReplay.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module C := SelectSavedCopies.

(** The collector proof receives the exact copied machine, including
    the lower words the child returned. It need not recover the call
    site, identify the successor or simulate the return itself. *)
Theorem ordinary {rt os} (a : addresses rt (output_lines os)) (mode : routing a)
    (result : FileCall.exit_contract) (outside : OpenIR.effect) w md ge allow
    outer parent c l before n u t T K ro m target xs rs args idx payload reads tag ch child fuel m' r
    x block eb b pre group post off locals :
  let f := fn x in let g := call_function c in let res := CTuple rs in let sy := module_symbols md in
  let rc := context x in let ws := fast_args args in let s := call_machine parent in
  let op := EPlain idx (PAbi (SelectSavedSuspend.actions g tag n args ch)) in
  let rest := flat_map source post ++ residual b (pre ++ group :: post) in
  let lf := mkLFrame f (lf_store (lc_frame l)) locals None (Exec (b_label b) rest (b_jump b)) in
  let site := start os x + length (SelectSavedSend.setup rc n ws) in
  let hs := SelectSavedLayout.homes_for (function_placement sy f) res in
  let st := C.install (refresh (lf_store lf) t) hs (C.cells (Rets xs)) in
  let ret := mkLConfig child ((lf,mkPending res None)::lc_callers l) m fuel in
  let cfg := config_of (layout_of md) ret in let next := mkLConfig (with_store lf st) (lc_callers l) m' fuel in
  force_pieces (module_code_allocated md) = Some os -> In x (items md) -> In (IFunc g) md ->
  action x = Instruction block eb off op -> nth_error (fn_blocks f) block = Some b ->
  nth_error (allocated_blocks (lowered x)) block = Some eb -> aligned (lowered x) b eb (pre ++ group :: post) ->
  flat_map chosen pre = firstn off (eb_insts eb) -> chosen group = [op] -> real_head rest ->
  In (Call res (Global (fn_name g)) args) (source group) ->
  lower_inst sy payload reads (FPlain (Call res (Global (fn_name g)) args)) =
    Some (PAbi (SelectSavedSuspend.actions g tag n args ch)) ->
  program_ok md ge -> SelectRuntime.ready w md outer -> returns_outside a outer /\ services mode w md outer ->
  (exists pc, label_pc (output_lines os) (call_label outer) = Some pc) ->
  SelectSavedReturn.continuation w md os rt a outer parent c l before lf (lowered x) rc n ws site u ->
  callers_linked w (call_machine outer) (entry c) u -> SelectRuntime.word_at u (tls (entry c)) = limit (entry c) ->
  SelectBufferRet.delivered T K ro m c n u r (fun p => (stack before - buffer_bytes n <= p < stack before)%Z) t (Rets xs) ->
  backed outer t -> reply T K ro m c n target t (Rets xs) ->
  SelectSavedReturn.restored md outer parent c l lf rc n ws t ->
  SelectBufferStep.provenance w K m ro t c (fun p => (stack before - buffer_bytes n <= p < stack before)%Z) (Rets xs) ->
  Semantics.step ge cfg = return_step cfg (Rets xs) -> invalidate_locals (lf_locals child) m = Some m' ->
  reached md ge outer ret -> LocatedReplay.replay md ge outer ret -> SelectReleaseLocals.released_locals K m m' ->
  (fuel < 0)%Z -> (local_objects f = [] -> locals = []) -> balance w allow outer lf (lc_callers l) m' ->
  (forall h k j, let y := SelectSavedStatus.checked k (released (packet n ws) h t) in
    let v := released (buffer_bytes n) j (C.replay s t (base c+8)%Z hs y) in
    lstep ge (layout_of md) ret next -> active_frame w md os a outer s next v -> mapped v = mapped t ->
    SelectSavedResume.result_roots w K m' ro s v hs xs ->
    SelectRetained.resident w md outer next v /\ SelectLocalState.live w md outer next v) ->
  run_by mode (OutsideStep:=outside) FileCall.owned result ge (layout_of md) (cuts os md)
    (region_post m' (rep os md (inv_by w md os a ge allow mode))) outer false ret (S site) t.
Proof.
  intros f g res sy rc ws s op rest lf site hs st ret cfg next Built X G Act B E Aligned Prefix Pick Head Call Lower
    Program Ready External Origin Cont Links Limit Delivered Back Reply Restored Provenance Return Free Path Replay Gone Neg Empty Bank Roots.
  pose proof Cont as (_ & _ & _ & Fn & _). change (f = lf_fn (lc_frame l)) in Fn.
  pose proof (nth_error_In _ _ (proj1 (item_facts _ _ X))) as Member. fold f in Member.
  pose proof (nth_error_In _ _ B) as Block.
  pose proof Aligned as (_ & _ & Body & Ops & _).
  assert (Source : In (Syntax.Call res (Global (fn_name g)) args) (b_insts b)).
  { rewrite Body. apply in_or_app. left. apply in_flat_map. exists group. split; [apply in_or_app; right; now left|exact Call]. }
  assert (Emitted : In op (eb_insts eb)).
  { rewrite Ops. apply in_flat_map. exists group. split; [apply in_or_app; right; now left|rewrite Pick; now left]. }
  rewrite Fn in Member,Block.
  destruct (SelectSavedResume.ordinary a result w md outer parent c l before lf (lowered x) rc n site u ge t T K ro m target xs
    b rs args eb idx payload reads tag ch child fuel m' r (proj1 Program) Member G Block Source (nth_error_In _ _ E)
    Emitted Lower Ready Cont Links Limit Delivered Back Reply Restored Provenance Gone Return Free) as (Step & ks & Eq & Run).
  subst ch. fold ret next in Step. fold ret next in Run.
  destruct (SelectSavedWindow.window a mode md x block eb b pre group post off idx g tag n args ks
    Built X Act B E Aligned Prefix Pick Head) as (Local & Here & Interior & [Cut Start] & Site).
  set (lines := SelectSavedStatus.suffix rc n ws ks).
  assert (Nonempty : lines <> []).
  { unfold lines,SelectSavedStatus.suffix,stack_release. destruct (_ >? _)%Z; discriminate. }
  fold rc ws in Run,Local,Here,Interior,Cut,Start,Site.
  fold lines in Run,Local,Here,Interior,Cut,Start,Site.
  destruct lines as [|line tail]; [contradiction|].
  refine (segment_local mode outer ge (layout_of md) (cuts os md) (region_post m' (rep os md (inv_by w md os a ge allow mode)))
    _ _ ret _ (line::tail) _ _ _ Local (rt_refl _ _ _) Here eq_refl Interior Run).
  intros dst after v pc Reach (-> & -> & Frame & Paid & Map & Results & h & k & j & ->) Dst.
  cbn [SelectFragment.destination] in Dst. subst pc. split; [exact Cut|]. split; [reflexivity|].
  split; [now apply Site|]. destruct (Roots h k j Step Frame Map Results) as [Resident Live].
  constructor; try assumption.
  - destruct Path as (tick & init & first & Negative & Begin & History).
    exists tick,init,first. split; [exact Negative|]. split; [exact Begin|eapply append_core; eassumption].
  - exact (replay_pop w md ge outer ret next K (lf_locals child) Program Ready Replay Step Free Gone).
  - apply running; [|now exists s|exact Start]. split; [reflexivity|]. split; [exact Empty|].
    split; [exact Neg|intros; discriminate].
Qed.
