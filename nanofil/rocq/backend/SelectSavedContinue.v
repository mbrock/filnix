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
  ResultArea SelectBuffer Amd64StaticUsesLines SelectReturn SelectMap.
From Backend Require SelectRuntime SelectBufferRet SelectSavedSuspend SelectSavedReturn
  SelectSavedStatus SelectSavedCopies SelectSavedLayout SelectSavedSend SelectSavedResume
  SelectSavedWindow SelectRetained SelectLocalState SelectReleaseLocals LocatedReplay
  SelectSavedFrame SelectSavedStep SelectSavedRoots SelectSuspended SelectEndLocals SelectReserved SelectRest.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module C := SelectSavedCopies.

(** The child supplies its collector state before the return stores.
    We recover the suspended caller and update its roots with the
    exact lower words that the copies put in its slots. *)
Theorem ordinary {rt os} (a : addresses rt (output_lines os)) (mode : routing a)
    (result : FileCall.exit_contract) (outside : OpenIR.effect) w md ge allow
    outer parent c l before n u t T K ro m target xs rs args idx payload reads tag ch child fuel m' r
    x block eb b pre group post off locals arrays :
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
  (fuel < 0)%Z -> balance w allow outer lf (lc_callers l) m' ->
  SelectSuspended.call_suffix lf -> SelectLocalState.live w md outer l before ->
  (local_objects f <> [] -> SelectLocalState.remaining (lf_at lf) <> [] -> SelectRuntime.nested md) ->
  SelectRuntime.origin_links w rt -> backed outer u ->
  (exists p, lower_function sy (lf_fn child) = Some p /\ allocated_context sy (lf_fn child) p = Some r) ->
  frame r (entry c) u -> exit_area r (entry c) u -> SelectRetained.retained_on w md outer ret u K ro arrays ->
  SelectRetained.suspended_demands w md outer ret u K ro -> mapped_slots w (call_machine outer) K m u ->
  SelectRuntime.lock_state w (bytes u) (tls (call_machine outer)) = SelectRuntime.released ->
  SelectEndLocals.returned_rows w (lc_callers ret) m m' -> SelectRuntime.represents_memory w u m' ->
  run_by mode (OutsideStep:=outside) FileCall.owned result ge (layout_of md) (cuts os md)
    (region_post m' (rep os md (inv_by w md os a ge allow mode))) outer false ret (S site) t.
Proof.
  intros f g res sy rc ws s op rest lf site hs st ret cfg next Built X G Act B E Aligned Prefix Pick Head Call Lower
    Program Ready External Origin Cont Links Limit Delivered Back Reply Restored Provenance Return Free Path Replay Gone Neg Bank
    Suffix Parent Nest Origins BackU Context Child Area Held Older Slots Lock Rows Memory.
  pose proof Cont as (_ & _ & _ & Fn & _ & Plan & Alloc & Fr & _). change (f = lf_fn (lc_frame l)) in Fn.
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
    Emitted Lower Ready Cont Links Limit Delivered Back Reply Restored Provenance Gone Return Free) as (Step & ks & Eq & Distinct & Dest & Run).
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
  intros dst after v pc Reach (-> & -> & Frame & Paid & Map & Results & h & k & j & EqV) Dst.
  cbn [SelectFragment.destination] in Dst. subst pc. split; [exact Cut|]. split; [reflexivity|].
  split; [now apply Site|]. rewrite <- Fn in Member,Block,Plan,Alloc.
  set (z := released (buffer_bytes n) j (released (packet n ws) h t)).
  destruct (SelectSavedRoots.pop a w md outer parent c l before lf (mkPending res None) (lowered x) rc n ws site u
    Ready Cont Member Suffix t T K ro arrays m m' fuel child r (Rets xs) h j (proj1 Program) Origins BackU Context
    Child Area Held Older Slots Lock Gone Rows Memory Restored Delivered) as (Waiting & Kept & Saved & Parents & Scanned & Released).
  pose proof (SelectSavedFrame.project a w md outer parent c l before lf (lowered x) rc n ws site u t
    Ready Cont Back Restored Links Limit T K ro m r (Rets xs) Delivered h j m' fuel) as Before.
  pose proof (proj1 (proj1 (proj2 Saved))) as Empty.
  assert (Objects : saved_locals md outer lf (lc_callers l)).
  { split.
    - split; [exact Empty|]. intros Has Later.
      destruct Program as (Valid & Plain & Reads & Env).
      pose proof (SelectReserved.older_names _ _ _ _ _ Valid Plain Reads Env Ready Path) as Names.
      exact (proj2 (SelectRest.save_credit w md outer s lf (lc_callers l) (lowered x) rc Empty
        (Nest Has Later) (Forall_inv Names) (Forall_inv_tail Names) (paid _ _ _ _ _ _ _ _ Before) Plan Alloc) Has Later).
    - cbn [lf lf_fn]. fold f. rewrite Fn. intros Has.
      destruct (Parent Has) as (Nested & Kind & _). now split. }
  destruct (SelectSavedRoots.writers md f rs args b m T K ro c n t xs (proj1 Program) Member G Block Source
    (proj1 (proj2 (proj2 (proj2 Reply))))) as [Writes Named].
  assert (Both : SelectRetained.resident w md outer next v /\ SelectLocalState.live w md outer next v).
  { refine (SelectSavedRoots.resume a w md ge outer s z t v lf child (lc_callers l) m' m fuel K ro arrays rs xs
      (lowered x) rc Program Ready Origins Member Plan Alloc Fr Path Step ltac:(intros; discriminate) Before Frame
      _ _ Results (SelectSavedStep.separate _ _ Distinct) _ Writes Named Objects
      (balance_base w allow outer lf (lc_callers l) m' Bank) Waiting Kept Saved Parents Scanned Released).
    - intros p P. rewrite EqV,released_bytes. eapply SelectSavedFrame.local; [exact Dest| | |exact P].
      + exact (body_frame _ _ _ _ _ (proj2 (proj2 (proj2 (Restored h j))))).
      + intros q _. unfold z. rewrite released_bytes. reflexivity.
    - unfold z. now rewrite !released_map.
    - intros d Align Away. rewrite EqV. unfold z,contents. rewrite !released_bytes.
      etransitivity; [exact (SelectSavedResume.untouched _ _ _ _ _ _ Dest Align Away (base c+8)%Z
        (SelectSavedStatus.checked k (released (packet n ws) h t)))|].
      unfold contents,SelectSavedStatus.checked. cbn [set_flags bytes]. now rewrite released_bytes. }
  destruct Both as [Resident Live].
  constructor; try assumption.
  - destruct Path as (tick & init & first & Negative & Begin & History).
    exists tick,init,first. split; [exact Negative|]. split; [exact Begin|eapply append_core; eassumption].
  - exact (replay_pop w md ge outer ret next K (lf_locals child) Program Ready Replay Step Free Gone).
  - apply running; [|now exists s|exact Start]. split; [reflexivity|]. split; [exact Empty|].
    split; [exact Neg|intros; discriminate].
Qed.
