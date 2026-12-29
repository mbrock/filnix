(** A [[poll]] tests the thread flags before it jumps back to a
    block. Both paths meet at a local label. From there the machine
    either jumps to the block or crosses its label by falling through. *)

From Stdlib Require Import String List PeanoNat Lia.
From Nanofil Require Import Term Syntax Semantics.
From Backend Require Import Asm Plan Layout Emit Regs Located LocatedAllocation Gimso SelectRep
  Amd64Machine Amd64Flow Amd64ProcedureLoop Amd64AuditCompiler Amd64Labels SelectWindows SelectLayout
  SelectEdges Amd64StaticUsesLines Amd64Survives Amd64Compiled Amd64File Amd64Procedure
  Amd64AuditDecode Amd64LoopGuard SelectFile SelectBranch SelectDriver SelectRoutes Fuse.
From Backend Require SelectExternal SelectFused.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope list_scope.

Section Window.
Context {OutsideStep : OpenIR.effect}.
Context (os : list (list (list line))) (md : Syntax.module).
Context {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (mode : routing a).
Hypothesis Unique : unique_labels (output_lines os) = true.
Hypothesis Built : force_pieces (module_code_allocated md) = Some os.

(** The processor finishes the [[phi]] moves before it checks the
    thread flags. We use the end of the moves as the starting line
    for both paths through the [[poll]]. *)
Lemma poll_lines rc p tag l : redge_moves rc p (Poll l) tag =
  redge_moves rc p (To l) tag ++ rpollcheck (rc_cx rc) p tag.
Proof. unfold redge_moves. cbn [edge_label]. now rewrite app_nil_r. Qed.

Context {result : FileCall.exit_contract}.
Definition interval_by rc p tag l j c inv pc :=
  let cx := rc_cx rc in let moves := redge_moves rc p (To l) tag in let lines := rpollcheck cx p tag in
  let test := pc + List.length moves in let last := test + List.length lines in
  let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge (layout_of md) (cuts os md) inv c in
  placed_at (output_lines os) pc moves /\ placed_at (output_lines os) test lines /\
  (forall k, pc < k < last -> cuts os md k = false) /\
  label_pc (output_lines os) (local_label cx p tag "poll"%string) = Some last /\
  forall curr next v, lreachable ge (layout_of md) curr next -> run (cuts os md j) next j v ->
    run (cuts os md last) curr last v.

(** The conditional jump selects one arm before the [[poll]] starts.
    A jump at the end of that arm skips the other arm. If the target
    follows immediately, the machine crosses its label instead. *)
Lemma arm_window_by rc p tag l j d c inv base stop pc skip :
  let cx := rc_cx rc in let lines := rpollcheck cx p tag in
  let name := block_label cx l in let moves := redge_moves rc p (Poll l) tag in
  let last := pc + List.length moves in
  slot cx KThread = Some d -> label_pc (output_lines os) name = Some j ->
  (forall k, base < k < stop -> cuts os md k = false) -> base <= pc ->
  (skip = true -> cuts os md stop = false /\ nth_error (output_lines os) stop = Some (label name) /\ j = S stop) ->
  placed_at (output_lines os) pc (moves ++ if skip then [] else [ins0 "jmp"%string [sym name]]) ->
  (if skip then last = stop else last < stop) ->
  interval_by rc p tag l j c inv pc.
Proof.
  intros cx lines name moves last Slot Label Inside Begin Fall Here Range.
  destruct (placed_split _ _ _ _ Here) as [Both Tail].
  unfold moves in Both. rewrite poll_lines in Both. destruct (placed_split _ _ _ _ Both) as [First Placed].
  assert (End : last = pc + List.length (redge_moves rc p (To l) tag) + List.length lines).
  { unfold last,moves. now rewrite poll_lines,length_app,Nat.add_assoc. }
  unfold interval_by. fold cx lines. rewrite <- End. split; [exact First|].
  assert (Length : List.length lines = 8).
  { unfold lines,rpollcheck,slot_load,with_slot. rewrite Slot. reflexivity. }
  split; [exact Placed|]. split; [intros; apply Inside; destruct skip; lia|]. split.
  - rewrite End,Length,Nat.add_succ_r. apply local_target; [exact Unique|].
    apply Placed. unfold lines,rpollcheck,slot_load,with_slot. fold cx. rewrite Slot. reflexivity.
  - intros curr next v Path Done. destruct skip.
    + destruct (Fall eq_refl) as (Open & At & ->). rewrite Range,Open. eapply routed_label; eassumption.
    + rewrite (Inside last ltac:(lia)).
      destruct (placed_cons _ _ _ _ Tail) as [At _]. eapply routed_line; [exact At|apply ordinary_here; discriminate| |].
      * exists (Basic (Amd64AuditDecode.Jump None name)). split; [reflexivity|].
        intros addr size need Touch. rewrite file_attempted_basic in Touch. discriminate.
      * intro h. assert (Step : file_step a h last (ins0 "jmp"%string [sym name]) v = Some (Go j,v)).
        { change (option_map (fun k => (Go k,v)) (label_pc (output_lines os) name) = Some (Go j,v)). now rewrite Label. }
        unfold ins0 in Step. rewrite Step. now exists next.
Qed.

(** An unconditional jump has only one arm. Its moves start on the
    first line, and the compiler can omit the final jump if the
    destination follows the poll. *)
Lemma poll_window_by x n eb b gs l j d c inv :
  let rc := context x in let cx := rc_cx rc in let p := eb_label eb in
  In x (items md) -> listing os (index x) (fn x) (lowered x) rc ->
  SelectDriver.action x = Terminator n eb -> eb_jump eb = EJumpPlain (PJump (JGoto (Poll l))) ->
  nth_error (allocated_blocks (lowered x)) n = Some eb -> aligned (lowered x) b eb gs ->
  placed_at (output_lines os) (start os x) (emitted x) -> SelectFused.runtime_only x = true ->
  slot cx KThread = Some d -> label_pc (output_lines os) (block_label cx l) = Some j ->
  interval_by rc p "j"%string l j c inv (start os x).
Proof.
  intros rc cx p X Listed Act Jump E Aligned Here Calls Slot Label.
  set (fall := to_next (Poll l) (following (lowered x) n)).
  set (moves := redge_moves rc p (Poll l) "j"%string).
  assert (Code : emitted x = moves ++ (if fall then [] else [ins0 "jmp"%string [sym (block_label cx l)]])).
  { unfold emitted. rewrite Act,Jump. unfold rejump_lines,rpjump_lines,rselected_edge,redge.
    fold fall. destruct fall; [now rewrite app_nil_r|reflexivity]. }
  pose proof (SelectFused.external_returns os md x _ (fun name => SelectExternal.runtime_external md os name Built) Calls) as No.
  rewrite Code in Here. apply (arm_window_by rc p "j"%string l j d c inv (start os x) (finish os x) _ fall Slot Label);
    [|apply Nat.le_refl| |exact Here|].
  - intros k Range. apply (window_interior os md x (start os x) k Built X (Nat.le_refl _)).
    unfold window. rewrite No,Nat.sub_diag. exact Range.
  - intro F. assert (Nonempty : emitted x <> []).
    { rewrite Code. intro Nil. apply app_eq_nil in Nil as [Nil _]. unfold moves in Nil. rewrite poll_lines in Nil.
      apply app_eq_nil in Nil as [_ Bad]. unfold rpollcheck,slot_load,with_slot in Bad. fold cx in Bad. rewrite Slot in Bad. discriminate. }
    split; [exact (SelectBranch.next_label os md x n eb (Poll l) Built X Act E F Nonempty No)|].
    pose proof (SelectEdges.fallthrough _ _ _ _ _ Listed n b eb gs (Poll l) Unique E Aligned F) as Edge.
    pose proof Aligned as (Name & _ & _ & Body & _).
    unfold jump_pc,group_lines,SelectLayout.jump_lines in Edge. rewrite length_app, <- Body,Name in Edge.
    cbn [List.length] in Edge. rewrite Nat.add_succ_r in Edge. destruct Edge as [At Target].
    unfold finish,start,emitted. rewrite Act. cbn [edge_label] in Target. unfold cx in Label.
    rewrite Label in Target. split; [exact At|now injection Target].
  - unfold finish. rewrite Code,length_app. fold moves. destruct fall; cbn [List.length]; lia.
Qed.
End Window.

(** In a single file the processor follows the file schedule at each step. *)
Definition interval {OutsideStep : OpenIR.effect} os md {rt} (a : addresses rt (output_lines os)) ge hs {result : FileCall.exit_contract} :=
  @interval_by OutsideStep os md rt a ge (FileRun a hs) result.
Definition arm_window {OutsideStep : OpenIR.effect} os md {rt} (a : addresses rt (output_lines os)) ge hs Unique {result : FileCall.exit_contract} :=
  @arm_window_by OutsideStep os md rt a ge (FileRun a hs) Unique result.
Definition poll_window {OutsideStep : OpenIR.effect} os md {rt} (a : addresses rt (output_lines os)) ge hs Unique Built {result : FileCall.exit_contract} :=
  @poll_window_by OutsideStep os md rt a ge (FileRun a hs) Unique Built result.
