(** A [[poll]] tests the thread flags before it jumps back to a
    block. Both paths meet at a local label. From there the machine
    either jumps to the block or crosses its label by falling through. *)

From Stdlib Require Import String List PeanoNat Lia.
From Nanofil Require Import Term Syntax Semantics.
From Backend Require Import Asm Plan Layout Emit Regs Located LocatedAllocation Gimso SelectRep
  Amd64Machine Amd64Flow Amd64ProcedureLoop Amd64AuditCompiler Amd64Labels SelectWindows SelectLayout
  SelectEdges Amd64StaticUsesLines Amd64Survives Amd64Compiled Amd64File Amd64Procedure
  Amd64AuditDecode Amd64LoopGuard SelectFile SelectBranch SelectDriver SelectRoutes Fuse.
From Backend Require SelectExternal Amd64Poll.
Import ListNotations.
Local Open Scope list_scope.

Section Window.
Context (os : list (list (list line))) (md : Syntax.module).
Context {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (hs : nat -> nat -> havoc).
Hypothesis Unique : unique_labels (output_lines os) = true.
Hypothesis Built : force_pieces (module_code_allocated md) = Some os.

(** The conditional jump selects one arm before the [[poll]] starts.
    A jump at the end of that arm skips the other arm. If the target
    follows immediately, the machine crosses its label instead. *)
Lemma arm_window rc p tag l j d c inv base stop pc skip :
  let cx := rc_cx rc in let lines := rpollcheck cx p tag in
  let name := block_label cx l in let last := pc + List.length lines in
  let run := segment FileCall.owned FileCall.result a hs ge (layout_of md) (cuts os md) inv c in
  slot cx KThread = Some d -> label_pc (output_lines os) name = Some j ->
  (forall k, base < k < stop -> cuts os md k = false) -> base < pc ->
  (skip = true -> cuts os md stop = false /\ nth_error (output_lines os) stop = Some (label name) /\ j = S stop) ->
  placed_at (output_lines os) pc (lines ++ if skip then [] else [ins0 "jmp"%string [sym name]]) ->
  (if skip then last = stop else last < stop) ->
  placed_at (output_lines os) pc lines /\
  (forall k, pc < k < last -> cuts os md k = false) /\
  label_pc (output_lines os) (local_label cx p tag "poll"%string) = Some last /\
  forall curr next v, lreachable ge (layout_of md) curr next -> run (cuts os md j) next j v ->
    run (cuts os md last) curr last v.
Proof.
  intros cx lines name last run Slot Label Inside Begin Fall Here Range.
  destruct (placed_split _ _ _ _ Here) as [Placed Tail].
  assert (Length : List.length lines = 8).
  { unfold lines,rpollcheck,slot_load,with_slot. rewrite Slot. reflexivity. }
  split; [exact Placed|]. split; [intros; apply Inside; destruct skip; lia|]. split.
  - unfold last. rewrite Length,Nat.add_succ_r. apply local_target; [exact Unique|].
    apply Placed. unfold lines,rpollcheck,slot_load,with_slot. rewrite Slot. reflexivity.
  - intros curr next v Path Done. destruct skip.
    + destruct (Fall eq_refl) as (Open & At & ->). rewrite Range,Open. eapply cross_label; eassumption.
    + rewrite (Inside last ltac:(unfold last in *; lia)).
      destruct (placed_cons _ _ _ _ Tail) as [At _]. eapply line_rule; [exact At| |].
      * exists (Basic (Amd64AuditDecode.Jump None name)). split; [reflexivity|].
        intros addr size need Touch. rewrite file_attempted_basic in Touch. discriminate.
      * intro h. assert (Step : file_step a h last (ins0 "jmp"%string [sym name]) v = Some (Go j,v)).
        { change (option_map (fun k => (Go k,v)) (label_pc (output_lines os) name) = Some (Go j,v)). now rewrite Label. }
        unfold ins0 in Step. rewrite Step. now exists next.
Qed.

Lemma poll_window x n eb b gs l j d c inv :
  let cx := rc_cx (context x) in let lines := rpollcheck cx (eb_label eb) "j"%string in
  let stop := start os x + List.length lines in
  let run := segment FileCall.owned FileCall.result a hs ge (layout_of md) (cuts os md) inv c in
  In x (items md) -> listing os (index x) (fn x) (lowered x) (context x) ->
  SelectDriver.action x = Terminator n eb -> eb_jump eb = EJumpPlain (PJump (JGoto (Poll l))) ->
  nth_error (allocated_blocks (lowered x)) n = Some eb -> aligned (lowered x) b eb gs ->
  placed_at (output_lines os) (start os x) (emitted x) ->
  redge_moves (context x) (eb_label eb) (To l) "j"%string = [] -> slot cx KThread = Some d ->
  label_pc (output_lines os) (block_label cx l) = Some j ->
  placed_at (output_lines os) (start os x) lines /\
  (forall k, start os x < k < stop -> cuts os md k = false) /\
  label_pc (output_lines os) (local_label cx (eb_label eb) "j"%string "poll"%string) = Some stop /\
  forall curr next v, lreachable ge (layout_of md) curr next -> run (cuts os md j) next j v ->
    run (cuts os md stop) curr stop v.
Proof.
  intros cx lines stop run X Listed Act Jump E Aligned Here Empty Slot Label.
  set (fall := to_next (Poll l) (following (lowered x) n)).
  set (name := block_label cx l).
  assert (Moves : redge_moves (context x) (eb_label eb) (Poll l) "j"%string = lines).
  { unfold redge_moves in *. cbn [edge_label] in *. rewrite app_nil_r in Empty. now rewrite Empty. }
  assert (Code : emitted x = lines ++ (if fall then [] else [ins0 "jmp"%string [sym name]])).
  { unfold emitted. rewrite Act,Jump. unfold rejump_lines,rpjump_lines,rselected_edge,redge.
    fold fall. rewrite Moves. destruct fall; [now rewrite app_nil_r|reflexivity]. }
  rewrite Code in Here. destruct (placed_split _ _ _ _ Here) as [Placed Tail].
  assert (Length : List.length lines = 8).
  { unfold lines,rpollcheck,slot_load,with_slot. rewrite Slot. reflexivity. }
  assert (No : resumes os md x = []).
  { assert (External : plan_call os md (ins0 "call"%string [plt Amd64Poll.poll_helper]) = false).
    { change (match label_pc (output_lines os) Amd64Poll.poll_helper with
        | Some pc => entry_at os md pc | None => false end = false).
      now rewrite (SelectExternal.runtime_external md os Amd64Poll.poll_helper Built eq_refl). }
    unfold resumes. rewrite Code. unfold lines,rpollcheck,slot_load,with_slot. rewrite Slot.
    cbn [app origin_store numbered]. unfold Amd64Poll.poll_helper in External. rewrite External.
    destruct fall; reflexivity. }
  assert (Inside : forall k, start os x < k < finish os x -> cuts os md k = false).
  { intros k Range. apply (window_interior os md x (start os x) k Built X (Nat.le_refl _)).
    unfold window. rewrite No,Nat.sub_diag. exact Range. }
  split; [exact Placed|]. split.
  - intros k Range. apply Inside. unfold finish. rewrite Code,length_app. unfold stop in Range. lia.
  - split.
    + unfold stop. rewrite Length,Nat.add_succ_r. apply local_target; [exact Unique|].
      apply Placed. unfold lines,rpollcheck,slot_load,with_slot. rewrite Slot. reflexivity.
    + intros curr next v Path Done. destruct fall eqn:F.
      * rewrite app_nil_r in Code. unfold stop. rewrite <- Code.
        assert (Nonempty : emitted x <> []) by (rewrite Code; intro Nil; rewrite Nil in Length; discriminate).
        fold (finish os x). rewrite (SelectBranch.next_label os md x n eb (Poll l) Built X Act E F Nonempty No).
        pose proof (SelectEdges.fallthrough _ _ _ _ _ Listed n b eb gs (Poll l) Unique E Aligned F) as Edge.
        pose proof Aligned as (Name & _ & _ & Body & _).
        unfold jump_pc,group_lines,SelectLayout.jump_lines in Edge. rewrite length_app, <- Body,Name in Edge.
        cbn [List.length] in Edge. rewrite Nat.add_succ_r in Edge. destruct Edge as [At Target].
        unfold finish,start,emitted. rewrite Act. cbn [edge_label] in Target. unfold cx in Label.
        rewrite Label in Target. injection Target as Eq. subst j. eapply cross_label; eassumption.
      * rewrite (Inside stop) by (unfold finish,stop; rewrite Code,length_app; cbn [List.length]; lia).
        destruct (placed_cons _ _ _ _ Tail) as [At _]. eapply line_rule; [exact At| |].
        -- exists (Basic (Amd64AuditDecode.Jump None name)). split; [reflexivity|].
           intros p size need Touch. rewrite file_attempted_basic in Touch. discriminate.
        -- intro h. assert (Step : file_step a h stop (ins0 "jmp"%string [sym name]) v = Some (Go j,v)).
           { change (option_map (fun k => (Go k,v)) (label_pc (output_lines os) name) = Some (Go j,v)).
             unfold name. now rewrite Label. }
           unfold ins0 in Step. rewrite Step. now exists next.
Qed.
End Window.
