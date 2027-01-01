(** A converted caller can suspend any number of direct callers in
    the same file. Each call puts its arguments and one return address
    below the caller's frame. The sum of these distances distinguishes
    a direct return from an adapter that saved two extra words. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Syntax Semantics.
From Backend Require Import Asm Layout Regs Amd64Word Amd64Machine Amd64Flow Amd64ProcedureLoop
  Amd64File Amd64Compiled Amd64StaticUsesLines Located Gimso SelectRep SelectHomes SelectCall SelectInv SelectRelease.
From Backend Require Import Amd64AuditCompiler SelectImportLane SelectStack.
From Backend Require SelectRuntime SelectResult.
Import ListNotations.
Local Open Scope Z_scope.

Section Stack.
Context (md : Syntax.module) (edge : func -> func -> Prop) (c root : function_call).
Let sy := Abi.module_symbols md.

(** The public call identifies the original function. Its private
    entry fixes the stack address from which we measure every gap. *)
Fixpoint path f (cs : list (lframe * pending)) level := match cs with
  | [] => f = call_function c /\ level = stack (call_machine root)
  | (lf,_)::rest => exists pl rc parent,
      Abi.lower_function sy (lf_fn lf) = Some pl /\ allocated_context sy (lf_fn lf) pl = Some rc /\
      variadic_func f = false /\ edge (lf_fn lf) f /\
      level + 8 + stack_bytes (stack_words f) = parent - 8 - depth rc /\ path (lf_fn lf) rest parent
  end.

Lemma push lf pd cs f pl rc parent entry : path (lf_fn lf) cs parent ->
  Abi.lower_function sy (lf_fn lf) = Some pl -> allocated_context sy (lf_fn lf) pl = Some rc ->
  variadic_func f = false -> edge (lf_fn lf) f ->
  entry + 8 + stack_bytes (stack_words f) = parent - 8 - depth rc ->
  path f ((lf,pd)::cs) entry.
Proof.
  intros Prior Plan Alloc Fixed Edge Gap. exists pl,rc,parent. now repeat split.
Qed.

Context (w : SelectRuntime.world) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)).

(** The saved continuation measures its packet from the caller's
    frame pointer. The suspended frame tells us which stack address
    that register held when the call began. *)
Lemma gap f lf cs s inner rc d resume parent before links :
  s = call_machine inner -> call_function inner = f ->
  (forall m fuel, direct_saved md os a (call_machine inner) (packet_bytes inner) lf cs m fuel rc d resume) ->
  suspended md (call_machine root) cs parent before links rc s s ->
  (forall m fuel, active_frame w md os a root parent (mkLConfig lf cs m fuel) before) ->
  (exists pl, Abi.lower_function sy (lf_fn lf) = Some pl /\ allocated_context sy (lf_fn lf) pl = Some rc) /\
  stack s + 8 + stack_bytes (stack_words f) = stack parent - 8 - depth rc.
Proof.
  intros -> <- Saved (_ & _ & _ & _ & _ & _ & _ & BP & _) Old.
  destruct (direct_window _ _ _ _ _ _ _ _ _ _ _ _ (Saved (call_memory c) 0))
    as (nf & Fn & _ & _ & _ & _ & _ & _ & _ & _ & Gap & pl & Plan & Alloc & _).
  rewrite Fn in Plan,Alloc.
  split; [now exists pl|].
  destruct (Old (call_memory c) 0) as [(p & r & Low & Ctx & Body) _ _ _ _ _ _ _ _ _].
  cbn [lc_frame] in Low,Ctx. rewrite Plan in Low. injection Low as <-. rewrite Alloc in Ctx. injection Ctx as <-.
  rewrite BP,(proj1 (body_frame _ _ _ _ _ Body)) in Gap. exact Gap.
Qed.

(** The return restores the same older path. The caller can use the
    saved continuation to move its result before it restarts. *)
Definition pop f s lf pd cs := exists inner caller d resume,
  s = call_machine inner /\ borrowed root inner /\
  (stack (call_machine root) + 8 <= tls s \/ tls s + 24 <= stack s) /\
  pd = mkPending (binding_of caller d) None /\
  SelectResult.compatible_result (fn_ret f) (type_of caller d) /\
  (forall m fuel, direct_saved md os a (call_machine inner) (packet_bytes inner) lf cs m fuel caller d resume) /\
  call_function inner = f /\ exists parent before links,
    suspended md (call_machine root) cs parent before links caller s s /\
    rc_framed caller = true /\ frame_link caller parent <> 0 /\
    backed root before /\ lf_doomed lf = None /\ saved_locals md root lf cs /\
    (forall m fuel, active_frame w md os a root parent (mkLConfig lf cs m fuel) before) /\
    path (lf_fn lf) cs (stack parent).

(** A direct edge preserves the distance to the private entry. An
    adapter increases it. No older edge can undo that increase. *)
Lemma bound cs f level s : path f cs level -> returns_to w md os a root s f cs ->
  stack s <= level /\ (stack s = level -> match cs with
    | [] => s = call_machine root | (lf,pd)::rest => pop f s lf pd rest end).
Proof.
  revert f level s. induction cs as [|[lf pd] cs IH]; intros f level s Path Return.
  - destruct Path as [_ ->]. change (s = call_machine root) in Return. subst s. now split.
  - destruct Path as (pl & rc & top & Plan & Alloc & Fixed & _ & Gap & Tail).
    destruct Return as [Direct|[[_ Adapter]|[Thunk|[Promoted|Buffered]]]].
    + destruct Direct as (inner & caller & d & resume & Eq & Loan & Apart & Pending & Ret & Saved & _ & Fn &
        parent & old & links & Suspended & Framed & NZ & Back & Normal & Locals & Old).
      destruct (gap _ _ _ _ _ _ _ _ _ _ _ Eq Fn Saved Suspended Old) as [(p & Low & Ctx) Distance].
      rewrite Plan in Low. injection Low as <-. rewrite Alloc in Ctx. injection Ctx as <-.
      pose proof (proj1 (IH _ _ _ Tail (continuation _ _ _ _ _ _ _ _ (Old (call_memory c) 0)))) as Below.
      split; [lia|]. intro Exact. assert (Same : top = stack parent) by lia. subst top.
      exists inner,rc,d,resume. repeat first [assumption | split | exists parent,old,links].
    + destruct Adapter as (i & caller & d & resume & parent & old & links & _ & _ & _ & _ &
        (p & Low & Ctx) & _ & _ & (_ & _ & _ & Distance & _) & _ & _ & _ & _ & _ & _ & Old).
      unfold sy in Plan,Alloc. rewrite Plan in Low. injection Low as <-. rewrite Alloc in Ctx. injection Ctx as <-.
      destruct (Old (call_memory c) 0) as [(p & r & Low & Ctx & Body) _ _ _ _ _ Cont _ _ _].
      cbn [lc_frame] in Low,Ctx,Cont. rewrite Plan in Low. injection Low as <-. rewrite Alloc in Ctx. injection Ctx as <-.
      rewrite (proj1 (proj2 (body_frame _ _ _ _ _ Body))) in Distance.
      unfold at_slot in Distance. pose proof (proj1 (IH _ _ _ Tail Cont)). split; [lia|]. intro Exact. lia.
    + destruct Thunk as (i & r & d & j & p & o & ls & t & mid & outgoing & alloc & pop & _ & _ & _ & _ & _ & Var & _). congruence.
    + destruct Promoted as (i & r & d & j & p & o & ls & _ & _ & _ & Var & _). congruence.
    + destruct Buffered as (n & _ & inner & pc & parent & before & l & x & v & ls & args & rs & _ & _ & Low & Ctx & Distance & Old & _).
      unfold sy in Plan,Alloc. rewrite Plan in Low. injection Low as Eq. rewrite Eq in Alloc.
      rewrite Alloc in Ctx. injection Ctx as Same. rewrite <- Same in Distance.
      pose proof (proj1 (IH _ _ _ Tail (continuation _ _ _ _ _ _ _ _ Old))). split; [lia|]. intro Exact. lia.
Qed.

Theorem unwind f s lf pd cs : path f ((lf,pd)::cs) (stack s) ->
  returns_to w md os a root s f ((lf,pd)::cs) -> pop f s lf pd cs.
Proof. intros Path Return. exact (proj2 (bound _ _ _ _ Path Return) eq_refl). Qed.
End Stack.
