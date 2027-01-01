(** A caller in another file needs more than the value in the result
    registers. It must also find its saved pointers in the heap after
    the callee frees its locals. We recover both facts from the same
    run of the callee. *)

From Stdlib Require Import List ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics.
From Backend Require OpenIR.
From Backend Require Import Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64AllocatedHome Amd64Procedure Amd64File
  Amd64StaticUsesLines Located LocatedAllocation Gimso OpenLocated SelectRep SelectTerms SelectStack SelectHeap SelectFootprint
  SelectRuntime SelectRetained SelectContext SelectMap SelectMapKeep SelectMapChain SelectMapOuter SelectMapLocal SelectMapStack
  SelectReturn SelectFramed SelectAdmission SelectCopy SelectLiveness SelectDriver SelectReleaseLocals SelectFramedSafety.
From Backend Require SelectCall.
From Backend Require SelectInv SelectAuxRow.
Import ListNotations.
Local Open Scope Z_scope.

(** Different callers can name their destinations differently. Each
    caller whose signature matches the callee receives the same words. *)
Definition packet signature o := forall r, signature = Abi.result_ret r ->
  exists ys, OpenIR.result_packet r o ys.

Lemma single k x : OpenIR.result_word k x -> packet (RClass k) (Ret x).
Proof.
  intros Word [|n t|ds] Eq; try discriminate. injection Eq as <-. exists [x]. now split.
Qed.

Lemma pair k h x y : OpenIR.result_word k x -> OpenIR.result_word h y ->
  packet (RTuple [k;h]) (Rets [x;y]).
Proof.
  intros Left Right [|n t|ds] Eq; try discriminate. injection Eq as Eq.
  eexists. split; [reflexivity|]. rewrite <- Eq. constructor; [|constructor; [|constructor]].
  all: assumption.
Qed.

Definition compiled_by run w ge c j v o t :=
  delivery run (fun K => context_slots w (call_machine c) K t v (stack v))
    (initial_context c (SelectFootprint.plain (fun _ => False)) (fun _ => false)) w ge c j v o t.

Definition compiled_delivery E := compiled_by (ir_runs E).

Definition file_result E w ge c why v o m := FileCall.result (function_lower w) c why v o m /\
  forall j, why = Returned j -> exists t, compiled_delivery E w ge c j v o t /\
    objects_fit (m_regions t) /\ packet (fn_ret (call_function c)) o.

(** A caller that tracks allocations needs to know how the callee changed
    memory on return. The callee frees its own locals and delivers the
    resulting memory to the caller. *)
Definition cleanup_by run w ge ls c why v o m := FileCall.result (function_lower w) c why v o m /\
  forall j, why = Returned j -> exists t, compiled_by run w ge c j v o t /\
    objects_fit (m_regions t) /\ packet (fn_ret (call_function c)) o /\ invalidate_locals ls m = Some t.

Definition cleanup_result E := cleanup_by (ir_runs E).

Lemma forget_cleanup E w ge ls c why v o m :
  cleanup_result E w ge ls c why v o m -> file_result E w ge c why v o m.
Proof.
  intros [Old Done]. split; [exact Old|]. intros j Eq.
  destruct (Done j Eq) as (t & Delivery & Fit & Packet & _).
  exists t. exact (conj Delivery (conj Fit Packet)).
Qed.

Lemma local_cleanup_by run w ge ls : SelectCall.local_exit (cleanup_by run w ge ls).
Proof.
  split.
  - intros c j v o m [Old _]. exact (proj1 (proj2 Old)).
  - intros c d v o m [Old _]. split; [exact Old|discriminate].
Qed.

Definition local_cleanup E := local_cleanup_by (ir_runs E).

Lemma local_result E w ge : SelectCall.local_exit (file_result E w ge).
Proof.
  split.
  - intros c j v o m [Old _]. exact (proj1 (proj2 Old)).
  - intros c d v o m [Old _]. split; [exact Old|discriminate].
Qed.

Lemma failure E w ge : FileCall.accepts_failure (file_result E w ge).
Proof. intros c v o m H. split; [exact H|discriminate]. Qed.

(** Source locations emit no instructions. The return proof can skip
    them before it asks which IR execution reached the final point. *)
Definition replay (run : genv -> config -> config -> Prop) md ge c l :=
  forall last, lreachable ge (layout_of md) l last -> In (IFunc (call_function c)) md ->
  SelectInv.program_ok md ge -> exists fr fuel ir,
    call_frame (call_function c) (call_arguments c) = Some fr /\ fuel < 0 /\
    run ge (mkConfig fr [] (call_memory c) fuel) ir /\ LocatedAllocation.matches (layout_of md) ir last /\
    forall o, lfinal ge (layout_of md) last o -> final ge ir o.

Lemma later run md ge c l next : replay run md ge c l -> lreachable ge (layout_of md) l next ->
  replay run md ge c next.
Proof. intros H Tail last More. apply H. eapply rt_trans; eassumption. Qed.

Lemma named E md ge c l : open_reached E md ge c l -> replay (ir_runs E) md ge c l.
Proof.
  intros (fuel & init & first & Neg & Start & Run) last Tail Member (V & Plain & Reads & Env).
  destruct (open_allocated_sound E _ V Plain Reads _ _ _ _ _ _ _ (proj1 Env) Member Start last
    (rt_trans _ _ _ _ _ Run (lift_run _ _ _ _ _ Tail))) as (ir & Steps & Match & _ & Done).
  destruct Start as (fr & st & Frame & Load & -> & _). exists fr,fuel,ir. auto.
Qed.

Section Exit.
Context (run : genv -> config -> config -> Prop).
Context (w : world) (md : Syntax.module) (ge : genv) (c : function_call) (rc : rctx) (l : lconfig) (u : machine)
  (K : SelectFootprint.tracked) (ro : oid -> bool) (arr : oid -> Z).
Let s := call_machine c.
Let m := lc_mem l.
Let ls := lf_locals (lc_frame l).
Hypothesis Ready : ready w md c.
Hypothesis Program : SelectInv.program_ok md ge.
Hypothesis Path : replay run md ge c l.
Hypothesis Empty : lc_callers l = [].
Hypothesis Heap : retained_on w md c l u K ro arr.
Hypothesis Release : forall v, represents_memory w v m -> exists t,
  invalidate_locals ls m = Some t /\ represents_memory w v t /\ released_locals K m t.
Hypothesis Out : forall n b, In (n,Some b) ls -> ~ K b.
Hypothesis Frame : frame rc s u.
Hypothesis Area : exit_area rc s u.
Hypothesis Pages : mapped_slots w s K m u.
Hypothesis Links : SelectInv.callers_linked w s s u.
Hypothesis Limit : word_at u (tls s) = limit s.
Hypothesis Lock : lock_state w (bytes u) (tls s) = released.
Hypothesis Back : backed c u.
Hypothesis Bank : SelectBank.base_spare w c ls m.

Lemma returned_map v : mapped v = mapped u ->
  (forall x, x < tls s+16 \/ tls s+24 <= x -> bytes v x = bytes u x) ->
  restored c (caller_pc s) v -> metadata_kept w u v -> retained_on w md c l v K ro arr ->
  context_slots w s K m v (stack v).
Proof.
  intros Map Same (_ & SP & _ & _ & Top) Meta Kept. fold s in SP,Top. unfold context_slots. rewrite Top.
  pose proof (initial_shape _ _ _ Ready) as Start. fold s in Start.
  assert (Shape : forall t, retained_on w md c l t K ro arr -> mapped t = mapped u ->
    scan_shape w t (tls s) (stack s+8) (top_link s s) (word_at t (top_link s s+8))).
  { intros t H M. refine (proj1 (outer_shape _ _ _ Start (links_held _ _ _ _ _ _ _ _ (outside_at _ _ _ _ _ _ _ _ H)) _
      (metadata_at _ _ _ _ _ _ _ _ H))). unfold outer_mapped. rewrite M. exact (proj1 Pages). }
  split.
  - eapply lower_floor; [|exact (Shape v Kept Map)]. rewrite SP. unfold wrap at 1. apply Z.mod_le.
    + pose proof (get_reg_range S64 RSP s). unfold stack. lia.
    + vm_compute. reflexivity.
  - split.
    2: { eapply private_aux; [exact (Z.le_refl _)|exact (Shape u Heap eq_refl)| |exact Meta|exact Map|intros; now apply Same].
         refine (proj2 (proj1 (SelectAuxRow.frame_arrays w K m s s u u rc eq_refl Frame eq_refl _) (proj2 (proj2 Pages)))).
         intros Framed. pose proof (proj1 (exit_link _ _ _ Area Framed)). pose proof (exit_low _ _ _ Area).
         unfold frame_link,at_slot. lia. }
    refine (saved_map w K m s u v _ Meta (fun p _ Away _ => Same p Away)).
    split; [exact (Shape u Heap eq_refl)|]. refine (proj2 (proj1 (frame_words w K m s s u u rc eq_refl Frame eq_refl _) (proj1 (proj2 Pages)))).
    intros Framed. pose proof (proj1 (exit_link _ _ _ Area Framed)). pose proof (exit_low _ _ _ Area).
    unfold frame_link,at_slot. lia.
Qed.

Theorem finish_by o v : objects_fit (m_regions m) -> packet (fn_ret (call_function c)) o ->
  lfinal ge (layout_of md) l o -> same_exit (Returned (caller_pc s)) o ->
  mapped v = mapped u -> (forall x, x < tls s+16 \/ tls s+24 <= x -> bytes v x = bytes u x) ->
  FileCall.result (function_lower w) c (Returned (caller_pc s)) v o m ->
  words_on w K m ro c (caller_pc s) v o -> cleanup_by run w ge ls c (Returned (caller_pc s)) v o m.
Proof.
  intros Fit Packet Final Exit Map Same Old Words. split; [exact Old|]. intros j Eq. injection Eq as <-.
  assert (Restore : restored c (caller_pc s) v).
  { destruct Old as (_ & A & B & C & D & Top & _). exact (conj A (conj B (conj C (conj D Top)))). }
  assert (Private : private_change s u v).
  { intros x Away. split; [apply Same; lia|now rewrite Map]. }
  pose proof (retained_change _ _ _ _ _ _ _ _ _ Ready Heap Map Private) as Kept.
  pose proof (private_metadata _ _ _ _ _ Ready Private) as Meta.
  destruct (Release v (history_at _ _ _ _ _ _ _ _ Kept)) as (t & End & Rep & Gone).
  destruct (Path l (Relation_Operators.rt_refl _ _ _) (proj1 (proj1 (initial_call _ _ _ Ready))) Program)
    as (fr & fuel & ir & Start & Neg & Steps & [[_ [Locals _]] [Parents [Memory _]]] & Done).
  rewrite Empty in Parents. inversion Parents.
  exists t. split; [|exact (conj (fit_after _ _ _ Gone Fit) (conj Packet End))].
  exists fr,fuel,ir,K,ro,arr. split; [exact Start|]. split; [exact Neg|]. split; [exact Steps|].
  split; [congruence|]. split; [now apply Done|]. split; [exact Exit|]. rewrite Locals,Memory.
  split; [exact End|]. split; [exact Out|]. split; [reflexivity|]. split; [exact Restore|].
  split; [exact (SelectInv.keep_links _ _ _ _ _ _ Ready Links Private (fun x _ => Same x))|].
  split; [exact (words_after Gone _ _ _ _ _ _ Words)|].
  split; [exact (retained_after Gone _ _ _ _ _ Rep (project_heap _ _ _ _ _ _ _ _ Kept))|].
  split; [exact (eq_trans (proj2 (private_stable _ _ _ Ready u v _ (history_at _ _ _ _ _ _ _ _ Heap) Private)) Lock)|].
  split; [intros x X; rewrite Map; exact (Back x X)|]. split.
  - change (word_at v (tls s) = limit s). rewrite <- Limit. apply read_at_agree. intros i I. cbn in I. apply Same. lia.
  - split.
    { destruct (returned_map _ Map Same Restore Meta Kept) as (Shape & Slots & Arrays & Cover).
      split; [exact Shape|]. split; [exact (proj2 (slots_after Gone _ _ _ _ _ _ (conj Shape Slots)))|].
      split; [|exact Cover]. intros p origin Link. destruct (Arrays _ _ Link) as [Count Cells].
      split; [exact Count|]. intros i I. destruct (Cells i I) as (Good & Away & Items).
      split; [exact Good|]. split; [exact Away|]. cbn zeta. intros NZ j J.
      eapply classified_more with (v:=v); [intros; now split| |intros kind id HeldH; exact HeldH|exact (Items NZ j J)].
      intros b obj B O. split; [exact B|]. exists obj. now rewrite (kept_region _ _ _ Gone b B). }
    split; [exact (held_after Gone _ _ _ _ _ _ (outside_at _ _ _ _ _ _ _ _ Kept))|].
    exact (SelectBank.refund _ _ _ _ _ Bank End).
Qed.
End Exit.

Definition finish E w md ge c rc l u K ro arr Ready Program Path :=
  finish_by (ir_runs E) w md ge c rc l u K ro arr Ready Program (named E md ge c l Path).
