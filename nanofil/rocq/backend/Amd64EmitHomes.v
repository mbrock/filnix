(** We describe the part of the [[frame]] that remains
    live throughout a function. It contains the caller's
    frame pointer, the saved registers and the thread
    pointer. The same description serves the prologue,
    polls, error handlers and returns. *)

From Stdlib Require Import List String Bool ZArith Lia Sorting.Permutation.
From Nanofil Require Import Term Maps Syntax Values Memory.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64AuditWorld Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditDecode
  Amd64AuditAccess Amd64AuditPermit Amd64Poll Amd64AuditEffect Amd64AuditCheck Amd64AuditDirect
  Amd64AuditRegisters Amd64AuditSpans Amd64AuditTable Amd64AuditRun Amd64AuditABI
  Amd64AuditABIRun Amd64AuditWords Amd64EmitStable Amd64EmitReuse Amd64EmitLinear
  Amd64EmitTable Amd64EmitPath Amd64EmitLocal Amd64EmitChain
  Amd64Checks Amd64Guarded Amd64LoopGuard Amd64AuditGuard Amd64AuditFindGuard
  Amd64AuditOperand Amd64EmitSpan Amd64AuditArrival Amd64EmitBounds Amd64EmitHalf Amd64EmitArrival
  Amd64AllocatedHome Amd64EmitFrame Amd64EmitBudget Amd64EmitStack RegsProof.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Registers that the caller expects back

    A callee-saved register keeps its original value
    until the compiler reserves a save slot for it.
    The frame and stack pointers have fixed offsets
    from the incoming stack pointer. *)

Definition as_home r :=
  match r with
  | R10 => Some HR10 | R11 => Some HR11 | RBX => Some HRbx
  | R12 => Some HR12 | R13 => Some HR13 | R14 => Some HR14 | R15 => Some HR15
  | _ => None
  end.

Lemma as_home_ok h : as_home (home_register h) = Some h.
Proof. destruct h; reflexivity. Qed.

Lemma home_as_ok r h : as_home r = Some h -> home_register h = r.
Proof. destruct r; try discriminate; intro E; injection E as <-; reflexivity. Qed.

Definition frame_register rc r :=
  match r with
  | RBP => Some (Origin RSP (-8))
  | RSP => Some (Origin RSP (stack_position (cx_size (rc_cx rc))))
  | _ =>
      match as_home r with
      | None => None
      | Some h =>
          if hreg_callee_saved h && negb (hreg_in_list h (map fst (rc_saves rc)))
          then Some (Origin r 0) else None
      end
  end.

Lemma frame_register_home rc h :
  frame_register rc (home_register h) =
    if hreg_callee_saved h && negb (hreg_in_list h (map fst (rc_saves rc)))
    then Some (Origin (home_register h) 0) else None.
Proof. destruct h; reflexivity. Qed.

Lemma reserved_home rc h :
  writable_register rc h -> frame_register rc (home_register h) = None.
Proof.
  intro Ready. rewrite frame_register_home.
  destruct (hreg_callee_saved h) eqn:Callee; [|reflexivity].
  specialize (Ready Callee). unfold saved_register in Ready.
  apply hreg_in_list_spec in Ready. now rewrite Ready.
Qed.

Lemma borrowed_home rc h :
  hreg_callee_saved h = true -> ~ saved_register rc h ->
  frame_register rc (home_register h) = Some (Origin (home_register h) 0).
Proof.
  intros Callee Absent. rewrite frame_register_home, Callee.
  destruct (hreg_in_list h (map fst (rc_saves rc))) eqn:Used; [|reflexivity].
  exfalso. apply Absent. now apply hreg_in_list_spec.
Qed.

Lemma across_call rc r :
  In r caller_saved -> frame_register rc r = None.
Proof.
  cbn [caller_saved In]. intro Hit. destruct Hit as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]];
    reflexivity.
Qed.

(** ## The saved words

    Each compiler offset names the first byte of a
    word below the frame pointer. We record a saved
    register at that offset relative to the original
    stack pointer. *)

Definition old_frame := stack_slot 0 (Origin RBP 0).

Definition saved_home (pair : hreg * Z) :=
  stack_slot (snd pair) (Origin (home_register (fst pair)) 0).

Definition callee_slots saves := old_frame :: map saved_home saves.

Definition thread_word rc := stack_slot (thread_offset rc) (Origin RDI 0).

Definition frame_slots rc := thread_word rc :: callee_slots (rc_saves rc).

Definition frame_state rc :=
  Knowledge (Facts (frame_register rc) (frame_slots rc)) [].

Lemma aligned_frame rc n :
  frame_ready rc n -> frame_word (rc_cx rc) (thread_offset rc).
Proof.
  intro Ready. exact (word_bounds _ _ Ready _ _ (thread_at _ _ Ready)).
Qed.

Lemma save_is_clear rc n d :
  frame_ready rc n -> frame_word (rc_cx rc) d ->
  forall saves, incl saves (rc_saves rc) ->
  (forall h, ~ In (h,d) saves) ->
  forall x, In x (callee_slots saves) -> separate_word (stack_position d) 8 x = true.
Proof.
  intros Ready [Bound Aligned] saves Sub Fresh x [<-|Member].
  - apply aligned_apart; [exact Aligned|reflexivity|lia].
  - apply in_map_iff in Member as ([h off] & <- & Seen).
    destruct (save_bounds _ _ Ready _ _ (Sub _ Seen)) as [[_ Mod] _].
    apply aligned_apart; [exact Aligned|exact Mod|]. intros ->. exact (Fresh h Seen).
Qed.


Lemma thread_is_clear rc n :
  frame_ready rc n ->
  forall x, In x (callee_slots (rc_saves rc)) ->
    separate_word (stack_position (thread_offset rc)) 8 x = true.
Proof.
  intro Ready. apply (save_is_clear _ _ _ Ready (aligned_frame _ _ Ready) _ (incl_refl _)).
  intros h Saved. exact (save_only _ _ Ready _ _ Saved _ (thread_at _ _ Ready)).
Qed.

Lemma temporary_clear rc n d :
  frame_ready rc n -> temporary_slot rc d ->
  forall x, In x (frame_slots rc) -> separate_word (stack_position d) 8 x = true.
Proof.
  intros Ready [Bounds [Thread Saves]] x [<-|Slot].
  - exact (aligned_apart _ _ _ (proj2 Bounds) (proj2 (aligned_frame _ _ Ready)) Thread).
  - exact (save_is_clear _ _ _ Ready Bounds _ (incl_refl _) Saves x Slot).
Qed.

Lemma frame_slots_unique rc n :
  frame_ready rc n -> distinct_slots (frame_slots rc).
Proof.
  intro Ready. apply next_fresh; [exact (thread_is_clear _ _ Ready)|].
  pose proof (save_unique _ _ Ready) as Unique.
  generalize (incl_refl (rc_saves rc)). revert Unique.
  generalize (rc_saves rc) at 1 2 4.
  intros saves. induction saves as [|[h d] saves IH]; intros Unique Sub.
  - constructor; [intro Hit; contradiction|constructor].
  - inversion Unique as [|? ? Fresh Rest]; subst.
    assert (Included : incl saves (rc_saves rc)).
    { intros p P. apply Sub. now right. }
    assert (Off : frame_word (rc_cx rc) d).
    { exact (proj1 (save_bounds _ _ Ready _ _ (Sub _ (or_introl eq_refl)))). }
    assert (Free : forall r, ~ In (r,d) saves).
    { intros r Hit. apply Fresh. apply in_map_iff. exists (r,d). now split. }
    pose proof (next_fresh d (Origin (home_register h) 0) _
      (save_is_clear _ _ _ Ready Off _ Included Free) (IH Rest Included)) as Added.
    unfold distinct_slots in *. cbn [callee_slots map fst stack_slot saved_home old_frame] in *.
    exact (Permutation_NoDup (perm_swap _ _ _) Added).
Qed.

Lemma lookup_thread rc n :
  frame_ready rc n ->
  known_slot (words (frame_state rc)) (stack_position (thread_offset rc)) =
    Some (Origin RDI 0).
Proof.
  intro Ready. apply slot_lookup; [exact (frame_slots_unique _ _ Ready)|now left].
Qed.

Lemma lookup_save rc n h d :
  frame_ready rc n -> In (h,d) (rc_saves rc) ->
  known_slot (words (frame_state rc)) (stack_position d) =
    Some (Origin (home_register h) 0).
Proof.
  intros Ready Save. apply slot_lookup; [exact (frame_slots_unique _ _ Ready)|].
  right. right. apply in_map_iff. exists (h,d). now split.
Qed.


(** ## The roots and the frame header

    The save area ends before the root array. New
    stores into the array or header therefore preserve
    every saved word. We use this both on entry and
    when linking a frame for the failure reporter. *)

Record active_frame a rc n : Prop := {
  active_ready : frame_ready rc n;
  active_depth : frame_depth a rc;
  active_short : short_frame rc
}.

Lemma frame_extent a rc n :
  active_frame a rc n ->
  0 <= n /\ 16 + 8 * n <= cx_base (rc_cx rc) <= cx_size (rc_cx rc).
Proof. intros [Ready _ _]. exact (base_bounds _ _ Ready). Qed.

Lemma active_range a rc n d :
  active_frame a rc n -> frame_word (rc_cx rc) d -> fits_stack a d.
Proof. intros [Ready Depth Short]. exact (word_range _ _ _ _ Depth Ready Short). Qed.

Lemma thread_range a rc n :
  active_frame a rc n -> fits_stack a (thread_offset rc).
Proof.
  intro Active. exact (active_range _ _ _ _ Active
    (aligned_frame _ _ (active_ready _ _ _ Active))).
Qed.

Lemma after_saves rc n d :
  frame_ready rc n -> cx_base (rc_cx rc) - 16 - 8 * n < d ->
  d mod 8 = 0 ->
  forall x, In x (frame_slots rc) -> separate_word (stack_position d) 8 x = true.
Proof.
  intros Ready Beyond Mod x [<-|[<-|Member]].
  - pose proof (thread_before _ _ Ready) as Before. unfold before_roots in Before.
    apply aligned_apart; [exact Mod|exact (proj2 (aligned_frame _ _ Ready))|lia].
  - pose proof (base_bounds _ _ Ready).
    apply aligned_apart; [exact Mod|reflexivity|lia].
  - apply in_map_iff in Member as ([h off] & <- & Seen).
    destruct (save_bounds _ _ Ready _ _ Seen) as [[_ Aligned] Before].
    unfold before_roots in Before. apply (aligned_apart d off); [exact Mod|exact Aligned|lia].
Qed.

Definition header_offset rc delta := cx_base (rc_cx rc) - delta.

Lemma header_clear rc n delta :
  frame_ready rc n -> (delta = 0 \/ delta = 8) ->
  forall x, In x (frame_slots rc) ->
    separate_word (stack_position (header_offset rc delta)) 8 x = true.
Proof.
  intros Ready Which. pose proof (base_bounds _ _ Ready).
  unfold header_offset. apply (after_saves _ n _ Ready); [lia|].
  destruct Which as [-> | ->]; rewrite Zminus_mod, (base_aligned _ _ Ready); reflexivity.
Qed.

Lemma header_range a rc n delta :
  active_frame a rc n -> (delta = 0 \/ delta = 8) ->
  fits_stack a (header_offset rc delta).
Proof.
  intros Active Which. pose proof (frame_extent _ _ _ Active).
  destruct Active as [Ready Depth Short]. unfold header_offset.
  apply (frame_range _ _ _ _ Depth Ready Short). lia.
Qed.
