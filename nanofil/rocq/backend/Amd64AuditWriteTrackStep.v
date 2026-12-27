(** We combine the facts about a pointer store with the
    ordinary register and slot analysis. When the evidence
    for an array is lost we drop that fact. A later write
    through the index register must recover all the evidence
    before it can proceed. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax.
From Backend Require Import Asm Layout EmitInst Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Checks Amd64Flow Amd64Procedure Amd64LoopAttempt
  Amd64AuditLines Amd64AuditWorld Amd64AuditState Amd64AuditFacts
  Amd64AuditClaims Amd64AuditSpans Amd64AuditShadowLayout Amd64AuditDecode
  Amd64AuditDerefPlan Amd64AuditRegisters Amd64AuditEffect Amd64AuditEffectProof
  Amd64AuditTransfer Amd64AuditCheck Amd64AuditWriteLayout Amd64AuditWritePrefix
  Amd64AuditWriteTracker.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The transfer for an instruction

    We begin tracking the array at the branch that
    follows the header mask. A write to the frame
    invalidates a saved array unless that instruction
    is the one saving it. *)

Definition begin_tracking code pc k op :=
  match op with
  | Jump _ _ =>
      if instructions_before code pc aux_of_lower then
        match write_root k with
        | Some root => TestedArray root
        | None => Untracked
        end
      else Untracked
  | _ => Untracked
  end.

Definition track_array code pc k op (stack : option Z) state :=
  match state with
  | Untracked => begin_tracking code pc k op
  | TestedArray root =>
      match stack,saved_by op with
      | Some d,Some _ => SavedArray root d
      | _,_ => Untracked
      end
  | SavedArray root d =>
      match stack with
      | Some _ => Untracked
      | None =>
          match loaded_by op with
          | Some addr =>
              if has_origin (Origin RSP d) (address_origin (words k) addr)
              then ReloadedArray root else state
          | None => state
          end
      end
  | ReloadedArray root =>
      if opcode_dec op copy_address then CopiedAddress root else Untracked
  | CopiedAddress root =>
      if opcode_dec op subtract_lower then IndexedArray root else Untracked
  | IndexedArray root => if keeps_index op then state else Untracked
  end.

Definition tracked_frame a w k v t op (stack : option Z) :=
  match stack with
  | Some d => frame_change a w k v t op (Some d)
  | None => frame_stable a w v t
  end.

Lemma begin_tracking_sound rt hs entry code s pc n v a w storage k op act t :
  well_placed a w -> store_layout a w storage -> holds_all a w k v ->
  arrives rt hs entry code s n pc v ->
  audit_step rt (hs n pc) op v = Some (act,t) ->
  tracks a w storage (begin_tracking code pc k op) t.
Proof.
  intros Layout Metadata Known Seen Step. destruct op; try exact I.
  cbn [begin_tracking].
  destruct (instructions_before _ _ _) eqn:Prefix; [|exact I].
  destruct (write_root k) as [root|] eqn:Root; [|exact I].
  injection Step as _ <-.
  exact (array_before _ _ _ _ _ _ _ _ _ _ _ _ _ Layout Metadata Known Root Prefix Seen).
Qed.

Theorem track_array_sound rt hs entry code s pc n v a w storage k op stack state act t :
  well_placed a w -> store_layout a w storage -> holds_all a w k v ->
  tracks a w storage state v -> arrives rt hs entry code s n pc v ->
  audit_step rt (hs n pc) op v = Some (act,t) ->
  tracked_frame a w k v t op stack ->
  tracks a w storage (track_array code pc k op stack state) t.
Proof.
  intros Layout Metadata Known Track Seen Step Frame.
  destruct state as [|root|root d|root|root|root]; cbn [track_array].
  - exact (begin_tracking_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
             Layout Metadata Known Seen Step).
  - destruct stack as [d|]; [|exact I]. destruct (saved_by op) as [addr|] eqn:Save; [|exact I].
    exact (capture_array _ _ _ k _ _ _ _ _ _ (proj1 Track) Save
             (audit_stored_word _ _ _ _ _ _ Step) Frame).
  - destruct stack as [x|]; [exact I|].
    pose proof (saved_stable _ _ _ _ _ _ _ Track Frame) as Saved.
    destruct (loaded_by op) as [addr|] eqn:Load; [|exact Saved].
    destruct (has_origin _ _) eqn:At; [|exact Saved].
    exact (recover_array _ _ _ _ _ _ _ _ _ _ _ _ _ Layout Known Track Load At Step).
  - destruct (opcode_dec _ _) as [->|]; [|exact I].
    exact (copied_address _ _ _ _ _ _ _ _ _ Track Step).
  - destruct (opcode_dec _ _) as [->|]; [|exact I].
    exact (subtracted_address _ _ a _ _ _ _ _ _ Track Step).
  - destruct (keeps_index op) eqn:Keep; [|exact I].
    exact (keeps_index_sound _ _ _ _ _ _ _ _ _ Track Keep Step).
Qed.

(** ## Edges that cannot occur

    The control graph contains both destinations of every
    conditional jump. A proof that a fallthrough is impossible
    lets us omit facts on that edge. The other incoming edges
    to its successor still need their own proofs. *)

Definition impossible_store code pc state :=
  follows_clear code pc ||
  match state with
  | TestedArray _ => follows_nonzero code pc
  | _ => false
  end.

Lemma impossible_store_sound rt hs entry code s pc n v a w storage state :
  tracks a w storage state v ->
  impossible_store code pc state = true ->
  arrives rt hs entry code s n pc v -> False.
Proof.
  intros Track Test Seen. unfold impossible_store in Test.
  apply orb_true_iff in Test as [Clear|Skip].
  - exact (cleared_barrier _ _ _ _ _ _ _ _ Clear Seen).
  - destruct state; try discriminate.
    pose proof (fell_through _ _ _ _ _ _ _ _ Skip Seen) as Flag.
    rewrite (proj2 Track) in Flag. discriminate.
Qed.
