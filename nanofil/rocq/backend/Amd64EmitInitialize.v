(** We prove that the prologue can initialize the
    [[root|root slots]] and link the frame without
    losing any incoming arguments. The proof follows
    the stores that the compiler emits. It allows
    any list of slots that the argument moves will
    fill later. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory.
From Backend Require Import Asm Plan Layout EmitOps EmitInst Abi Emit Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64AuditWorld Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditDecode
  Amd64AuditAccess Amd64AuditPermit Amd64Poll Amd64AuditEffect Amd64AuditCheck Amd64AuditDirect
  Amd64AuditRegisters Amd64AuditSpans Amd64AuditTable Amd64AuditRun Amd64AuditABI
  Amd64AuditABIRun Amd64AuditWords Amd64EmitStable Amd64EmitReuse Amd64EmitLinear
  Amd64EmitTable Amd64EmitPath Amd64EmitLocal Amd64EmitChain
  Amd64Checks Amd64Guarded Amd64LoopGuard Amd64AuditGuard Amd64AuditFindGuard
  Amd64AuditOperand Amd64EmitSpan Amd64AuditArrival Amd64EmitBounds Amd64EmitHalf Amd64EmitPair Amd64EmitLinks
  Amd64EmitGraph Amd64EmitArrival Amd64EmitSequence Amd64EmitLayout
  Amd64AllocatedHome Amd64EmitFrame Amd64EmitBudget Amd64EmitStack RegsProof Amd64EmitHomes Amd64EmitSetup Amd64EmitSaves Amd64EmitHeader.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


(** ## Stores in the root array

    The root array starts just after the header.
    The emitter can skip a store when a later move
    will fill the same slot. Every store it keeps
    must remain inside the frame and away from the
    saved registers. *)

Definition root_position rc i := cx_base (rc_cx rc) - 16 - 8 * i.

Lemma root_space a rc n i :
  active_frame a rc n -> 0 <= i < n ->
  fits_stack a (root_position rc i) /\
  clear_word (incoming_frame rc) (root_position rc i).
Proof.
  intros Active Index. pose proof (frame_extent _ _ _ Active).
  destruct Active as [Ready Depth Short].
  unfold root_position. split.
  - apply (frame_range _ _ _ _ Depth Ready Short). lia.
  - refine (after_saves _ _ _ Ready _ _); [lia|].
    rewrite Zminus_mod, (Zminus_mod (cx_base _) 16 8), (base_aligned _ _ Ready).
    rewrite (Z.mul_comm 8 i), Z.mod_mul by lia. reflexivity.
Qed.

Definition stable_rows (k : knowledge) (ls : list line) := repeat (Some k) (List.length ls).

Lemma clear_roots a code table rc n fuel i skip :
  active_frame a rc n -> 0 <= i -> i + Z.of_nat fuel <= n ->
  let k := incoming_frame rc in
  let ls := rlower_entry_stores fuel i (cx_base (rc_cx rc)) skip in
  sequence_ok a code (rc_cx rc) table k ls (stable_rows k ls) (Some k).
Proof.
  intro Active. revert i. induction fuel as [|fuel IH]; intros i Start End k ls.
  - apply sequence_nil.
  - unfold ls. cbn [rlower_entry_stores].
    destruct (existsb _ skip); cbn [app].
    + apply IH; lia.
    + destruct (root_space _ _ _ i Active ltac:(lia)) as [Fits Clear].
      replace (sixteen + eight * i - cx_base (rc_cx rc)) with (- root_position rc i)
        by (unfold sixteen, eight, root_position; lia).
      unfold stable_rows. cbn [List.length repeat].
      eapply (sequence_cons _ _ _ _ _ _ k); [exact I| |].
      * intro pc. exact (scratch_write _ _ _ _ _ _ _ "rax" RAX
          (incoming_base _) Fits eq_refl Clear).
      * apply IH; lia.
Qed.

Lemma clear_eax a code cx table pc k :
  known_reg (words k) RAX = None ->
  segment a code cx table pc k [ins "xor" "l" [reg "eax";reg "eax"]] [Some k] (Some k).
Proof.
  intro Empty. apply segment_next.
  eapply explain_less; [|exact (forget_scratch _ _ Empty)].
  apply explain_local. reflexivity.
Qed.

Theorem zeroing a code table rc n skip :
  active_frame a rc n ->
  let k := incoming_frame rc in
  let ls := rlowers_zeroing n (cx_base (rc_cx rc)) skip in
  sequence_ok a code (rc_cx rc) table k ls (stable_rows k ls) (Some k).
Proof.
  intro Active. pose proof (frame_extent _ _ _ Active).
  pose proof (clear_roots a code table rc n (Z.to_nat n) 0 skip Active ltac:(lia) ltac:(lia)) as Run.
  unfold rlowers_zeroing.
  destruct (rlower_entry_stores _ _ _ _) as [|l ls]; [apply sequence_nil|].
  set (k := incoming_frame rc). unfold stable_rows. cbn [List.length repeat].
  eapply (sequence_cons _ _ _ _ _ _ k); [exact I| |exact Run].
  intro pc. apply clear_eax. reflexivity.
Qed.


(** ## The optional link

    The compiler can omit linking when the function
    has no safepoints. Either choice takes the same
    incoming registers to the argument moves. *)

Definition initialize_lines rc pl :=
  let cx := rc_cx rc in
  if rc_framed rc then
    rlowers_zeroing (root_count pl) (cx_base cx) (incoming_lower_offs cx (pl_incoming pl)) ++
    header_lines cx "rdi" "rax"
  else [].

Lemma stable_append k xs ys :
  stable_rows k (xs ++ ys) = stable_rows k xs ++ stable_rows k ys.
Proof. unfold stable_rows. now rewrite length_app, repeat_app. Qed.

Theorem initialize a code table rc pl :
  active_frame a rc (root_count pl) ->
  let k := incoming_frame rc in
  let ls := initialize_lines rc pl in
  sequence_ok a code (rc_cx rc) table k ls (stable_rows k ls) (Some k).
Proof.
  intros Active k ls. unfold ls, initialize_lines. destruct (rc_framed rc); [|apply sequence_nil].
  rewrite stable_append. eapply sequence_join; [exact (zeroing _ _ _ _ _ _ Active)|].
  apply (link_header a code table rc (root_count pl) k "rdi" RDI "rax" RAX).
  - exact Active.
  - exact (initial_header _ _ _ (active_ready _ _ _ Active) (incoming_base _) eq_refl).
  - split; [reflexivity|]. split; [now left|reflexivity].
  - reflexivity.
  - reflexivity.
Qed.

Definition opening_lines rc pl := reservation_lines rc ++ initialize_lines rc pl.

Definition opening_rows rc pl :=
  reservation_rows rc ++ stable_rows (incoming_frame rc) (initialize_lines rc pl).

Theorem open_frame a code table rc pl :
  active_frame a rc (root_count pl) ->
  sequence_ok a code (rc_cx rc) table starts (opening_lines rc pl) (opening_rows rc pl)
    (Some (incoming_frame rc)).
Proof.
  intro Active. unfold opening_lines, opening_rows.
  eapply sequence_join; [exact (reserve_frame _ _ _ _ _ Active)|now apply initialize].
Qed.
