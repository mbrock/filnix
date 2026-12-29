(** The [[check]] before a raw access reads its bounds from
    registers and header bytes. We ask what the processor has
    actually checked when it reaches the access. The answer
    requires no correspondence with an IR object.

    A corrupt [[lower]] bound could point almost anywhere. The
    machine computes each header address modulo the word size.
    We keep that arithmetic explicit and derive the mapping of
    every byte that the processor inspects. *)

From Stdlib Require Import String List ZArith Bool Lia.
From Nanofil Require Import Syntax Values Memory.
From Nanofil Require Validate Coverage.
From Backend Require Import Asm Plan Layout EmitInst Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Checks Amd64Flow Amd64Access Amd64ReusedCheck Amd64Guarded.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The conditions for reaching the access

    A full check requires a nonzero base and both unsigned
    bounds. An upper [[half_check]] omits the lower comparison.
    Both halves inspect the free flag even on a read. A full
    check needs the flags byte only for a write. *)

Definition native_base s :=
  get_reg S64 RCX s <> 0 /\ get_reg S64 RCX s <= get_reg S64 RAX s.

Definition native_flags s mask :=
  let p := effective_address (mkAddress RCX (-2)) s in
  accessible S8 p s = true /\ Z.land (read_at S8 (bytes s) p) mask = 0.

Definition native_upper s n write :=
  let p := effective_address (mkAddress RCX (-16)) s in
  accessible S64 p s = true /\
  get_reg S64 RAX s + n <= read_at S64 (bytes s) p /\
  (write = true -> native_flags s 6).

(** A lower half check compares signed values. It tests the
    free bit even on a read, since it never loads the upper
    bound. Writes also test the read-only bit. *)
Definition native_lower s (write : bool) :=
  signed_at S64 (get_reg S64 RCX s) <= signed_at S64 (get_reg S64 RAX s) /\
  native_flags s (if write then 6 else 4).

Definition native_policy s side n rights al :=
  get_reg S64 RAX s mod al = 0 /\
  match side with
  | None => native_base s /\ native_upper s n (rights_write rights)
  | Some Upper => native_upper s n (rights_write rights) /\
                  (rights_write rights = false -> native_flags s 4)
  | Some Lower => native_lower s (rights_write rights)
  end.

(** ## Combining tests

    The instructions may change flags and use [%rdx] as scratch
    space. They preserve every input to the other tests. No
    branch can land inside a later test and skip part of it. *)

Local Definition stable (P : machine -> Prop) :=
  forall s t, check_keeps s t -> (P s <-> P t).

Local Definition tests (ls : list line) (P : machine -> Prop) :=
  (forall dst, avoids dst ls = true) /\ stable P /\
  forall rt hs s,
    (P s -> exists t, run_flow rt hs ls s = Some (None,t,[])) /\
    (forall t events, run_flow rt hs ls s = Some (None,t,events) ->
       events = [] /\ check_keeps s t /\ P s).

Local Lemma tests_app xs ys P Q :
  tests xs P -> tests ys Q -> tests (xs ++ ys) (fun s => P s /\ Q s).
Proof.
  intros [X [SP TX]] [Y [SQ TY]].
  split.
  { intro dst. unfold avoids in *. now rewrite forallb_app, X, Y. }
  split.
  { intros s t K. now rewrite (SP s t K), (SQ s t K). }
  intros rt hs s. destruct (TX rt hs s) as [L Left]. split.
  - intros [p q]. destruct (L p) as [u First].
    destruct (Left _ _ First) as [_ [Keeps _]].
    destruct (TY rt (advance hs xs) u) as [R _].
    destruct (R (proj1 (SQ s u Keeps) q)) as [t Last].
    exists t. exact (flow_continue _ _ _ _ _ _ _ _ _ _ First Last).
  - intros t events. rewrite run_flow_app.
    destruct (run_flow rt hs xs s) as [[[[dst|] u] calls]|] eqn:First;
      try discriminate.
    + rewrite forward_avoids by apply Y. discriminate.
    + destruct (Left _ _ eq_refl) as [-> [K p]]. rewrite record_empty.
      intro Last. destruct (proj2 (TY rt (advance hs xs) u) _ _ Last) as [-> [J q]].
      split; [reflexivity|]. split.
      * destruct K as [B [M R]], J as [B' [M' R']].
        split; [congruence|]. split; [congruence|]. intros r Hr. rewrite R', R; auto.
      * exact (conj p (proj2 (SQ s u K) q)).
Qed.

(** A fragment with mapped operands takes one of two exits.
    If an operand is unmapped, the machine can stop earlier
    without reaching either exit. *)
Local Lemma tests_decision ls target P :
  (forall dst, avoids dst ls = true) -> stable P ->
  (forall s, (exists pass, (P s <-> pass = true) /\ decides ls s target pass) \/
             (~ P s /\ forall rt hs, run_flow rt hs ls s = None)) ->
  tests ls P.
Proof.
  intros Avoid Stable Decide. split; [exact Avoid|]. split; [exact Stable|].
  intros rt hs s. destruct (Decide s) as [[pass [Iff Run]]|[No Fault]].
  - destruct (Run hs) as [u [Line K]]. destruct pass.
    + pose proof (checked_flow rt _ _ _ _ Line) as Flow. split.
      * intro. now exists u.
      * intros t events. rewrite Flow. intros E. injection E as <- <-.
        exact (conj eq_refl (conj K (proj2 Iff eq_refl))).
    + rewrite (checked_exit rt _ _ _ _ _ Line (Avoid target)).
      split; [intro ProofP; discriminate (proj1 Iff ProofP)|intros; discriminate].
  - rewrite Fault. split; [contradiction|intros; discriminate].
Qed.

(** ## Header reads

    The first instruction of each fragment reads the memory
    operand. If that read would fault, neither interpreter
    supplies a successor state for it. *)

Local Lemma tests_flags mask target :
  mask = 4 \/ mask = 6 ->
  tests [ins "test" "b" [imm mask; mem (-2) "rcx"]; ins0 "jnz" [sym target]]
    (fun s => native_flags s mask).
Proof.
  intro Mask. apply (tests_decision _ target); [reflexivity| |].
  - intros s t [B [M R]]. unfold native_flags, accessible, effective_address.
    cbn [address_base address_displacement]. unfold get_reg.
    now rewrite B, M, (R RCX) by discriminate.
  - intro s. unfold native_flags.
    destruct (accessible S8 (effective_address (mkAddress RCX (-2)) s) s) eqn:Read.
    + left. eexists. split; [|exact (flags_decide_at s mask target Mask Read)].
      rewrite Z.eqb_eq. intuition.
    + right. split; [intros [H _]; discriminate|].
      intros rt hs. unfold run_flow. cbn [forward]. unfold flow_step.
      assert (Fault : check_step (hs O) (ins "test" "b" [imm mask; mem (-2) "rcx"]) s = None).
      { cbn [check_step ins imm mem].
        assert (Addr : memory_operand (OMem (LInt (-2)) "rcx") = Some (mkAddress RCX (-2)))
          by reflexivity. now rewrite Addr, Read, andb_false_r. }
      rewrite Fault. reflexivity.
Qed.

Local Lemma tests_end n target :
  0 < n < 2 ^ 31 ->
  tests [ins "mov" "q" [mem (-16) "rcx"; reg "rdx"];
         ins "sub" "q" [imm n; reg "rdx"]; ins0 "jb" [sym target];
         ins "cmp" "q" [reg "rdx"; reg "rax"]; ins0 "ja" [sym target]]
    (fun s => let p := effective_address (mkAddress RCX (-16)) s in
              accessible S64 p s = true /\ get_reg S64 RAX s + n <= read_at S64 (bytes s) p).
Proof.
  intro N. apply (tests_decision _ target); [reflexivity| |].
  - intros s t [B [M R]]. unfold accessible, effective_address.
    cbn [address_base address_displacement]. unfold get_reg.
    now rewrite B, M, (R RCX), (R RAX) by discriminate.
  - intro s. cbn zeta.
    destruct (accessible S64 (effective_address (mkAddress RCX (-16)) s) s) eqn:Read.
    + left. eexists. split; [|exact (end_decides_at s target n Read N)].
      rewrite Z.leb_le. intuition.
    + right. split; [intros [H _]; discriminate|].
      intros rt hs. unfold run_flow. cbn [forward]. unfold flow_step.
      assert (Fault : check_step (hs O) (ins "mov" "q" [mem (-16) "rcx"; reg "rdx"]) s = None).
      { change (match step (hs O) (ILoad S64 (mkAddress RCX (-16)) RDX) s with
                | Next t => Some (@None string,t) | _ => None end = None).
        cbn [step]. now rewrite Read. }
      rewrite Fault. reflexivity.
Qed.

Local Lemma tests_iff ls P Q :
  tests ls P -> (forall s, P s <-> Q s) -> tests ls Q.
Proof.
  intros [Avoid [Stable Run]] Equal.
  split; [exact Avoid|]. split.
  - intros s t K. rewrite <- !Equal. exact (Stable s t K).
  - intros rt hs s. destruct (Run rt hs s) as [Pass After]. split.
    + intro q. apply Pass. now apply Equal.
    + intros t events E. rewrite <- Equal. exact (After _ _ E).
Qed.

Local Lemma tests_write write target :
  tests (write_check write target) (fun s => write = true -> native_flags s 6).
Proof.
  destruct write.
  - eapply tests_iff; [apply tests_flags; right; reflexivity|]. intuition.
  - apply (tests_decision _ target); [reflexivity|intros s t K; intuition discriminate|].
    intro s. left. exists true. split; [intuition discriminate|].
    intro hs. exists s. repeat split; auto.
Qed.

Local Lemma tests_upper k target :
  0 < ck_size k < 2 ^ 31 ->
  tests (upper_check k target) (fun s => native_upper s (ck_size k) (ck_write k)).
Proof.
  intro N. eapply tests_iff.
  - exact (tests_app _ _ _ _ (tests_end _ target N) (tests_write (ck_write k) target)).
  - intro s. unfold native_upper. tauto.
Qed.

(** ## The whole guard

    The signed comparison in a lower half check and the unsigned
    comparison in a full check use different conditions. The
    final alignment test works the same way on every path. *)

Local Lemma tests_base target :
  tests [ins "test" "q" [reg "rcx"; reg "rcx"]; ins0 "jz" [sym target];
         ins "cmp" "q" [reg "rcx"; reg "rax"]; ins0 "jb" [sym target]] native_base.
Proof.
  apply (tests_decision _ target); [reflexivity| |].
  - intros s t [_ [_ R]]. unfold native_base, get_reg.
    now rewrite (R RCX), (R RAX) by discriminate.
  - intro s. left. eexists. split; [|exact (base_decides s target)].
    rewrite andb_true_iff, negb_true_iff, Z.eqb_neq, Z.leb_le. reflexivity.
Qed.

Local Lemma tests_signed target :
  tests [ins "cmp" "q" [reg "rcx"; reg "rax"]; ins0 "jl" [sym target]]
    (fun s => signed_at S64 (get_reg S64 RCX s) <= signed_at S64 (get_reg S64 RAX s)).
Proof.
  apply (tests_decision _ target); [reflexivity| |].
  - intros s t [_ [_ R]]. unfold get_reg. now rewrite (R RCX), (R RAX) by discriminate.
  - intro s. left. eexists. split; [|exact (lower_decides s target)].
    now rewrite Z.leb_le.
Qed.

Local Lemma tests_align al target :
  al = 1 \/ al = 2 \/ al = 4 \/ al = 8 ->
  tests (align_check al target) (fun s => get_reg S64 RAX s mod al = 0).
Proof.
  intro A. apply (tests_decision _ target).
  - intro dst. destruct A as [-> | [-> | [-> | ->]]]; reflexivity.
  - intros s t [_ [_ R]]. unfold get_reg. now rewrite (R RAX) by discriminate.
  - intro s. left. eexists. split; [|exact (alignment_decides s al target A)].
    now rewrite Z.eqb_eq.
Qed.

Local Lemma tests_guard cx side n rights al :
  supported_check n al ->
  tests (guard_lines cx side n rights al) (fun s => native_policy s side n rights al).
Proof.
  intros [N A]. set (k := mkKind n (rights_write rights) al).
  set (dst := check_fail_label cx k).
  pose proof (tests_align al dst A) as Align.
  pose proof (tests_upper k dst N) as UpperTest.
  destruct side as [[|]|]; eapply tests_iff.
  - assert (Free : tests (if ck_write k then [] else
        [ins "test" "b" [imm 4; mem (-2) "rcx"]; ins0 "jnz" [sym dst]])
        (fun s => ck_write k = false -> native_flags s 4)).
    { destruct (ck_write k).
      - eapply tests_iff; [exact (tests_write false dst)|]. intuition discriminate.
      - eapply tests_iff; [apply tests_flags; left; reflexivity|]. intuition. }
    exact (tests_app _ _ _ _ (tests_app _ _ _ _ UpperTest Free) Align).
  - intro s. unfold native_policy, k. cbn [ck_write ck_size]. tauto.
  - assert (Mask : (if ck_write k then 6 else 4) = 4 \/ (if ck_write k then 6 else 4) = 6).
    { destruct (ck_write k); auto. }
    exact (tests_app _ _ _ _
      (tests_app _ _ _ _ (tests_signed dst) (tests_flags _ dst Mask)) Align).
  - intro s. unfold native_policy, native_lower. unfold k. cbn [ck_write]. tauto.
  - exact (tests_app _ _ _ _ (tests_base dst) (tests_app _ _ _ _ UpperTest Align)).
  - intro s. unfold native_policy. tauto.
Qed.

(** The policy describes the machine both before the guard
    and on entry to the raw access. The guard makes no calls
    and preserves all memory and all registers except [%rdx]. *)
Theorem native_guard_passed rt hs cx side n rights al s t events :
  supported_check n al ->
  run_flow rt hs (guard_lines cx side n rights al) s = Some (None,t,events) ->
  events = [] /\ check_keeps s t /\
  native_policy s side n rights al /\ native_policy t side n rights al.
Proof.
  intros Span Run. destruct (tests_guard cx side n rights al Span) as [_ [Stable Tests]].
  destruct (proj2 (Tests rt hs s) _ _ Run) as [-> [Keep Before]].
  exact (conj eq_refl (conj Keep (conj Before (proj1 (Stable s t Keep) Before)))).
Qed.

(** These conditions also suffice to reach the access under
    every choice of undefined processor flags. They say nothing
    about the mapping of the payload itself. *)
Theorem native_guard_iff rt hs cx side n rights al s :
  supported_check n al ->
  (native_policy s side n rights al <->
   exists t, run_flow rt hs (guard_lines cx side n rights al) s = Some (None,t,[])).
Proof.
  intro Span. destruct (tests_guard cx side n rights al Span) as [_ [_ Tests]].
  destruct (Tests rt hs s) as [Pass After]. split; [exact Pass|].
  intros [t E]. exact (proj2 (proj2 (After t [] E))).
Qed.

(** ## A narrower operand

    The [[validator]] can accept a smaller operand after a check
    of a wider span. A write check also permits a read. For the
    lower half, a successful write test shows that the free bit
    required by the read is clear. *)

Local Lemma flags_for_read s :
  native_flags s 6 -> native_flags s 4.
Proof.
  unfold native_flags. intros [Mapped Write]. split; [exact Mapped|].
  replace 4 with (Z.land 6 4) by reflexivity.
  now rewrite Z.land_assoc, Write, Z.land_0_l.
Qed.

Lemma native_policy_covers s side x need n rights al :
  covers_operand x need n rights al ->
  native_policy s side n rights al ->
  native_policy s side (fst (Validate.access_size_align x)) need
    (snd (Validate.access_size_align x)).
Proof.
  intros [Size [Allow Div]] [Align Bounds]. split.
  - eapply Coverage.aligned_divisor; [|exact Align|exact Div].
    destruct x as [[]|[]| |[| |[]]]; reflexivity.
  - assert (UpperBound : native_upper s n (rights_write rights) ->
              native_upper s (fst (Validate.access_size_align x)) (rights_write need)).
    { intros [Mapped [End Flags]]. split; [exact Mapped|]. split; [lia|].
      destruct rights, need; try discriminate; auto. }
    destruct side as [[|]|].
    + destruct Bounds as [Upper Free]. split; [exact (UpperBound Upper)|].
      destruct rights, need; try discriminate; auto.
      intros _. apply flags_for_read. exact (proj2 (proj2 Upper) eq_refl).
    + destruct Bounds as [Signed Flags]. split; [exact Signed|].
      destruct rights, need; try discriminate; try exact Flags.
      now apply flags_for_read.
    + exact (conj (proj1 Bounds) (UpperBound (proj2 Bounds))).
Qed.
