(** A guard that supplied alignment can differ from the
    guards that established the bounds of an object. We
    combine earlier visits on the same native execution.
    Each visit identifies a range by its offset from the
    pointer that the machine now reloads.

    A single covering guard suffices on its own. For a hull
    the guards must describe the same object, and the header
    that they used must still describe that object. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Syntax Values Memory Validate.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Checks Amd64ReusedEvidence Amd64NativePolicy
  Amd64NativeHeader Amd64NativeOperand Amd64NativeRenew Amd64NativeReusePolicy
  Amd64NativeReuseTransfer Amd64StaticUsesHull.
Local Open Scope Z_scope.

(** ## Earlier visits

    Each witness gives the time and register state at a
    successful [[check]]. A [[half_check|half check]] can
    serve as a witness when its own history supplies the
    missing comparison. *)

Definition earlier_interval rt hs entry code s tick u a lo hi r al old :=
  exists k,
    (k < tick)%nat /\
    guarded_history rt hs entry code s k old (hi-lo) r al /\
    16 <= get_reg S64 RCX old /\
    get_reg S64 RAX old = raw_address a lo /\
    header_preserved old u.

Definition hull_visits rt hs entry code s tick u a old p live once :=
  upper_word old - get_reg S64 RCX old <= 2 ^ 63 /\
  forall l h r, In (l,h,r) (translated_spans p live once) ->
    exists prior al,
      get_reg S64 RCX prior = get_reg S64 RCX old /\
      earlier_interval rt hs entry code s tick u a l h r al prior.

Definition earlier_hull rt hs entry code s tick u a raw q old :=
  exists p live once lo hi r al,
    hull_covered raw q p lo al live once = true /\
    earlier_interval rt hs entry code s tick u a lo hi r al old /\
    hull_visits rt hs entry code s tick u a old p live once.

Definition supporting_history rt hs entry code s tick u a raw q old :=
  earlier_guard rt hs entry code s tick u a raw q old \/
  earlier_hull rt hs entry code s tick u a raw q old.

(** A fact that covers the entire operand needs no other
    witnesses. We ask for more visits only when the validator
    used the hull. *)
Lemma supporting_fact rt hs entry code s tick u a raw q old live once fa :
  (covered_access raw q (f_lo fa) (f_hi fa) (f_r fa) (f_al fa) = true \/
   hull_covered raw q (f_p fa) (f_lo fa) (f_al fa) live once = true) ->
  earlier_interval rt hs entry code s tick u a (f_lo fa) (f_hi fa) (f_r fa) (f_al fa) old ->
  (covered_access raw q (f_lo fa) (f_hi fa) (f_r fa) (f_al fa) = false ->
     hull_visits rt hs entry code s tick u a old (f_p fa) live once) ->
  supporting_history rt hs entry code s tick u a raw q old.
Proof.
  intros Valid Visit More.
  destruct (covered_access _ _ _ _ _ _) eqn:Covered.
  - left. destruct Visit as (k & Before & Guard & Rest).
    exists k,(f_lo fa),(f_hi fa),(f_r fa),(f_al fa).
    exact (conj Before (conj Guard (conj Covered Rest))).
  - right. destruct Valid as [Bad|Hull]; [discriminate|].
    exists (f_p fa),live,once,(f_lo fa),(f_hi fa),(f_r fa),(f_al fa).
    exact (conj Hull (conj Visit (More eq_refl))).
Qed.

(** ## Restoring the common header

    The reloaded pair puts the address and the lower word in
    the registers where a full check expects them. Changing
    those registers preserves the bytes and mapping of the
    header. *)

Lemma preserved_upper old u a :
  16 <= get_reg S64 RCX old -> header_preserved old u ->
  upper_word (reloaded_pair old u a) = upper_word old.
Proof.
  intros Base Keep. unfold upper_word, effective_address.
  cbn [address_base address_displacement]. rewrite reloaded_lower.
  exact (header_read _ _ S64 (-16) Base Keep ltac:(lia) ltac:(cbn; lia)).
Qed.

Lemma earlier_hull_tests rt hs entry code s tick u a raw q old x off need :
  earlier_hull rt hs entry code s tick u a raw q old ->
  Validate.raw_access raw = Some (q,x,off,need) ->
  operand_tests (reloaded_pair old u (raw_address a off)) None x need.
Proof.
  intros (p & live & once & lo & hi & r & al & Hull & Visit & Fit & More) Raw.
  destruct Visit as (k & _ & Guard & Base & Address & Keep).
  destruct (history_policy _ _ _ _ _ _ _ _ _ _ Guard) as [_ [Aligned _]].
  eapply hull_policy; [exact Raw|exact Hull| | | |].
  - rewrite reloaded_address. unfold raw_address. apply Z.mod_mod. lia.
  - rewrite (preserved_upper _ _ _ Base Keep), reloaded_lower. exact Fit.
  - now rewrite <- Address.
  - intros l h rights Member.
    destruct (More _ _ _ Member) as (prior & align & Common & i & _ & Earlier & Lower & Start & Saved).
    destruct (history_policy _ _ _ _ _ _ _ _ _ _ Earlier) as [[[Width _] _] Policy].
    eapply interval_from_guard; [exact Policy|exact Lower|exact Saved| |exact Start|lia].
    now rewrite reloaded_lower.
Qed.

Theorem history_tests rt hs entry code s tick u a raw q old x off need :
  supporting_history rt hs entry code s tick u a raw q old ->
  Validate.raw_access raw = Some (q,x,off,need) ->
  operand_tests (reloaded_pair old u (raw_address a off)) None x need.
Proof.
  intros [Single|Hull] Raw.
  - exact (earlier_tests _ _ _ _ _ _ _ _ _ _ _ _ _ _ Single Raw).
  - exact (earlier_hull_tests _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hull Raw).
Qed.

(** Pointer loads actually reload both words. The policy
    therefore holds in the state that enters the shadow
    lookup when the root still holds the same lower word. *)
Theorem reloaded_history_tests rt hs entry code s tick u a raw q old x off need w :
  supporting_history rt hs entry code s tick u a raw q old ->
  Validate.raw_access raw = Some (q,x,off,need) ->
  get_reg S64 RAX w = raw_address a off ->
  get_reg S64 RCX w = get_reg S64 RCX old ->
  bytes w = bytes u -> mapped w = mapped u ->
  operand_tests w None x need.
Proof.
  intros Prior Raw Address Root Bytes Map.
  pose proof (history_tests _ _ _ _ _ _ _ _ _ _ _ _ _ _ Prior Raw) as Tests.
  eapply reload_policy; [| | | |exact Tests].
  - rewrite reloaded_lower.
    destruct Prior as [(_ & _ & _ & _ & _ & _ & _ & _ & Base & _)|
      (_ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & Base & _) & _)];
      exact Base.
  - split; [exact Map|]. intros d Range addr. now rewrite Bytes.
  - rewrite Address, reloaded_address.
    unfold raw_address. symmetry. apply Z.mod_mod. lia.
  - now rewrite reloaded_lower.
Qed.
