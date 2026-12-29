(** A [[half_check|half check]] omits one comparison that an
    earlier test established. We recover that comparison using
    the word origins and bounds that hold on the incoming paths.
    No assumption about which path ran is needed. *)

From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Checks Amd64Flow Amd64Procedure Amd64Access
  Amd64Guarded Amd64NativePolicy Amd64NativeHeader Amd64NativeObject Amd64NativeHeap Amd64AuditWorld
  Amd64AuditState Amd64AuditFacts Amd64AuditGuard
  Amd64AuditClaims Amd64NativeRenew Amd64AuditFindGuard Amd64LoopAttempt.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Describing an old check in the current state

    We put the earlier address into a copy of the accumulator.
    The lower bound, mapping and header stay the same. We can
    therefore use the IR permission for this pair of words to
    recover both native comparisons. *)

Lemma input_word w r : word_of (initial w) (Origin r 0) = root_word w r.
Proof.
  unfold root_word, word_of. rewrite Z.add_0_r. apply wrap_small, get_reg_range.
Qed.

Lemma root_in_register a w k v r :
  holds_all a w k v -> known_reg (words k) RCX = Some (Origin r 0) ->
  get_reg S64 RCX v = root_word w r.
Proof.
  intros (_ & Reg & _) Known. now rewrite (holds_reg _ _ _ Reg _ _ Known), input_word.
Qed.

Definition replay w start v :=
  set_reg S64 RAX (word_of (initial w) start) v.

Lemma replay_address w start v :
  get_reg S64 RAX (replay w start v) = word_of (initial w) start.
Proof.
  unfold replay. rewrite get_set_reg_same by reflexivity. apply wrap_small, word_of_range.
Qed.

Lemma replay_lower w start v :
  get_reg S64 RCX (replay w start v) = get_reg S64 RCX v.
Proof. unfold replay. now apply get_set_reg_other. Qed.

Lemma replay_pass a w root start n need al v :
  well_placed a w -> intact a w v ->
  get_reg S64 RCX v = root_word w root ->
  claim_holds a w (Span root start n need al) ->
  native_policy (replay w start v) None n need al /\
  word_of (initial w) start <= 2 ^ 48.
Proof.
  intros Layout Safe Current (Root & _ & Width & _ & Pass).
  cbn [claim_root] in Root. pose proof (entry_roots _ _ Layout _ Root) as Grant.
  assert (Base : get_reg S64 RCX (replay w start v) = root_word w root)
    by now rewrite replay_lower.
  pose proof (intact_headers _ _ _ Layout Safe) as Headers.
  pose proof (headers_at_operand _ _ _ (replay w start v) _ _ Headers Grant eq_refl eq_refl Base) as Input.
  rewrite <- (replay_address w start v) in Pass.
  pose proof (proj2 (native_permission _ _ _ _ _ _ _ Width Base Input) Pass) as Policy.
  split; [exact Policy|].
  destruct (native_live _ _ _ _ _ _ _ Width Base Input Policy)
    as (id & obj & _ & _ & _ & Found & _ & _ & _ & End).
  pose proof (small_objects _ _ Layout _ _ Found). rewrite replay_address in End. lia.
Qed.

Lemma input_shift s r i j :
  word_of s (Origin r j) = wrap S64 (word_of s (Origin r i) + (j-i)).
Proof.
  unfold word_of. rewrite wrap_add_l. f_equal. lia.
Qed.

Definition completes root start side width old :=
  match start,old with
  | Origin r d, Span g (Origin q i) n _ _ =>
      gpr_eqb root g && gpr_eqb r q && half_known side 0 width (d-i) 0 n
  | _,_ => false
  end.

Theorem completes_sound a w root start side width need al old v :
  well_placed a w -> intact a w v ->
  get_reg S64 RCX v = root_word w root ->
  get_reg S64 RAX v = word_of (initial w) start ->
  claim_holds a w old -> completes root start side width old = true ->
  native_policy v (Some side) width need al ->
  native_policy v None width need al.
Proof.
  intros Layout Safe Base Address Valid Test Partial.
  destruct start as [r d], old as [|g [q i] n prior align]; [discriminate|].
  cbn [completes] in Test. rewrite !andb_true_iff, !gpr_eqb_eq in Test.
  destruct Test as [[<- <-] Known].
  destruct (replay_pass _ _ _ _ _ _ _ _ Layout Safe Base Valid) as [Policy Small].
  destruct Valid as (_ & _ & Positive & _).
  eapply completed_half with (d:=d-i);
    [exact Positive|exact Policy| |exact Partial].
  split; [symmetry; apply replay_lower|].
  split; [rewrite Address, replay_address; apply input_shift|].
  split; [now rewrite replay_address|]. split; [exact Known|].
  intros _ Flags. destruct Policy as [_ [_ [Mapped _]]]. split; [exact Mapped|apply Z.le_refl].
Qed.

(** ## Adding facts after a test

    We compare the lower bound with the entry register itself.
    An offset from that register cannot introduce a new root.
    A half check also needs a claim for a compatible interval. *)

Definition supplied a r := existsb (gpr_eqb r) (root_registers a).

Lemma supplied_spec a r : supplied a r = true <-> In r (root_registers a).
Proof.
  unfold supplied. rewrite existsb_exists. split.
  - intros (q & Member & Eq). now apply gpr_eqb_eq in Eq as ->.
  - intro Here. exists r. split; [exact Here|apply gpr_eqb_refl].
Qed.

Definition justifies k root start g :=
  match test_side g with
  | None => true
  | Some side => existsb (completes root start side (test_size g)) (claims k)
  end.

Lemma justified_policy a w k root start g v :
  well_placed a w -> holds_all a w k v ->
  get_reg S64 RCX v = root_word w root ->
  get_reg S64 RAX v = word_of (initial w) start ->
  justifies k root start g = true ->
  native_policy v (test_side g) (test_size g) (test_need g) (test_align g) ->
  native_policy v None (test_size g) (test_need g) (test_align g).
Proof.
  intros Layout (Safe & _ & _ & All) Base Address.
  unfold justifies. destruct (test_side g) as [side|]; [|auto].
  rewrite existsb_exists. intros (c & Member & Covered) Test.
  rewrite Forall_forall in All.
  exact (completes_sound _ _ _ _ _ _ _ _ _ _ Layout Safe Base Address (All _ Member) Covered Test).
Qed.

Lemma checked_span a w k root start g v :
  well_placed a w -> holds_all a w k v ->
  known_reg (words k) RCX = Some (Origin root 0) ->
  known_reg (words k) RAX = Some start ->
  supplied a root = true -> justifies k root start g = true ->
  supported_check (test_size g) (test_align g) ->
  native_policy v (test_side g) (test_size g) (test_need g) (test_align g) ->
  claim_holds a w (Span root start (test_size g) (test_need g) (test_align g)).
Proof.
  intros Layout Known Lower Value Source Reason Supported Policy.
  pose proof (root_in_register _ _ _ _ _ Known Lower) as Base.
  destruct Known as (Safe & Reg & Rest).
  pose proof (holds_reg _ _ _ Reg _ _ Value) as Address.
  pose proof (justified_policy _ _ _ _ _ _ _ Layout (conj Safe (conj Reg Rest))
    Base Address Reason Policy) as Full.
  apply supplied_spec in Source.
  pose proof (headers_at_operand _ _ _ _ _ _ (intact_headers _ _ _ Layout Safe)
    (entry_roots _ _ Layout _ Source) eq_refl eq_refl Base) as Input.
  split; [exact Source|].
  split; [cbn [claim_root]; rewrite <- Base; exact (proj1 (proj1 (proj2 Full)))|].
  destruct Supported as [[Width _] Alignment].
  split; [exact Width|]. split; [lia|]. rewrite <- Address.
  exact (proj1 (native_permission _ _ _ _ _ _ _ Width Base Input) Full).
Qed.

Definition learn a code pc cx k :=
  match known_reg (words k) RCX with
  | Some (Origin root displacement) =>
      if (displacement =? 0) && supplied a root then
        if nonzero_before code pc then add_claim k (Nonzero root)
        else
          match find_guard code pc cx, known_reg (words k) RAX with
          | Some g, Some start =>
              if justifies k root start g then
                add_claim k (Span root start (test_size g) (test_need g) (test_align g))
              else k
          | _,_ => k
          end
      else k
  | None => k
  end.

Theorem learn_from_evidence a w code pc v cx k :
  well_placed a w ->
  guard_evidence code pc v ->
  holds_all a w k v ->
  holds_all a w (learn a code pc cx k) v.
Proof.
  intros Layout Seen Known. unfold learn.
  destruct (known_reg (words k) RCX) as [[root delta]|] eqn:Lower; [|exact Known].
  destruct ((delta =? 0) && supplied a root) eqn:Supplied; [|exact Known].
  rewrite andb_true_iff, Z.eqb_eq in Supplied. destruct Supplied as [-> Root].
  destruct (nonzero_before code pc) eqn:NonzeroTest.
  - apply add_claim_sound; [exact Known|].
    split; [now apply supplied_spec|]. split; [|exact I].
    cbn [claim_root]. rewrite <- (root_in_register _ _ _ _ _ Known Lower).
    exact (proj1 Seen NonzeroTest).
  - destruct (find_guard code pc cx) as [g|] eqn:Found; [|exact Known].
    destruct (known_reg (words k) RAX) as [start|] eqn:Value; [|exact Known].
    destruct (justifies k root start g) eqn:Reason; [|exact Known].
    apply add_claim_sound; [exact Known|].
    pose proof (find_guard_sound _ _ _ _ Found) as Checked.
    exact (checked_span _ _ _ _ _ _ _ Layout Known Lower Value Root Reason
      (proj1 (proj1 (guard_before_spec _ _ _ _) Checked))
      (proj2 Seen _ _ Checked)).
Qed.

Theorem learn_sound_from a w rt hs entry code n pc v cx k s :
  well_placed a w ->
  arrives rt hs entry code s n pc v ->
  holds_all a w k v ->
  holds_all a w (learn a code pc cx k) v.
Proof.
  intros Layout Seen. exact (learn_from_evidence a w code pc v cx k
    Layout (arrival_evidence _ _ _ _ _ _ _ _ Seen)).
Qed.

Theorem learn_sound a w rt hs entry code n pc v cx k :
  well_placed a w ->
  arrives rt hs entry code (initial w) n pc v ->
  holds_all a w k v ->
  holds_all a w (learn a code pc cx k) v.
Proof. exact (learn_sound_from a w rt hs entry code n pc v cx k (initial w)). Qed.
