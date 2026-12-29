(** We check the actual instruction at the end of any
    execution prefix. The active procedure has a frame
    of its own. Each payload it can access must also
    belong to a root from the original caller. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64AuditWorld Amd64AuditClaims Amd64AuditDecode Amd64AuditDecodeProof
  Amd64AuditEffect Amd64AuditAccess Amd64AuditPermit Amd64AuditRun
  Amd64FipStack Amd64FipPush Amd64FipFacts Amd64FipCheck Amd64FipModel
  Amd64FipHistory Amd64FipPermission Amd64FipRoots Amd64FipProfiles
  Amd64FipPositions Amd64FipNested.
Import ListNotations.
Local Open Scope Z_scope.

(** ## Instructions and calls

    We state the result at the attempt, before the hardware
    would test the mapping of an operand. For a direct call
    we include the return word, the callee's entry contract
    and the only possible continuation if it returns. *)

Definition profile_safe_line area file rt link p w pc v n l :=
  match direct_target l with
  | None => forall h, safe_attempt rt h (profile_bounds p) w l v /\
      forall act t, procedure_step rt h l v = Some (act,t) ->
        intact_frame area (profile_bounds p) w t /\
        forall target, act = Stop (Returned target) -> profile_result area p w target t
  | Some name =>
      exists callee, can_call area n file rt p w v name (link pc) callee /\
        forall target t, execution (image file) rt link n name (pushed v (link pc)) target t ->
          target = wrap S64 (link pc) /\
          rooted_resumed area (profile_bounds p) w v t /\
          returned_lower (profile_bounds callee) (gives_lower callee) (child w v (link pc)) t
  end.

Definition protected_visit area file rt link p w inside u pc v :=
  intact_frame area (profile_bounds p) w v /\
  exists active n, select_target file inside = Some active /\
    forwards (profile_bounds p) (profile_bounds active) w (enter w u) /\
    rooted_stack area (profile_bounds active) (S n) (enter w u) /\
    intact_frame area (profile_bounds active) (enter w u) v /\
    (forall t, intact_frame area (profile_bounds active) (enter w u) t ->
      intact_frame area (profile_bounds p) w t) /\
    forall name suffix args, nth_error (body_lines file) pc = Some (Ins name suffix args) ->
      profile_safe_line area file rt link active (enter w u) pc v n (Ins name suffix args).

Theorem profile_safe rounds area file rt link height p w inside u pc v :
  checked_profiles rounds (stride area) file = true ->
  select_profile file (profile_name p) = Some p ->
  rooted_stack area (profile_bounds p) height w -> stack_poll area w rt ->
  reached (image file) rt link height (profile_name p) (initial w) inside u pc v ->
  protected_visit area file rt link p w inside u pc v.
Proof.
  intros Checked Found Layout Poll Seen.
  assert (Base : enter w (initial w) = w) by (destruct w; reflexivity).
  rewrite <- Base in Layout, Poll.
  destruct (profile_reached _ _ _ _ _ _ _ _ _ _ _ _ Checked Seen p w (typed_target _ _ _ Found) Layout Poll)
    as (Parent & active & n & Selected & Pass & Space & Valid & Lift & Past & k & Row & Facts).
  rewrite Base in Parent, Pass, Lift.
  pose proof (proj1 (target_found _ _ _ Selected)) as Present.
  split; [exact Parent|]. exists active,n. split; [exact Selected|]. split; [exact Pass|].
  split; [exact Space|]. split; [exact (conj (proj1 (proj1 Facts)) (proj2 Facts))|].
  split; [exact Lift|]. intros name suffix args At. unfold profile_safe_line.
  destruct (direct_target _) as [callee|] eqn:Direct.
  - destruct (profile_invocation _ _ _ _ _ _ _ _ _ _ _ (link pc) _
      Checked Present Space Valid Facts Row At Direct) as (body & May & _).
    exists body. split; [exact May|]. intros target t Done.
    destruct May as [Resolves Ready Push Range Roots Child CanPoll].
    destruct (profile_execution_contract _ _ _ _ _ _ Checked w _ _ _ _ _ Resolves Child CanPoll Done)
      as [Returned Lower].
    destruct (rooted_resume_summary _ _ _ _ _ _ _ _ _ Space Ready
      (fun r H => proj1 (Roots r H)) Returned) as [Target Kept].
    exact (conj Target (conj Kept Lower)).
  - intro h. destruct (profile_frame _ _ _ _ Checked Present) as (_ & _ & Control).
    destruct (profile_instruction _ _ _ _ _ _ _ _ Control Row At Direct)
      as (op & post & Decode & Lower & Accept & _).
    destruct (rooted_approved rt h _ _ _ _ _ _ _ _ _ _ _ _ Space Valid
      (history_guard _ _ _ _ Past) Facts Decode Accept) as [Attempt Effects].
    split; [exact Attempt|]. intros act t Step. destruct (Effects _ _ Step) as [After Done].
    split; [exact (conj (proj1 (proj1 After)) (proj2 After))|]. intros target ->.
    split; [exact (Done _ eq_refl)|]. rewrite (audit_decode_sound rt h _ _ _ Decode) in Step.
    exact (check_lower_sound _ _ _ _ _ _ _ _ _ _ (proj1 Facts) Lower Step).
Qed.

(** ## The original authority

    Each procedure inherits the same object map. A root
    identifies its original input register and lower word
    through any number of intervening calls. We use that
    register's [[capability]] to justify each access. *)

Lemma forwarded_payload a b w u p n need alignment :
  forwards a b w (enter w u) ->
  admitted_payload b (enter w u) p n need alignment ->
  admitted_payload a w p n need alignment.
Proof.
  intros Pass (r & obj & Root & Found & Lo & Hi & Access).
  destruct (Pass _ Root) as [Here Same]. rewrite Same in Lo.
  exists r,obj. exact (conj Here (conj Found (conj Lo (conj Hi Access)))).
Qed.

Lemma active_attempt area file rt link p w inside u pc v name suffix args h :
  protected_visit area file rt link p w inside u pc v ->
  nth_error (body_lines file) pc = Some (Ins name suffix args) ->
  direct_target (Ins name suffix args) = None ->
  exists b, well_placed b (enter w u) /\ forwards (profile_bounds p) b w (enter w u) /\
    safe_attempt rt h b (enter w u) (Ins name suffix args) v.
Proof.
  intros (_ & active & n & _ & Pass & [_ Layout] & _ & _ & May) At Ordinary.
  specialize (May _ _ _ At). unfold profile_safe_line in May. rewrite Ordinary in May.
  exists (profile_bounds active). exact (conj Layout (conj Pass (proj1 (May h)))).
Qed.

Lemma protected_step area file rt link p w inside u pc v name suffix args h act t :
  protected_visit area file rt link p w inside u pc v ->
  nth_error (body_lines file) pc = Some (Ins name suffix args) ->
  direct_target (Ins name suffix args) = None ->
  procedure_step rt h (Ins name suffix args) v = Some (act,t) ->
  intact_frame area (profile_bounds p) w t.
Proof.
  intros (_ & active & n & _ & _ & _ & _ & Lift & May) At Ordinary Step.
  specialize (May _ _ _ At). unfold profile_safe_line in May. rewrite Ordinary in May.
  exact (Lift _ (proj1 (proj2 (May h) _ _ Step))).
Qed.

Theorem profile_payload area file rt link p w inside u pc v name suffix args op addr n need h :
  protected_visit area file rt link p w inside u pc v ->
  nth_error (body_lines file) pc = Some (Ins name suffix args) ->
  direct_target (Ins name suffix args) = None ->
  audit_decode (Ins name suffix args) = Some op ->
  touches op = Operand addr n need -> area_of addr = Payload ->
  let x := effective_address addr v in
  admitted_payload (profile_bounds p) w x n need (alignment_of op) /\
  0 < n /\ 0 <= x /\ x + n <= size_modulus S64 /\
  (all_mapped (Z.to_nat n) (mapped v) x = false ->
    procedure_step rt h (Ins name suffix args) v = None).
Proof.
  intros Safe At Ordinary Decode Touch Kind.
  destruct (active_attempt _ _ _ _ _ _ _ _ _ _ _ _ _ h Safe At Ordinary)
    as (b & _ & Pass & decoded & stack & Eq & _ & OperandSafe & _).
  rewrite Decode in Eq. injection Eq as <-.
  destruct (OperandSafe _ _ _ Touch) as (_ & Positive & Low & High & Grant & Fault).
  exact (conj (forwarded_payload _ _ _ _ _ _ _ _ Pass (Grant Kind))
    (conj Positive (conj Low (conj High Fault)))).
Qed.

(** We can ask about overlap with a particular object
    without classifying the address register. A stack
    access, a thread access and a header read must all
    miss the payload. A payload access must use a root
    for this very object. *)

Lemma overlapping_grant a w x n need base obj :
  well_placed a w -> allowed a w x n need ->
  object_region base (m_regions (objects w)) = Some obj ->
  x < r_end obj -> addr base < x + n ->
  exists r al, In r (root_registers a) /\ root_word w r = addr base /\
    addr base <= x /\ x + n <= r_end obj /\
    access_res (objects w) x (authority w r) n need al = Some ok.
Proof.
  intros Layout Allowed Region End Start.
  destruct Allowed as [Lo Hi _|Lo Hi _|r reg _ Root Found Lo Hi|r reg al Root Found Lo Hi Pass].
  - pose proof (frames_apart _ _ Layout _ _ Region). lia.
  - pose proof (threads_apart _ _ Layout _ _ Region). lia.
  - pose proof (root_address _ _ _ Layout Root). pose proof (objects_apart _ _ Layout _ _ _ _ Found Region ltac:(intro Eq; rewrite Eq in *; lia)). lia.
  - pose proof (root_address _ _ _ Layout Root) as Lower.
    destruct (oid_eqb (root_id w r) base) eqn:Eq.
    2: { apply oid_eqb_neq in Eq. pose proof (objects_apart _ _ Layout _ _ _ _ Found Region Eq). lia. }
    apply oid_eqb_eq in Eq. rewrite Eq in Found, Lower. rewrite Region in Found. injection Found as <-.
    assert (Same : root_word w r = addr base) by auto. rewrite Same in Lo.
    exists r,al. exact (conj Root (conj Same (conj Lo (conj Hi Pass)))).
Qed.

Theorem profile_overlap area file rt link p w inside u pc v name suffix args op addr n need base obj :
  protected_visit area file rt link p w inside u pc v ->
  nth_error (body_lines file) pc = Some (Ins name suffix args) ->
  direct_target (Ins name suffix args) = None ->
  audit_decode (Ins name suffix args) = Some op ->
  touches op = Operand addr n need ->
  object_region base (m_regions (objects w)) = Some obj ->
  let x := effective_address addr v in
  x < r_end obj -> Values.addr base < x + n ->
  exists r al, In r (root_registers (profile_bounds p)) /\ root_word w r = Values.addr base /\
    Values.addr base <= x /\ x + n <= r_end obj /\
    access_res (objects w) x (authority w r) n need al = Some ok.
Proof.
  intros Safe At Ordinary Decode Touch Region x End Start.
  destruct (active_attempt _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => false) Safe At Ordinary)
    as (b & Fit & Pass & decoded & stack & Eq & _ & OperandSafe & _).
  rewrite Decode in Eq. injection Eq as <-.
  destruct (OperandSafe _ _ _ Touch) as [Allowed _].
  destruct (overlapping_grant _ _ _ _ _ _ _ Fit Allowed Region End Start)
    as (r & al & Root & Same & Rest).
  destruct (Pass _ Root) as [Original From].
  exists r,al. split; [exact Original|]. split; [congruence|exact Rest].
Qed.
