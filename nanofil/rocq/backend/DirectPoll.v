(** A loop takes the slow path at a poll. We follow the compiled loop
    to the call and show that the runtime must both accept the call
    and let the helper borrow the caller's stack. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics ExternalMachine.
From Backend Require Import Asm Abi Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AuditDecodeProof
  Amd64AuditTable Amd64File Amd64Poll Amd64Compiled Amd64AuditCompiler Amd64AuditInterface
  Amd64AuditWorld SelectTerms SelectRep Gimso SelectRuntime SelectCrossEdge FunctionImage SelectPollExample.
From Backend Require DirectNarrow DirectSafety ImageViews ImagePolicy DirectGrants.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
(** Changing the permissions leaves the entry and its memory intact.
    Even a runtime that refuses every call can meet its obligations
    for the calls it accepts. *)
Definition change_permissions valid loan (w : world) := SelectRuntime.World valid loan
 (represents_memory w) (lock_state w) (getter_pair w) (data_cache w) (origin_table w)
 (singleton w) (function_lower w) (outside_function w) (issued w) (fast_object w) (imported w) (imported_data_names w)
 (registered_frame w) (local_space w).
Definition deny w := change_permissions (fun _ _ => False) (borrows w) w.
Lemma still_honest w r : honest w r -> honest (deny w) r.
Proof.
  intros H. destruct H. constructor; try assumption.
  all: unfold contract, atomic_update, checked_input; cbn [deny change_permissions valid_call]; intros;
    repeat match goal with h : context [if ?b then _ else _] |- _ => destruct b eqn:? in h end; intuition.
Qed.
Section Permission.
Variable valid : string -> machine -> Prop.
Variable loan : function_call -> string -> machine -> Prop.
Lemma protect w s K m a v x : protected_word (change_permissions valid loan w) s K m a v x -> protected_word w s K m a v x.
Proof. intros P. destruct P; [apply protect_reserved|apply protect_metadata|apply protect_frame|eapply protect_data|
  eapply protect_pending|eapply (protect_shadow _ _ _ _ _ _ _ u b obj a0 lw)]; eassumption. Qed.
Lemma still_ready w md f : ready w md f -> ready (change_permissions valid loan w) md f.
Proof.
  intros [Init Hist Space Bytes Regions Gen Data Fn Fast Imports Values Stable Store Pointer Locals Inline Bound].
  constructor; try assumption.
  - destruct Init as [(Member & spec & u & Spec & Label & Mem & State &
      (Place & (K & Heap & Apart & Stack & (Links & Frames & Roots & Slots) & Packet & Cache & Tables & Rules & Protect & Before) & Rest) & Args) Typed].
    split; [|exact Typed]. split; [exact Member|]. exists spec,u.
    refine (conj Spec (conj Label (conj Mem (conj State (conj _ Args))))).
    split; [exact Place|]. split; [|exact Rest]. exists K.
    refine (conj Heap (conj Apart (conj Stack (conj _ (conj Packet (conj Cache (conj Tables _))))))).
    + refine (conj Links (conj Frames (conj _ Slots))). destruct Roots as (Auth & Mark & Roots).
      assert (Lift : forall b, traced w K (call_machine f) (saved_origin (call_machine f)) (call_memory f) b ->
        traced (change_permissions valid loan w) K (call_machine f) (saved_origin (call_machine f)) (call_memory f) b).
      { intros b Path. induction Path; [apply SelectRuntime.direct|apply auxiliary|eapply registered|eapply through_shadow]; eassumption. }
      split; [exact Auth|]. split; [|intros; apply Lift; now apply Roots with obj].
      intros k i H. destruct (Mark k i H) as [A|[A|(b & obj & a & Trace & More)]]; [now left|right; now left|].
      right. right. exists b,obj,a. split; [now apply Lift|exact More].
    + split; [|split; [intros x P; exact (Protect x (protect _ _ _ _ _ _ _ P))|exact Before]].
      destruct Rules as (R & F & Opaque & Auth & Away). split.
      2: { split; [exact F|]. split; [exact Opaque|]. split; [exact Auth|]. intros x Word P. apply (Away x Word). now apply protect. }
      intros l b g S. destruct (R l b g S) as [L H].
      split; [exact L|]. intro E. destruct (H E) as (A & P & B).
      split; [exact A|]. split; [|exact B]. intros x X T. apply (P x X). now apply protect.
  - destruct Locals. constructor; assumption.
Qed.
End Permission.
Definition one := @Fin.F1 0.
Definition files (_ : Fin.t 1) := File program code rt link (mkGenv program [] free_res) (fun _ => None).
Definition locate (_:Z) : option (Fin.t 1 * nat) := None.
Definition relocate (_:Fin.t 1) (_:string) : option Z := None.
Definition view := @ImageViews.constant 1 (deny arena_world).
Example selected : DirectSafety.checked files (fun _ => O) view = true /\
  DirectNarrow.check (deny arena_world) program = true /\ direct_services files locate view.
Proof. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. intros i l n A InL Local Form. left; reflexivity. Qed.
Lemma trace n pc u j v : reaches files locate relocate one c [] one pc u ->
  run n pc u = Some (j,v) -> reaches files locate relocate one c [] one j v.
Proof.
  revert pc u. induction n as [|n IH]; intros pc u Reach; cbn [run].
  - intros [= -> ->]. exact Reach.
  - destruct (nth_error code pc) as [l|] eqn:Here; [|discriminate].
    destruct l as [label|fixed|op suf args|dir]; try discriminate.
    + destruct label; try discriminate. apply IH. eapply skip; eassumption.
    + destruct (file_step _ _ _ _ _) as [[[dst|why] t]|] eqn:Go; try discriminate.
      apply IH. refine (execute files locate relocate one c [] one pc u op suf args (quiet O pc) one dst None t Reach Here _).
      unfold step. assert (F : foreign files locate relocate one (Ins op suf args) u = None).
      { unfold foreign. destruct (destination _ _ _ _ _ _) as [[i q]|]; [|reflexivity].
        destruct (Fin.eq_dec one i) as [|Ne]; [reflexivity|]. exfalso. apply Ne. clear Ne. refine (Fin.caseS' i (fun k => one = k) _ _); [reflexivity|]. intros k. inversion k. }
      rewrite F. assert (R : routed_line files locate relocate one (Ins op suf args) = Ins op suf args).
      { unfold routed_line,outside_call,relocate. destruct (helper_form _) as [| |o s a|]; try reflexivity.
        repeat first [reflexivity | match goal with |- match (match ?x with _ => _ end) with _ => _ end = _ => destruct x end]. }
      rewrite R. cbn [files addr SelectCrossEdge.code SelectCrossEdge.rt]. now rewrite Go.
Qed.
(** Could the loop have overwritten the caller's data before the poll?
    We run eighteen steps and check each byte in the arena against its
    value when the loop started. *)
Theorem required valid loan : let w := change_permissions valid loan arena_world in
  honest w rt -> ImagePolicy.selected_sites files locate relocate w one c ->
  exists v, reaches files locate relocate one c [] one 23 v /\ valid poll_helper v /\ loan c poll_helper v.
Proof.
  intros w H Sites.
  assert (Trace : match run 18 5 s with
    | Some (pc,v) => pc = 23%nat /\ stack v = 131360 /\ tls v = 128 /\
        mapped v = (fun _ => true) /\ word_at v 0 = 0 /\
        forallb (fun i => bytes v (Z.of_nat i) =? arena_byte (Z.of_nat i)) (seq 32 80) = true
    | None => False end) by (vm_compute; easy).
  destruct (run 18 5 s) as [[pc v]|] eqn:Run; [|contradiction].
  destruct Trace as (E & Stack & Thread & Map & Zero & Bytes). subst pc.
  assert (Reach : reaches files locate relocate one c [] one 23 v).
  { eapply trace; [|exact Run]. apply begin_at; reflexivity. }
  assert (Hist : arena_history v ArenaEntry.m).
  { constructor; [|intros x _; split; [exact (initial_bytes _ _ _ arena_ready x)|split; [reflexivity|left; reflexivity]]|discriminate|exact Zero|reflexivity].
    intros x Range. split; [|now rewrite Map]. change (bytes v x = arena_byte x + 0). rewrite Z.add_0_r.
    apply forallb_forall with (x:=Z.to_nat x) in Bytes; [|apply in_seq; lia]. rewrite Z2Nat.id in Bytes by lia. now apply Z.eqb_eq. }
  assert (Site : site s poll_helper v).
  { unfold site. rewrite Stack. split; [change (131072 <= 131360 <= 131400); lia|]. split; [reflexivity|].
    split; [left; exact Thread|]. right. right. right. right. left. reflexivity. }
  assert (Lock : coherent v released).
  { split; [constructor|]. split; [intros x Bad; contradiction|]. split; [auto|constructor]. }
  assert (Need : @SelectRouting.needs code w 23%nat).
  { exists poll_helper. split; [reflexivity|]. split; [unfold reporter;simpl;intuition discriminate|now left]. }
  assert (Stay : forall l, nth_error code 23 = Some l -> ImagePolicy.leaves files locate relocate one l v = false).
  { intros l At. change (Some (ins0 "call" [plt poll_helper]) = Some l) in At. injection At as <-. reflexivity. }
  destruct (Sites 23%nat (ins0 "call" [plt poll_helper]) poll_helper v ArenaEntry.m H compiled eq_refl
    (conj Need (conj (ex_intro _ [] (conj Reach empty_depth)) Stay))
    eq_refl (or_introl (conj eq_refl eq_refl)) Hist (or_introl Site) Lock ltac:(intros Bad; discriminate)) as [A B].
  exact (ex_intro _ v (conj Reach (conj A B))).
Qed.
Theorem rejected : ready (deny arena_world) program c /\ honest (deny arena_world) rt /\
  ~ ImagePolicy.selected_sites files locate relocate (deny arena_world) one c.
Proof.
  pose proof (still_honest _ _ (proj1 (proj2 reached_loan))) as H.
  split; [exact (still_ready _ _ _ _ _ (proj1 loop_ready))|]. split; [exact H|]. intro Sites.
  destruct (required _ _ H Sites) as (v & _ & Bad & _). exact Bad.
Qed.
Definition no_loan := change_permissions (fun name _ => name = poll_helper) (fun _ _ _ => False) arena_world.
Theorem loan_missing : ready no_loan program c /\ honest no_loan rt /\ (forall u, valid_call no_loan poll_helper u) /\
  ~ ImagePolicy.selected_sites files locate relocate no_loan one c.
Proof.
  assert (H : honest no_loan rt).
  { pose proof (proj1 (proj2 reached_loan)) as Old. destruct Old. constructor; try assumption;
      try (unfold contract; intros; discriminate); try (intros ? ? _; reflexivity); try (unfold atomic_update; intros; contradiction).
    - intros K v t _ E. change (Some v = Some t) in E. injection E as E. subst t.
      split; [split; [constructor; unfold Amd64AuditTransfer.kept_regs; auto|reflexivity]|].
      intros m ro arrays Hist [Auth _] Heap. split; [exact Hist|]. unfold keeps_heap; auto 8.
    - intros name Report v t _ Call. unfold reporter in Report.
      repeat destruct Report as [E|Report]; try contradiction; subst name; discriminate.
    - intros name Partial v t _ Call. unfold partial in Partial.
      repeat destruct Partial as [E|Partial]; try contradiction; subst name; discriminate.
    - intros name v Input _ Failed. apply checked_valid in Input. change (name = poll_helper) in Input. subst. discriminate.
    - intros name v why Input Failed. apply checked_valid in Input. change (name = poll_helper) in Input. subst. discriminate.
  }
  split; [exact (still_ready _ _ _ _ _ (proj1 loop_ready))|]. split; [exact H|]. split; [reflexivity|].
  intro Sites. destruct (required _ _ H Sites) as (v & _ & _ & Bad). exact Bad.
Qed.

(** The original runtime grants the one loan the loop needs. Even at the
    lowest stack address the ABI permits, the stack clears the arena. *)
Definition views := @ImageViews.constant 1 arena_world.
Example names i : DirectGrants.names (files i) (ImageViews.at_file views i) = [poll_helper].
Proof. vm_compute. reflexivity. Qed.
Theorem law : DirectGrants.grants files views c.
Proof.
  intros i entry name u m w st Member Frame _ Mem Site Lock.
  rewrite names in Member. destruct Member as [<-|[]].
  split; [left;reflexivity|]. change (above_arena (call_machine entry)).
  unfold st in *. destruct Frame as [->|(L & T & [Lo Hi] & Align)]; [vm_compute; easy|].
  change (limit (call_machine entry) = 131072) in L. change (tls (call_machine entry) = 128) in T.
  change (131072 - 32768 + 8 <= stack (call_machine entry)) in Lo. unfold above_arena,stack_slack. lia.
Qed.
Example positive : ImagePolicy.selected_sites files locate relocate arena_world one c.
Proof.
  exact (DirectGrants.sites files views c locate relocate one empty_frame c law (or_introl eq_refl)
    (or_introl eq_refl)).
Qed.
Example needed : exists v, reaches files locate relocate one c [] one 23 v /\
  valid_call arena_world poll_helper v /\ borrows arena_world c poll_helper v.
Proof. exact (required _ _ (proj1 (proj2 reached_loan)) positive). Qed.
