(** The collector must still find the caller's pointers while the
    runtime copies the arguments. We check that the copy preserves
    the [[root|roots]] listed in the caller's stack map. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64AuditCompiler Amd64File Amd64StaticUsesLines Located LocatedAllocation Gimso SelectRep
  SelectStack SelectInv SelectRuntime SelectRetained SelectMap SelectMapActive SelectCall.
From Backend Require SelectSuspended.
Import ListNotations.
Local Open Scope Z_scope.

Lemma start w md os rt (a : addresses rt (output_lines os)) c l parent before entry u lf pd ls rc K ro arrays :
  let s := call_machine c in let cs := lc_callers l in let links := frame_link rc parent :: ls in
  validated md -> ready w md c -> honest w rt -> backed c before -> In (IFunc (lf_fn (lc_frame l))) md ->
  active_frame w md os a c parent l before -> rc_framed rc = true -> suspended md s cs parent before ls rc entry entry ->
  retained_on w md c l before K ro arrays -> mapped_slots w s K (lc_mem l) before ->
  chain md s ((lf,pd)::cs) entry entry links -> callers_linked w s entry entry ->
  retained_on w md c l entry K ro arrays -> lock_state w (bytes entry) (tls s) = released ->
  (forall x, stack before <= x -> ~ cc s x -> bytes entry x = bytes before x) -> mapped entry = mapped before ->
  limit s - stack_slack <= stack u <= stack entry -> tls u = tls s -> mapped u = mapped entry ->
  (forall x, ~ cc s x -> x < limit s - stack_slack \/ stack entry <= x -> bytes u x = bytes entry x) ->
  backed c u /\ retained_on w md c l u K ro arrays /\ lock_state w (bytes u) (tls s) = released /\
  top_link s u = top_link entry entry /\ limit u = limit s /\ helper_prefix c u /\
  callers_linked w s u u /\ mapped_slots w s K (lc_mem l) u /\
  forall x, stack entry <= x < stack s+8 -> bytes u x = bytes entry x.
Proof.
  intros s cs links Valid Ready Honest Back Member Frame Framed Suspended Old Slots Chain Linked Held Free Above
    EntryMap Range Thread Map Same.
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Limit & TLS).
  pose proof (limit_apart _ _ _ _ _ _ _ Ready (chain_nil md s s)) as Apart. fold s in Apart.
  pose proof Suspended as (_ & _ & Order & _ & _ & Parent & Top & _).
  assert (Change : private_change s entry u) by (intros x X; split; [apply Same; [tauto|lia]|now rewrite Map]).
  assert (Stack : forall x, stack entry <= x < stack s+8 -> bytes u x = bytes entry x).
  { intros x X. apply Same; [intro Hit; apply (proj2 (proj2 (initial_cc _ _ _ Ready) x Hit)); fold s; lia|lia]. }
  assert (Keep : forall p, tls s <= p <= tls s+16 -> word_at u p = word_at entry p).
  { intros p P. apply read_at_agree. intros i I. change (0 <= i < 8) in I. apply Same; [unfold cc,cc_at; lia|lia]. }
  assert (Head : top_link s u = top_link entry entry) by (unfold top_link; rewrite TLS; apply Keep; lia).
  assert (Bound : limit u = limit s) by (rewrite <- Limit; unfold limit; rewrite Thread,TLS; apply Keep; lia).
  pose proof (retained_change _ _ _ _ _ _ _ _ _ Ready Held Map Change) as New.
  assert (Nodes : callers_linked w s entry u).
  { apply (keep_nodes _ _ _ _ _ _ Ready Linked Change). intros p o x Path X.
    destruct (Linked _ _ Path) as (Low & _ & _ & Where & _). apply Same; [|lia].
    destruct Where as [Inside|Outside].
    - intro Hit. apply (proj2 (proj2 (initial_cc _ _ _ Ready) x Hit)). fold s. lia.
    - destruct (initial_call _ _ _ Ready) as [[_ (spec & world & _ & _ & _ & _ & (_ & (K' & _ & _ & _ & (_ & Links & _) & _) & _) & _)] _].
      destruct (Links p o Outside) as (_ & _ & _ & _ & _ & _ & [[_ Away] _] & _). exact (Away x X). }
  assert (Self : top_link u u = top_link entry entry) by (unfold top_link at 1; rewrite Thread; exact Head).
  split; [unfold backed; now rewrite Map,EntryMap|]. split; [exact New|].
  split; [exact (eq_trans (proj2 (private_stable _ _ _ Ready _ _ _ (history_at _ _ _ _ _ _ _ _ Held) Change)) Free)|].
  split; [exact Head|]. split; [exact Bound|]. split.
  - pose proof (chain_links _ _ _ _ _ _ (chain_above _ _ _ _ _ _ u Chain ltac:(intros; apply Stack; lia))) as Prefix.
    unfold links in Prefix. cbn [linked_prefix] in Prefix. destruct Prefix as [Eq [NZ Tail]].
    unfold helper_prefix. fold s. rewrite Head,Eq. split; [lia|]. split; [exact NZ|]. split; [|now exists ls].
    pose proof (proj1 (chain_bounds _ _ _ _ _ _ (proj1 Suspended))) as Hi.
    pose proof (proj1 (proj2 (proj2 (proj2 (proj2 Suspended)))) _ (or_intror (or_intror (conj Framed eq_refl)))) as Place. lia.
  - split.
    + unfold callers_linked. rewrite Self. intros p o Path. destruct (Nodes _ _ Path) as (Low & Sep & Rest).
      split; [lia|]. split; [lia|exact Rest].
    + split; [|exact Stack]. eapply (push_map _ _ _ _ a _ _ _ _ _ _ _ _ Valid Ready (linked_origins _ _ Honest)
        Back Member Frame Old Slots); [congruence| | |].
      * intros x X. destruct (metadata_at _ _ _ _ _ _ _ _ Old _ X) as [A B], (metadata_at _ _ _ _ _ _ _ _ New _ X) as [C D]. now rewrite A,B,C,D.
      * rewrite <- Top. unfold top_link in Head |- *. rewrite <- Parent,TLS. rewrite TLS in Head. exact Head.
      * intros p P Away. rewrite Same,Above by auto with zarith. reflexivity.
Qed.
