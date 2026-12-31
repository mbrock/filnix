(** The collector must still find the caller's pointers while the
    runtime copies the arguments. We check that the copy preserves
    the [[root|roots]] listed in the caller's stack map. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64AuditCompiler Amd64File Amd64StaticUsesLines Located LocatedAllocation Gimso SelectRep
  SelectStack SelectInv SelectRuntime SelectRetained SelectMap SelectMapActive SelectCall.
From Backend Require SelectSuspended.
From Backend Require LocalLinks BufferedBase BufferedBuffer BufferedLoan BufferedScan FixedSender.
Import ListNotations.
Local Open Scope Z_scope.

Lemma start w md os rt (a : addresses rt (output_lines os)) public c l parent before entry u lf pd ls rc K ro arrays :
  let s := call_machine c in let cs := lc_callers l in let links := frame_link rc parent :: ls in
  validated md -> BufferedBase.setup w md public c -> honest w rt -> FixedSender.backed public before -> In (IFunc (lf_fn (lc_frame l))) md ->
  active_frame w md os a c parent l before -> rc_framed rc = true -> suspended md s cs parent before ls rc entry entry ->
  retained_on w md public l before K ro arrays -> mapped_slots w (call_machine public) K (lc_mem l) before ->
  chain md s ((lf,pd)::cs) entry entry links -> callers_linked w s entry entry ->
  retained_on w md public l entry K ro arrays -> lock_state w (bytes entry) (tls (call_machine public)) = released ->
  (forall x, stack before <= x -> ~ cc s x -> bytes entry x = bytes before x) -> mapped entry = mapped before ->
  limit s - stack_slack <= stack u <= stack entry -> tls u = tls s -> mapped u = mapped entry ->
  (forall x, ~ cc s x -> x < limit s - stack_slack \/ stack entry <= x -> bytes u x = bytes entry x) ->
  FixedSender.backed public u /\ retained_on w md public l u K ro arrays /\ lock_state w (bytes u) (tls (call_machine public)) = released /\
  top_link s u = top_link entry entry /\ limit u = limit s /\ helper_prefix public u /\
  callers_linked w s u u /\ mapped_slots w (call_machine public) K (lc_mem l) u /\
  forall x, stack entry <= x < stack s+8 -> bytes u x = bytes entry x.
Proof.
  intros s cs links Valid Ready Honest Back Member Frame Framed Suspended Old Slots Chain Linked Held Free Above
    EntryMap Range Thread Map Same.
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Limit & TLS).
  pose proof (BufferedBase.public _ _ _ _ Ready) as Public.
  pose proof (BufferedBase.preserve _ _ _ Public) as Pres.
  destruct (BufferedBase.private_root _ _ _ _ Ready) as (Less & _ & T & Lim & Saved & _). fold s in Less,T,Lim,Saved.
  destruct (BufferedBase.limits _ _ _ Public) as (_ & Apart & _).
  pose proof Suspended as (_ & _ & Order & _ & _ & Parent & Top & _).
  assert (Change : private_change s entry u) by (intros x X; split; [apply Same; [tauto|lia]|now rewrite Map]).
  assert (Stack : forall x, stack entry <= x < stack s+8 -> bytes u x = bytes entry x).
  { intros x X. apply Same; [intro Hit; apply (proj2 (proj2 (BufferedBuffer.space _ _ _ _ Ready) x Hit)); fold s; lia|lia]. }
  assert (Keep : forall p, tls s <= p <= tls s+16 -> word_at u p = word_at entry p).
  { intros p P. apply read_at_agree. intros i I. change (0 <= i < 8) in I. apply Same; [unfold cc,cc_at; lia|lia]. }
  assert (Head : top_link s u = top_link entry entry) by (unfold top_link; rewrite TLS; apply Keep; lia).
  assert (Bound : limit u = limit s) by (rewrite <- Limit; unfold limit; rewrite Thread,TLS; apply Keep; lia).
  pose proof (BufferedLoan.private _ _ _ _ (BufferedBase.private_root _ _ _ _ Ready) Change) as Spill.
  pose proof (retained_change_by _ _ _ _ _ _ _ _ _ Pres Held Map Spill) as New.
  assert (Nodes : callers_linked w s entry u).
  { refine (LocalLinks.links _ _ _ _ Ready _ _ _ (BufferedBase.prior _ _ _ _ Ready) Linked Change _ _); fold s; [lia|intros;apply Same;[assumption|lia]]. }
  assert (Self : top_link u u = top_link entry entry) by (unfold top_link at 1; rewrite Thread; exact Head).
  split; [unfold FixedSender.backed; now rewrite Map,EntryMap|]. split; [exact New|].
  split; [exact (eq_trans (proj2 (entry_stable _ _ _ Pres _ _ _ (history_at _ _ _ _ _ _ _ _ Held) Spill)) Free)|].
  split; [exact Head|]. split; [exact Bound|]. split.
  - pose proof (chain_links _ _ _ _ _ _ (chain_above _ _ _ _ _ _ u Chain ltac:(intros; apply Stack; lia))) as Prefix.
    unfold links in Prefix. cbn [linked_prefix] in Prefix. destruct Prefix as [Eq [NZ Tail]].
    unfold helper_prefix. cbv zeta. assert (E : top_link (call_machine public) u = top_link s u) by (unfold top_link; now rewrite T). assert (Orig : top s = top (call_machine public)) by (change (top_link s s = top_link (call_machine public) (call_machine public)); unfold top_link; rewrite T; exact Saved). rewrite E,Head,Eq,<- Orig. split; [lia|]. split; [exact NZ|]. split; [|now exists ls].
    pose proof (proj1 (chain_bounds _ _ _ _ _ _ (proj1 Suspended))) as Hi.
    pose proof (proj1 (proj2 (proj2 (proj2 (proj2 Suspended)))) _ (or_intror (or_intror (conj Framed eq_refl)))) as Place. lia.
  - split.
    + unfold callers_linked. rewrite Self. intros p o Path. destruct (Nodes _ _ Path) as (Low & Sep & Rest).
      split; [lia|]. split; [lia|exact Rest].
    + split; [|exact Stack]. eapply (BufferedScan.push_map _ _ _ _ a _ _ _ _ _ _ _ _ _ Valid Ready (linked_origins _ _ Honest)
        Back Member Frame Old Slots); [congruence| | |].
      * intros x X. destruct (metadata_at _ _ _ _ _ _ _ _ Old _ X) as [A B], (metadata_at _ _ _ _ _ _ _ _ New _ X) as [C D]. now rewrite A,B,C,D.
      * rewrite <- Top. unfold top_link in Head |- *. rewrite <- Parent,TLS. rewrite TLS in Head. exact Head.
      * intros p P Away. unfold cc in Away. rewrite <- T in Away. rewrite Same,Above by auto with zarith. reflexivity.
Qed.
