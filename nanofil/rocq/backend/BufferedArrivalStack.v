(** The public call lends stack space to the adapter. A nested callee
    can read its arguments from that same space, even when the private
    body has already saved several [[frame|frames]]. *)
From Backend Require BufferedBase BufferedSegment BufferedFrame FixedSender BufferedLoan BufferedScan BufferedSaved.
From Backend Require BufferedOrigin BufferedAccess.
From Stdlib Require Import String List ZArith Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Runtime Single Evidence Identity.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64AuditInterface Amd64AuditWorld Amd64AuditCompiler Amd64Survives Amd64StaticUsesLines Amd64File
  Amd64Compiled Located LocatedAllocation Gimso SelectTerms SelectRep SelectFile SelectLayout SelectFragment
  SelectReturn SelectEntry SelectDriver SelectInstall SelectHomes SelectRetained Amd64Labels SelectInv SelectRuntime
  SelectRouting SelectVariadicStep SelectCopy PacketBodyCut OpenLocated SelectStack SelectSnapshotPacket.
From Backend Require PacketRoot ProviderRoot SelectCall.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
From Backend Require RootSaved SelectSuspended ColdOrigin.

Lemma stack_inputs_access w md c root inner rc ro cs ls :
  let outer := call_machine root in
  let base := call_machine c in let s := call_machine inner in
  let env := Amd64AuditWorld.World s (call_memory inner) ro (fun _ => CNone) in
  BufferedAccess.setup w md c root -> chain md outer cs s s ls -> borrowed root inner -> FixedSender.backed c s ->
  stack s mod 16 = 8 -> (forall i, In (LocStack i) (SelectRep.inputs (call_function inner)) -> 0 <= i) ->
  0 <= depth rc ->
  entry_inputs (call_function inner) s /\ stack s + 8 <= size_modulus S64 /\ tls s + 24 <= size_modulus S64 /\
  backing (limit s - stack_slack) env /\ (limit s < stack s - 8 - depth rc ->
    placed_call (function_lower w) (CallBounds (depth rc + 8 + 16) []) env).
Proof.
  intros outer base s env Start Chain Borrow Map Align Index Pos.
  pose proof (BufferedAccess.public _ _ _ _ Start) as Ready.
  pose proof (proj1 (BufferedAccess.private_root _ _ _ _ Start)) as Less.
  destruct (BufferedAccess.private_root _ _ _ _ Start) as (_ & _ & T & L & _ & Original).
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Limit & TLS).
  fold outer base in Less,T,L. rewrite T in TLS. rewrite L in Limit.
  assert (Loan : borrowed c inner).
  { destruct Borrow as [->|Args]; [exact Original|]. right. intros i At. specialize (Args i At). fold outer base s in Args |- *. lia. }
  destruct (BufferedAccess.limits _ _ _ Ready) as (Low & Apart & Pages & _ & [Thread Away] & Bound).
  change (tls base + 24 <= limit base - stack_slack \/ stack base + 8 <= tls base) in Apart.
  change (forall x, limit base - stack_slack <= x < stack base+8 \/ tls base <= x < tls base+24 -> mapped base x = true) in Pages.
  fold base in Low,Bound. fold base in Thread,Away.
  assert (Read : forall x, limit base - stack_slack <= x < stack base+8 \/ tls base <= x < tls base+24 -> mapped s x = true).
  { intros x X. rewrite Map; [now apply Pages|]. unfold BufferedOrigin.lent. rewrite (proj1 Ready). change (limit base - stack_slack <= x < stack base + 8 + 8*0 \/ tls base <= x < tls base + 24 \/ cc base x). intuition lia. }
  split.
  - intros i Arg. pose proof (Index i Arg). destruct Loan as [Eq|Loan]; [unfold s in High; rewrite Eq in High; fold base in High; lia|].
    specialize (Loan _ Arg). fold s base in Loan. split; [assumption|]. split; [lia|]. intros x X.
    split; [apply Read;left;lia|]. unfold reserved,cc. rewrite TLS,Limit. intros [Bad|[Bad|Bad]]; try lia.
    exact (proj2 (Away x Bad) ltac:(lia)).
  - split; [lia|]. split; [lia|]. split.
    + change (0 <= limit s - stack_slack /\ (tls s + 24 <= limit s - stack_slack \/ stack s + 8 <= tls s) /\
        forall x, limit s - stack_slack <= x < stack s+8 \/ tls s <= x < tls s+24 -> mapped s x = true).
      split; [lia|]. split; [lia|]. intros x X. apply Read;lia.
    + intro Room. unfold stack_slack in *. constructor; cbn [stack_depth root_registers];
        unfold Amd64AuditWorld.sp,Amd64AuditWorld.thread,env; cbn [Amd64AuditWorld.initial];
        fold (stack s) (tls s); try lia. intros r Bad. contradiction.
Qed.

(** The prologue writes below the return address. The private callers
    keep their saved registers and the public caller keeps its metadata. *)
Lemma setup_chain_access w md rt public c cs s ls v :
  let outer := call_machine c in
  BufferedAccess.setup w md public c -> chain md outer cs s s ls ->
  Forall2 (SelectSuspended.caller md rt s) cs ls -> callers_linked w outer s s ->
  limit s - stack_slack + 8 <= stack s -> mapped v = mapped s -> untouched s v ->
  chain md outer cs s v ls /\ Forall2 (SelectSuspended.caller md rt v) cs ls /\
  callers_linked w outer s v /\ private_change outer s v.
Proof.
  intros outer Ready Chain Callers Links Room Map Safe.
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Limit & TLS).
  pose proof (proj1 (BufferedAccess.private_root _ _ _ _ Ready)) as Less.
  destruct (BufferedAccess.private_root _ _ _ _ Ready) as (_ & _ & T & L & _).
  destruct (BufferedAccess.limits _ _ _ (BufferedAccess.public _ _ _ _ Ready)) as (_ & Sep & _). unfold outer in *.
  assert (Apart : tls s + 24 <= limit s - stack_slack \/ stack (call_machine c) + 8 <= tls s) by lia.
  assert (Private : private_change (call_machine c) s v) by (intros p Away; split; [apply Safe; lia|now rewrite Map]).
  pose proof (BufferedAccess.preserve _ _ _ (BufferedAccess.public _ _ _ _ Ready)) as Pres.
  pose proof (private_metadata_by _ _ _ _ _ Pres (BufferedLoan.private _ _ _ _ (BufferedAccess.private_root _ _ _ _ Ready) Private)) as Meta.
  unfold stack_slack in Apart,Room.
  split; [eapply SelectCall.chain_above; [exact Chain|intros; apply Safe; lia]|].
  split; [eapply SelectSuspended.keep_callers; [exact Chain|exact Callers|intros; apply Safe; lia]|].
  split; [|exact Private]. eapply keep_nodes_metadata; [exact Meta|exact Links|].
  intros p o x Node X. destruct (Links _ _ Node) as (Hi & Away & _). apply Safe; lia.
Qed.
Definition stack_inputs w md c root inner rc ro cs ls setup :=
  stack_inputs_access w md c root inner rc ro cs ls (BufferedAccess.prepared _ _ _ _ setup).
Definition setup_chain w md rt public c cs s ls v setup :=
  setup_chain_access w md rt public c cs s ls v (BufferedAccess.prepared _ _ _ _ setup).
