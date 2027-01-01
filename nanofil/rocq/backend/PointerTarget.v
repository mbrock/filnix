(** A call through a function pointer may change the width of an
    integer argument. The callee needs its own view of the converted
    arguments and the same stack limit and metadata as the caller. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics Steps ExternalMachine.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Machine Amd64Flow Amd64File
  Amd64Word Amd64Memory Amd64AuditWorld Amd64AuditInterface Gimso SelectTerms SelectRep SelectRuntime
  SelectContext SelectImport SelectCrossEdge FunctionImage ImageViews SelectCrossEntry SelectReservation SelectRetained.
From Backend Require ViewTransport SelectPacket SelectInv SelectImportPacket SelectStack Ownership.
From Backend Require DirectInventory PacketRoot DirectEntry SelectMixedWire FastEvent BufferedOrigin FixedLimits FixedSender FromMiss.
From Backend Require BufferedAccess.
Import ListNotations.
Local Open Scope Z_scope.
Section Image.
Context {extra : list Values.ptr}.
Context {count:nat} (V : @views count) (root : function_call).
Local Abbreviation id := (Fin.t count).
(** The checked inventory and the actual push establish the callee's
    entry conditions without requiring an exact match of IR classes. *)
Lemma cross L i j D origin how A B site b xs ys m p u F thread D' q :
  let w := active_world V i D in let t := active_world V j D in let md := program B in
  let c := invoke b ys m u (address_of (addr A) (S p)) in
  DirectEntry.check V root j md = true -> built B -> DirectInventory.anchor w root origin ->
  FastEvent.fast_ask_roots extra L w A B origin how site b xs ys m p u F thread D' q ->
  (FixedSender.ready w (program A) origin how \/ BufferedAccess.ready w (program A) origin) ->
  honest w (rt A) -> limit u <= stack u + reservation (fast_params (fn_params (callee b))) ->
  8 <= stack u -> DirectInventory.pending t md c -> local_requirements t md c ->
  cross_file_entry t md origin c /\ DirectInventory.anchor (active_world V j D') root c.
Proof.
  intros w t md c Check Built [Limit Keep] Ask Ready Honest Floor Push Cold Locals.
  apply andb_true_iff in Check as [Test Targets].
  change (DirectInventory.check t md (call_machine root) = true) in Test.
  destruct Ask as (_ & Named & _ & _ & _ & Found & _ & (sig & _ & Label & _ & Fast & _) & _ & _ & _ &
      (_ & _ & _ & [(_ & _ & Base & Loan & _) _] & _ & _ & Enter) & _). fold c in Enter.
  change (fast_object (shared_world V) (site_name site) = Some (sig,address_of (addr B) q)) in Fast.
  pose proof Enter as (_ & _ & _ & _ & _ & Lim & _ & _ & State & _).
  pose proof (metadata_intact _ _ _ _ _ _ _ State) as Meta. rewrite Base in Meta,Lim.
  assert (Transfer : forall a, metadata t a -> metadata w a) by exact (ViewTransport.meta V D j i).
  split; [|split; [now rewrite Lim|]].
  2: { intros a H. specialize (Keep a (Transfer a H)). specialize (Meta a (Transfer a H)).
       destruct Keep,Meta. split; congruence. }
  split.
  { apply (DirectInventory.static t md root origin Test); [split; [exact Limit|intros a H; apply Keep,Transfer,H]|].
    assert (KeepOrigin : preservation w (program A) origin).
    { destruct Ready as [R|R]; [exact (FixedSender.preservation _ _ _ _ R)|exact (BufferedAccess.preserve _ _ _ R)]. }
    intros o info Listed. apply (proj1 (proj2 (entry_origins _ _ _ KeepOrigin))). exact (ViewTransport.origin V D j i _ _ Listed). }
  split; [exact (DirectInventory.fast t md root Test)|]. split; [exact (DirectInventory.imports t md root Test)|].
  split; [exact (DirectInventory.own t md root Test)|]. split.
  { assert (Cache : cache_state t (kept F) (call_memory c) (readonly F) (call_machine c)).
    { intros n g flag Row. destruct (ViewTransport.row V D j i n _ Row) as [k R]. exact (published _ _ _ _ _ _ _ State _ _ _ R). }
    intros n Val. destruct (DirectInventory.values t md root Test c _ _ Cache Cold n Val) as [(g & flag & G & obj & O)|Fn];
      [left; exists g,flag,obj;auto|now right]. }
  split; [exact Locals|]. pose proof (find_fn_in _ _ _ Found) as Member.
  rewrite (proj1 (environment_base _ _ _ (proj2 (proj2 (proj2 Built))))) in Member.
  split; [exact Member|]. pose proof (proj1 (forallb_forall _ _) Targets _ Member) as H.
  cbn [DirectEntry.target] in H. rewrite Named,Fast in H. apply andb_true_iff in H as [Fixed H].
  split; [now apply negb_true_iff in Fixed|]. destruct (function_interface _ _) as [spec|] eqn:E; [|discriminate].
  rewrite !andb_true_iff,String.eqb_eq,!Z.leb_le in H. destruct H as [[Sym Low] Fits].
  exists spec. split; [reflexivity|]. split; [exact (eq_trans Label (eq_sym Sym))|]. split; [exact Low|].
  destruct (SelectMixedWire.wire_layout (fast_params (fn_params (callee b)))) as (_ & _ & _ & Nonneg & _).
  assert (Bounds : 0 <= limit (call_machine origin) - stack_slack /\
    (tls (call_machine origin) + 24 <= limit (call_machine origin) - stack_slack \/ stack (call_machine origin) + 8 <= tls (call_machine origin))).
  { destruct Ready as [R|R].
    - destruct (FixedLimits.limits _ _ _ _ _ _ _ R Honest Enter Base Loan) as (_ & _ & Bound & Apart & _). now split.
    - destruct (BufferedAccess.limits _ _ _ R) as (Bound & Apart & _). now split. }
  destruct Bounds as [Bound Apart].
  destruct Enter as (_ & Low0 & _ & _ & _ & _ & Thread & High & _). rewrite Base in Thread,High.
  assert (Sep : tls (call_machine c) + 24 <= limit (call_machine c) - stack_slack \/ stack (call_machine c)+8 <= tls (call_machine c)) by lia.
  pose proof (proj2 (FromMiss.pushed u (address_of (addr A) (S p)) Push Low0 Sep)) as Same.
  change (limit (call_machine c) = limit u) in Same.
  assert (SP : stack (call_machine c) = stack u - 8) by (apply SelectStack.pushed_stack; lia).
  lia.
Qed.
End Image.
