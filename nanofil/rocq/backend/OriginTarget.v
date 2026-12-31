(** The callee subtracts its frame size before testing the stack limit.
    We must show that this subtraction cannot wrap, even when the
    caller has already reserved space for arguments on the stack. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics Steps ExternalMachine.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Machine Amd64Flow Amd64File
  Amd64Word Amd64Memory Amd64AuditWorld Amd64AuditInterface Gimso SelectTerms SelectRep SelectRuntime
  SelectContext SelectImport SelectCrossEdge FunctionImage ImageViews SelectCrossEntry SelectReservation SelectRetained.
From Backend Require ViewTransport SelectPacket SelectInv SelectImportPacket SelectStack Ownership.
From Backend Require DirectInventory PacketRoot BufferedOrigin ImageOrigin ColdOrigin.
From Backend Require Import DirectEntry.
From Backend Require OriginFixed.
Import ListNotations.
Local Open Scope Z_scope.
Lemma room w md rt origin b xs m u k F pop depth : let c := invoke b xs m u k in
  ImageOrigin.source w md origin -> honest w rt -> outer F = call_machine origin -> loan F = BufferedOrigin.lent origin -> entered F w c ->
  8 <= stack u -> limit u <= stack u + pop -> depth + pop <= stack_slack -> depth <= stack (call_machine c)+16.
Proof.
  intros c Ready Honest Base Loan Enter Push Floor Fits.
  destruct (OriginFixed.limits _ _ _ _ _ _ Ready Honest Enter Base Loan) as (_ & _ & Bound & Apart & _).
  rewrite Base in Bound,Apart.
  destruct Enter as (Ret & Low & _ & _ & _ & Limit & Thread & High & _).
  rewrite Base in Limit, Thread, High.
  unfold stack_slack in Bound,Low,Fits,Apart.
  assert (Same : limit (call_machine c) = limit u).
  { change (limit (push_address u k) = limit u). unfold limit. rewrite SelectStack.pushed_tls.
    change (read_at S64 (write_at S64 (bytes u) (wrap S64 (stack u - 8)) k) (tls u) = read_at S64 (bytes u) (tls u)).
    apply read_write_at_apart. change (tls u + 8 <= wrap S64 (stack u - 8) \/ wrap S64 (stack u - 8) + 8 <= tls u).
    change (tls (push_address u k) = tls (call_machine origin)) in Thread. rewrite SelectStack.pushed_tls in Thread.
    assert (SP : stack (call_machine c) = wrap S64 (stack u - 8)).
    { unfold c, invoke, stack, push_address. cbn [call_machine]. rewrite get_set_reg_same by easy. apply wrap_wrap. }
    lia. }
  assert (Size : stack (call_machine c) = stack u - 8) by (apply SelectStack.pushed_stack; lia).
  lia.
Qed.

Section Image.
Context {count:nat} (V : @views count) (root : function_call).
Local Abbreviation id := (Fin.t count).
(** The inventory bounds the frame and outgoing arguments together.
    The resolved symbol tells us which function's bound to use. *)
Lemma cross i j D origin A B site b xs m p u F thread D' name :
  let w := active_world V i D in let t := active_world V j D in let md := program B in
  let c := invoke b xs m u (address_of (addr A) (S p)) in
  BufferedOrigin.fixed_buffer origin = false -> check V root j md = true -> built B -> DirectInventory.anchor w root origin -> honest w (rt A) ->
  BufferedOrigin.direct_ask w A origin BufferedOrigin.ordinary site b xs m p u F thread D' name ->
  find_fn (env B) (site_name site) = Some (Semantics.Defined (callee b)) ->
  (exists sig x, fast_object (shared_world V) (site_name site) = Some (sig,x) /\
      symbol_name b = impl_symbol sig (name_text (site_name site))) ->
  8 <= stack u -> DirectInventory.pending t md c -> local_requirements t md c ->
  cross_file_entry t md origin c /\ DirectInventory.anchor (active_world V j D') root c.
Proof.
  intros w t md c Plain Check Built [Limit Keep] Honest Ask Found (sig & x & Fast & Label) Push Cold Locals.
  apply andb_true_iff in Check as [Test Targets].
  change (DirectInventory.check t md (call_machine root) = true) in Test.
  destruct Ask as (_ & _ & Named & _ & Params & _ & _ & _ & _ & _ & _ & Floor & _ & Enter & Src & _).
  destruct Src as [(_ & Ready & Base & Loan & _) _]. fold c in Enter.
  cbn [BufferedOrigin.source] in Ready. rewrite Plain in Ready.
  change (ImageOrigin.source w (program A) origin) in Ready.
  pose proof Enter as (_ & _ & _ & _ & _ & Lim & _ & _ & State & _).
  pose proof (metadata_intact _ _ _ _ _ _ _ State) as Meta. rewrite Base in Meta,Lim.
  assert (Transfer : forall a, metadata t a -> metadata w a) by exact (ViewTransport.meta V D j i).
  split; [|split; [now rewrite Lim|]].
  2: { intros a H. specialize (Keep a (Transfer a H)). specialize (Meta a (Transfer a H)).
       destruct Keep,Meta. split; congruence. }
  split.
  { apply (DirectInventory.static t md root origin Test); [split; [exact Limit|intros a H; apply Keep,Transfer,H]|].
    intros o info Listed. apply ColdOrigin.source_entry in Ready. destruct Ready as [R|R].
    - apply (proj1 (proj2 (initial_origins _ _ _ R))). exact (ViewTransport.origin V D j i _ _ Listed).
    - destruct (PacketRoot.Generic.initial_call _ _ _ R) as
        (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & a & p0 & r & K & ro & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Origins & _).
      apply (proj1 (proj2 Origins)). exact (ViewTransport.origin V D j i _ _ Listed). }
  split; [exact (DirectInventory.fast t md root Test)|]. split; [exact (DirectInventory.imports t md root Test)|].
  split; [exact (DirectInventory.own t md root Test)|]. split.
  { assert (Cache : cache_state t (kept F) (call_memory c) (readonly F) (call_machine c)).
    { intros n g flag Row. destruct (ViewTransport.row V D j i n _ Row) as [k R]. exact (published _ _ _ _ _ _ _ State _ _ _ R). }
    intros n Val. destruct (DirectInventory.values t md root Test c _ _ Cache Cold n Val) as [(g & flag & G & obj & O)|Fn];
      [left; exists g,flag,obj;auto|now right]. }
  split; [exact Locals|]. pose proof (find_fn_in _ _ _ Found) as Member.
  rewrite (proj1 (environment_base _ _ _ (proj2 (proj2 (proj2 Built))))) in Member.
  split; [exact Member|]. pose proof (proj1 (forallb_forall _ _) Targets _ Member) as H.
  cbn [target] in H. rewrite Named,Fast in H. apply andb_true_iff in H as [Fixed H].
  split; [now apply negb_true_iff in Fixed|]. destruct (function_interface _ _) as [spec|] eqn:E; [|discriminate].
  rewrite !andb_true_iff,String.eqb_eq,!Z.leb_le in H. destruct H as [[Sym Low] Fits].
  exists spec. split; [reflexivity|]. split; [exact (eq_trans Label (eq_sym Sym))|]. split; [exact Low|].
  eapply room; [exact Ready|exact Honest|exact Base|exact Loan|exact Enter|exact Push|exact Floor|].
  unfold SelectImportPacket.import_pop,reservation,typed_locations in *. now rewrite (words _ _ Params) in Fits.
Qed.
End Image.
