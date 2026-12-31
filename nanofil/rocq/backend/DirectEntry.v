(** The callee subtracts its frame size before testing the stack limit.
    We must show that this subtraction cannot wrap, even when the
    caller has already reserved space for arguments on the stack. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics Steps ExternalMachine.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Machine Amd64Flow Amd64File
  Amd64Word Amd64Memory Amd64AuditWorld Amd64AuditInterface Gimso SelectTerms SelectRep SelectRuntime
  SelectContext SelectImport SelectCrossEdge FunctionImage ImageViews SelectCrossEntry SelectReservation SelectRetained.
From Backend Require ViewTransport SelectPacket SelectInv SelectImportPacket SelectStack Ownership.
From Backend Require DirectInventory PacketRoot.
Import ListNotations.
Local Open Scope Z_scope.
Definition target w md it := match it with
 | IFunc f => match fast_object w (fn_name f) with
   | Some (sig,_) => negb (variadic_func f) && match function_interface (module_symbols md) f with
     | Some spec => String.eqb (symbol spec) (impl_symbol sig (name_text (fn_name f))) &&
       (8 <=? stack_depth (bounds spec)) &&
       (stack_depth (bounds spec) + reservation (fast_params (fn_params f)) <=? stack_slack)
     | None => false end
   | None => true end
 | _ => true end.
Lemma words ps args : map fst ps = map SelectPacket.arg_class args ->
  map word_class (fast_params ps) = map word_class (fast_args args).
Proof.
  revert args. induction ps as [|[k n] ps IH]; intros [|[a v] args] E; try discriminate; [reflexivity|].
  injection E as Eq Tail. cbn in Eq. subst a. specialize (IH _ Tail). unfold fast_params,fast_args in *; destruct k; cbn; now rewrite IH.
Qed.
Lemma room w md origin b xs m u k F pop depth : let c := invoke b xs m u k in
  ready w md origin -> outer F = call_machine origin -> entered F w c ->
  8 <= stack u -> limit u <= stack u + pop -> depth + pop <= stack_slack -> depth <= stack (call_machine c)+16.
Proof.
  intros c Ready Base (Ret & Low & _ & _ & _ & Limit & Thread & High & _) Push Floor Fits.
  rewrite Base in Limit, Thread, High.
  destruct (initial_call _ _ _ Ready) as [[_ (spec & state & _ & _ & _ & Init & (_ & _ & _ & Bound & _) & _)] _].
  rewrite <- Init in Bound. unfold stack_slack in Bound,Low,Fits.
  pose proof (SelectInv.limit_apart _ _ _ _ u _ _ Ready (chain_nil _ _ _)) as Apart.
  unfold stack_slack in Apart.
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
Definition check j md := DirectInventory.check (at_file V j) md (call_machine root) &&
  forallb (target (shared_world V) md) md.

(** The caller and callee can use different names for the same cache.
    The caller supplies the live objects in populated caches. The loader
    must account for the remaining imports before the callee starts. *)
Lemma cross i j D origin A B site b xs m p u F thread D' name :
  let w := active_world V i D in let t := active_world V j D in let md := program B in
  let c := invoke b xs m u (address_of (addr A) (S p)) in
  check j md = true -> built B -> DirectInventory.anchor w root origin ->
  direct_ask w A origin site b xs m p u F thread D' name ->
  find_fn (env B) (site_name site) = Some (Semantics.Defined (callee b)) ->
  (exists sig x, fast_object (shared_world V) (site_name site) = Some (sig,x) /\
      symbol_name b = impl_symbol sig (name_text (site_name site))) ->
  8 <= stack u -> DirectInventory.pending t md c -> local_requirements t md c ->
  cross_file_entry t md origin c /\ DirectInventory.anchor (active_world V j D') root c.
Proof.
  intros w t md c Check Built [Limit Keep] Ask Found (sig & x & Fast & Label) Push Cold Locals.
  apply andb_true_iff in Check as [Test Targets].
  change (DirectInventory.check t md (call_machine root) = true) in Test.
  destruct Ask as (_ & _ & Named & _ & Params & _ & _ & _ & _ & _ & _ & Floor & _ & Enter & Src & _).
  destruct Src as (_ & Ready & Base & _). fold c in Enter.
  pose proof Enter as (_ & _ & _ & _ & _ & Lim & _ & _ & State & _).
  pose proof (metadata_intact _ _ _ _ _ _ _ State) as Meta. rewrite Base in Meta,Lim.
  assert (Transfer : forall a, metadata t a -> metadata w a) by exact (ViewTransport.meta V D j i).
  split; [|split; [now rewrite Lim|]].
  2: { intros a H. specialize (Keep a (Transfer a H)). specialize (Meta a (Transfer a H)).
       destruct Keep,Meta. split; congruence. }
  split.
  { apply (DirectInventory.static t md root origin Test); [split; [exact Limit|intros a H; apply Keep,Transfer,H]|].
    intros o info Listed. apply (proj1 (proj2 (initial_origins _ _ _ Ready))). exact (ViewTransport.origin V D j i _ _ Listed). }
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
  eapply room; [exact Ready|exact Base|exact Enter|exact Push|exact Floor|].
  unfold SelectImportPacket.import_pop,reservation,typed_locations in *. now rewrite (words _ _ Params) in Fits.
Qed.
End Image.

(** To show that stack arguments cannot overlap the heap, we need to
    know where they end. Whenever the caller reserves space for arguments,
    it puts an argument in the last slot. *)
Lemma last_slot ks rs x s ls n y : bank_locations ks rs x s = (ls,n,y) ->
  s < n -> In (LocStack (n-1)) ls.
Proof.
  revert rs x s ls n y. induction ks as [|k ks IH]; intros rs x s ls n y E Less; cbn in E.
  { injection E as _ Eq _. lia. }
  destruct (float_class k); [destruct (x <? eight)|destruct rs];
    match type of E with context [bank_locations ks ?r ?a ?b] =>
      destruct (bank_locations ks r a b) as [[l z] t] eqn:R; injection E as <- <- <-;
      cbn; destruct (Z_lt_dec b z); [right; eapply IH; eassumption|try lia; left; f_equal; lia] end.
Qed.
Lemma nested w F c o : entered F w c -> outer F = call_machine o -> stack (call_machine c) < stack (call_machine o) ->
  PacketRoot.stack_end c <= stack (call_machine o)+8.
Proof.
  intros (_ & _ & _ & _ & [ [Same _] | Slots ] & _) Base Less; [rewrite Same,Base in Less; lia|].
  rewrite Base in Slots. unfold PacketRoot.stack_end. destruct (PacketRoot.adapter c) eqn:A.
  all: unfold inputs,typed_locations in *;
    destruct (bank_locations (map word_class (fast_params (fn_params (call_function c)))) (form_short_regs Registers) 0 0) as [[ls n] y] eqn:R; cbn [fst snd] in *.
  all: try (destruct (Z_lt_dec 0 n); [specialize (Slots _ (last_slot _ _ _ _ _ _ _ R l))|]; lia).
Qed.
Lemma inherit_space w t F c o : entered F w c -> outer F = call_machine o -> stack (call_machine c) < stack (call_machine o) ->
  represents_memory t = represents_memory w -> issued t = issued w -> PacketRoot.stack_space w o -> PacketRoot.stack_space t c.
Proof.
  intros Enter Base Less Same Issued Space v m Mem K ro arr Heap Auth x X. rewrite Same in Mem.
  unfold authorized in Auth. rewrite Issued in Auth.
  apply (Space _ _ Mem _ _ _ Heap Auth x). pose proof (nested _ _ _ _ Enter Base Less) as End.
  destruct Enter as (_ & _ & _ & _ & _ & Lim & _). rewrite Base in Lim.
  assert (Bound : stack (call_machine o)+8 <= PacketRoot.stack_end o).
  { unfold PacketRoot.stack_end. destruct (PacketRoot.adapter o); lia. } lia.
Qed.
