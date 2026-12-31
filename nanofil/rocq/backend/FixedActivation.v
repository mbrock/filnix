(** The caller selects either the fast entry or the public adapter of a
    fixed function. Only the adapter receives an argument packet. *)
From Stdlib Require Import List String ZArith Lia Bool.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64Procedure
  Amd64ProcedureLoop Amd64File Amd64AuditInterface Amd64AuditCompiler SelectRep SelectRuntime SelectTerms
  SelectCrossEdge SelectImport SelectRetained FunctionImage BufferedOrigin Amd64Step Amd64StaticUsesLines SelectFootprint SelectHeap.
From Backend Require BufferEntry BufferBody SelectContext SelectHomes SelectReturn ImageExtended SelectFramed
  SelectIndirectLink InitialCaps Gimso LinkedIR.
From Backend Require Import Amd64Published.
Import ListNotations.
Local Open Scope Z_scope.
From Backend Require PacketRoot BufferedEvent LiveCut SelectVariadicDepth.
Definition headers w (B:file) f b q :=
  (forall u m, represents_memory w u m -> accessible S64 (b+8) u = true /\
    word_at u (b+8) = address_of (addr B) q) /\
  (variadic_func f = false -> exists tag need ws res pc,
    Abi.public_object f = Some (FastAndGeneric tag need ws res) /\
    label_pc (code B) (impl_symbol tag (name_text (fn_name f))) = Some pc /\
    fast_object w (fn_name f) = Some (tag,address_of (addr B) pc) /\
    line_at (addr B) (address_of (addr B) pc) = Some pc).
Lemma fast_word w B f b q : headers w B f b q -> honest w (rt B) ->
  function_lower w (fn_name f) = Some b -> variadic_func f = false ->
  exists pc, line_at (addr B) (address_of (addr B) pc) = Some pc /\
    forall u m, represents_memory w u m -> accessible S64 b u = true /\
      word_at u b = address_of (addr B) pc /\ accessible S64 (b+8) u = true /\
      word_at u (b+8) = address_of (addr B) q.
Proof.
  intros [Generic Fast] Honest Lower Fixed.
  destruct (Fast Fixed) as (tag & need & ws & res & pc & _ & _ & Row & Line).
  destruct (linked_fast _ _ Honest _ _ _ Row) as (p & g & Pin & _ & _ & Read).
  rewrite Lower in Pin. injection Pin as <-. exists pc. split; [exact Line|].
  intros u m H. destruct (Read u m H) as (Read0 & Word & _). exact (conj Read0 (conj Word (Generic u m H))).
Qed.
Definition target w (A:file) c := let f := call_function c in let s := call_machine c in
  let obj := get_reg S64 RSI s in
  function_lower w (fn_name f) = Some obj /\
  exists q, label_pc (code A) (call_label c) = Some q /\ headers w A f obj q /\
    exists pl, Abi.lower_function (Abi.module_symbols (program A)) f = Some pl /\
    exists rc, allocated_context (Abi.module_symbols (program A)) f pl = Some rc /\
      16 + stack_bytes (SelectHomes.stack_words f) + Z.max 0 (SelectRep.depth rc) <= stack_slack.

Definition packet_entry w md c site xs := let f := call_function c in
  let s := call_machine c in let m := call_memory c in let ys := call_arguments c in
  In (IFunc f) md /\ variadic_func f = false /\ BufferEntry.label f = Some (call_label c) /\
  BufferBody.body w md c /\ SelectRetained.preservation w md c /\
  SelectContext.static_link w md s (limit s) /\
  stack s mod 16 = 8 /\ stack s + 8 <= size_modulus S64 /\
  (exists thread, stack s <= stack thread /\ SelectRuntime.confined thread (lender c) (registered_frame w)) /\
  exists words K ro fr,
    BufferEntry.cells w (with_arguments c xs) K ro site ys words /\ packet_frame f (ys,xs) = Some fr /\
    backing (limit s - stack_slack) (Amd64AuditWorld.World s m ro (fun _ => CNone)) /\
    private_heap s K m ro (arrays_of s) s /\
    (forall x, reserved s x -> forall b obj, K b -> object_region b (m_regions m) = Some obj ->
      (x < Values.addr b - 16 \/ Z.max (Values.addr b) (r_end obj) <= x) /\ ~ in_array (arrays_of s) b obj x) /\
    caller_roots w K s m /\ cache_state w K m ro s /\ shadow_rules w s K m (arrays_of s) s /\
    protected_apart w s K m (arrays_of s) s /\ BufferBody.registration (registered_frame w) w c K ro.

Record laws (w:world) (md:Syntax.module) (c:function_call) : Prop := {
  fast_names : forall n g sig, local_fast md n g sig -> exists entry, fast_object w n = Some (sig,entry);
  imports : forall n, outside_name md n -> imported w n = true /\ exists b, function_lower w n = Some b;
  imported_values : forall n, Gimso.value_only_import md n ->
    (exists g flag obj, imported_data w n = Some (g,flag) /\
      object_region (global_id (payload_base g)) (m_regions (call_memory c)) = Some obj /\
      r_kind obj = GlobalData /\ r_life obj = Live) \/
    (imported w n = true /\ exists b, function_lower w n = Some b);
  scalar : forall v t m (K : oid -> Prop) ro arrays b obj a z value,
    represents_memory w v m -> heap_on K m ro arrays v -> K b -> object_region b (m_regions m) = Some obj ->
    r_life obj = Live -> Values.addr b <= a -> a + Z.of_nat (size_bytes z) <= r_end obj -> mapped t = mapped v ->
    (forall x, bytes t x = write_at z (bytes v) a value x) ->
    represents_memory w t (store_bytes m a (Z.of_nat (size_bytes z)) value) /\
    lock_state w (bytes t) (tls (call_machine c)) = lock_state w (bytes v) (tls (call_machine c));
  pointer : forall v t m (K : oid -> Prop) ro arrays b obj a p lw,
    represents_memory w v m -> heap_on K m ro arrays v -> K b -> object_region b (m_regions m) = Some obj ->
    r_life obj = Live -> pointer_position (Values.addr b) obj a -> arrays b <> 0 -> ro b = false ->
    access_res m a (Obj b) 8 Write 8 = Some ok -> home_lower w K m ro v lw (ptr_cap p) ->
    0 <= ptr_addr p < 2^64 -> mapped t = mapped v ->
    (forall x, bytes t x = write_at S64 (write_at S64 (bytes v) (arrays b + (a-Values.addr b)) lw) a (ptr_addr p) x) ->
    represents_memory w t (store_aux (store_bytes m a 8 (ptr_addr p)) a (ptr_cap p)) /\
    lock_state w (bytes t) (tls (call_machine c)) = lock_state w (bytes v) (tls (call_machine c))
}.
Definition fixed_buffer c := andb (BufferEntry.buffer c) (negb (PacketRoot.adapter c)).
Definition room md c := let s := call_machine c in let f := call_function c in
  forall pl rc, Abi.lower_function (Abi.module_symbols md) f = Some pl ->
    allocated_context (Abi.module_symbols md) f pl = Some rc ->
    Z.max (limit s - stack_slack) (SelectRep.depth rc) + 24 + stack_bytes (SelectHomes.stack_words f) <= stack s.
Definition fixed_ready w md c how := (laws w md c /\ room md c) /\ exists site xs,
  packet_entry w md c site xs /\ match how with
  | ordinary => True | packet ys raw => ys = call_arguments c /\ raw = xs end.
Definition source w md c how := match how with
  | ordinary => if fixed_buffer c then fixed_ready w md c ordinary else BufferedOrigin.source w md c ordinary
  | packet ys xs => packet_ready w md c ys xs end.
Definition entry w A c how := source w (program A) c how /\ (fixed_buffer c = true ->
  target w A c /\ match how with ordinary => True | packet _ _ => fixed_ready w (program A) c how end).
Lemma activation w A c how : entry w A c how -> fixed_buffer c = true ->
  target w A c /\ fixed_ready w (program A) c how.
Proof.
  intros [Src Target] B. destruct (Target B) as [T P]. split; [exact T|].
  destruct how; [unfold source in Src; now rewrite B in Src|exact P].
Qed.
Definition admission w A c := if fixed_buffer c then
  target w A c /\ laws w (program A) c /\ limit (call_machine c) <= stack (call_machine c) /\
  exists site xs, packet_entry w (program A) c site xs /\ fn_ret (call_function c) = Abi.result_ret (site_result site)
  else SelectRuntime.ready w (program A) c.

(** The fast entry remains available with its original premises. *)
Lemma fast_admission w A c : SelectRuntime.ready w (program A) c -> admission w A c.
Proof.
  intro Ready. pose proof (BufferedEvent.fixed _ _ _ Ready) as No.
  unfold buffered in No. apply Bool.orb_false_iff in No as [_ No].
  unfold admission,fixed_buffer. now rewrite No.
Qed.

(** A pointer takes two words. At least four words fit in registers
    when the packet fills all the available slots. *)
Lemma pop_bound f : (List.length (fn_params f) <= 32)%nat ->
  0 <= stack_bytes (SelectHomes.stack_words f) <= 480.
Proof.
  intro Count. assert (Width : forall ps, (List.length (Abi.fast_params ps) <= 2 * List.length ps)%nat).
  { unfold Abi.fast_params. induction ps as [|[k n] ps IH]; [easy|]. destruct k; cbn; lia. }
  specialize (Width (fn_params f)).
  pose proof (SelectVariadicDepth.spill_bound (map word_class (Abi.fast_params (fn_params f))) (form_short_regs Registers) 0 0 4
    ltac:(reflexivity) ltac:(lia)) as Bound. rewrite length_map in Bound.
  unfold SelectHomes.stack_words,typed_locations,stack_bytes,sixteen. set (hi := snd (fst (bank_locations _ _ _ _))) in *.
  assert (0 <= (hi+1)/2) by (apply Z.div_pos; lia).
  assert ((hi+1)/2 < 31) by (apply Z.div_lt_upper_bound; lia). lia.
Qed.
Lemma root_room w A c site xs : target w A c -> limit (call_machine c) <= stack (call_machine c) ->
  packet_entry w (program A) c site xs -> room (program A) c.
Proof.
  intros (_ & q & _ & _ & pl & Plan & rc & Ctx & Size) Limit
    (_ & _ & _ & _ & _ & _ & Align & _ & _ & ws & K & ro & fr & (Check & Enough & _) & _ & (Low & _) & _).
  unfold BufferEntry.check in Check. repeat rewrite andb_true_iff in Check. destruct Check as [[[[Count _] _] _] _].
  apply Nat.leb_le in Count. cbn [with_arguments call_function] in Enough.
  pose proof (pop_bound (call_function c) ltac:(lia)).
  intros p r P C. rewrite Plan in P. injection P as <-. rewrite Ctx in C. injection C as <-.
  pose proof (Z.div_mod (stack (call_machine c)) 16 ltac:(lia)). unfold stack_slack in *. lia.
Qed.
Lemma inner_room md c pl rc u : let f := call_function c in room md c ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  stack u + 16 + stack_bytes (SelectHomes.stack_words f) = stack (call_machine c) -> limit u = limit (call_machine c) ->
  limit u - stack_slack + 8 <= stack u /\ SelectRep.depth rc + 8 + 16 <= stack u + 16.
Proof. intros f R P C SP L. specialize (R _ _ P C). unfold f in *. lia. Qed.
Lemma initial w A c : admission w A c -> entry w A c ordinary.
Proof.
  unfold admission,entry,source. destruct (fixed_buffer c) eqn:B.
  - intros (Target & Laws & Limit & site & xs & Packet & _). split; [|auto].
    split; [exact (conj Laws (root_room _ _ _ _ _ Target Limit Packet))|]. exists site,xs. auto.
  - intro Ready. split; [|discriminate]. pose proof (BufferedEvent.fixed _ _ _ Ready) as No.
    unfold buffered in No. apply Bool.orb_false_iff in No as [No _]. cbn [BufferedOrigin.source]. now rewrite No.
Qed.
Lemma source_ok w md c site xs : packet_entry w md c site xs ->
  BufferedOrigin.source w md c (packet (call_arguments c) xs).
Proof.
  intros (Member & Fixed & Label & Body & Stable & _ & _ & _ & _ &
    words & K & ro & fr & Cells & Frame & _).
  unfold BufferedOrigin.source,packet_ready. rewrite Fixed.
  exact (conj Member (conj Label (conj eq_refl (conj Body (conj Stable
    (ex_intro _ site (ex_intro _ words (ex_intro _ K (ex_intro _ ro (ex_intro _ fr (conj Cells Frame))))))))))).
Qed.

Lemma erase w md c how : fixed_ready w md c how -> exists xs,
  BufferedOrigin.source w md c (packet (call_arguments c) xs) /\
  entry_frame how (call_function c) (call_arguments c) = call_frame (call_function c) (call_arguments c) /\
  forall E ge ir, reaches_from how E ge c ir <-> Gimso.ir_reaches E ge c ir.
Proof.
  intros (_ & site & xs & P & Tie). exists xs. split; [exact (source_ok _ _ _ _ _ P)|].
  pose proof (proj1 (proj2 P)) as Fixed. destruct how as [|ys raw]; [easy|].
  destruct Tie as [-> ->]. unfold reaches_from,Gimso.ir_reaches. cbn [entry_frame].
  unfold packet_frame,call_frame. rewrite Fixed. easy.
Qed.
