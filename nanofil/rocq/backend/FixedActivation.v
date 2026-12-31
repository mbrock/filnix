(** The caller selects either the fast entry or the public adapter of a
    fixed function. Only the adapter receives an argument packet. *)
From Stdlib Require Import List String ZArith Lia Bool.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64Procedure
  Amd64ProcedureLoop Amd64File Amd64AuditInterface Amd64AuditCompiler SelectRep SelectRuntime SelectTerms
  SelectCrossEdge SelectImport SelectRetained FunctionImage BufferedOrigin Amd64Step Amd64StaticUsesLines SelectFootprint SelectHeap.
From Backend Require BufferEntry BufferBody SelectContext SelectHomes SelectReturn SelectFramed
  SelectIndirectLink InitialCaps Gimso LinkedIR.
From Backend Require Import Amd64Published.
Import ListNotations.
Local Open Scope Z_scope.
From Backend Require PacketRoot BufferedEvent SelectVariadicDepth.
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

Definition entry w A c how := BufferedOrigin.source w (program A) c how /\ (fixed_buffer c = true ->
  target w A c /\ match how with ordinary => True | packet _ _ => fixed_ready w (program A) c how end).
Lemma activation w A c how : entry w A c how -> fixed_buffer c = true ->
  target w A c /\ fixed_ready w (program A) c how.
Proof.
  intros [Src Target] B. destruct (Target B) as [T P]. split; [exact T|].
  destruct how; [unfold BufferedOrigin.source in Src; now rewrite B in Src|exact P].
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
  packet_entry w (program A) c site xs -> BufferedOrigin.room (program A) c.
Proof.
  intros (_ & q & _ & _ & pl & Plan & rc & Ctx & Size) Limit
    (_ & _ & _ & _ & _ & _ & Align & _ & _ & ws & K & ro & fr & (Check & Enough & _) & _ & (Low & _) & _).
  unfold BufferEntry.check in Check. repeat rewrite andb_true_iff in Check. destruct Check as [[[[Count _] _] _] _].
  apply Nat.leb_le in Count. cbn [with_arguments call_function] in Enough.
  pose proof (pop_bound (call_function c) ltac:(lia)).
  intros p r P C. rewrite Plan in P. injection P as <-. rewrite Ctx in C. injection C as <-.
  pose proof (Z.div_mod (stack (call_machine c)) 16 ltac:(lia)). unfold stack_slack in *. lia.
Qed.
Lemma inner_room md c pl rc u : let f := call_function c in BufferedOrigin.room md c ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  stack u + 16 + stack_bytes (SelectHomes.stack_words f) = stack (call_machine c) -> limit u = limit (call_machine c) ->
  limit u - stack_slack + 8 <= stack u /\ SelectRep.depth rc + 8 + 16 <= stack u + 16.
Proof. intros f R P C SP L. specialize (R _ _ P C). unfold f in *. lia. Qed.
(** Both entry conventions reserve the local objects before the body runs. *)
Lemma locals w A c : admission w A c -> local_requirements w (program A) c.
Proof.
  unfold admission. destruct (fixed_buffer c); [|apply initial_locals].
  intros (_ & _ & _ & site & xs & (_ & _ & _ & Body & _) & _). exact (BufferBody.local _ _ _ Body).
Qed.
Lemma initial w A c : admission w A c -> entry w A c ordinary.
Proof.
  unfold admission,entry,BufferedOrigin.source. destruct (fixed_buffer c) eqn:B.
  - intros (Target & Laws & Limit & site & xs & Packet & _). split; [|auto].
    split; [exact (conj Laws (root_room _ _ _ _ _ Target Limit Packet))|]. exists site,xs. auto.
  - intro Ready. split; [|discriminate]. pose proof (BufferedEvent.fixed _ _ _ Ready) as No.
    unfold buffered in No. apply Bool.orb_false_iff in No as [No _]. cbn [BufferedOrigin.source]. now rewrite No.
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
