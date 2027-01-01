(** SetjmpReturn.v proves that a return takes the buffers of the ending
    frame away. It asks for a list of facts about the machine just before the
    exit, for example that the thread's top word names the running frame and
    that the callers' frames lie higher. The proof about whole runs already
    carries such facts from one instruction to the next. In this file we
    derive the list from them, so that a run does not have to show it again.

    One exit does more than remove its frame. A function can end with an
    exception while its caller waits for the result in memory. The compiled
    code then removes the frame first and stores one byte in the caller's
    memory afterwards. This store happens under the caller's list of frames,
    and it could change a word that the runtime reads when it looks for a
    buffer. We say which bytes the runtime reads, and we show what keeps the
    stored byte away from them. *)
From Stdlib Require Import String List ZArith Bool Lia Sorting.Sorted.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Jumps.
From Nanofil Require Validate.
From Backend Require Import Asm Plan Abi Layout EmitInst Emit Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Checks Amd64Flow Amd64Procedure Amd64ProcedureFlow Amd64StaticUsesLines Amd64Frame Amd64Layout Amd64SetjmpLayout Amd64SetjmpWrites Amd64SetjmpRestore.
From Backend Require SetjmpContract SelectRuntime SelectRep SelectStack SelectReturn SelectInv Located Fuse.
From Backend Require Import SetjmpSites SetjmpReturn.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Module J := SetjmpContract.
Module Rep := SelectRep.
Module Ret := SelectReturn.
Local Abbreviation rd s a := (read_at S64 (bytes s) a).

(** ## The machine just before the exit

    The proof about whole runs compares two machines. The first, s, is the
    machine at the function's entry. The second, u, is the machine now. The
    function keeps %rbp eight bytes below its return address, and it finds
    its own words from there. [at_exit] lists the words that the exit reads.
    It also says where the callers' frames lie. *)
Definition callers_high s u := forall q, linked_from u (Rep.top_link s s) q ->
  Rep.stack s + 8 <= q /\ (q+16 <= Rep.tls s \/ Rep.tls s + 24 <= q).
Record at_exit rc s u : Prop := {
  base_pointer : get_reg S64 RBP u = Rep.stack s - 8;
  own_thread : exists d, slot (rc_cx rc) KThread = Some d /\ 8 <= d <= Rep.depth rc /\ rd u (Rep.at_slot s d) = Rep.tls s;
  own_base : 8 <= cx_base (rc_cx rc) <= Rep.depth rc;
  own_parent : rd u (Rep.frame_link rc s) = Rep.top_link s s;
  own_top : rd u (top_word (Rep.tls s)) = Rep.frame_link rc s;
  own_return : rd u (Rep.stack s - 8) = get_reg S64 RBP s /\ rd u (Rep.stack s) = Ret.caller_pc s;
  own_area : Ret.exit_area rc s u;
  own_callers : callers_high s u
}.

(** The invariant of the whole run gives all of it. [Rep.frame] describes
    the words of the running frame, [Ret.exit_area] describes its memory and
    [SelectInv.callers_linked] describes the frames above. *)
Lemma linked_high w outer s u : SelectInv.callers_linked w outer s u -> callers_high s u.
Proof. intros L q [o C]. destruct (L q o C) as (A & B & _). auto. Qed.
Theorem invariant_exit w outer rc s u : rc_framed rc = true -> Rep.frame rc s u -> Ret.exit_area rc s u ->
  SelectInv.callers_linked w outer s u -> at_exit rc s u.
Proof.
  intros Framed Frame Area Links. destruct (Ret.exit_link _ _ _ Area Framed) as (Base & d & Slot & Range).
  pose proof Frame as (BP & _ & _ & _ & Words). constructor; try assumption.
  - exists d. split; [exact Slot|]. split; [exact Range|]. apply Words. right; right; left. now exists d.
  - exact (SelectStack.frame_parent _ _ _ Frame Framed).
  - pose proof (SelectStack.frame_top _ _ _ Frame) as Top. rewrite Framed in Top. exact Top.
  - split; apply Words; [right; left|left]; auto.
  - exact (linked_high _ _ _ _ Links).
Qed.

(** The same facts follow from the record [SelectInv.active_frame], which the
    proof about whole runs keeps at each of its stops. The record allows any
    function, and so does this theorem. The proof that keeps the record from
    step to step does not cover functions that call [setjmp] yet. *)
Section Invariant.
Context (w : SelectRuntime.world) (md : Syntax.module) (outputs : list (list (list line)))
  {rt : linkage} (a : Amd64File.addresses rt (Amd64AuditCompiler.output_lines outputs)).
Theorem active_exit c s l u p rc : SelectInv.active_frame w md outputs a c s l u ->
  let f := Located.lf_fn (Located.lc_frame l) in let sy := module_symbols md in
  lower_function sy f = Some p -> allocated_context sy f p = Some rc -> rc_framed rc = true -> at_exit rc s u.
Proof.
  intros State f sy Low Chosen Framed. destruct State as [(pl & rc' & P & C & Body) _ Area _ _ Links _ _ _ _].
  fold sy f in P,C. assert (pl = p) as -> by congruence. assert (rc' = rc) as -> by congruence.
  eapply invariant_exit; [exact Framed|exact (Rep.body_frame _ _ _ _ _ Body)| |exact Links].
  exact (Area p rc Low Chosen).
Qed.
End Invariant.

(** ## The frame leaves the list

    The exit loads the thread, loads the parent's address from the frame and
    stores it in the top word. SetjmpReturn.v follows these instructions for
    a function that calls [setjmp]. The facts of [at_exit] are enough to
    follow them in every function with a frame record, whether or not it
    calls [setjmp]. *)
Definition unlinked s u := set_bytes (write_at S64 (bytes u) (top_word (Rep.tls s)) (Rep.top_link s s)) u.
Lemma unlinked_word s u : rd (unlinked s u) (top_word (Rep.tls s)) = Rep.top_link s s.
Proof. cbn [unlinked set_bytes bytes]. rewrite read_write_at_same. apply wrap_small,read_at_range. Qed.
Lemma unlinked_only s u : only_top (Rep.tls s) u (unlinked s u).
Proof. intros x X. cbn [unlinked set_bytes bytes]. apply write_bytes_outside. change (x < top_word (Rep.tls s) \/ top_word (Rep.tls s) + 8 <= x). exact X. Qed.
Lemma top_pop rt hs rc s u : rc_framed rc = true -> at_exit rc s u ->
  exists t, run_flow rt hs (rframe_pop rc) u = Some (None,t,[]) /\ get_reg S64 RBP t = Rep.stack s - 8 /\ mapped t = mapped u /\
    bytes t = bytes (unlinked s u).
Proof.
  intros Framed [BP (d & Slot & Range & Thread) Base Par Top _ Area _].
  pose proof (Ret.exit_low _ _ _ Area) as Low. pose proof (Ret.exit_thread _ _ _ Area) as Room.
  pose proof (Ret.exit_map _ _ _ Area) as Open. pose proof (Ret.exit_disp _ _ _ Area) as Fit. apply fits_signed_iff in Fit.
  pose proof (get_reg_range S64 RBP u) as Rb. rewrite BP in Rb. pose proof (get_reg_range S64 RDI s) as Rt. change (get_reg S64 RDI s) with (Rep.tls s) in Rt.
  assert (Fits : forall x, 8 <= x <= Rep.depth rc -> fits_signed S32 (- x) = true) by (intros x X; apply fits_signed_iff; lia).
  assert (Ea : forall v x, get_reg S64 RBP v = Rep.stack s - 8 -> 8 <= x <= Rep.depth rc -> effective_address (mkAddress RBP (- x)) v = Rep.at_slot s x).
  { intros v x E X. unfold effective_address. cbn [address_base address_displacement]. rewrite E. unfold Rep.at_slot. rewrite wrap_small; lia. }
  assert (Ok : forall x, 8 <= x <= Rep.depth rc -> accessible S64 (Rep.at_slot s x) u = true).
  { intros x X. apply Open. left. unfold Rep.at_slot. lia. }
  set (b := Rep.frame_link rc s) in *. set (v1 := set_reg S64 RSI (Rep.tls s) u). set (v2 := set_reg S64 RDI (Rep.top_link s s) v1).
  assert (B1 : get_reg S64 RBP v1 = Rep.stack s - 8) by (unfold v1; rewrite get_set_reg_other by discriminate; exact BP).
  assert (Par2 : get_reg S64 RDI v2 = Rep.top_link s s) by (unfold v2; rewrite get_set_reg_same by reflexivity; apply wrap_small,read_at_range).
  assert (Dst : effective_address (mkAddress RSI 16) v2 = top_word (Rep.tls s)).
  { unfold effective_address. cbn [address_base address_displacement].
    assert (E : get_reg S64 RSI v2 = Rep.tls s) by (unfold v2,v1; rewrite get_set_reg_other by discriminate; rewrite get_set_reg_same by reflexivity; apply wrap_small; exact Rt).
    rewrite E. apply wrap_small. unfold top_word. lia. }
  exists (set_bytes (write_at S64 (bytes u) (top_word (Rep.tls s)) (Rep.top_link s s)) v2). split; [|split; [|split; reflexivity]].
  - unfold rframe_pop. rewrite Framed. unfold frame_pop,slot_load,with_slot. rewrite Slot. unfold run_flow. cbn [app forward].
    rewrite (SetjmpReturn.load_step rt _ (- d) "rsi" RSI u (Rep.at_slot s d) (or_introl (conj eq_refl eq_refl)) (Fits d Range) (Ea u d BP Range) (Ok d Range)).
    rewrite Thread. fold v1. cbn [record_calls].
    rewrite (SetjmpReturn.load_step rt _ (- cx_base (rc_cx rc)) "rdi" RDI v1 b (or_intror (conj eq_refl eq_refl)) (Fits _ Base) (Ea v1 _ B1 Base) (Ok _ Base)).
    change (rd v1 b) with (rd u b). rewrite Par. fold v2.
    rewrite (SetjmpReturn.top_store rt _ v2 (top_word (Rep.tls s)) Dst (Open _ (or_intror eq_refl))). rewrite Par2. reflexivity.
  - change (get_reg S64 RBP v2 = Rep.stack s - 8). unfold v2. rewrite get_set_reg_other by discriminate. exact B1.
Qed.

(** The law [chain_law] turns the change of the top word into a change of
    the registry. The frame that ends loses its buffers, and no other frame
    does. We ask the law only about lists above the stack limit, because
    every frame that the exit can see lies there. *)
Theorem frame_departs w ground rc s u t p : chain_law w (Rep.tls s) ground -> ground <= Rep.limit s ->
  at_exit rc s u -> at_frame p = Rep.frame_link rc s ->
  bytes t = bytes (unlinked s u) -> departed w u t p /\ grounded ground t (Rep.tls s).
Proof.
  intros Law Lim [_ _ Base Par Top _ Area High] At Same.
  assert (Pop : rd t (top_word (Rep.tls s)) = Rep.top_link s s) by (rewrite Same; apply unlinked_word).
  assert (Only : only_top (Rep.tls s) u t) by (intros x X; rewrite Same; now apply unlinked_only).
  pose proof (Ret.exit_low _ _ _ Area) as Low. pose proof (Ret.exit_limit _ _ _ Area) as Above.
  unfold Rep.frame_link,Rep.at_slot in *.
  eapply unlinked_departs; [exact Law|lia|lia|exact (eq_trans Top (eq_sym At))| |exact Only|].
  - rewrite At. exact (eq_trans Pop (eq_sym Par)).
  - intros q Q. rewrite At in Q. change (linked_from u (rd u (Rep.stack s - 8 - cx_base (rc_cx rc))) q) in Q. rewrite Par in Q. destruct (High q Q) as [H A]. split; [lia|unfold top_word; lia].
Qed.

(** A function with a frame record reaches its exit, and its own table stands
    first. The instructions run, and afterwards the match holds for the
    callers. The function may have any table, and the empty one is allowed. *)
Theorem framed_return w ground rest a p rs rt hs rc s u : chain_law w (Rep.tls s) ground -> ground <= Rep.limit s ->
  rc_framed rc = true -> at_exit rc s u -> at_frame p = Rep.frame_link rc s ->
  mirrors w (Rep.tls s) rest ((a,p)::rs) u ->
  exists t, run_flow rt hs (rframe_pop rc) u = Some (None,t,[]) /\ departed w u t p /\ mirrors w (Rep.tls s) rest rs t /\
    forall v, bytes v = bytes t -> mirrors w (Rep.tls s) rest rs v.
Proof.
  intros Law Lim Framed Exit At M. destruct (top_pop rt hs rc s u Framed Exit) as (t & Run & _ & _ & Mem).
  destruct (frame_departs _ _ _ _ _ _ _ Law Lim Exit At Mem) as [Gone High].
  pose proof (mirrors_return _ _ _ _ _ _ _ _ Gone M) as N. exists t. split; [exact Run|]. split; [exact Gone|]. split; [exact N|].
  intros v Same. exact (mirrors_quiet _ _ _ _ _ _ (memory_decides _ _ _ _ _ Law High Same) N).
Qed.

(** The optimizer gives some functions no frame record. Such a function never
    calls [setjmp], so its table is empty, and its exit does not touch the
    list. *)
Theorem unframed_return w ow outer ground rest p rs rt hs rc s u : chain_law w (Rep.tls s) ground -> ground <= Rep.limit s ->
  rc_framed rc = false -> Rep.frame rc s u -> Ret.exit_area rc s u -> SelectInv.callers_linked ow outer s u ->
  mirrors w (Rep.tls s) rest (([],p)::rs) u ->
  run_flow rt hs (rframe_pop rc) u = Some (None,u,[]) /\ forall v, bytes v = bytes u -> mirrors w (Rep.tls s) rest rs v.
Proof.
  intros Law Lim Plain Frame Area Links M. split; [unfold rframe_pop; rewrite Plain; reflexivity|]. intros v Same.
  pose proof (SelectStack.frame_top _ _ _ Frame) as Top. rewrite Plain in Top.
  assert (High : grounded ground u (Rep.tls s)).
  { intros q Q. unfold on_list in Q. change (linked_from u (Rep.top_link s u) q) in Q. rewrite Top in Q.
    apply (linked_high _ _ _ _ Links) in Q as [Q _]. pose proof (Ret.exit_limit _ _ _ Area). pose proof (Ret.exit_nonneg _ _ _ Area). unfold Rep.at_slot in *. lia. }
  exact (mirrors_drop _ _ _ _ _ _ _ (memory_decides _ _ _ _ _ Law High Same) M).
Qed.

(** ## The bytes that the runtime reads

    Some exits store one byte after the frame has left the list. The law
    [chain_law] cannot answer for this store, because it speaks only about
    the top word. We need to know which bytes the runtime reads when it looks
    for a buffer.

    The function [filc_native_zlongjmp] starts at the top word. At each frame
    it reads the link, the address of the function's description and the
    counts in that description. The counts tell it which cells of the frame
    are hidden, and it compares each hidden cell with the address of the
    buffer. Then it reads the buffer. A world may also describe a registered
    buffer by the values in its snapshot, so the snapshot belongs to the set
    as well. *)
Definition counted v q off := read_at S32 (bytes v) (rd v (rd v (q+8)) + off).
Definition described_at v q x := let o := rd v (q+8) in let i := rd v o in o <= x < o+8 \/ i+16 <= x < i+20 \/ i+36 <= x < i+44.
Definition looked_at v q x := q <= x < q+16 \/ described_at v q x \/
  exists n, 0 <= n /\ counted v q 16 - counted v q 36 <= n < counted v q 16 /\ q+16+8*n <= x < q+24+8*n.
(** A frame can name a buffer that a world does not register, for example
    because a word in the buffer is wrong. A store that repairs the word
    would register it, so the set contains such buffers too. *)
Definition offered v thr z := on_list v thr (J.owner z) /\ J.layout_ok v z /\
  rd v (J.slot z) = addr (J.ident z) /\ rd v (J.slot z) <> 0.
Definition in_snapshot z x := exists n, (n < List.length (J.payload z))%nat /\ J.inside (J.snap z + 8*Z.of_nat n) x.
Definition watched w thr v x := J.inside (top_word thr) x \/ SelectRuntime.metadata (J.base w) x \/
  (exists q, on_list v thr q /\ looked_at v q x) \/
  (exists z, (J.registered w v z \/ offered v thr z) /\ J.private_buffer w z x) \/
  (exists z, J.registered w v z /\ in_snapshot z x).
(** This is a second promise about the runtime, and it is separate from
    [chain_law]. A store that changes none of these bytes leaves every buffer
    registered or unregistered as it was.

    The runtime can also meet a frame whose description belongs to inlined
    code. It then follows further pointers, which our set does not contain.
    We therefore ask for the promise only when the table of descriptions
    lists every frame. The invariant of the run proves that it does. *)
Definition frames_listed w v thr := forall q, on_list v thr q -> SelectRuntime.listed (J.base w) (rd v (q+8)) (rd v (rd v (q+8))).
Definition search_law w thr := forall v t, frames_listed w v thr -> (forall x, watched w thr v x -> bytes t x = bytes v x) -> J.preserved w v t.

(** ## The caller's space for a result

    A caller reserves space on its stack before it makes a call with a large
    result. The space lies above the return address and below the caller's
    own frame. The called function gets the address and stores there.

    [caller_space] says that a set of bytes stays away from everything that
    the runtime reads. The first five fields are facts about the stack and
    the thread. The last two say that no buffer and no snapshot lies in
    the reserved space. *)
Record caller_space w s v (W : Z -> Prop) : Prop := {
  space_above : forall x, W x -> Rep.stack s + 8 <= x;
  space_thread : forall x, W x -> x < Rep.tls s \/ Rep.tls s + 24 <= x;
  space_tables : forall x, W x -> ~ SelectRuntime.metadata (J.base w) x;
  space_frames : forall x q, W x -> on_list v (Rep.tls s) q -> x < q \/ q + 16 + 8*Z.max 0 (counted v q 16) <= x;
  space_listed : frames_listed w v (Rep.tls s);
  space_buffers : forall x z, W x -> J.registered w v z \/ offered v (Rep.tls s) z -> ~ J.private_buffer w z x;
  space_snapshots : forall x z, W x -> J.registered w v z -> ~ in_snapshot z x
}.
Lemma space_unwatched w s v W : caller_space w s v W -> forall x, W x -> ~ watched w (Rep.tls s) v x.
Proof.
  intros [_ Th Tab Fr Or Bu Sn] x X [T|[M|[(q & Q & L)|[(z & Z & B)|(z & Z & S)]]]].
  - specialize (Th x X). unfold J.inside,top_word in T. lia.
  - exact (Tab x X M).
  - specialize (Fr x q X Q). destruct L as [L|[L|(n & N & C & L)]]; [lia| |lia].
    apply (Tab x X). right. left. exists (rd v (q+8)),(rd v (rd v (q+8))). split; [exact (Or q Q)|exact L].
  - exact (Bu x z X Z B).
  - exact (Sn x z X Z S).
Qed.
Theorem space_keeps w s v t W : search_law w (Rep.tls s) -> caller_space w s v W ->
  (forall x, ~ W x -> bytes t x = bytes v x) -> J.preserved w v t.
Proof. intros Law Space Only. apply Law; [exact (space_listed _ _ _ _ Space)|]. intros x X. apply Only. intro In0. exact (space_unwatched _ _ _ _ Space x In0 X). Qed.

(** A call inside the file can prove the first five fields. The caller's
    space then lies in the stack that the outermost caller lent to the file.
    The thread, the tables and the frame records all stay out of that part,
    and the links of the frames only go up. *)
Lemma unlinked_list s u : callers_high s u ->
  forall q, on_list (unlinked s u) (Rep.tls s) q <-> linked_from u (Rep.top_link s s) q.
Proof.
  intros High q. unfold on_list. change (J.rd (unlinked s u) (top_word (Rep.tls s))) with (rd (unlinked s u) (top_word (Rep.tls s))).
  rewrite unlinked_word. symmetry. apply linked_moves. intros a A. apply High in A as [_ A].
  split; apply read_at_agree; intros i I; change (0 <= i < 8) in I; apply unlinked_only; unfold top_word; lia.
Qed.
Lemma chain_origin v h q o : SelectRuntime.frame_chain v h (rd v (h+8)) q o -> o = rd v (q+8).
Proof. intro C. destruct C; reflexivity. Qed.
Lemma tables_still ow outer s u : SelectInv.callers_linked ow outer s u ->
  (forall x, SelectRuntime.metadata ow x -> x < Rep.tls s \/ Rep.tls s + 24 <= x) ->
  forall q, on_list (unlinked s u) (Rep.tls s) q -> SelectRuntime.listed ow (rd (unlinked s u) (q+8)) (rd (unlinked s u) (rd (unlinked s u) (q+8))).
Proof.
  intros Links Off q Q. pose proof (linked_high _ _ _ _ Links) as High. apply (unlinked_list _ _ High) in Q.
  pose proof (proj2 (High q Q)) as Apart. destruct Q as [o C]. pose proof (chain_origin _ _ _ _ C) as ->.
  destruct (Links _ _ C) as (_ & _ & In0 & _). change (SelectRuntime.word_at u (rd u (q+8))) with (rd u (rd u (q+8))) in In0.
  assert (Same : forall a, a+8 <= Rep.tls s + 16 \/ Rep.tls s + 24 <= a -> rd (unlinked s u) a = rd u a).
  { intros a A. apply read_at_agree. intros i I. change (0 <= i < 8) in I. apply unlinked_only. unfold top_word. lia. }
  rewrite (Same (q+8)) by lia.
  assert (Away : forall i, 0 <= i < 8 -> rd u (q+8) + i < Rep.tls s \/ Rep.tls s + 24 <= rd u (q+8) + i).
  { intros i I. apply Off. right. left. exists (rd u (q+8)),(rd u (rd u (q+8))). split; [exact In0|left; lia]. }
  rewrite Same; [exact In0|]. pose proof (Away 0 ltac:(lia)). pose proof (Away 7 ltac:(lia)). lia.
Qed.
Theorem inner_space w md c s u (W : Z -> Prop) : SelectRuntime.ready (J.base w) md c ->
  let outer := SelectTerms.call_machine c in
  SelectInv.callers_linked (J.base w) outer s u -> Rep.tls s = Rep.tls outer -> Rep.limit s = Rep.limit outer ->
  Rep.limit s <= Rep.stack s + 8 + Rep.stack_slack ->
  (Rep.tls s + 24 <= Rep.stack s + 8 \/ Rep.stack outer + 8 <= Rep.tls s) ->
  (forall x, W x -> Rep.stack s + 8 <= x < Rep.stack outer + 8) ->
  (forall x, W x -> Rep.top_link s s <> 0 -> x < Rep.top_link s s) ->
  (forall x z, W x -> J.registered w (unlinked s u) z \/ offered (unlinked s u) (Rep.tls s) z -> ~ J.private_buffer w z x) ->
  (forall x z, W x -> J.registered w (unlinked s u) z -> ~ in_snapshot z x) ->
  caller_space w s (unlinked s u) W.
Proof.
  intros Ready outer Links Th Lim Lo Apart Within Below Buffers Snaps.
  pose proof (proj2 (proj2 (SelectRuntime.initial_origins _ _ _ Ready))) as Tables. fold outer in Tables.
  assert (Off : forall x, SelectRuntime.metadata (J.base w) x -> x < Rep.tls s \/ Rep.tls s + 24 <= x).
  { intros x X. apply Tables in X as [_ X]. unfold Rep.reserved in X. lia. }
  pose proof (linked_high _ _ _ _ Links) as High.
  assert (Tab : forall x, W x -> ~ SelectRuntime.metadata (J.base w) x).
  { intros x X M. apply Tables in M as [_ M]. apply Within in X. apply M. unfold Rep.reserved. left. lia. }
  constructor; try assumption.
  - intros x X. apply Within in X. lia.
  - intros x X. apply Within in X. lia.
  - intros x q X Q. left. apply (unlinked_list _ _ High) in Q. destruct Q as [o C].
    induction C as [Nz|q o C IH Nz]; [exact (Below x X Nz)|].
    destruct (Links _ _ C) as (_ & _ & _ & _ & Up). specialize (Up Nz). apply Within in X. unfold outer in *. lia.
  - exact (tables_still _ _ _ _ Links Off).
Qed.

(** ## An exception that returns

    The exit for an exception sets a flag for the caller. When the result
    comes back in registers, the flag goes into %al and memory stays as it
    is. Otherwise the function loads the address of the caller's space from
    its own frame and stores the flag there. We follow the whole exit down to
    the return instruction. *)
(** Every exit ends with the same two instructions, if the function has no
    registers to restore. They read the saved %rbp and the return address from
    the frame and change no memory. We can attach them to any straight piece
    of code that leaves the two words alone. *)
Lemma leave_frame rt hs pre rc s u t : Forall shared_line pre -> forward rt hs pre None u = Some (None,t,[]) ->
  get_reg S64 RBP t = Rep.stack s - 8 -> mapped t = mapped u -> Ret.exit_area rc s u ->
  (forall x, Rep.stack s - 8 <= x < Rep.stack s + 8 -> bytes t x = bytes u x) ->
  rd u (Rep.stack s - 8) = get_reg S64 RBP s -> rd u (Rep.stack s) = Ret.caller_pc s ->
  exists v events, run_from rt hs (pre ++ leave_ret) 0 None u = Some (Returned (Ret.caller_pc s),v,events) /\
    Rep.stack v = wrap S64 (Rep.stack s + 8) /\ get_reg S64 RBP v = get_reg S64 RBP s /\ bytes v = bytes t /\
    get_reg S8 RAX v = get_reg S8 RAX t.
Proof.
  intros Shared Run BP Map Area Keep Old Back. pose proof (Ret.exit_low _ _ _ Area) as Low. pose proof (Ret.exit_nonneg _ _ _ Area) as Pos.
  pose proof (get_reg_range S64 RSP s) as Rsp. change (get_reg S64 RSP s) with (Rep.stack s) in Rsp.
  destruct (forward_procedure rt hs _ None u None t 0 Shared Run) as (events & [_ Go] & _).
  set (final := set_reg S64 RSP (wrap S64 (Rep.stack s - 8 + 8) + 8) (set_reg S64 RSP (Rep.stack s - 8 + 8) (set_reg S64 RBP (rd t (Rep.stack s - 8)) t))).
  exists final. eexists. unfold leave_ret. rewrite Go,(leave_and_return rt _ [] _ t),BP.
  assert (Rs : wrap S64 (Rep.stack s - 8 + 8) = Rep.stack s) by (rewrite wrap_small; lia).
  assert (Ac : forall q, q = Rep.stack s - 8 \/ q = Rep.stack s -> accessible S64 q t = true).
  { intros q Q. unfold accessible. rewrite Map. apply (Ret.exit_map _ _ _ Area). left. unfold Rep.at_slot. lia. }
  assert (Wd : forall q, q = Rep.stack s - 8 \/ q = Rep.stack s -> rd t q = rd u q).
  { intros q Q. apply read_at_agree. intros i I. change (0 <= i < 8) in I. apply Keep. lia. }
  rewrite Rs,(Ac _ (or_introl eq_refl)),(Ac _ (or_intror eq_refl)). cbn [andb prepend_trace]. rewrite (Wd _ (or_intror eq_refl)),Back.
  split; [subst final; rewrite Rs; reflexivity|]. split; [|split; [|split]].
  - subst final. unfold Rep.stack at 1. rewrite get_set_reg_same by reflexivity. now rewrite Rs.
  - subst final. rewrite !get_set_reg_other by discriminate. rewrite get_set_reg_same by reflexivity. rewrite (Wd _ (or_introl eq_refl)),Old. unfold get_reg. apply wrap_wrap.
  - reflexivity.
  - subst final. now rewrite !get_set_reg_other by discriminate.
Qed.

Definition returns_at rc s u b := exists o, slot (rc_cx rc) KRetbuf = Some o /\ 8 <= o <= Rep.depth rc /\ rd u (Rep.at_slot s o) = b.
Definition exception_mark ret := match ret with
  | Registers => [ins "mov" "b" [imm 1; reg "al"]]
  | Buffer _ => [ins "mov" "b" [imm 1; mem 0 "rax"]] end.
Definition flag_space w ret rc s u b := match ret with
  | Registers => True
  | Buffer _ => search_law w (Rep.tls s) /\ returns_at rc s u b /\ accessible S8 b u = true /\
      caller_space w s (unlinked s u) (eq b) end.
Theorem exception_exit w ground rest a p rs rt hs rc ret s u b : chain_law w (Rep.tls s) ground -> ground <= Rep.limit s ->
  rc_framed rc = true -> rc_saves rc = [] -> at_exit rc s u -> at_frame p = Rep.frame_link rc s ->
  mirrors w (Rep.tls s) rest ((a,p)::rs) u -> flag_space w ret rc s u b ->
  exists t events, run_from rt hs (rexc_exit_lines rc ret) 0 None u = Some (Returned (Ret.caller_pc s),t,events) /\
    Rep.stack t = wrap S64 (Rep.stack s + 8) /\ get_reg S64 RBP t = get_reg S64 RBP s /\
    match ret with Registers => get_reg S8 RAX t = 1 | Buffer _ => bytes t b = 1 end /\
    (forall x, match ret with Registers => True | Buffer _ => x <> b end -> bytes t x = bytes (unlinked s u) x) /\
    mirrors w (Rep.tls s) rest rs t.
Proof.
  intros Law Lim Framed Saves Exit At M Flag. pose proof (own_area _ _ _ Exit) as Area. pose proof (own_return _ _ _ Exit) as [Old Back].
  destruct (framed_return w ground rest a p rs rt hs rc s u Law Lim Framed Exit At M) as (t1 & Run & _ & _ & Any).
  destruct (top_pop rt hs rc s u Framed Exit) as (t1' & Run' & BP & Map & Mem). assert (t1' = t1) as -> by congruence. clear Run'.
  assert (MU : mirrors w (Rep.tls s) rest rs (unlinked s u)) by (apply Any; now symmetry).
  pose proof (Ret.exit_map _ _ _ Area) as Open. pose proof (Ret.exit_low _ _ _ Area) as Low. pose proof (Ret.exit_nonneg _ _ _ Area) as Pos.
  pose proof (Ret.exit_apart _ _ _ Area) as Apart. pose proof (get_reg_range S64 RSP s) as Rsp. change (get_reg S64 RSP s) with (Rep.stack s) in Rsp.
  set (mid := match ret with Registers => [] | Buffer _ => slot_load (rc_cx rc) KRetbuf "rax" end ++ exception_mark ret).
  assert (Shape : rexc_exit_lines rc ret = (rframe_pop rc ++ mid) ++ leave_ret).
  { unfold rexc_exit_lines,rleave_ret,mid,exception_mark. rewrite Saves. destruct ret; cbn [callee_save_restores map]; rewrite <- !app_assoc; reflexivity. }
  assert (Middle : exists t, forward rt (advance hs (rframe_pop rc)) mid None t1 = Some (None,t,[]) /\ get_reg S64 RBP t = Rep.stack s - 8 /\ mapped t = mapped u /\
    match ret with Registers => get_reg S8 RAX t = 1 | Buffer _ => bytes t b = 1 end /\
    (forall x, match ret with Registers => True | Buffer _ => x <> b end -> bytes t x = bytes (unlinked s u) x) /\
    (forall x, Rep.stack s - 8 <= x < Rep.stack s + 8 -> bytes t x = bytes (unlinked s u) x) /\
    (forall v, bytes v = bytes t -> mirrors w (Rep.tls s) rest rs v)).
  { destruct ret as [|n].
    - exists (set_reg S8 RAX 1 t1). split; [reflexivity|]. split; [rewrite get_set_reg_other by discriminate; exact BP|]. split; [exact Map|].
      split; [rewrite get_set_reg_same by reflexivity; reflexivity|]. cbn [set_reg bytes]. rewrite Mem.
      split; [reflexivity|]. split; [reflexivity|]. intros v V. apply Any. rewrite Mem. exact V.
    - destruct Flag as (Search & (o & Slot & Range & Word) & Ok & Space).
      pose proof (Ret.exit_disp _ _ _ Area) as Fit. apply fits_signed_iff in Fit.
      assert (Hi : Rep.stack s + 8 <= b) by (apply (space_above _ _ _ _ Space); reflexivity).
      assert (Cell : rd t1 (Rep.at_slot s o) = b).
      { rewrite <- Word. apply read_at_agree. intros i I. change (0 <= i < 8) in I. rewrite Mem. apply unlinked_only. unfold top_word,Rep.at_slot in *. lia. }
      assert (Rb : 0 <= b < size_modulus S64) by (rewrite <- Cell; apply read_at_range).
      set (t2 := set_reg S64 RAX b t1).
      assert (Ax : effective_address (mkAddress RAX 0) t2 = b).
      { unfold effective_address. cbn [address_base address_displacement]. unfold t2. rewrite get_set_reg_same by reflexivity. rewrite (wrap_small S64 b Rb),Z.add_0_r. now apply wrap_small. }
      assert (Ok2 : accessible S8 b t2 = true) by (unfold accessible in *; cbn [t2 set_reg mapped]; now rewrite Map).
      set (t := set_bytes (write_at S8 (bytes t2) b 1) t2). exists t.
      assert (Out : forall x, x <> b -> bytes t x = bytes (unlinked s u) x).
      { intros x X. rewrite <- Mem. cbn [t set_bytes bytes]. apply write_bytes_outside. change (x < b \/ b + 1 <= x). lia. }
      split; [|split; [|split; [exact Map|split; [|split; [exact Out|split]]]]].
      + unfold mid,exception_mark,slot_load,with_slot. rewrite Slot. cbn [app forward].
        assert (Ea : effective_address (mkAddress RBP (- o)) t1 = Rep.at_slot s o).
        { unfold effective_address. cbn [address_base address_displacement]. rewrite BP. unfold Rep.at_slot. rewrite wrap_small; lia. }
        assert (Acc : accessible S64 (Rep.at_slot s o) t1 = true).
        { unfold accessible. rewrite Map. apply Open. left. unfold Rep.at_slot. lia. }
        assert (Load : forall h, flow_step rt h (ins "mov" "q" [mem (- o) "rbp"; reg "rax"]) t1 = Some (None,t2,[])).
        { intro h. assert (D : forall k, fits_signed S32 k = true -> decode_line (ins "mov" "q" [mem k "rbp"; reg "rax"]) = Some (ILoad S64 (mkAddress RBP k) RAX))
            by (intros k K; lazy -[fits_signed]; now rewrite K).
          unfold flow_step. cbn [check_step ins]. rewrite (D (- o)) by (apply fits_signed_iff; lia). cbn [step]. rewrite Ea,Acc,Cell. reflexivity. }
        assert (Store : forall h, flow_step rt h (ins "mov" "b" [imm 1; mem 0 "rax"]) t2 = Some (None,t,[])).
        { intro h. change (flow_step rt h (ins "mov" "b" [imm 1; mem 0 "rax"]) t2) with
            (let q := effective_address (mkAddress RAX 0) t2 in if immediate_fits S8 1 && accessible S8 q t2 then Some (None : option string,set_bytes (write_at S8 (bytes t2) q 1) t2,[] : calls) else None).
          cbv zeta. rewrite Ax,Ok2. reflexivity. }
        rewrite Load. cbn [record_calls]. rewrite Store. reflexivity.
      + change (get_reg S64 RBP t2 = Rep.stack s - 8). unfold t2. rewrite get_set_reg_other by discriminate. exact BP.
      + cbn [t set_bytes bytes]. change (write_bytes 1 (bytes t2) b 1 b = 1). unfold write_bytes.
        rewrite (proj2 (Z.leb_le b b)),(proj2 (Z.ltb_lt b (b+1))),Z.sub_diag by lia. reflexivity.
      + intros x X. apply Out. lia.
      + intros v V. refine (mirrors_quiet _ _ _ _ _ _ (space_keeps _ _ _ _ _ Search Space _) MU). intros x X. rewrite V. apply Out. congruence. }
  destruct Middle as (t & Mid & BPt & Mapt & Mark & Bytes & Keep & N).
  assert (Whole : forward rt hs (rframe_pop rc ++ mid) None u = Some (None,t,[])).
  { rewrite forward_app. unfold run_flow in Run. rewrite Run,Mid. reflexivity. }
  assert (Shared : Forall shared_line (rframe_pop rc ++ mid)).
  { unfold mid,exception_mark,rframe_pop,frame_pop,slot_load,with_slot. rewrite Framed.
    destruct (slot (rc_cx rc) KThread); destruct ret; [| | |]; try destruct (slot (rc_cx rc) KRetbuf); cbn [app todo]; repeat constructor; intros rt' h' s'; reflexivity. }
  assert (Same : forall x, Rep.stack s - 8 <= x < Rep.stack s + 8 -> bytes t x = bytes u x).
  { intros x X. rewrite Keep by exact X. apply unlinked_only. unfold top_word,Rep.at_slot in *. lia. }
  destruct (leave_frame _ _ _ _ _ _ _ Shared Whole BPt Mapt Area Same Old Back) as (v & events & Go & Sp & Bp & Mv & Ax).
  exists v,events. rewrite Shape. split; [exact Go|]. split; [exact Sp|]. split; [exact Bp|].
  split; [destruct ret; [now rewrite Ax|now rewrite Mv]|]. split; [intros x X; rewrite Mv; now apply Bytes|exact (N v Mv)].
Qed.

(** ## A compiled function that calls [setjmp]

    We collect the results for the functions that matter here. The compiler
    gives such a function a frame record and no registers to restore, and a
    function with a large result has a cell for the caller's address. The
    remaining premises are the two laws of the runtime, the invariant of the
    run and the caller's space. *)
Section Compiled.
Variables (md : module) (sy : symbols) (f : func) (p : plan) (d : name) (rc : rctx).
Hypothesis Valid : Validate.valid md = Some true.
Hypothesis Fn : In (IFunc f) md.
Hypothesis Low : lower_function sy f = Some p.
Hypothesis Site : In d (pl_sites p).
Hypothesis Chosen : allocated_context sy f p = Some rc.

Lemma result_cell n : pl_return p = Buffer n -> exists o, slot (rc_cx rc) KRetbuf = Some o /\ 8 <= o <= Rep.depth rc.
Proof.
  intro Large. assert (In0 : In KRetbuf (fr_plain (pl_frame p))).
  { pose proof Low as L. unfold lower_function in L. destruct (Fuse.fused_blocks _ _) as [bs|]; [|discriminate]. destruct (signature _ _); [|discriminate].
    destruct (return_protocol _) as [ret|]; [|discriminate]. destruct (frame_of _ _ _ _) as [[[fr payload] count]|] eqn:Frame in L; [|discriminate].
    destruct (all_some _ _) in L; [|discriminate]. destruct (public_object _) in L; [|discriminate]. injection L as <-. cbn [pl_return pl_frame fst snd] in *.
    subst ret. unfold frame_of in Frame. destruct (temp_storage _ _ _ _) as [[[keys lowers] als]|]; [|discriminate]. injection Frame as <- _ _. cbn [fr_plain].
    rewrite !in_app_iff. cbn [In]. tauto. }
  pose proof (optimized_snapshot_fits _ _ _ _ _ Valid Fn Low Site _ Chosen) as Fits.
  destruct (setjmp_context _ _ _ _ _ Low Site Chosen) as (Cx & _). destruct (site_roots _ _ _ _ Low Site) as [NoAls _].
  assert (Here : exists o, slot (rc_cx rc) KRetbuf = Some o).
  { rewrite Cx. apply payload_has_slot; [exact NoAls| |intros x k; discriminate].
    unfold kept_payload,rplain_keys. apply filter_In. split; [exact In0|reflexivity]. }
  destruct Here as [o O]. exists o. split; [exact O|]. exact (proj1 (fits_laid _ _ _ _ Fits _ _ O)).
Qed.

Theorem setjmp_return w ground rest a label rs rt hs s u : chain_law w (Rep.tls s) ground -> ground <= Rep.limit s -> at_exit rc s u ->
  mirrors w (Rep.tls s) rest ((a,compiled_place (rc_cx rc) p (Rep.stack s - 8) label)::rs) u ->
  exists t, run_flow rt hs (rframe_pop rc) u = Some (None,t,[]) /\ forall v, bytes v = bytes t -> mirrors w (Rep.tls s) rest rs v.
Proof.
  intros Law Lim Exit M. destruct (setjmp_frame _ _ _ _ _ _ Valid Fn Low Chosen Site) as [_ Framed].
  destruct (framed_return _ _ _ _ (compiled_place (rc_cx rc) p (Rep.stack s - 8) label) _ rt hs _ _ _ Law Lim Framed Exit eq_refl M) as (t & Run & _ & _ & Any). eauto.
Qed.
Theorem setjmp_exception w ground rest a label rs rt hs s u b : chain_law w (Rep.tls s) ground -> ground <= Rep.limit s -> at_exit rc s u ->
  mirrors w (Rep.tls s) rest ((a,compiled_place (rc_cx rc) p (Rep.stack s - 8) label)::rs) u ->
  flag_space w (pl_return p) rc s u b ->
  exists t events, run_from rt hs (rexc_exit_lines rc (pl_return p)) 0 None u = Some (Returned (Ret.caller_pc s),t,events) /\
    Rep.stack t = wrap S64 (Rep.stack s + 8) /\ get_reg S64 RBP t = get_reg S64 RBP s /\ mirrors w (Rep.tls s) rest rs t.
Proof.
  intros Law Lim Exit M Flag. destruct (setjmp_frame _ _ _ _ _ _ Valid Fn Low Chosen Site) as [_ Framed].
  destruct (setjmp_context _ _ _ _ _ Low Site Chosen) as (_ & _ & Saves).
  destruct (exception_exit _ _ _ _ (compiled_place (rc_cx rc) p (Rep.stack s - 8) label) _ rt hs _ _ _ _ _ Law Lim Framed Saves Exit eq_refl M Flag) as (t & ev & Run & Sp & Bp & _ & _ & N). eauto 6.
Qed.
End Compiled.
