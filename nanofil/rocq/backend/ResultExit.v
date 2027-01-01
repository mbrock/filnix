(** SetjmpResult.v shows that a function which calls [setjmp] leaves its
    caller's jump buffers alone when it returns through a result area. It
    takes the place of the area as a premise. An area that overlapped a frame
    link or the thread would break the proof.

    In this file we replace that premise by facts about the caller. We join the
    caller's lines, the call and the callee's entry from ResultArea.v. They
    fix the area between the callee's return address and the caller's stack
    pointer. The two theorems at the end cover the exit by an exception and
    the normal return. They still assume that the callee's plan uses an area
    of the same size, which ResultRow.v proves for every direct call that
    reserves one. *)
From Stdlib Require Import String List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Jumps.
From Nanofil Require Validate.
From Backend Require Import Asm Plan Abi Layout EmitInst Emit Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Checks Amd64Flow Amd64Procedure Amd64File Amd64StaticUsesLines Amd64EmitFrame Amd64SetjmpLayout Amd64SetjmpRestore.
From Backend Require SetjmpContract SelectRuntime SelectRep SelectStack SelectReturn SelectInv Amd64AuditInterface Amd64AuditDecode.
From Backend Require Import SetjmpSites SetjmpReturn SetjmpExit SetjmpResult ResultRow ResultArea.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Module J := SetjmpContract.
Module Rep := SelectRep.
Module Ret := SelectReturn.
Local Abbreviation rd s a := (read_at S64 (bytes s) a).

(** ## The call instruction

    A direct call pushes the return address and continues at the callee. The
    relation [enters] says that nothing else changes. *)
Record enters v e : Prop := {
  entered_stack : Rep.stack e = Rep.stack v - 8;
  entered_regs : forall q, q <> RSP -> get_reg S64 q e = get_reg S64 q v;
  entered_map : mapped e = mapped v;
  entered_bytes : forall x, ~ Rep.stack v - 8 <= x < Rep.stack v -> bytes e x = bytes v x
}.
Lemma local_entry {rt code} (a : addresses rt code) pc dst v act e : 8 <= Rep.stack v -> enter_local a pc dst v = Some (act,e) -> enters v e.
Proof.
  intros Room E. pose proof (get_reg_range S64 RSP v) as R. change (get_reg S64 RSP v) with (Rep.stack v) in R. unfold enter_local in E. cbv zeta in E.
  change (get_reg S64 RSP v) with (Rep.stack v) in E. rewrite (wrap_small S64 (Rep.stack v - 8)) in E by lia. destruct (_ && _)%bool; [|discriminate]. injection E as _ <-. constructor.
  - unfold Rep.stack at 1. rewrite get_set_reg_same by reflexivity. apply wrap_small. lia.
  - intros q Q. now rewrite get_set_reg_other.
  - reflexivity.
  - intros x X. cbn [set_reg set_bytes bytes]. apply write_bytes_outside. change (x < Rep.stack v - 8 \/ Rep.stack v - 8 + 8 <= x). lia.
Qed.
Lemma direct_entry {rt code} (a : addresses rt code) h pc g s dst v act e : 8 <= Rep.stack v -> file_decode code (area_call g s) = Some (Direct dst) ->
  file_step a h pc (area_call g s) v = Some (act,e) -> enters v e.
Proof.
  intros Room D St. unfold file_decode in D. unfold file_step in St. destruct (local_call code (area_call g s)) as [q|].
  - eapply (local_entry a pc q); [exact Room|]. exact St.
  - exfalso. clear St. destruct (extra_decode _); [discriminate D|]. destruct (Amd64AuditDecode.audit_decode _); discriminate D.
Qed.

(** The theorems of SetjmpExit.v describe an entry with the thread in %rdi.
    A function with a result area receives the thread in %rsi. We therefore
    compare with the machine [taken], which has already moved it. *)
Definition taken e := set_reg S64 RDI (get_reg S64 RSI e) (set_reg S64 RAX (get_reg S64 RDI e) e).
Lemma taken_facts e : Rep.stack (taken e) = Rep.stack e /\ Rep.tls (taken e) = get_reg S64 RSI e /\ get_reg S64 RBP (taken e) = get_reg S64 RBP e /\ bytes (taken e) = bytes e /\ mapped (taken e) = mapped e.
Proof.
  unfold taken,Rep.stack,Rep.tls.
  split; [rewrite get_set_reg_other by discriminate; now rewrite get_set_reg_other by discriminate|].
  split; [rewrite get_set_reg_same by reflexivity; apply wrap_small,get_reg_range|].
  split; [rewrite get_set_reg_other by discriminate; now rewrite get_set_reg_other by discriminate|split; reflexivity].
Qed.
Theorem area_kept_returns rc e u : area_kept rc e u -> returns_at rc (taken e) u (get_reg S64 RDI e).
Proof.
  intros [_ _ _ (d & S & R & W) _ _ _]. exists d. split; [exact S|]. split; [exact R|]. unfold Rep.at_slot in *. now rewrite (proj1 (taken_facts e)).
Qed.

(** ## Where the area lies

    The caller reserves the area below its stack pointer, and the packet and
    the return address follow below the area. So the area lies above the
    callee's frame and below the rest of the caller's. *)
Section Area.
Variables (rc1 : rctx) (n : Z) (ws : list word) (u0 v e : machine).
Hypothesis Count : 0 <= n.
Hypothesis Room : buffer_bytes n + packet n ws + 8 <= Rep.stack u0.
Hypothesis Passed : area_passed rc1 n ws u0 v.
Hypothesis Entered : enters v e.
Let s := taken e.
Let b := get_reg S64 RDI e.
Lemma area_place : b = Rep.stack s + 8 + packet n ws /\ 0 <= b /\ b + 8 + 8*n <= Rep.stack u0.
Proof.
  destruct Passed as [St Ar _ _ _ _], Entered as [Es Er _ _]. subst s b. rewrite (proj1 (taken_facts e)), Es, (Er RDI) by discriminate. change (Rep.stack v) with (get_reg S64 RSP v).
  rewrite St, Ar. change (Rep.stack u0) with (get_reg S64 RSP u0) in *. pose proof (buffer_holds n Count). pose proof (proj1 (packet_range n ws)). lia.
Qed.
Theorem area_between x : space b n x -> Rep.stack s + 8 <= x < Rep.stack u0.
Proof. intros X. destruct area_place as (E & P & T). pose proof (proj1 (packet_range n ws)). unfold space in X. lia. Qed.
End Area.

(** The code outside this file lends it a stretch of stack. Every byte of
    that stretch is mapped when the outermost call begins. *)
Lemma lent_mapped w md c x : SelectRuntime.ready w md c -> let o := SelectTerms.call_machine c in Rep.limit o - Rep.stack_slack <= x < Rep.stack o + 8 -> mapped o x = true.
Proof.
  intros Ready o X. destruct (SelectRuntime.ready_file _ _ _ Ready) as [T [(_ & spec & q & _ & _ & _ & Init & (_ & _ & _ & _ & _ & Map) & _) _]].
  subst o. rewrite Init in *. apply Map. left. exact X.
Qed.
(** The safety theorem gives no interface to a function with a result area, so
    no code outside the file calls one under that theorem. *)
Lemma no_outside_entry sy f p n : lower_function sy f = Some p -> pl_return p = Buffer n -> Amd64AuditInterface.function_interface sy f = None.
Proof. intros L R. unfold Amd64AuditInterface.function_interface. now rewrite L, R. Qed.

(** ## What the caller's frame guarantees

    The caller u0 is a compiled function in a linked frame, somewhere below
    the outermost call c. Its frame invariant says where the thread, the stack
    limit and the frame link are. We derive the same facts for the callee.
    The area and the packet together must fit in the slack below the stack
    limit, because the callee checks the limit only after the call. *)
Section Caller.
Variables (w : SelectRuntime.world) (md : Syntax.module) (c : SelectTerms.function_call) (rc1 : rctx) (n : Z) (ws : list word) (e1 u0 v e : machine).
Let outer := SelectTerms.call_machine c.
Hypothesis Ready : SelectRuntime.ready w md c.
Hypothesis Frame : Rep.frame rc1 e1 u0.
Hypothesis Area : Ret.exit_area rc1 e1 u0.
Hypothesis Framed : rc_framed rc1 = true.
Hypothesis High : Rep.stack e1 <= Rep.stack outer.
Hypothesis Thread : Rep.tls e1 = Rep.tls outer.
Hypothesis Limit : Rep.limit e1 = Rep.limit outer.
Hypothesis Word : rd u0 (Rep.tls outer) = Rep.limit outer.
Hypothesis Far : Rep.tls outer + 24 <= Rep.limit outer - Rep.stack_slack \/ Rep.stack outer + 8 <= Rep.tls outer.
Hypothesis Count : 0 <= n.
Hypothesis Small : buffer_bytes n + packet n ws + 8 <= Rep.stack_slack.
Lemma area_room : Rep.limit outer <= Rep.stack u0 /\ buffer_bytes n + packet n ws + 8 <= Rep.stack u0.
Proof.
  destruct Frame as (_ & Sp & _). pose proof (Ret.exit_limit _ _ _ Area) as L. rewrite <- Sp, Limit in L. split; [exact L|].
  destruct (SelectRuntime.ready_file _ _ _ Ready) as [T [(_ & spec & q & _ & _ & _ & Init & (_ & _ & _ & Zero & _) & _) _]]. fold outer in Init. rewrite <- Init in Zero. lia.
Qed.
Hypothesis Passed : area_passed rc1 n ws u0 v.
Hypothesis Entered : enters v e.
Let s := taken e.
Theorem caller_gives : Rep.tls s = Rep.tls outer /\ Rep.limit s = Rep.limit outer /\ Rep.limit s <= Rep.stack s + 8 + Rep.stack_slack /\
  (Rep.tls s + 24 <= Rep.stack s + 8 \/ Rep.stack outer + 8 <= Rep.tls s) /\ Rep.stack u0 <= Rep.stack outer /\
  (Rep.top_link s s <> 0 -> Rep.stack u0 <= Rep.top_link s s).
Proof.
  destruct area_room as [Low Room]. destruct (taken_facts e) as (Ss & Ts & _ & Bs & _). pose proof Frame as (BP & Sp & _ & _ & Saved).
  destruct (area_place _ _ _ _ _ _ Count Room Passed Entered) as (Pl & Pos & Top). pose proof (buffer_holds n Count) as Hold. pose proof (proj1 (packet_range n ws)) as Pk.
  destruct Passed as [St Ar (d & Slot & Th) _ _ By], Entered as [Es Er _ Eb]. change (get_reg S64 RSP u0) with (Rep.stack u0) in *. change (get_reg S64 RSP v) with (Rep.stack v) in St.
  pose proof (Ret.exit_nonneg _ _ _ Area) as Nn.
  destruct (Ret.exit_link _ _ _ Area Framed) as (Base & d' & Slot' & Range). assert (d' = d) as -> by congruence. unfold Rep.at_slot in Sp.
  assert (T : Rep.tls s = Rep.tls outer).
  { unfold s. rewrite Ts, (Er RSI) by discriminate. assert (Cell : rd u0 (Rep.at_slot e1 d) = Rep.tls e1) by (apply Saved; right; right; left; now exists d).
    rewrite Th, BP by lia. unfold Rep.at_slot in Cell. now rewrite Cell. }
  assert (Same : forall a, a + 8 <= Rep.tls outer + 24 -> Rep.tls outer <= a -> rd s a = rd u0 a).
  { intros a A A'. apply read_at_agree. intros i I. change (0 <= i < 8) in I. unfold s. rewrite Bs, Eb, By by lia. reflexivity. }
  split; [exact T|]. split; [unfold Rep.limit at 1; rewrite T, Same by lia; exact Word|].
  assert (L : Rep.limit s = Rep.limit outer) by (unfold Rep.limit at 1; rewrite T, Same by lia; exact Word).
  unfold s in *. rewrite L, T, Ss. split; [lia|]. split; [lia|]. split; [lia|]. intros _. unfold Rep.top_link. rewrite T, Same by lia.
  pose proof (SelectStack.frame_top _ _ _ Frame) as Link. rewrite Framed in Link. unfold Rep.top_link in Link. rewrite Thread in Link. rewrite Link. unfold Rep.frame_link,Rep.at_slot. lia.
Qed.
(** The area belongs to the stack that the file may write. *)
Theorem area_owned m x : space (get_reg S64 RDI e) n x -> Rep.FileCall.owned c m u0 x 1 Write.
Proof.
  intro X. destruct area_room as [_ Room]. destruct caller_gives as (_ & L & Lo & _ & Top & _). pose proof (area_between _ _ _ _ _ _ Count Room Passed Entered x X). left. fold outer. unfold s in *. lia.
Qed.
End Caller.

(** ## The callee returns through the area

    We now take a function f that calls [setjmp], called with a result area.
    The premise [Agreed] says that its plan uses an area of the same size. The
    run from the entry to the exit must keep the frame and the slot with the
    address. The runtime's two promises about its list of buffers are
    premises, as in SetjmpExit.v. *)
Section Return.
Variables (w : J.world) (md : Syntax.module) (c : SelectTerms.function_call) (rt : linkage) (f : func) (p : plan) (d : name) (rc : rctx).
Let outer := SelectTerms.call_machine c.
Hypothesis Ready : SelectRuntime.ready (J.base w) md c.
Hypothesis Honest : SelectRuntime.honest (J.base w) rt.
Hypothesis Valid : Validate.valid md = Some true.
Hypothesis Fn : In (IFunc f) md.
Hypothesis Low : lower_function (module_symbols md) f = Some p.
Hypothesis Site : In d (pl_sites p).
Hypothesis Chosen : allocated_context (module_symbols md) f p = Some rc.
(** The caller's side of the call comes first. *)
Variables (rc1 : rctx) (n : Z) (args : list word) (u0 v e u : machine).
Hypothesis Agreed : pl_return p = Buffer n.
Hypothesis Room : buffer_bytes n + packet n args + 8 <= Rep.stack u0.
Hypothesis Passed : area_passed rc1 n args u0 v.
Hypothesis Entered : enters v e.
Let s := taken e.
Let b := get_reg S64 RDI e.
Hypothesis Inside : Rep.stack u0 <= Rep.stack outer.
Hypothesis Under : Rep.top_link s s <> 0 -> Rep.stack u0 <= Rep.top_link s s.
(** These are the facts at the exit. *)
Hypothesis Exit : at_exit rc s u.
Hypothesis Links : SelectInv.callers_linked (J.base w) outer s u.
Hypothesis Th : Rep.tls s = Rep.tls outer.
Hypothesis Lim : Rep.limit s = Rep.limit outer.
Hypothesis Lo : Rep.limit s <= Rep.stack s + 8 + Rep.stack_slack.
Hypothesis Apart : Rep.tls s + 24 <= Rep.stack s + 8 \/ Rep.stack outer + 8 <= Rep.tls s.
Hypothesis Cell : returns_at rc s u b.
Lemma count_known : 0 <= n.
Proof.
  pose proof (plan_return _ _ _ Low) as R. rewrite Agreed in R. destruct (proj1 (large_result _ _ _ Valid Fn) R) as (ks & _ & [E|[E|[E|[]]]]); injection E as <- <-; lia.
Qed.
Lemma outer_stack : Rep.stack outer < size_modulus S64.
Proof. exact (proj2 (get_reg_range S64 RSP outer)). Qed.
Lemma place : b = Rep.stack s + 8 + packet n args /\ 0 <= b /\ b + 8 + 8*n <= Rep.stack u0.
Proof. exact (area_place _ _ _ _ _ _ count_known Room Passed Entered). Qed.
Lemma within x : space b n x -> Rep.stack s + 8 <= x < Rep.stack outer + 8.
Proof. intro X. pose proof (area_between _ _ _ _ _ _ count_known Room Passed Entered x X) as H. fold s in H. lia. Qed.
Lemma below x : space b n x -> Rep.top_link s s <> 0 -> x < Rep.top_link s s.
Proof. intros X Nz. pose proof (area_between _ _ _ _ _ _ count_known Room Passed Entered x X). specialize (Under Nz). lia. Qed.

Variables (ground : Z) (rest : J.destination -> Prop) (rs : list SetjmpSites.row) (acts : table) (label : name -> Z).
Hypothesis Chain : chain_law w (Rep.tls s) ground.
Hypothesis Search : search_law w (Rep.tls s).
Hypothesis Ground : ground <= Rep.limit s.
Hypothesis Match : mirrors w (Rep.tls s) rest ((acts,compiled_place (rc_cx rc) p (Rep.stack s - 8) label)::rs) u.

(** An exception stores one byte in the area. The function's own buffers go,
    and the buffers of its callers stay. No buffer or snapshot may lie in the
    area. *)
Theorem area_exception hs : SelectRep.backed c u ->
  (forall x z, space b n x -> J.registered w (unlinked s u) z \/ offered (unlinked s u) (Rep.tls s) z -> ~ J.private_buffer w z x) ->
  (forall x z, space b n x -> J.registered w (unlinked s u) z -> ~ in_snapshot z x) ->
  exists t events, run_from rt hs (rexc_exit_lines rc (pl_return p)) 0 None u = Some (Returned (Ret.caller_pc s),t,events) /\
    Rep.stack t = wrap S64 (Rep.stack s + 8) /\ get_reg S64 RBP t = get_reg S64 RBP s /\ mirrors w (Rep.tls s) rest rs t.
Proof.
  intros Backed Buffers Snaps. destruct place as (Pl & Pos & Top). pose proof count_known as N.
  assert (Here : space b n b) by (unfold space; lia).
  eapply (setjmp_exception md (module_symbols md) f p d rc Valid Fn Low Site Chosen w ground rest acts label rs rt hs s u b Chain Ground Exit Match).
  rewrite Agreed. cbn [flag_space]. split; [exact Search|]. split; [exact Cell|]. split.
  - apply all_mapped_spec. intros i I. change (0 <= i < 1) in I. replace (b + i) with b by lia.
    assert (L : Rep.limit outer - Rep.stack_slack <= b < Rep.stack outer + 8) by (pose proof (within _ Here); lia).
    rewrite Backed by (apply SelectRetained.lent_stack; exact L). exact (lent_mapped _ _ _ _ Ready L).
  - assert (All : caller_space w s (unlinked s u) (space b n)) by (eapply (inner_space w md c s u); eauto using within, below).
    destruct All as [A B C D E F G]. constructor; try (intros x <-; auto; fail); try exact E; try (intros x y <-; now auto).
Qed.
Variables (blk : pblock) (sent : list word).
Hypothesis Block : In blk (pl_blocks p).
Hypothesis Row : pb_jump blk = PReturnBuffer sent.
Lemma row_length : Z.of_nat (List.length sent) = n.
Proof.
  destruct (row_in_plan _ _ _ _ _ _ Valid Fn Low Block Row) as (ks & k & v1 & v2 & _ & In0 & R & ->). rewrite Agreed in R. injection R as <-. exact (proj2 (row_made _ _ v1 v2 In0)).
Qed.

Hypothesis Origin : exists which, In which ["n"%string;"c"%string] /\
  symbol_address rt (origin_label (name_text (fn_name f)) which) = Some (rd u (Rep.frame_link rc s + 8)).
Hypothesis Tables : SelectRuntime.metadata_kept (J.base w) outer u.
(** A normal return stores every word of the row in the area. We assume that
    these stores run to their end. *)
Theorem area_result hs from next dst t0 tr :
  (forall x z, space b n x -> J.registered w u z \/ offered u (Rep.tls s) z -> ~ J.private_buffer w z x) ->
  (forall x z, space b n x -> J.registered w u z -> ~ in_snapshot z x) ->
  forward rt hs (slot_load (rc_cx rc) KRetbuf "rax" ++ rbuffer_words_acc rc sent eight [] ++ [ins "mov" "b" [imm 0; mem 0 "rax"]]) None u = Some (dst,t0,tr) ->
  exists t events, run_from rt hs (rpjump_lines rc from next (PReturnBuffer sent)) 0 None u = Some (Returned (Ret.caller_pc s),t,events) /\
    Rep.stack t = wrap S64 (Rep.stack s + 8) /\ get_reg S64 RBP t = get_reg S64 RBP s /\ mirrors w (Rep.tls s) rest rs t.
Proof.
  intros Buffers Snaps Run. destruct place as (Pl & Pos & Top). pose proof row_length as Len.
  eapply (setjmp_result md (module_symbols md) f p d rc w ground rest acts label rs rt hs from next sent s u b dst t0 tr); eauto.
  - rewrite Len. pose proof outer_stack. lia.
  - rewrite Len. eapply own_space; eauto using within, below.
Qed.
End Return.
