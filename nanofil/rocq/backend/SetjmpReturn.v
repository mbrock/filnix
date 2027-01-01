(** A compiled function removes its own stack frame when it returns. It loads
    the address of its parent's frame and writes it into the thread's top
    word. SetjmpSites.v asks for this step, and there it is a premise. Here
    we prove it for every function that calls [setjmp] and that the compiler
    accepts.

    We run the emitted instructions on the processor model. They change one
    word of memory, so the runtime loses sight of the returning frame and of
    nothing else. The model drops the table of the same function in the same
    step, and the two records still match afterwards. *)
From Stdlib Require Import String List ZArith Bool Lia Sorting.Sorted.
From Nanofil Require Import Term Maps Syntax Semantics Jumps.
From Nanofil Require Validate.
From Backend Require Import Asm Plan Abi Layout EmitInst Emit Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Checks Amd64Frame Amd64Layout Amd64Flow Amd64SetjmpLayout Amd64SetjmpWrites Amd64StaticUsesLines Amd64SetjmpRestore.
From Backend Require SetjmpContract SelectRuntime SelectMap.
From Backend Require Import SetjmpSites.
Module J := SetjmpContract.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Local Abbreviation rd s a := (read_at S64 (bytes s) a).

(** ## The place of a compiled function

    The compiler fixes the offset of every hidden cell below %rbp. The value
    of %rbp then gives the whole [place]. The return address of each call
    depends on where the linker puts the code, so it stays a parameter. *)
Definition compiled_place cx p bp label := Place (bp - cx_base cx) (bp - cx_size cx) bp
  (fun d => match slot cx (buffer_root d) with Some o => bp - o | None => 0 end) label (fun d => In d (pl_sites p)).

Section Compiled.
Variables (md : module) (sy : symbols) (f : func) (p : plan) (d : name) (rc : rctx).
Hypothesis Valid : Validate.valid md = Some true.
Hypothesis Fn : In (IFunc f) md.
Hypothesis Low : lower_function sy f = Some p.
Hypothesis Site : In d (pl_sites p).
Hypothesis Chosen : allocated_context sy f p = Some rc.
Let cx := rc_cx rc.

Theorem compiled_well_formed bp label : well_formed (compiled_place cx p bp label).
Proof.
  pose proof (optimized_snapshot_fits _ _ _ _ _ Valid Fn Low Site _ Chosen) as Fits. fold cx in Fits.
  destruct (fits_origin _ _ _ _ Fits) as [Base _].
  destruct (setjmp_context _ _ _ _ _ Low Site Chosen) as (Cx & _). fold cx in Cx.
  assert (Cell : forall e, In e (pl_sites p) -> exists o, slot cx (buffer_root e) = Some o /\ 8 <= o < cx_base cx).
  { intros e E. destruct (hidden_root_index _ _ _ (kept_payload p) _ Low E) as (n & _ & _ & S & _). rewrite <- Cx in S.
    eexists. split; [exact S|]. destruct (fits_laid _ _ _ _ Fits _ _ S) as [R _]. lia. }
  unfold well_formed,compiled_place. cbn [low at_frame upper cell site]. split; [lia|]. split; [lia|]. split.
  - intros e E. destruct (Cell e E) as (o & -> & R). lia.
  - intros e g E G. destruct (Cell e E) as (o & Oe & _), (Cell g G) as (o' & Og & _). rewrite Oe,Og. intro Eq.
    assert (o = o') as <- by lia. pose proof (fits_apart _ _ _ _ Fits _ _ _ Oe Og) as K. injection K. auto.
Qed.

(** ## Running the three instructions *)
Local Lemma load_step rt h o r R s a : (r = "rsi" /\ R = RSI) \/ (r = "rdi" /\ R = RDI) ->
  fits_signed S32 o = true -> effective_address (mkAddress RBP o) s = a -> accessible S64 a s = true ->
  flow_step rt h (ins "mov" "q" [mem o "rbp"; reg r]) s = Some (None, set_reg S64 R (rd s a) s, []).
Proof.
  intros Reg Fit <- Ok.
  assert (D : decode_line (ins "mov" "q" [mem o "rbp"; reg r]) = Some (ILoad S64 (mkAddress RBP o) R))
    by (destruct Reg as [[-> ->]|[-> ->]]; lazy -[fits_signed]; now rewrite Fit).
  unfold flow_step. cbn [check_step ins]. rewrite D. cbn [step]. now rewrite Ok.
Qed.
Local Lemma top_store rt h s a : effective_address (mkAddress RSI 16) s = a -> accessible S64 a s = true ->
  flow_step rt h (ins "mov" "q" [reg "rdi"; mem thread_top_frame "rsi"]) s =
    Some (None, set_bytes (write_at S64 (bytes s) a (get_reg S64 RDI s)) s, []).
Proof.
  intros <- Ok. assert (D : decode_line (ins "mov" "q" [reg "rdi"; mem thread_top_frame "rsi"]) = Some (IStore S64 RDI (mkAddress RSI 16))) by reflexivity.
  unfold flow_step. cbn [check_step ins]. rewrite D. cbn [step]. now rewrite Ok.
Qed.

(** The instructions write the parent's address into the top word. They
    change no other byte of memory. *)
Theorem unlinking_runs rt hs s thr : frame_encodable cx -> frame_placed cx s -> held cx s KThread = Some thr ->
  thr + 24 <= size_modulus S64 -> accessible S64 (top_word thr) s = true ->
  exists t, run_flow rt hs (rframe_pop rc) s = Some (None,t,[]) /\ regs t RBP = regs s RBP /\ mapped t = mapped s /\
    rd t (top_word thr) = rd s (regs s RBP - cx_base cx) /\ only_top thr s t.
Proof.
  intros Enc Placed Thread Room Open. pose proof (optimized_snapshot_fits _ _ _ _ _ Valid Fn Low Site _ Chosen) as Fits. fold cx in Fits.
  pose proof (fits_laid _ _ _ _ Fits) as Laid. destruct (fits_origin _ _ _ _ Fits) as [Base _].
  destruct (setjmp_frame _ _ _ _ _ _ Valid Fn Low Chosen Site) as [_ Framed].
  unfold held in Thread. destruct (slot cx KThread) as [o|] eqn:K; [|discriminate]. cbn [option_map] in Thread. injection Thread as Thread.
  destruct (Laid _ _ K) as [R _]. pose proof Placed as [Range Map]. unfold frame_encodable in Enc. unfold slot_address in Thread.
  assert (Fits32 : forall x, 0 <= x <= cx_size cx -> fits_signed S32 (- x) = true).
  { intros x X. apply fits_signed_iff. change (-2147483648 <= - x < 2147483648). lia. }
  assert (Ea : forall u x, regs u RBP = regs s RBP -> 0 <= x <= cx_size cx -> effective_address (mkAddress RBP (- x)) u = regs s RBP - x).
  { intros u x E X. unfold effective_address,get_reg. cbn [address_base address_displacement]. rewrite E.
    rewrite (wrap_small S64 (regs s RBP)) by lia. rewrite wrap_small by lia. lia. }
  assert (Ok : forall u x, mapped u = mapped s -> 8 <= x <= cx_size cx -> accessible S64 (regs s RBP - x) u = true).
  { intros u x E X. apply all_mapped_spec. intros i I. change (0 <= i < 8) in I. rewrite E. apply Map. lia. }
  assert (Tr : 0 <= thr) by (rewrite <- Thread; apply read_at_range).
  set (a := regs s RBP - cx_base cx). set (u := set_reg S64 RSI thr s). set (v := set_reg S64 RDI (rd s a) u).
  assert (Par : get_reg S64 RDI v = rd s a) by (unfold v; rewrite get_set_reg_same by reflexivity; apply wrap_small,read_at_range).
  assert (Top : effective_address (mkAddress RSI 16) v = top_word thr).
  { unfold effective_address. cbn [address_base address_displacement].
    assert (E : get_reg S64 RSI v = thr) by (unfold v,u; rewrite get_set_reg_other by discriminate; rewrite get_set_reg_same by reflexivity; apply wrap_small; lia).
    rewrite E. apply wrap_small. unfold top_word. lia. }
  exists (set_bytes (write_at S64 (bytes s) (top_word thr) (rd s a)) v). split; [|split; [reflexivity|split; [reflexivity|split]]].
  - unfold rframe_pop. rewrite Framed. fold cx. unfold frame_pop,slot_load,with_slot. rewrite K. unfold run_flow. cbn [app forward].
    rewrite (load_step rt _ (- o) "rsi" RSI s (regs s RBP - o) (or_introl (conj eq_refl eq_refl)) (Fits32 o ltac:(lia)) (Ea s o eq_refl ltac:(lia)) (Ok s o eq_refl ltac:(lia))).
    rewrite Thread. fold u. cbn [record_calls].
    rewrite (load_step rt _ (- cx_base cx) "rdi" RDI u a (or_intror (conj eq_refl eq_refl)) (Fits32 (cx_base cx) ltac:(lia)) (Ea u (cx_base cx) eq_refl ltac:(lia)) (Ok u (cx_base cx) eq_refl ltac:(lia))).
    change (rd u a) with (rd s a). fold v.
    rewrite (top_store rt _ v (top_word thr) Top Open). rewrite Par. reflexivity.
  - cbn [set_bytes bytes]. rewrite read_write_at_same. apply wrap_small,read_at_range.
  - intros x X. cbn [set_bytes bytes]. apply write_bytes_outside. change (x < top_word thr \/ top_word thr + 8 <= x). exact X.
Qed.

(** ## Every return takes this path

    A function can return in several ways, and it can also end with an
    exception. The emitter prints the same three instructions in each case.
    Only a jump to another block and the end of an unreachable block go
    without them. *)
Definition leaves j := match j with PJump _ => False | PReturnRegisters [_;_] => True | PReturnRegisters _ => False | _ => True end.
Theorem every_return_unlinks from next j : leaves j -> exists before after,
  rpjump_lines rc from next j = before ++ rframe_pop rc ++ after.
Proof.
  destruct j as [j|k v q|ws|ks vs|[|v1 [|v2 [|v3 vs]]]|q|v]; cbn [leaves rpjump_lines]; try contradiction; intros _.
  - eexists _,_. reflexivity.
  - eexists (slot_load (rc_cx rc) KRetbuf "rax" ++ rbuffer_words_acc rc ws eight [] ++ [ins "mov" "b" [imm 0; mem 0 "rax"]]),_.
    repeat (rewrite <- app_assoc; cbn [app]). reflexivity.
  - eexists _,_. reflexivity.
  - eexists (rload rc v1 L "d" ++ rload rc v2 L "c"),_. rewrite <- app_assoc. reflexivity.
  - eexists [],_. reflexivity.
  - eexists (rflight_load rc v ++ return_data_tail (rc_cx rc) from),_. rewrite <- app_assoc. reflexivity.
Qed.
Theorem exception_unlinks ret : exists after, rexc_exit_lines rc ret = rframe_pop rc ++ after.
Proof. eexists. reflexivity. Qed.

(** ## The return of a compiled function

    The general theorem asks that the callers' frames lie above the returning
    frame and apart from the word that it writes. The proof about whole runs
    already describes the list of frames in [SelectMap.scan_shape], and that
    description gives both facts. *)
Lemma scan_clears w v thr floor q : at_frame q < floor ->
  SelectMap.scan_shape w v thr floor (rd v (at_frame q)) (rd v (rd v (at_frame q) + 8)) -> parents_clear v thr q.
Proof.
  intros Below [_ Rows] a (o & C). destruct (Rows a o C) as (Above & _ & _ & ((Apart & _) & _) & _).
  split; [lia|]. unfold top_word. lia.
Qed.

(** A compiled function with any number of [setjmp] calls reaches its exit in
    the state s. The emitted instructions run, and the match between the
    tables and the registered buffers holds again for the caller. *)
Theorem compiled_return w thr ground rest a rs label rt hs s : chain_law w thr ground ->
  frame_encodable cx -> frame_placed cx s -> held cx s KThread = Some thr ->
  thr + 24 <= size_modulus S64 -> accessible S64 (top_word thr) s = true ->
  let q := compiled_place cx p (regs s RBP) label in
  0 < at_frame q -> ground <= at_frame q -> rd s (top_word thr) = at_frame q -> parents_clear s thr q ->
  mirrors w thr rest ((a,q)::rs) s ->
  exists t, run_flow rt hs (rframe_pop rc) s = Some (None,t,[]) /\ departed w s t q /\ mirrors w thr rest rs t /\
    forall v, bytes v = bytes t -> mirrors w thr rest rs v.
Proof.
  intros Law Enc Placed Thread Room Open q Pos Ground Top Clear M.
  destruct (unlinking_runs rt hs s thr Enc Placed Thread Room Open) as (t & Run & _ & _ & Word & Only).
  assert (Gone : departed w s t q /\ grounded ground t thr).
  { eapply unlinked_departs; [exact Law|lia|exact Ground|exact Top|exact Word|exact Only|exact Clear]. }
  destruct Gone as [Gone High]. pose proof (mirrors_return _ _ _ _ _ _ _ _ Gone M) as N. exists t. split; [exact Run|]. split; [exact Gone|]. split; [exact N|].
  intros v Same. exact (mirrors_quiet _ _ _ _ _ _ (memory_decides _ _ _ _ _ Law High Same) N).
Qed.
End Compiled.

(** ## One function on a concrete machine

    We compile the function [held_over] of Amd64SetjmpRestore.v and run its
    exit. The thread record lies at 20480 and the parent's frame at 30000.
    The top word holds the function's own frame before, and the parent's frame
    after. An exit that loads the neighbouring word of the frame record
    would put the function's [[origin]] there instead. *)
Definition exit_state cx := let f := 9120 - cx_base cx in
  mkMachine (fun r => match r with RBP => 9120 | _ => 0 end) (fun _ => false)
    (write_at S64 (write_at S64 (write_at S64 (fill cx [KThread] 20480 (fun _ => 0)) f 30000) (f+8) 777) 20496 f) (fun _ => true).
Definition wrong_pop cx := slot_load cx KThread "rsi" ++
  [ins "mov" "q" [mem (8 - cx_base cx) "rbp"; reg "rdi"]; ins "mov" "q" [reg "rdi"; mem thread_top_frame "rsi"]].
Definition top_after (code : rctx -> list line) := match sample_context with
  | Some rc => let s := exit_state (rc_cx rc) in
      option_map (fun t => (rd s 20496 =? 9120 - cx_base (rc_cx rc), rd t 20496)) (after s (code rc))
  | None => None end.
Example exit_restores_parent : top_after rframe_pop = Some (true,30000) /\ top_after (fun rc => wrong_pop (rc_cx rc)) = Some (true,777).
Proof. split; vm_compute; reflexivity. Qed.
