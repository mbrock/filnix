(** A loop checks whether the runtime needs its attention before it
    starts another iteration. If the thread flags are clear, it skips
    the call. Otherwise we show that the loop restores the caller's
    [[origin]] after the helper returns. *)

From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard
  Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditEffect Amd64EmitStack Amd64File
  Amd64Poll Amd64Checks Amd64AuditRegisters Amd64AuditTransfer Located LocatedAllocation Gimso SelectTerms SelectRep
  SelectFile SelectDriver SelectRuntime SelectRuntimePoll SelectRetained SelectStack.
From Backend Require SelectExternal.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(** Each suspended frame begins above the younger frame's return
    address. A helper that leaves this interval intact preserves every
    saved slot and the argument words between successive frames. *)
Lemma suspended_bytes md outer cs entry v links t : chain md outer cs entry v links ->
  (forall x, stack entry + 8 <= x < stack outer + 8 -> bytes t x = bytes v x) ->
  chain md outer cs entry t links.
Proof.
  intros Chain. induction Chain; intro Keep; [constructor|].
  rewrite pushed_stack in Keep by lia.
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (Bound & _).
  eapply chain_cons; try eassumption.
  - apply IHChain. intros x Range. apply Keep. lia.
  - intros a Private i Range. rewrite Keep.
    + now apply H8.
    + destruct (H10 a Private). lia.
  - intros x Range. rewrite Keep by lia. now apply H9.
Qed.

Section Edge.
Context {OutsideStep : OpenIR.effect}.
Context {rt code} (a : addresses rt code) (mode : routing a) (ge : genv) (lo : layout)
  (cut : nat -> bool) (rep : function_call -> lconfig -> nat -> machine -> Prop)
  (result : function_call -> procedure_exit -> machine -> Semantics.outcome -> Memory.mem -> Prop)
  (c : function_call) (l : lconfig).
Let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut rep c.

(** Each line extends the same machine prefix. In particular the
    runtime can require a reachable call even when the preceding test
    leaves some flags undefined. *)
Lemma advance_by pc u op suf args i :
  let line := Ins op suf args in
  reaches mode c pc u -> nth_error code pc = Some line -> stays mode line u ->
  file_decode code line = Some (Basic i) -> is_ret line = false ->
  (forall p n r, attempted (Basic i) u = Some (p,n,r) -> FileCall.owned c (lc_mem l) u p n r) ->
  (forall h, exists dst j v, audit_step rt h i u = Some (Continue dst,v) /\
    next_pc code pc dst = Some j /\ (reaches mode c j v ->
      exists next, lreachable ge lo l next /\ run (cut j) next j v)) ->
  run false l pc u.
Proof.
  intros line Reach Here Local Decode Ret Safe Next.
  eapply routed_line; [exact Here|exact Local|exists (Basic i); split; [exact Decode|intros; left; now apply Safe]|].
  intro h. destruct (Next h) as (dst & j & v & Step & Target & Rest).
  assert (Go : file_step a h pc line u = Some (Go j,v)).
  { unfold file_decode in Decode. destruct (local_call code line) eqn:Call; [discriminate|].
    destruct (extra_decode line) eqn:Extra; [discriminate|].
    destruct (audit_decode (helper_form line)) eqn:Op; [|discriminate]. injection Decode as E. subst o.
    rewrite ordinary_step; try assumption; rewrite (audit_decode_sound _ _ _ _ _ Op), Step; [|discriminate].
    unfold advance_file. now rewrite Target. }
  unfold line in Go. rewrite Go. apply Rest.
  eapply reach_step; [eassumption|eassumption|exact Local|eassumption].
Qed.

Definition tested u thread h := set_flags h
  (binary_flags BTest S8 (read_at S8 (bytes u) (thread + thread_state)) 14)
  (set_reg S64 RDI thread u).

Definition restore cx t origin :=
  let p := effective_address (mkAddress RBP (eight - cx_base cx)) t in
  set_bytes (write_at S64 (bytes t) p (wrap S64 origin)) (set_reg S64 RAX origin t).

Local Ltac at_line k := let H := fresh in let P := match goal with P : placed_at _ _ _ |- _ => P end in
  pose proof (P k _ eq_refl) as H; rewrite ?Nat.add_succ_r, ?Nat.add_0_r in H; exact H.

(** The located machine loses scratch homes as it enters the target.
    Both continuations can take that step once the machine knows which
    values the helper left in those homes. *)
Theorem poll_interval_by w md pc cx block tag d u loc origin :
  let thread := tls (call_machine c) in
  let saved := effective_address (mkAddress RBP (-d)) u in
  let done := local_label cx block tag "poll" in
  let finish := (pc + List.length (rpollcheck cx block tag))%nat in
  honest w rt -> reaches mode c pc u -> placed_at code pc (rpollcheck cx block tag) ->
  (forall j, (pc < j < finish)%nat -> cut j = false) -> label_pc code done = Some finish ->
  compiles_to_amd64 md code -> slot cx KThread = Some d ->
  fits_signed S32 (-d) = true -> fits_signed S32 (eight - cx_base cx) = true ->
  FileCall.owned c (lc_mem l) u saved 8 Read -> accessible S64 saved u = true ->
  word_at u saved = thread -> thread + thread_state < size_modulus S64 ->
  accessible S8 (thread + thread_state) u = true ->
  (forall h, poll_clear u thread = true -> reaches mode c finish (tested u thread h) ->
    exists next, lreachable ge lo l next /\ run (cut finish) next finish (tested u thread h)) ->
  (poll_clear u thread = false ->
    symbol_address rt (origin_label (cx_name cx) "n") = Some loc /\
    symbol_address rt (origin_label (cx_name cx) "c") = Some origin /\
    forall h, let v := set_reg S64 RSI loc (tested u thread h) in
    reaches mode c (pc+4)%nat v -> valid_call w poll_helper v /\
    FileCall.owned c (lc_mem l) v (wrap S64 (stack v - 8)) 8 Write /\
    forall t, call_helper rt poll_helper v = Some t ->
      let p := effective_address (mkAddress RBP (eight - cx_base cx)) t in
      FileCall.owned c (lc_mem l) (set_reg S64 RAX origin t) p 8 Write /\
      accessible S64 p t = true /\ (reaches mode c finish (restore cx t origin) ->
        exists next, lreachable ge lo l next /\ run (cut finish) next finish (restore cx t origin))) ->
  run false l pc u.
Proof.
  intros thread saved done finish Honest Reach Here Inside Target Comp Slot Fit Disp Safe Map Word Range State Fast Slow.
  pose proof (SelectExternal.compiled_external md code poll_helper Comp eq_refl) as External.
  unfold finish, rpollcheck, slot_load, with_slot in *. rewrite Slot in Here, Inside, Target, Fast, Slow.
  cbn [app origin_store List.length] in Here, Inside, Target, Fast, Slow.
  replace (pc + 8)%nat with (S (S (S (S (S (S (S (S pc)))))))) in * by lia.
  eapply advance_by with (i:=Ordinary (ILoad S64 (mkAddress RBP (-d)) RDI));
    [exact Reach|at_line 0%nat|apply ordinary_here; discriminate|exact (f_equal (option_map Basic) (decode_stack_load d "rdi" RDI Fit eq_refl))|reflexivity| |].
  - intros p n r E. injection E as <- <- <-. exact Safe.
  - intro h0. exists None, (S pc), (set_reg S64 RDI thread u). split.
    { cbn [audit_step Amd64Step.step]. fold saved. rewrite Map. unfold word_at in Word. now rewrite Word. }
    split; [reflexivity|]. intros R1. exists l. split; [apply rt_refl|rewrite Inside by lia].
    assert (Addr : effective_address (mkAddress RDI thread_state) (set_reg S64 RDI thread u) = thread + thread_state).
    { unfold effective_address. cbn [address_base address_displacement]. rewrite get_set_reg_same by easy.
      assert (Bounds : 0 <= thread < size_modulus S64) by (unfold thread, tls, get_reg; apply wrap_range).
      rewrite (wrap_small S64 thread Bounds). apply wrap_small. unfold thread_state in *. lia. }
    eapply advance_by with (i:=TestByte 14 (mkAddress RDI thread_state)); [exact R1|at_line 1%nat|apply ordinary_here; discriminate|reflexivity|reflexivity| |].
    { intros p n r E. injection E as <- <- <-. rewrite Addr. right. left. unfold thread, thread_state. split; [lia|]. split; [lia|discriminate]. }
    intro h. exists None, (S (S pc)), (tested u thread h). split.
    { cbn [audit_step]. rewrite Addr. change (accessible S8 _ _) with (accessible S8 (thread + thread_state) u). rewrite State. reflexivity. }
    split; [reflexivity|]. intros R2. exists l. split; [apply rt_refl|rewrite Inside by lia].
    eapply advance_by with (i:=Jump (Some CondE) done); [exact R2|at_line 2%nat|apply ordinary_here; discriminate|reflexivity|reflexivity|discriminate|].
    intro h2. cbn [audit_step]. change (condition_holds _ _) with (poll_clear u thread).
    destruct (poll_clear u thread) eqn:Clear.
    { do 3 eexists. split; [reflexivity|]. split; [exact Target|]. apply Fast. reflexivity. }
    destruct (Slow eq_refl) as (Normal & Catch & Call).
    do 3 eexists. split; [reflexivity|]. split; [reflexivity|]. intros R3. exists l. split; [apply rt_refl|rewrite Inside by lia].
    eapply advance_by with (i:=Rip (origin_label (cx_name cx) "n") RSI); [exact R3|at_line 3%nat|apply ordinary_here; discriminate|reflexivity|reflexivity|discriminate|].
    intro h3. cbn [audit_step]. rewrite Normal. do 3 eexists. split; [reflexivity|]. split; [reflexivity|].
    intros R4. exists l. split; [apply rt_refl|rewrite Inside by lia].
    specialize (Call h). rewrite !Nat.add_succ_r, Nat.add_0_r in Call. destruct (Call R4) as (Valid & SlotOK & Return).
    destruct (poll_returns _ _ Honest _ Valid) as [t E]. destruct (Return t E) as (WriteOK & Access & Resume).
    eapply advance_by with (i:=Invoke poll_helper); [exact R4|at_line 4%nat|eapply runtime_here; [at_line 4%nat|exact External|reflexivity]| |reflexivity| |].
    { unfold file_decode. change (local_call _ _) with (label_pc code poll_helper). rewrite External. reflexivity. }
    { intros p n r Touch. injection Touch as <- <- <-. exact SlotOK. }
    intro h4. cbn [audit_step]. rewrite E. do 3 eexists. split; [reflexivity|]. split; [reflexivity|].
    intros R5. exists l. split; [apply rt_refl|rewrite Inside by lia].
    eapply advance_by with (i:=Rip (origin_label (cx_name cx) "c") RAX); [exact R5|at_line 5%nat|apply ordinary_here; discriminate|reflexivity|reflexivity|discriminate|].
    intro h5. cbn [audit_step]. rewrite Catch. do 3 eexists. split; [reflexivity|]. split; [reflexivity|].
    intros R6. exists l. split; [apply rt_refl|rewrite Inside by lia].
    eapply advance_by with (i:=Ordinary (IStore S64 RAX (mkAddress RBP (eight - cx_base cx))));
      [exact R6|at_line 6%nat|apply ordinary_here; discriminate| |reflexivity| |].
    { replace (eight - cx_base cx) with (- (cx_base cx - eight)) in * by lia.
      exact (f_equal (option_map Basic) (decode_stack_store _ "rax" RAX Disp eq_refl)). }
    { intros p n r Eq. injection Eq as <- <- <-. exact WriteOK. }
    intro h6. exists None, (S (S (S (S (S (S (S pc))))))), (restore cx t origin). split.
    { cbn [audit_step Amd64Step.step]. rewrite get_set_reg_same by easy.
      change (accessible _ _ _) with (accessible S64 (effective_address (mkAddress RBP (eight - cx_base cx)) t) t).
      rewrite Access. reflexivity. }
    split; [reflexivity|]. intros Arrive.
    assert (Label : nth_error code (S (S (S (S (S (S (S pc))))))) = Some (label done)) by (at_line 7%nat).
    destruct (Resume (reach_label mode c _ _ _ Arrive Label)) as (next & Path & Continue).
    exists next. split; [exact Path|]. rewrite Inside by lia. eapply routed_skip; eassumption.
Qed.
End Edge.

(** ## Returning from a handshake

    What can the collector change while the loop waits? It can map
    new pages and redirect pointers to freed objects. It must leave
    the callers' saved words and the objects they still need intact. *)

Lemma lent_stack c x : limit (call_machine c) - stack_slack <= x < stack (call_machine c) + 8 -> lent c x.
Proof. apply SelectRetained.lent_stack. Qed.

Lemma call_loan_by w md c {rt code} (a : addresses rt code) (mode : routing a) pc name v m :
  honest w rt -> compiles_to_amd64 md code -> returns_outside a c /\ services mode w md c ->
  reaches mode c pc v -> nth_error code pc = Some (ins0 "call" [plt name]) ->
  SelectExternal.runtime_name name = true -> ~ reporter name -> represents_memory w v m -> SelectRuntime.site (call_machine c) name v ->
  coherent v (lock_state w (bytes v) (tls (call_machine c))) ->
  helper_input w (call_machine c) name v -> valid_call w name v /\ borrows w c name v.
Proof.
  intros H Comp [Out Sites] Reach Here Runtime Ordinary Hist Site Lock Input.
  pose proof (SelectExternal.compiled_external md code name Comp Runtime) as External.
  pose proof (service_here mode w c pc v _ Reach Here (runtime_here mode pc name v Here External Runtime)
    (ex_intro _ name (conj Here (conj Ordinary (or_introl Runtime))))) as Service.
  eapply Sites; try eassumption; [left; split; [exact External|reflexivity]|now left].
Qed.

(** The active frame contributes the head. The suspended frames
    supply the rest of the chain down to the caller's link. *)
Lemma active_prefix c md cs entry v links rc : chain md (call_machine c) cs entry v links ->
  frame rc entry v -> rc_framed rc = true -> tls v = tls (call_machine c) ->
  stack v <= stack (call_machine c) -> top v <> 0 -> top v < stack (call_machine c) + 8 ->
  helper_prefix c v.
Proof.
  intros Chain Frame Framed Thread Range NZ High.
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (_ & _ & TLS).
  unfold helper_prefix. cbn zeta. unfold top_link. rewrite <- Thread.
  split; [exact Range|]. split; [exact NZ|]. split; [exact High|]. exists links.
  pose proof (suspended_prefix _ _ _ _ _ _ _ Chain Frame) as Links.
  rewrite Framed in Links. unfold top_link in Links. rewrite TLS in Links.
  rewrite Thread. exact Links.
Qed.

Lemma poll_return w md c l K ro arrays rt v t :
  SelectRuntime.ready w md c -> helper_prefix c v ->
  honest w rt -> valid_call w poll_helper v -> borrows w c poll_helper v ->
  call_helper rt poll_helper v = Some t -> retained_on w md c l v K ro arrays ->
  rooted w K v (reg64_at v RSI) (lc_mem l) -> backed c v ->
  thread_call 0 (Some (top v + 8)) v t /\ retained_on w md c l t K ro arrays /\ backed c t /\
  (forall x, stack v <= x < stack (call_machine c) + 8 -> limit (call_machine c) <= stack v ->
    top v + 16 <= x -> ~ (tls (call_machine c) <= x < tls (call_machine c) + 24) -> bytes t x = bytes v x).
Proof.
  intros Ready Prefix H Valid Loan Call State Roots Map.
  destruct (poll_ok _ _ H K v t Valid Call) as [Conv Survive].
  destruct (borrowed_ok _ _ H _ poll_helper _ _ Valid Loan Call) as (Maps & Keep & Locks & _ & Saved & _ & _ & Caches).
  pose proof (retained_heap _ _ _ _ _ _ _ _ State) as Heap.
  destruct State as [Hist Lock Apart Private Data Meta Shadows Initial Held Hidden].
  destruct (Survive _ _ _ Hist Roots Heap) as (Next & _ & _ & _ & Rules & Protect & Space & Stable).
  destruct (Locks Lock Apart) as [Lock' Apart'].
  split; [exact Conv|]. split.
  { constructor; try assumption; [now apply (Stable c Loan)|exact (cache_unchanged _ _ _ _ _ _ Data Caches)|
      exact (Protect c Loan Meta)|exact (Rules c Loan Shadows)|eapply keep_metadata; eassumption|].
    eapply held_helper with (name:=poll_helper); [exact Ready|exact H|exact Valid|exact Loan|exact Call|exact Prefix|eassumption|exact Held|apply (Space c Loan)|auto|].
    intros lw cap Same Lower. eapply home_change; [exact Lower|reflexivity|auto|auto|auto|exact Same]. }
  split; [intros x L; rewrite Maps by assumption; now apply Map|].
  intros x Range Bound Hole Outside. apply Keep; [apply lent_stack; unfold stack_slack; lia|assumption|].
  change (stack v + 0 <= x /\ (x < top v + 8 \/ top v + 8 + 8 <= x) /\ True). intuition lia.
Qed.

(** The caller writes the catching origin in the same word the
    helper could change. This write preserves the calling convention
    and restores the frame without assuming a fixed heap mapping. *)
Lemma restore_call cx v t origin :
  thread_call 0 (Some (top v + 8)) v t ->
  effective_address (mkAddress RBP (eight - cx_base cx)) v = top v + 8 ->
  (top v + 16 <= reg64_at v RDI + 16 \/ reg64_at v RDI + 24 <= top v + 8) ->
  effective_address (mkAddress RBP (eight - cx_base cx)) t = top v + 8 /\
  thread_call 0 (Some (top v + 8)) v (restore cx t origin).
Proof.
  intros [[Regs Words] Link] Address Apart.
  assert (Eq : effective_address (mkAddress RBP (eight - cx_base cx)) t = top v + 8).
  { unfold effective_address in *. cbn [address_base]. rewrite Regs by (simpl; intuition discriminate). exact Address. }
  split; [exact Eq|]. unfold restore. rewrite Eq. split.
  - constructor.
    + intros r Keep. change (get_reg S64 r (set_reg S64 RAX origin t) = get_reg S64 r v).
      rewrite get_set_reg_other by (intro; subst; apply Keep; now left). now apply Regs.
    + intros x Safe. destruct (Words x Safe) as [Word Map]. split; [|exact Map].
      unfold word_at. cbn [set_bytes set_reg bytes]. rewrite read_write_at_apart; [exact Word|].
      exact (proj2 (proj2 Safe)).
  - unfold word_at. cbn [set_bytes set_reg bytes]. rewrite read_write_at_apart; [exact Link|].
    unfold thread_top_frame. change (reg64_at v RDI + 16 + 8 <= top v + 8 \/ top v + 8 + 8 <= reg64_at v RDI + 16). lia.
Qed.

Section Slow.
Context {rt code} (a : addresses rt code) (mode : routing a) (w : world) (md : Syntax.module) (c : function_call).
Let s := call_machine c.

(** The loop has already moved the values it needs for the next
    iteration. We wait until the helper returns before we read the
    two registers it can overwrite. *)
Theorem slow_poll_by pc l pm rc entry links st K ro arrays v origin :
  let cx := rc_cx rc in let p := top v + 8 in
  SelectRuntime.ready w md c -> honest w rt -> compiles_to_amd64 md code -> returns_outside a c /\ services mode w md c ->
  reaches mode c pc v -> nth_error code pc = Some (ins0 "call" [plt poll_helper]) ->
  limit s <= stack v <= stack s -> stack v mod 16 = 0 ->
  chain md s (lc_callers l) entry v links -> protected pm rc entry v ->
  rc_framed rc = true -> top v <> 0 ->
  homes pm rc entry st v -> frame rc entry v ->
  retained_on w md c l v K ro arrays -> rooted w K v (reg64_at v RSI) (lc_mem l) -> backed c v ->
  effective_address (mkAddress RBP (eight - cx_base cx)) v = p ->
  stack v <= p -> p + 8 <= stack entry -> (stack s + 8 <= tls s \/ tls s + 24 <= stack v) ->
  accessible S64 p s = true ->
  valid_call w poll_helper v /\ borrows w c poll_helper v /\ forall t, call_helper rt poll_helper v = Some t ->
    let u := restore cx t origin in
    effective_address (mkAddress RBP (eight - cx_base cx)) t = p /\
    FileCall.owned c (lc_mem l) (set_reg S64 RAX origin t) p 8 Write /\ accessible S64 p t = true /\
    retained_on w md c l u K ro arrays /\ backed c u /\ chain md s (lc_callers l) entry u links /\
    homes pm rc entry (after_poll st u) u /\ frame rc entry u.
Proof.
  intros cx p Ready H Comp Out Reach Here Range Align Chain Protect Framed NZ Homes Frame State Roots Map Addr Lo Hi Sep Access.
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (Bound & _ & TLS).
  assert (Thread : reg64_at v RDI = tls s) by (rewrite <- TLS; exact (proj1 Protect)).
  assert (Site : SelectRuntime.site s poll_helper v).
  { split; [exact Range|]. split; [exact Align|]. split; [now left|]. right. right. right. right. left. reflexivity. }
  destruct (call_loan_by _ _ _ a mode _ _ _ _ H Comp Out Reach Here eq_refl
    ltac:(unfold reporter; simpl; intuition discriminate)
    (history_at _ _ _ _ _ _ _ _ State) Site (locks_at _ _ _ _ _ _ _ _ State) ltac:(intros Bad; discriminate)) as [Valid Loan].
  split; [exact Valid|]. split; [exact Loan|]. intros t Call u.
  assert (Prefix : helper_prefix c v).
  { eapply active_prefix; [exact Chain|exact Frame|exact Framed|exact Thread| |exact NZ|]; fold s; unfold p in Hi; lia. }
  destruct (poll_return _ _ _ _ _ _ _ _ _ _ Ready Prefix H Valid Loan Call State Roots Map) as (Conv & Next & Maps & Keep).
  destruct (restore_call cx v t origin Conv Addr ltac:(rewrite Thread; unfold p in *; lia)) as [Eq Rest].
  split; [exact Eq|]. split; [left; fold s; unfold stack_slack; lia|]. split.
  - unfold accessible in *. rewrite all_mapped_spec in Access |- *.
    intros i R. rewrite Maps; [now apply Access|]. apply lent_stack. fold s. unfold stack_slack. cbn in R. lia.
  - split.
    + eapply retained_change; [exact Ready|exact Next|reflexivity|].
      intros x Outside. split; [|reflexivity]. unfold u, restore. rewrite Eq. apply write_bytes_outside.
      fold s in Outside. unfold stack_slack in Outside. change (x < p \/ p + 8 <= x). lia.
    + split; [exact Maps|]. split; [|now apply (poll_frame _ _ _ _ v)].
      eapply suspended_bytes; [exact Chain|]. intros x R. unfold u, restore. rewrite Eq.
      transitivity (bytes t x).
      * apply write_bytes_outside. change (x < p \/ p + 8 <= x). lia.
      * apply Keep; fold s; unfold stack_slack; unfold p in *; lia.
Qed.
End Slow.

(** The flag test and the origin load touch neither a home nor a
    saved register. The fast path needs no roots or helper contract. *)
Lemma setup_frame pm rc entry st u h thread loc :
  homes pm rc entry st u -> frame rc entry u ->
  let v := tested u thread h in
  homes pm rc entry st v /\ frame rc entry v /\
  homes pm rc entry st (set_reg S64 RSI loc v) /\ frame rc entry (set_reg S64 RSI loc v).
Proof.
  intros Homes (BP & SP & Slot & Callee & Words) v.
  assert (Preserved : forall t, bytes t = bytes u -> stack t = stack u -> get_reg S64 RBP t = get_reg S64 RBP u ->
    (forall r, get_reg S64 (Amd64AllocatedHome.home_register r) t = get_reg S64 (Amd64AllocatedHome.home_register r) u) ->
    homes pm rc entry st t /\ frame rc entry t).
  { intros t B S P R. split.
    - intros n k h' Member At. specialize (Homes n k h' Member At).
      destruct h'; [now rewrite R|unfold contents; now rewrite B|exact I].
    - unfold frame. rewrite P, S, B. repeat split; try assumption. intros r InR. rewrite R. now apply Callee. }
  destruct (Preserved v eq_refl eq_refl eq_refl ltac:(intros []; reflexivity)) as [H F].
  split; [exact H|]. split; [exact F|]. apply Preserved; try reflexivity. intros []; reflexivity.
Qed.

(** The loop resumes at the same instruction whether or not it calls
    the runtime. Only the branch that makes the call needs to show
    how the collector finds the pointers on the stack. *)
Theorem poll_edge_by {OutsideStep : OpenIR.effect} {rt code} (a : addresses rt code) (mode : routing a) ge lo cut rep result c start l w md
    pc pm rc block tag d u loc origin entry links st K ro arrays :
  let s := call_machine c in let cx := rc_cx rc in let thread := tls s in
  let saved := effective_address (mkAddress RBP (-d)) u in
  let finish := (pc + List.length (rpollcheck cx block tag))%nat in
  let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut rep c in
  lc_mem start = lc_mem l ->
  SelectRuntime.ready w md c -> honest w rt -> compiles_to_amd64 md code -> returns_outside a c /\ services mode w md c ->
  reaches mode c pc u -> placed_at code pc (rpollcheck cx block tag) ->
  (forall j, (pc < j < finish)%nat -> cut j = false) -> label_pc code (local_label cx block tag "poll") = Some finish ->
  slot cx KThread = Some d ->
  fits_signed S32 (-d) = true -> fits_signed S32 (eight - cx_base cx) = true ->
  FileCall.owned c (lc_mem start) u saved 8 Read -> accessible S64 saved u = true ->
  word_at u saved = thread -> thread + thread_state < size_modulus S64 ->
  accessible S8 (thread + thread_state) u = true ->
  chain md s (lc_callers l) entry u links -> homes pm rc entry st u -> frame rc entry u ->
  retained_on w md c l u K ro arrays -> backed c u ->
  (poll_clear u thread = false ->
    symbol_address rt (origin_label (cx_name cx) "n") = Some loc /\
    symbol_address rt (origin_label (cx_name cx) "c") = Some origin /\
    forall h, let v := set_reg S64 RSI loc (tested u thread h) in let p := top v + 8 in
    limit s <= stack v <= stack s /\ stack v mod 16 = 0 /\ protected pm rc entry v /\
    rc_framed rc = true /\ top v <> 0 /\
    rooted w K v (reg64_at v RSI) (lc_mem l) /\ effective_address (mkAddress RBP (eight - cx_base cx)) v = p /\
    stack v <= p /\ p + 8 <= stack entry /\ (stack s + 8 <= tls s \/ tls s + 24 <= stack v) /\ accessible S64 p s = true) ->
  (forall v st', reaches mode c finish v -> retained_on w md c l v K ro arrays -> backed c v ->
    chain md s (lc_callers l) entry v links -> homes pm rc entry st' v -> frame rc entry v ->
    (st' = st /\ bytes v = bytes u /\ mapped v = mapped u \/ st' = after_poll st v /\
      exists h t, let arg := set_reg S64 RSI loc (tested u thread h) in
        valid_call w poll_helper arg /\ borrows w c poll_helper arg /\
        call_helper rt poll_helper arg = Some t /\ v = restore cx t origin) ->
    exists next, lreachable ge lo start next /\ run (cut finish) next finish v) ->
  run false start pc u.
Proof.
  intros s cx thread saved finish run Mem Ready H Comp Out Reach Here Inside Target Slot Fit Disp Safe Map Word Range State
    Chain Homes Frame Retained Back Slow Next.
  eapply (poll_interval_by a mode ge lo cut rep result c start w md pc cx block tag d u loc origin); try eassumption.
  - intros h _ Arrive. destruct (setup_frame _ _ _ _ _ h thread loc Homes Frame) as (Home & Fr & _).
    apply (Next _ st Arrive); [|exact Back|eapply chain_bytes; [exact Chain|reflexivity]|exact Home|exact Fr|left; repeat split].
    eapply retained_change; [exact Ready|exact Retained|reflexivity|]. intros x _. split; reflexivity.
  - intros Clear. destruct (Slow Clear) as (Normal & Catch & Inputs). split; [exact Normal|]. split; [exact Catch|].
    intros h v At. destruct (Inputs h) as (Bounds & Align & Protect & Framed & NZ & Roots & Address & Low & High & Sep & Access).
    destruct (setup_frame _ _ _ _ _ h thread loc Homes Frame) as (_ & _ & Home & Fr).
    assert (Call : nth_error code (pc+4)%nat = Some (ins0 "call" [plt poll_helper])).
    { apply Here. unfold rpollcheck, slot_load, with_slot. rewrite Slot. reflexivity. }
    assert (Keep : retained_on w md c l v K ro arrays).
    { eapply retained_change; [exact Ready|exact Retained|reflexivity|]. intros x _. split; reflexivity. }
    destruct (slow_poll_by a mode w md c _ _ _ _ _ _ _ _ _ _ v origin Ready H Comp Out At Call Bounds Align
      (chain_bytes _ _ _ _ _ _ v Chain eq_refl) Protect Framed NZ Home Fr Keep Roots Back Address Low High Sep Access) as (Valid & Loan & Return).
    split; [exact Valid|]. split.
    { eapply return_slot; [exact (initial_call _ _ _ Ready)|].
      change (limit s <= stack v <= stack s) in Bounds. change (limit s - 1072 <= stack v <= stack s). lia. }
    intros t E p. destruct (Return t E) as (Eq & WriteOK & Access' & Ret & Maps & Chain' & Home' & Fr').
    unfold p. fold cx in Eq. rewrite Eq. split; [now rewrite Mem|]. split; [exact Access'|]. intro Arrive.
    eapply Next; [exact Arrive|exact Ret|exact Maps|exact Chain'|exact Home'|exact Fr'|].
    right. split; [reflexivity|]. exists h, t. split; [exact Valid|]. split; [exact Loan|]. split; [exact E|reflexivity].
Qed.

(** In a single file every instruction follows the file machine.
    We use its schedule and its original reachability test. *)
Definition advance {OutsideStep : OpenIR.effect} {rt code} (a : addresses rt code) hs ge lo cut rep result c l pc u op suf args i Reach At :=
  @advance_by OutsideStep rt code a (FileRun a hs) ge lo cut rep result c l pc u op suf args i Reach At eq_refl.
Definition poll_interval {OutsideStep : OpenIR.effect} {rt code} (a : addresses rt code) hs ge lo cut rep result c l :=
  @poll_interval_by OutsideStep rt code a (FileRun a hs) ge lo cut rep result c l.
Definition call_loan w md c {rt code} (a : addresses rt code) :=
  @call_loan_by w md c rt code a (FileRun a (fun _ _ => fun _ => false)).
Definition slow_poll {rt code} (a : addresses rt code) :=
  @slow_poll_by rt code a (FileRun a (fun _ _ => fun _ => false)).
Definition poll_edge {OutsideStep : OpenIR.effect} {rt code} (a : addresses rt code) hs :=
  @poll_edge_by OutsideStep rt code a (FileRun a hs).
