(** An external helper call occupies one line in the file machine.
    The call must either return to the next line or stop for a reason
    the IR simulation accepts. We obtain the runtime's permission to
    borrow the stack from the execution that reached this line. *)

From Stdlib Require Import List String Bool ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import SelectFootprint Asm Layout EmitData Amd64Word Amd64Memory Amd64Machine
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64File Amd64Checks
  Amd64NativeHeap Amd64GetterCold Located Gimso SelectTerms SelectRep SelectFile
  SelectDriver SelectRuntime SelectRetained SelectPoll SelectGetter.
From Backend Require SelectExternal.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(** The helper contract controls the result. The call instruction
    itself needs permission to save the return address. *)
Theorem borrowed_line_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} w md {rt code} (a : addresses rt code) (mode : routing a) ge lo cut rep c l pc v name (Local : stays mode (ins0 "call" [plt name]) v) :
  let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut rep c in
  SelectRuntime.ready w md c -> honest w rt ->
  reaches mode c pc v -> nth_error code pc = Some (ins0 "call" [plt name]) ->
  label_pc code name = None -> name <> "_setjmp" -> ~ reporter name -> limit (call_machine c)-1072 <= stack v <= stack (call_machine c) ->
  checked_input w name v -> borrows w c name v ->
  (forall why, allowed_stop w name v why -> finished result ge lo c l (RuntimeStop name why) v) ->
  (forall t, valid_call w name v -> borrows w c name v -> call_helper rt name v = Some t ->
    borrowed_storage w c name v t -> reaches mode c (S pc) t ->
    exists next, lreachable ge lo l next /\ run (cut (S pc)) next (S pc) t) -> run false l pc v.
Proof.
  intros run Ready H Reach Here External Native Ordinary Range Valid Loan Stop Return.
  assert (Other : name <> "filc_optimized_access_check_fail") by (intro E; apply Ordinary; subst; unfold reporter; simpl; auto).
  assert (No : reporter_reason name = None).
  { unfold reporter_reason. repeat match goal with |- context [if String.eqb name ?s then _ else _] =>
      destruct (String.eqb_spec name s); [subst; exfalso; apply Ordinary; unfold reporter; simpl; auto 9|] end.
    reflexivity. }
  eapply routed_line; [exact Here|exact Local| |].
  - exists (Basic (Invoke name)). split.
    2: { intros p n r Touch. injection Touch as <- <- <-. left.
         eapply return_slot; [exact (initial_call _ _ _ Ready)|exact Range]. }
    unfold file_decode.
    change (local_call _ _) with (label_pc code name). rewrite External.
    change (extra_decode _) with (match reporter_reason name with
      | Some why => Some (Report why) | None => if String.eqb name "_setjmp" then Some Capture else None end).
    rewrite No. apply String.eqb_neq in Native. rewrite Native.
    change (audit_decode _) with (Some (if String.eqb name "filc_optimized_access_check_fail" then Fail else Invoke name)).
    apply String.eqb_neq in Other. now rewrite Other.
  - intro h. pose proof (external_plt a h pc name v External Other Native) as Step.
    rewrite No in Step. unfold ins0 in Step. unfold helper_result in Step. destruct (call_helper rt name v) as [t|] eqn:Call.
    + rewrite Step. apply (Return t (checked_valid w name v Valid) Loan eq_refl (borrowed_ok _ _ H c name v t Valid Loan Call)).
      eapply reach_step; [exact Reach|exact Here|exact Local|exact Step].
    + destruct (total _ _ H name v Valid Ordinary Call) as [why Halt].
      unfold without_return,runtime_stop in Step. rewrite Halt in Step. rewrite Step. apply Stop. eapply stop_ok; eassumption.
Qed.

Theorem helper_line_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} w md {rt code} (a : addresses rt code) (mode : routing a) ge lo cut rep c l pc v name :
  let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut rep c in
  SelectRuntime.ready w md c -> honest w rt -> compiles_to_amd64 md code -> returns_outside a c /\ services mode w md c ->
  reaches mode c pc v -> nth_error code pc = Some (ins0 "call" [plt name]) ->
  SelectExternal.runtime_name name = true -> name <> "filc_prepare_to_return_with_data" ->
  ~ reporter name -> SelectRuntime.site (call_machine c) name v ->
  represents_memory w v (lc_mem l) -> coherent v (lock_state w (bytes v) (tls (call_machine c))) ->
  helper_input w (call_machine c) name v ->
  (forall why, allowed_stop w name v why -> finished result ge lo c l (RuntimeStop name why) v) ->
  (forall t, valid_call w name v -> borrows w c name v -> call_helper rt name v = Some t ->
    borrowed_storage w c name v t -> reaches mode c (S pc) t ->
    exists next, lreachable ge lo l next /\ run (cut (S pc)) next (S pc) t) -> run false l pc v.
Proof.
  intros run Ready H Comp Out Reach Here Runtime Other Ordinary Site Hist Lock Guard.
  assert (Native : name <> "_setjmp").
  { intro E. subst name. destruct Site as (_ & _ & _ & Listed). unfold compiler_call,reporter,partial,partial_helpers,site_helpers in Listed.
    simpl in Listed. intuition discriminate. }
  pose proof (SelectExternal.compiled_external md code name Comp Runtime) as External.
  destruct (call_loan_by _ _ _ a mode _ _ _ _ H Comp Out Reach Here Runtime Ordinary Hist Site Lock Guard) as [Valid Loan].
  assert (Input : checked_input w name v) by (unfold checked_input; now rewrite (proj2 (String.eqb_neq _ _) Other)).
  refine (borrowed_line_by w md a mode ge lo cut rep c l pc v name (runtime_here mode pc name v Here External Runtime) Ready H Reach Here External Native Ordinary _ Input Loan).
  destruct Site as [Range _]. destruct (_ || _)%bool in Range; [lia|].
  destruct (String.eqb _ _) in Range; [lia|]. destruct (String.eqb _ _) in Range; lia.
Qed.

(** ## The first visit to a global

    The getter starts initialization if either word in the cache
    is zero. When no other initializer is running, the first caller
    takes responsibility for filling in the cache. *)

Definition miss v g := word_at v (address g) = 0 \/ word_at v (address g + 8) = 0.

Lemma payload_range w rt n g flag : honest w rt -> data_cache w n = Some (g,flag) -> 16 <= payload_base g < 2^48.
Proof.
  intros H Row. pose proof (linked_data _ _ H _ _ _ Row) as Link. cbv zeta in Link.
  destruct (existsb _ _) in Link; tauto.
Qed.

Lemma first_owner w rt c v t n g flag : honest w rt -> valid_call w begin_name v ->
  borrowed_storage w c begin_name v t -> call_helper rt begin_name v = Some t ->
  data_cache w n = Some (g,flag) -> begin_pair v = g -> miss v g ->
  lock_state w (bytes v) (reg64_at v RDI) = released ->
  init_completed t = false /\ lock_state w (bytes t) (reg64_at v RDI) = Generation [g] [g].
Proof.
  intros H Valid (_ & _ & _ & _ & _ & _ & _ & Keep) Call Entry Pair Cold Free.
  pose proof (begin_branch _ _ _ _ H Valid Call) as Branch. cbv zeta in Branch. rewrite Free,Pair in Branch.
  destruct (init_completed t); [|now split].
  destruct Branch as (_ & _ & Hit). destruct (Hit eq_refl) as (_ & _ & Left & Right).
  assert (Stable : forall p, p = address g \/ p = address g + 8 -> word_at t p = word_at v p).
  { intros p At. apply read_at_agree. intros i Range. change (0 <= i < 8) in Range.
    exact (proj1 (Keep n g flag Entry (p+i) ltac:(lia))). }
  rewrite Stable in Left,Right by auto. pose proof (payload_range _ _ _ _ _ H Entry).
  unfold miss in Cold. lia.
Qed.

(** Begin can write the origin even when it does not collect. The
    caller needs its exact value for any subsequent relocation. *)
Definition passed v := if reg64_at v RSI =? 0 then word_at v (top v + 8) else reg64_at v RSI.
Lemma begin_return w md rt c l v t K ro arrays :
  SelectRuntime.ready w md c -> helper_prefix c v ->
  honest w rt -> valid_call w begin_name v -> borrows w c begin_name v ->
  call_helper rt begin_name v = Some t -> retained_on w md c l v K ro arrays ->
  rooted w K v (passed v) (lc_mem l) -> top v <> 0 ->
  thread_call 0 (Some (top v + 8)) v t /\ word_at t (top v + 8) = passed v /\
  retained_on w md c l t K ro arrays.
Proof.
  intros Ready Prefix H Valid Loan Call State Roots Frame.
  destruct (start_ok _ _ H v t Valid Call) as (Conv & _ & Origin & Survive).
  destruct (borrowed_ok _ _ H _ begin_name _ _ Valid Loan Call) as (_ & _ & Locks & _ & Saved & _ & _ & Caches).
  pose proof (retained_heap _ _ _ _ _ _ _ _ State) as Heap.
  destruct State as [Hist Lock Apart Private Data Meta Shadows Initial Held Hidden].
  destruct (Survive K _ _ _ Hist Roots Heap) as (Next & _ & _ & _ & Rules & Protect & Space & Stable).
  destruct (Locks Lock Apart) as [Lock' Apart'].
  split; [exact Conv|]. split; [exact (Origin Frame)|].
  constructor; try assumption; [now apply (Stable c Loan)|exact (cache_unchanged _ _ _ _ _ _ Data Caches)|
    exact (Protect c Loan Meta)|exact (Rules c Loan Shadows)|eapply keep_metadata; eassumption|].
  eapply held_helper with (name:=begin_name); [exact Ready|exact H|exact Valid|exact Loan|exact Call|exact Prefix|eassumption|exact Held|apply (Space c Loan)|auto|].
  intros lw cap Same Lower. eapply home_change; [exact Lower|reflexivity|auto|auto|auto|exact Same].
Qed.

(** A batch may invoke other getters. They leave the same initializer
    active, though its pending list and the retained heap can grow. *)
Definition relocator := "filc_execute_constant_relocations".
Lemma relocation_return w md rt c l v t K ro arrays :
  SelectRuntime.ready w md c -> helper_prefix c v ->
  honest w rt -> valid_call w relocator v -> borrows w c relocator v ->
  call_helper rt relocator v = Some t -> retained_on w md c l v K ro arrays ->
  rooted w K v (word_at v (top v + 8)) (lc_mem l) ->
  thread_call 0 (Some (top v + 8)) v t /\ word_at t (top v + 8) = word_at v (top v + 8) /\
  active (lock_state w (bytes t) (reg64_at v RDI)) = active (lock_state w (bytes v) (reg64_at v RDI)) /\
  exists (K' : SelectFootprint.tracked) (ro' : oid -> bool) arrays',
    growth (lc_mem l) K K' ro ro' /\ retained_on w md c l t K' ro' arrays'.
Proof.
  intros Ready Prefix H Valid Loan Call State Roots.
  destruct (relocations_ok _ _ H v t Valid Call) as (Conv & Origin & Survive & _ & _ & _ & Active & _).
  split; [exact Conv|]. split; [exact Origin|]. split; [exact Active|].
  destruct (Survive K _ _ _ (history_at _ _ _ _ _ _ _ _ State) Roots (retained_heap _ _ _ _ _ _ _ _ State))
    as (Hist & _ & _ & _ & _ & _ & _ & Stable).
  eapply publication with (name:=relocator); [exact Ready|exact H|exact Valid|exact Loan|exact Call|exact Prefix|exact State|reflexivity|exact Hist|].
  exact (Stable c Loan (objects_at _ _ _ _ _ _ _ _ State)).
Qed.

(** The last helper leaves the caller's origin untouched. Once the
    helper publishes the address, we can read the object's
    [[capability]] from the cache. *)
Lemma end_return w md rt c l v t K ro arrays n g flag :
  SelectRuntime.ready w md c -> helper_prefix c v ->
  honest w rt -> valid_call w end_name v -> borrows w c end_name v ->
  call_helper rt end_name v = Some t -> retained_on w md c l v K ro arrays ->
  data_cache w n = Some (g,flag) -> active (lock_state w (bytes v) (reg64_at v RDI)) = [g] ->
  stack_word v 0 None (top v + 8) ->
  thread_call 0 None v t /\ word_at t (top v + 8) = word_at v (top v + 8) /\
  lock_state w (bytes t) (reg64_at v RDI) = released /\ published t g /\
  exists (K' : SelectFootprint.tracked) (ro' : oid -> bool) arrays',
    growth (lc_mem l) K K' ro ro' /\ retained_on w md c l t K' ro' arrays' /\
    K' (global_id (payload_base g)) /\ native_root (lc_mem l) ro' (payload_base g) (object_cap (global_id (payload_base g)) flag).
Proof.
  intros Ready Prefix H Valid Loan Call State Entry Active Word.
  destruct (end_ok _ _ H v t Valid Call) as (Conv & _ & Same).
  destruct (end_branch _ _ _ _ g [] H Valid Call Active) as (Free & Hit & _).
  split; [exact Conv|]. split; [exact (proj1 (stack_kept _ _ _ _ (proj1 Conv) _ Word))|].
  split; [exact Free|]. split; [exact Hit|].
  destruct (Same K _ _ _ (history_at _ _ _ _ _ _ _ _ State) (proj1 (proj2 (proj2 (proj2 (shadows_at _ _ _ _ _ _ _ _ State))))) (retained_heap _ _ _ _ _ _ _ _ State))
    as (Hist & _ & _ & _ & _ & _ & _ & Stable).
  destruct (publication _ _ _ _ _ _ _ _ _ end_name _ Ready H Valid Loan Call Prefix State
    eq_refl Hist (Stable c Loan (objects_at _ _ _ _ _ _ _ _ State))) as (K' & ro' & arr & More & Next).
  exists K',ro',arr. split; [exact More|]. split; [exact Next|].
  destruct Hit as (_ & _ & Left & Right). pose proof (payload_range _ _ _ _ _ H Entry).
  destruct (data_at _ _ _ _ _ _ _ _ Next _ _ _ Entry) as (_ & _ & Pair).
  destruct (Pair ltac:(lia) ltac:(lia)) as (_ & _ & Kept & RO & obj & Found & _).
  split; [exact Kept|]. rewrite <- RO. exact (RegionRoot _ _ _ _ Found).
Qed.

(** In a single file every instruction follows the file machine.
    We use its schedule and its original reachability test. *)
Definition borrowed_line {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} w md {rt code} (a : addresses rt code) hs ge lo cut rep c l pc v name :=
  @borrowed_line_by OutsideStep result w md rt code a (FileRun a hs) ge lo cut rep c l pc v name eq_refl.
Definition helper_line {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} w md {rt code} (a : addresses rt code) hs :=
  @helper_line_by OutsideStep result w md rt code a (FileRun a hs).
