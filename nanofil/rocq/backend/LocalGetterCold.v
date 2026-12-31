(** When a [[getter]] finds an empty cache, it saves the thread pointer
    and asks the runtime to initialize the object. We follow the calls
    through publication and restore the saved word using only the stack
    space that the caller lent. *)
From Stdlib Require Import List String Bool ZArith Lia Relations.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics Dominance.
From Backend Require Plan Regs.
From Backend Require Import SelectFootprint Asm Layout EmitData Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Asm
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64AuditDecode Amd64File Amd64Checks
  Amd64NativeHeap Amd64GetterLayout Amd64GetterCache Amd64GetterCold Located Gimso SelectTerms SelectRep SelectFile
  SelectDriver SelectRuntime SelectRetained SelectPoll SelectGetter SelectHelper SelectStack
  Amd64AuditTransfer Amd64AuditRegisters SelectReturn SelectMapKeep SelectAuxGetter.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
From Backend Require Import SelectCold LocalGetterFacts LocalGetterHelper.
Section Cold.
Context {OutsideStep : OpenIR.effect}.
Context {rt code} (a : addresses rt code) (mode : routing a) (ge : genv) (lo : layout)
  (cut : nat -> bool) (rep : function_call -> lconfig -> nat -> machine -> Prop)
  (c : function_call) (l : lconfig).
Context {result : FileCall.exit_contract}.
Let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut rep c.

Local Ltac row k := let E := fresh in let P := match goal with P : placed_at _ _ _ |- _ => P end in
  pose proof (P k _ eq_refl) as E; rewrite ?Nat.add_succ_r, ?Nat.add_0_r in E; exact E.

Theorem start_generation_by d pc v w md K ro arrays n g flag :
  let s := call_machine c in
  facts w md c -> honest w rt -> compiles_to_amd64 md code -> returns_outside a c /\ services mode w md c ->
  reaches mode c pc v -> placed_at code pc (firstn 3 (skipn 5 (slow_lines d))) ->
  (forall j, (pc < j <= pc+3)%nat -> cut j = false) ->
  limit s - 32 <= stack v <= stack s -> stack v mod 16 = 0 -> reg64_at v RDI = tls s ->
  data_cache w n = Some (g,flag) -> begin_pair v = g -> miss v g ->
  lock_state w (bytes v) (tls s) = released -> retained_on w md c l v K ro arrays ->
  top v <> 0 -> helper_prefix c v -> rooted w K v (passed v) (lc_mem l) ->
  (forall t h, reaches mode c (pc+3)%nat (init_test h t) ->
    borrowed_storage w c begin_name v t -> thread_call 0 (Some (top v + 8)) v t ->
    word_at t (top v + 8) = passed v -> retained_on w md c l t K ro arrays ->
    lock_state w (bytes t) (tls s) = Generation [g] [g] -> run false l (pc+3)%nat (init_test h t)) ->
  run false l pc v.
Proof.
  intros s Ready H Comp Out Reach Here Inside Range Align Thread Entry Pair Cold Free State Frame Prefix Roots Next.
  eapply (helper_line_by w md a mode ge lo cut rep c l pc v begin_name Ready H Comp Out Reach);
    [row 0%nat|reflexivity|discriminate|unfold reporter; simpl; intuition discriminate| |exact (history_at _ _ _ _ _ _ _ _ State)|
     exact (locks_at _ _ _ _ _ _ _ _ State)|intros Bad; discriminate| |].
  - split; [exact Range|]. split; [exact Align|]. split; [now left|]. right. right. now left.
  - intros why [->| ->]; now left.
  - intros t Valid Loan Call Storage At.
    destruct (begin_return _ _ _ _ _ _ _ _ _ _ Ready Prefix H Valid Loan Call State Roots Frame) as (Conv & Saved & Ret).
    rewrite <- Thread in Free.
    destruct (first_owner _ _ _ _ _ _ _ _ H Valid Storage Call Entry Pair Cold Free) as [Own Held].
    rewrite Thread in Held. exists l. split; [apply rt_refl|rewrite Inside by lia].
    eapply advance_by with (i:=Ordinary (IBinary BTest S8 (SImm 1) RAX)); [exact At|row 1%nat|apply ordinary_here; discriminate|reflexivity|reflexivity|discriminate|].
    intro h. exists None, (S (S pc)), (init_test h t). split; [reflexivity|]. split; [reflexivity|].
    intro R2. exists l. split; [apply rt_refl|rewrite Inside by lia].
    eapply advance_by with (i:=Jump (Some CondE) (local_done d)); [exact R2|row 2%nat|apply ordinary_here; discriminate|reflexivity|reflexivity|discriminate|].
    intro h2. cbn [audit_step]. change (condition_holds _ _) with (init_completed t). rewrite Own.
    do 3 eexists. split; [reflexivity|]. split; [reflexivity|]. intro R3. exists l. split; [apply rt_refl|rewrite Inside by lia].
    rewrite !Nat.add_succ_r, Nat.add_0_r in Next. now apply Next.
Qed.

Theorem run_batch_by pc v t u w md K ro arrays g :
  let s := call_machine c in
  facts w md c -> honest w rt -> compiles_to_amd64 md code -> returns_outside a c /\ services mode w md c ->
  reaches mode c pc u -> nth_error code pc = Some (ins0 "call" [plt relocator]) ->
  limit s - 32 <= stack u <= stack s -> stack u mod 16 = 0 -> reg64_at u RDI = tls s ->
  helper_prefix c u -> borrowed_storage w c begin_name v t -> reg64_at v RDI = tls s ->
  (forall p o, linked_frame v (passed v) p o -> stack v <= p /\ word_at v p <> top v) ->
  supported w v (tls s) (passed v) -> rooted w K v (passed v) (lc_mem l) -> bytes u = bytes t -> mapped u = mapped t ->
  thread_call 0 (Some (top v+8)) v t -> word_at t (top v+8) = passed v ->
  retained_on w md c l t K ro arrays -> lock_state w (bytes t) (tls s) = Generation [g] [g] ->
  (forall y K' ro' arr, reaches mode c (S pc) y -> borrowed_storage w c relocator u y ->
    thread_call 0 (Some (top u+8)) u y -> word_at y (top v+8) = passed v ->
    active (lock_state w (bytes y) (tls s)) = [g] -> growth (lc_mem l) K K' ro ro' ->
    retained_on w md c l y K' ro' arr -> run (cut (S pc)) l (S pc) y) -> run false l pc u.
Proof.
  intros s Ready H Comp Out Reach Here Range Align Thread Prefix Storage Original Bounds Support Roots Bytes Map Conv Saved Ret Held Next.
  assert (Head : top u = top v).
  { unfold top at 1. rewrite Thread, <- Original. unfold word_at. rewrite Bytes. exact (proj2 Conv). }
  assert (Origin : word_at u (top u+8) = passed v) by (rewrite Head; unfold word_at; rewrite Bytes; exact Saved).
  assert (State : retained_on w md c l u K ro arrays).
  { eapply retained_change_by; [exact (preserve _ _ _ Ready)|exact Ret|exact Map|]. intros x _. now rewrite Bytes,Map. }
  eapply (helper_line_by w md a mode ge lo cut rep c l pc u relocator Ready H Comp Out Reach);
    [exact Here|reflexivity|discriminate|unfold reporter, relocator; simpl; intuition discriminate| |exact (history_at _ _ _ _ _ _ _ _ State)|
     exact (locks_at _ _ _ _ _ _ _ _ State)|intros Bad; discriminate| |].
  - split; [exact Range|]. split; [exact Align|]. split; [now left|]. right. right. simpl. auto 6.
  - intros why [->| ->]; now left.
  - intros y Valid Loan Call Keep At.
    pose proof (begin_roots _ _ _ _ _ _ _ Storage Original Bounds Bytes Map Head Origin Support Roots) as Traced.
    destruct (relocation_return _ _ _ _ _ _ _ _ _ _ Ready Prefix H Valid Loan Call State Traced)
      as (Preserve & Word & Active & K' & ro' & arr & More & After).
    rewrite Origin, Head in Word. rewrite Thread, Bytes, Held in Active.
    exists l. split; [apply rt_refl|]. eapply Next; eassumption.
Qed.

Theorem finish_generation_by d pc t w md K ro arrays n g flag :
  let s := call_machine c in let v := pass_thread t in
  facts w md c -> honest w rt -> compiles_to_amd64 md code -> returns_outside a c /\ services mode w md c ->
  reaches mode c pc t -> placed_at code pc (skipn 8 (slow_lines d)) ->
  (forall j, (pc < j <= pc+3)%nat -> cut j = false) ->
  limit s - 32 <= stack t <= stack s -> stack t mod 16 = 0 -> reg64_at t RBX = tls s ->
  data_cache w n = Some (g,flag) -> active (lock_state w (bytes t) (tls s)) = [g] ->
  retained_on w md c l t K ro arrays -> helper_prefix c v -> reg64_at v RBP + 8 <= stack s -> stack_word v 0 None (top v+8) ->
  (forall y K' ro' arr, reaches mode c (pc+3)%nat y -> borrowed_storage w c end_name v y ->
    thread_call 0 None v y -> word_at y (top v+8) = word_at v (top v+8) ->
    lock_state w (bytes y) (tls s) = released -> published y g ->
    growth (lc_mem l) K K' ro ro' -> retained_on w md c l y K' ro' arr ->
    K' (global_id (payload_base g)) -> native_root (lc_mem l) ro' (payload_base g) (object_cap (global_id (payload_base g)) flag) ->
    run false l (pc+3)%nat y) -> run false l pc t.
Proof.
  intros s v Ready H Comp Out Reach Here Inside Range Align Saved Entry Held Ret Prefix Ceiling Word Next.
  assert (Thread : reg64_at v RDI = tls s) by (unfold v; now rewrite restore_thread).
  assert (State : retained_on w md c l v K ro arrays).
  { eapply retained_change_by; [exact (preserve _ _ _ Ready)|exact Ret|reflexivity|]. intros x _. split; reflexivity. }
  eapply advance_by with (i:=Ordinary (IMov S64 (SReg RBX) RDI)); [exact Reach|row 0%nat|apply ordinary_here; discriminate|reflexivity|reflexivity|discriminate|].
  intro h. exists None, (S pc), v. split; [reflexivity|]. split; [reflexivity|].
  intro R1. exists l. split; [apply rt_refl|rewrite Inside by lia].
  eapply (helper_line_by w md a mode ge lo cut rep c l (S pc) v end_name Ready H Comp Out R1);
    [row 1%nat|reflexivity|discriminate|unfold reporter; simpl; intuition discriminate| |exact (history_at _ _ _ _ _ _ _ _ State)|
     exact (locks_at _ _ _ _ _ _ _ _ State)| | |].
  - split; [exact Range|]. split; [exact Align|]. split; [now left|]. right. right. right. now left.
  - intros _. rewrite Thread. split.
    + change (active (lock_state w (bytes t) (tls s)) <> []). rewrite Held. discriminate.
    + exact (conj (caches_at _ _ _ _ _ _ _ _ State) Ceiling).
  - intros why Bad. contradiction.
  - intros y Valid Loan Call Storage At.
    rewrite <- Thread in Held.
    destruct (end_return _ _ _ _ _ _ _ _ _ _ _ _ _ Ready Prefix H Valid Loan Call State Entry Held Word)
      as (Conv & Origin & Free & Hit & K' & ro' & arr & More & After & Keep & Root).
    rewrite Thread in Free. exists l. split; [apply rt_refl|rewrite Inside by lia].
    assert (Label : nth_error code (S (S pc)) = Some (label (local_done d))) by (row 2%nat).
    eapply routed_skip; [exact Label|rewrite Inside by lia]. rewrite !Nat.add_succ_r, Nat.add_0_r in Next.
    eapply Next; try eassumption. eapply reach_label; eassumption.
Qed.

End Cold.
Section Initialize.
Context {OutsideStep : OpenIR.effect}.
Context {rt code} (a : addresses rt code) (mode : routing a) (ge : genv) (lo : layout)
  (cut : nat -> bool) (rep : function_call -> lconfig -> nat -> machine -> Prop)
  (c : function_call) (l : lconfig) (w : world) (md : Syntax.module).
Context {result : FileCall.exit_contract}.
Let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut rep c.
Let s := call_machine c.
Hypothesis Ready : facts w md c.
Hypothesis H : honest w rt.
Hypothesis Comp : compiles_to_amd64 md code.
Hypothesis Out : returns_outside a c /\ services mode w md c.

(** Both paths arrive at end with the same saved register and
    return address. Only the set of published objects can grow. *)
Theorem initialize_by d pc v K ro arrays n g flag :
  let rs := rev' (snd (payload_items (local_items d) 0 [])) in
  let last := (pc + 8 + List.length (relocations_call rs (local_object d) (table_name d)))%nat in
  placed_at code pc (cold_lines d) -> (forall j, (pc < j <= last+3)%nat -> cut j = false) ->
  (rs <> [] -> exists p, label_pc code (table_name d) = Some p) -> immediate_fits S32 (Zlength rs) = true ->
  symbol_address rt (local_object d) = Some (payload_base g-16) ->
  reaches mode c (pc+5)%nat v -> limit s - 32 <= stack v <= stack s -> stack v mod 16 = 0 ->
  reg64_at v RDI = tls s -> reg64_at v RBX = tls s ->
  data_cache w n = Some (g,flag) -> begin_pair v = g -> miss v g ->
  lock_state w (bytes v) (tls s) = released -> retained_on w md c l v K ro arrays ->
  top v <> 0 -> helper_prefix c v -> reg64_at v RBP + 8 <= stack s -> stack_word v 0 None (top v+8) -> rooted w K v (passed v) (lc_mem l) ->
  supported w v (tls s) (passed v) ->
  (forall p o, linked_frame v (passed v) p o -> stack v <= p /\ word_at v p <> top v) ->
  (forall y K' ro' arr, reaches mode c (last+3)%nat y -> intact w c v y ->
    word_at y (top v+8) = passed v -> lock_state w (bytes y) (tls s) = released -> published y g ->
    growth (lc_mem l) K K' ro ro' -> retained_on w md c l y K' ro' arr ->
    K' (global_id (payload_base g)) -> native_root (lc_mem l) ro' (payload_base g) (object_cap (global_id (payload_base g)) flag) ->
    run false l (last+3)%nat y) -> run false l (pc+5)%nat v.
Proof.
  intros rs last Here Inside Table Fits Object Reach Range Align Thread BX Entry Pair Cold Free Ret Frame Prefix Ceiling Slot Roots Support Bounds Next.
  assert (Carry : forall u, intact w c v u -> helper_prefix c u).
  { intros u Keep. eapply copy_prefix; [exact Prefix|exact Thread|now rewrite (intact_sp _ _ _ _ Keep)|exact (intact_top _ _ _ _ Keep)|].
    intros p o Link. exact (proj1 (intact_links _ _ _ _ Keep _ Bounds _ _ Link)). }
  unfold cold_lines in Here. fold rs in Here.
  assert (EndRows : placed_at code last (skipn 8 (slow_lines d))).
  { unfold last. rewrite <- Nat.add_assoc. eapply subrows; [exact Here|]. destruct rs; reflexivity. }
  assert (End : forall t (K' : tracked) ro' arr, reaches mode c last t -> intact w c v t ->
    word_at t (top v+8) = passed v -> active (lock_state w (bytes t) (tls s)) = [g] ->
    growth (lc_mem l) K K' ro ro' -> retained_on w md c l t K' ro' arr -> run false l last t).
  { intros t K' ro' arr At Keep Saved Held More State.
    assert (SP := intact_sp _ _ _ _ Keep).
    assert (RB : reg64_at t RBX = tls s) by (rewrite <- BX; apply (intact_regs _ _ _ _ Keep); simpl; intuition discriminate).
    assert (U : intact w c v (pass_thread t)).
    { eapply intact_prepare; [exact Keep|reflexivity|reflexivity|]. intros r Safe. unfold pass_thread.
      rewrite get_set_reg_other; [reflexivity|intro E; subst; apply Safe; simpl; auto 7]. }
    assert (T : reg64_at (pass_thread t) RDI = tls s) by now rewrite restore_thread.
    assert (Head : top (pass_thread t) = top v) by (unfold top at 1; rewrite T; exact (intact_top _ _ _ _ U)).
    eapply (finish_generation_by a mode ge lo cut rep c l d last t w md K' ro' arr n g flag Ready H Comp Out At EndRows);
      [intros; apply Inside; unfold last in *; lia|now rewrite SP|now rewrite SP|exact RB|exact Entry|exact Held|exact State|now apply Carry| | |].
    - unfold reg64_at. rewrite (intact_regs _ _ _ _ U RBP) by (simpl; intuition discriminate). exact Ceiling.
    - rewrite Head. unfold stack_word, reg64_at. rewrite (intact_regs _ _ _ _ U RSP), (intact_regs _ _ _ _ U RBP)
        by (simpl; intuition discriminate). exact Slot.
    - intros y K'' ro'' arr' Arrive Loan Conv Origin Release Hit Grow After Kept Root.
      rewrite Head in Origin. change (word_at y (top v+8) = word_at t (top v+8)) in Origin. rewrite Saved in Origin.
      eapply Next; [exact Arrive| |exact Origin|exact Release|exact Hit| |exact After|exact Kept|exact Root].
      + eapply intact_helper with (name:=end_name); [exact U|exact T|change (agree w v (word_at t (top v+8)) (word_at v (top v+8))); rewrite Saved; exact (proj1 Support)|auto|exact Loan|exact Conv].
      + split.
        * intros b B. destruct (proj1 More b B) as [B' Eq]. rewrite <- Eq. now apply (proj1 Grow).
        * split.
          -- intros k i Hk. apply (proj1 (proj2 Grow)), (proj1 (proj2 More)), Hk.
          -- split.
             ++ intros b obj Found Life. now rewrite (proj1 (proj2 (proj2 Grow)) _ _ Found Life), (proj1 (proj2 (proj2 More)) _ _ Found Life).
             ++ intros b obj New Found Kind. apply (proj2 (proj2 (proj2 More)) b obj); try assumption.
                exact (proj2 (proj2 (proj2 Grow)) b obj New Found Kind). }
  eapply (start_generation_by a mode ge lo cut rep c l d (pc+5)%nat v w md K ro arrays n g flag Ready H Comp Out Reach);
    [eapply subrows; [exact Here|reflexivity]|intros; apply Inside; unfold last; lia|exact Range|exact Align|exact Thread|
     exact Entry|exact Pair|exact Cold|exact Free|exact Ret|exact Frame|exact Prefix|exact Roots|].
  intros t h At Storage Conv Saved State Held. replace (pc+5+3)%nat with (pc+8)%nat in At |- * by lia.
  assert (Keep : intact w c v t).
  { eapply intact_helper; [|exact Thread|now left|now left|exact Storage|exact Conv].
    constructor; [intros r _; reflexivity|unfold top; now rewrite Thread|reflexivity|unfold links_kept; auto|intros; reflexivity|intros; reflexivity|intros; now split|unfold rows_kept,row_storage; repeat split|unfold arrays_kept; repeat split]. }
  assert (Flags : intact w c v (init_test h t)).
  { eapply intact_prepare; [exact Keep|reflexivity|reflexivity|]. intros r _. unfold init_test. now rewrite get_reg_set_flags. }
  unfold last in *. destruct rs as [|r rs].
  - cbn [relocations_call List.length] in End. rewrite Nat.add_0_r in End.
    eapply End with (K':=K) (ro':=ro) (arr:=arrays); [exact At|exact Flags|exact Saved|exact (f_equal active Held)|split; auto|].
    eapply retained_change_by; [exact (preserve _ _ _ Ready)|exact State|reflexivity|]. intros x _. split; reflexivity.
  - destruct (Table ltac:(discriminate)) as [p Link].
    eapply (batch_lines_by a mode ge lo cut rep c l d (pc+8)%nat _ (payload_base g) (address_of a p) r rs At);
      [eapply subrows; [exact Here|reflexivity]|intros; apply Inside; cbn [relocations_call List.length]; lia|
       exact Object|exact (linked _ _ a _ _ Link)|exact Fits|].
    intros Batch Call. set (u := batch_args _ _ _ _) in Batch |- *.
    assert (U : intact w c v u).
    { eapply intact_prepare; [exact Flags|reflexivity|reflexivity|]. intros q Safe.
      unfold u, batch_args, pass_thread. now rewrite !get_set_reg_other by (intro E; subst; apply Safe; simpl; auto 7). }
    assert (T : reg64_at u RDI = tls s).
    { change (reg64_at (pass_thread (init_test h t)) RDI = tls s). rewrite restore_thread, <- BX.
      apply (intact_regs _ _ _ _ Flags). simpl. intuition discriminate. }
    pose proof (intact_sp _ _ _ _ U) as SP.
    eapply (run_batch_by a mode ge lo cut rep c l _ v t u w md K ro arrays g Ready H Comp Out Batch Call);
      [now rewrite SP|now rewrite SP|exact T|now apply Carry|exact Storage|exact Thread|exact Bounds|exact Support|exact Roots|reflexivity|reflexivity|
       exact Conv|exact Saved|exact State|exact Held|].
    intros y K' ro' arr Arrive Loan Preserve Word Active More After.
    cbn [relocations_call List.length] in End, Inside. rewrite Inside by lia.
    replace (S (pc+8+4)) with (pc+8+5)%nat in Arrive |- * by lia.
    eapply End; [exact Arrive| |exact Word|exact Active|exact More|exact After].
    eapply intact_helper with (name:=relocator); [exact U|exact T|change (agree w v (word_at t (top v+8)) (word_at v (top v+8))); rewrite Saved; exact (proj1 Support)|auto|exact Loan|exact Preserve].
Qed.
End Initialize.
Theorem cold_getter_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt code} (a : addresses rt code) (mode : routing a) ge lo cut rep c l w md K ro arrays n g flag align items pc u :
  let d := LocalData (name_text n) flag align items in let s := call_machine c in
  let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut rep c in
  let rs := rev' (snd (payload_items items 0 [])) in let b := payload_base g in
  facts w md c -> honest w rt -> compiles_to_amd64 md code -> returns_outside a c /\ services mode w md c ->
  data_cache w n = Some (g,flag) -> existsb (name_eqb n) (imported_data_names w) = false ->
  retained_on w md c l u K ro arrays -> entry_roots w c l K u -> miss u g ->
  reaches mode c pc u -> placed_at code pc (warm_lines d) -> placed_at code (pc+7)%nat (cold_lines d) ->
  (forall j, (pc <= j < pc+7+List.length (cold_lines d))%nat -> cut j = false) ->
  (rs <> [] -> exists p, label_pc code (table_name d) = Some p) -> immediate_fits S32 (Zlength rs) = true ->
  (exists before after, code = (before ++ Dir (DSection SBss) :: Dir (DP2align (LInt 4)) ::
    Label (LSym (local_cache d)) :: Dir (DZero (LInt 16)) :: after)%list) ->
  8 <= stack u <= stack s -> limit s-32 <= stack u-8 -> (stack u-8) mod 16 = 0 -> separate c u ->
  accessible S64 (stack u-8) u = true ->
  (forall j z K' ro' arr, reaches mode c j z -> nth_error code j = Some (ins0 "ret" []) ->
    intact w c u z -> word_at z (top u+8) = passed u -> lock_state w (bytes z) (tls s) = released ->
    reg64_at z RAX = b -> reg64_at z RDX = b -> growth (lc_mem l) K K' ro ro' ->
    retained_on w md c l z K' ro' arr -> K' (global_id b) -> native_root (lc_mem l) ro' b (object_cap (global_id b) flag) ->
    run false l j z) -> run false l pc u.
Proof.
  intros d s run rs b Ready H Comp Out Entry Local State Roots Cold Reach Warm Here Inside Table Fits Defined Range Low Align Sep Map Next.
  pose proof (linked_data _ _ H _ _ _ Entry) as Links. rewrite Local in Links. destruct Links as (First & Second & Object & Base).
  destruct (data_at _ _ _ _ _ _ _ _ State _ _ _ Entry) as (Left & Right & _).
  set (batch := relocations_call rs (local_object d) (table_name d)).
  assert (Len : List.length (cold_lines d) = (8 + List.length batch + 7)%nat).
  { unfold cold_lines. rewrite !length_app, Nat.add_assoc. reflexivity. }
  rewrite Len in Inside.
  assert (Target : label_pc code (local_slow d) = Some (pc+8)%nat).
  { destruct Comp as (_ & _ & _ & Unique). replace (pc+8)%nat with (S (pc+7)) by lia.
    apply linked_label; [exact Unique|]. pose proof (Here 0%nat _ eq_refl) as L. now rewrite Nat.add_0_r in L. }
  eapply (cache_miss_by a mode ge lo cut rep c l d g pc u Reach Warm Target);
    [intros; apply Inside; lia|exact First|exact Second|exact Left|exact Right|exact Cold|exact Defined|].
  intros t At Bytes Maps Regs.
  assert (SP : stack t = stack u) by (apply Regs; discriminate).
  assert (GP : symbol_address rt (local_cache d) = Some (address g) /\ 0 <= address g < size_modulus S64).
  { change (linked_word rt (local_cache d) 0 = Some (address g)) in First.
    unfold linked_word in First. destruct (symbol_address _ _) as [x|]; [|discriminate].
    destruct (_ && _)%bool eqn:Test; [|discriminate]. rewrite !andb_true_iff, !Z.leb_le in Test. injection First as Eq.
    split; [f_equal; lia|lia]. }
  replace (pc+8)%nat with (pc+7+1)%nat in At |- * by lia.
  eapply (save_thread_by a mode ge lo cut rep c l d _ g t At);
    [eapply subrows; [exact Here|reflexivity]|intros; apply Inside; lia|rewrite SP; exact Range|rewrite SP; exact Low|rewrite SP; unfold accessible; now rewrite Maps|
     exact (proj1 GP)|exact Object|].
  intro Start. set (v := begin_args g t) in Start |- *.
  replace (pc+7+1+4)%nat with (pc+7+5)%nat in Start |- * by lia.
  assert (P : stack v = stack u-8) by (change (stack (push_address t (reg64_at t RBX)) = stack u-8); rewrite pushed_stack; lia).
  assert (B : bytes v = write_at S64 (bytes u) (stack u-8) (reg64_at u RBX)) by (apply pushed_bytes; [exact Bytes|exact SP|apply Regs; discriminate|lia]).
  assert (Keep : forall r, r <> RAX -> r <> RDX -> r <> RCX -> r <> RBX -> r <> RSP -> reg64_at v r = reg64_at u r).
  { intros r X Y C B' S'. unfold v, begin_args, push_address, reg64_at. rewrite !get_set_reg_other by assumption. now apply Regs. }
  assert (Outside : forall x, x < stack v \/ stack u <= x -> bytes v x = bytes u x).
  { intros x R. rewrite B. apply write_bytes_outside. change (x < stack u-8 \/ stack u-8+8 <= x). lia. }
  destruct (push_facts_by w md c l K u v (preserve _ _ _ Ready) (history_at _ _ _ _ _ _ _ _ State) Roots ltac:(fold s; lia) P (proj2 Range) Sep
    ltac:(apply Keep; discriminate) ltac:(apply Keep; discriminate) ltac:(apply Keep; discriminate) Maps Outside)
    as (Head & Arg & (Thread & Free & Frame & High & Bounds & Prefix & Support & Traced) & Private).
  assert (Pair : begin_pair v = g).
  { unfold begin_pair, v, begin_args, reg64_at. rewrite get_set_reg_other by discriminate.
    rewrite !get_set_reg_same by reflexivity. rewrite wrap_small by exact (proj2 GP).
    rewrite wrap_small by (change (0 <= payload_base g-16 < 2^64); lia). rewrite Z.sub_add. now destruct g. }
  assert (BX : reg64_at v RBX = tls s).
  { fold s in Thread. rewrite <- Thread, (Keep RDI) by discriminate. unfold v, begin_args, reg64_at.
    rewrite !get_set_reg_other by discriminate. rewrite get_set_reg_same by reflexivity.
    rewrite wrap_small by apply get_reg_range. apply Regs; discriminate. }
  assert (Miss : miss v g).
  { assert (Stable : forall p, p = address g \/ p = address g+8 -> word_at v p = word_at u p).
    { intros p Q. apply read_at_agree. intros i R. change (0 <= i < 8) in R. apply Outside.
      pose proof (proj2 (proj2 (data _ _ _ Ready) _ _ _ Entry (p+i) ltac:(lia))) as Apart.
      unfold reserved,stack_slack in Apart. fold s in Apart. lia. }
    unfold miss. now rewrite !Stable by auto. }
  eapply (initialize_by a mode ge lo cut rep c l w md Ready H Comp Out d (pc+7)%nat v K ro arrays n g flag Here);
    [intros j J; change (pc+7 < j <= pc+7+8+List.length batch+3)%nat in J; apply Inside; lia|exact Table|exact Fits|exact Object|exact Start|fold s; lia|now rewrite P|
     exact Thread|exact BX|exact Entry|exact Pair|exact Miss|exact Free| | |exact Prefix|exact (proj2 High)| |exact Traced|exact Support|exact Bounds|].
  - eapply retained_change_by; [exact (preserve _ _ _ Ready)|exact State|exact Maps|exact Private].
  - rewrite Head. pose proof (proj1 (proj2 (proj2 Roots))). lia.
  - unfold stack_word. change (stack v + 0 <= top v + 8 /\ top v + 8 + 8 <= reg64_at v RBP + 16 /\ True). intuition lia.
  - intros y K' ro' arr Arrive Intact Saved Release Hit More After Kept Root.
    rewrite Head,Arg in Saved.
    assert (Other : forall r, ~ In r caller_saved -> r <> RSP -> r <> RBX -> reg64_at v r = reg64_at u r).
    { intros r Safe Q X. apply Keep; try assumption; intro E; subst r; apply Safe; simpl; auto 10. }
    assert (Restores : word_at y (stack y) = reg64_at u RBX -> kept_regs u (answer y b) caller_saved).
    { intros Word r Safe. unfold answer, popped. rewrite Word. fold (stack y). rewrite (intact_sp _ _ _ _ Intact), P, Z.sub_add.
      rewrite !get_set_reg_other by (intro E; subst r; apply Safe; simpl; auto 6).
      assert (Dec : forall q : gpr, {r = q} + {r <> q}) by decide equality.
      destruct (Dec RBX) as [->|X].
      - rewrite get_set_reg_same by reflexivity. apply wrap_small, get_reg_range.
      - rewrite get_set_reg_other by assumption. destruct (Dec RSP) as [->|Q].
        + rewrite get_set_reg_same by reflexivity. apply wrap_small, get_reg_range.
        + rewrite get_set_reg_other by assumption. rewrite (intact_regs _ _ _ _ Intact _ Safe). now apply Other. }
    destruct (restore_word_by w md c u v y (answer y b) _ (preserve _ _ _ Ready) Intact P Head Maps B (get_reg_range _ _ _) eq_refl eq_refl Restores
      ltac:(fold s; lia) (proj2 Range) (proj1 (proj2 (proj2 Roots))) Sep Map) as (_ & Access & Restored).
    assert (Valid : 0 <= b < size_modulus S64) by (change (0 <= payload_base g < 2^64); lia).
    eapply (result_lines_by a mode ge lo cut rep c l d _ y b Arrive);
      [|intros j J; unfold batch,rs in Inside; cbn [d local_items] in J,Inside; apply Inside; lia|rewrite (intact_sp _ _ _ _ Intact); fold s; lia|exact Access|exact Object|exact Valid|].
    + rewrite <- (Nat.add_assoc _ _ 3), <- (Nat.add_assoc _ 8 _). eapply subrows; [exact Here|].
      unfold cold_lines. destruct (rev' (snd (payload_items (local_items d) 0 []))); reflexivity.
    + intros Return Line. eapply Next; [exact Return|exact Line|exact Restored|exact Saved|exact Release| | |exact More| |exact Kept|exact Root].
      * unfold answer, reg64_at. rewrite get_set_reg_other by discriminate. rewrite get_set_reg_same by reflexivity. now apply wrap_small.
      * unfold answer, reg64_at. rewrite get_set_reg_same by reflexivity. now apply wrap_small.
      * eapply retained_change_by; [exact (preserve _ _ _ Ready)|exact After|reflexivity|]. intros x _. split; reflexivity.
Qed.

(** A caller with fixed arguments supplies the same four facts. This
    recovers the statement of [SelectCold.cold_getter_by] without using
    its proof. *)
Corollary fixed_cold {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt code} (a : addresses rt code) (mode : routing a) ge lo cut rep c l w md K ro arrays n g flag align items pc u :
  let d := LocalData (name_text n) flag align items in let s := call_machine c in
  let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut rep c in
  let rs := rev' (snd (payload_items items 0 [])) in let b := payload_base g in
  SelectRuntime.ready w md c -> honest w rt -> compiles_to_amd64 md code -> returns_outside a c /\ services mode w md c ->
  data_cache w n = Some (g,flag) -> existsb (name_eqb n) (imported_data_names w) = false ->
  retained_on w md c l u K ro arrays -> entry_roots w c l K u -> miss u g ->
  reaches mode c pc u -> placed_at code pc (warm_lines d) -> placed_at code (pc+7)%nat (cold_lines d) ->
  (forall j, (pc <= j < pc+7+List.length (cold_lines d))%nat -> cut j = false) ->
  (rs <> [] -> exists p, label_pc code (table_name d) = Some p) -> immediate_fits S32 (Zlength rs) = true ->
  (exists before after, code = (before ++ Dir (DSection SBss) :: Dir (DP2align (LInt 4)) ::
    Label (LSym (local_cache d)) :: Dir (DZero (LInt 16)) :: after)%list) ->
  8 <= stack u <= stack s -> limit s-32 <= stack u-8 -> (stack u-8) mod 16 = 0 -> separate c u ->
  accessible S64 (stack u-8) u = true ->
  (forall j z K' ro' arr, reaches mode c j z -> nth_error code j = Some (ins0 "ret" []) ->
    intact w c u z -> word_at z (top u+8) = passed u -> lock_state w (bytes z) (tls s) = released ->
    reg64_at z RAX = b -> reg64_at z RDX = b -> growth (lc_mem l) K K' ro ro' ->
    retained_on w md c l z K' ro' arr -> K' (global_id b) -> native_root (lc_mem l) ro' b (object_cap (global_id b) flag) ->
    run false l j z) -> run false l pc u.
Proof.
  intros d s run rs b Ready.
  exact (@cold_getter_by OutsideStep result rt code a mode ge lo cut rep c l w md K ro arrays n g flag align items pc u
    (LocalGetterFacts.fixed _ _ _ Ready)).
Qed.
