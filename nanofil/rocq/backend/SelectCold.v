(** The first request for a global can run other getters while it
    fills the object's pointer slots. Before the runtime can trace
    those pointers, it must still find every [[root]] that the
    caller supplied when it started initialization. *)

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

(** ## The relocation count must fit in ECX

    The validator checks each pointer's alignment separately. It does
    not bound the length of the array. We check the immediate operand
    when we find the data definition for this getter. *)

Definition getter_ok md n := existsb (fun it => match it with
  | IData x lk _ items => name_eqb n x &&
      match linkage_flags lk with
      | Some _ => immediate_fits S32 (Zlength (rev' (snd (payload_items items 0 []))))
      | None => false end
  | _ => false end) md.

Definition getter_family md x := match SelectDriver.action x with
  | Instruction _ _ _ (Regs.EPlain _ (Plan.PAbi [Plan.AOrigin; Plan.AGetter (Plan.GetLocal n) _])) => getter_ok md n
  | _ => false end.

Lemma checked_getter md n : getter_ok md n = true ->
  exists lk align items linkage flags, In (IData n lk align items) md /\
    linkage_flags lk = Some (linkage,flags) /\ immediate_fits S32 (Zlength (rev' (snd (payload_items items 0 [])))) = true.
Proof.
  unfold getter_ok. rewrite existsb_exists. intros (it & Member & Test).
  destruct it; try discriminate. apply andb_true_iff in Test as [Eq Fits]. apply name_eqb_true in Eq. subst n.
  match type of Fits with context [linkage_flags ?lk] => destruct (linkage_flags lk) as [[linkage flags]|] eqn:E end;
    [|discriminate]. do 5 eexists. split; [exact Member|]. now rewrite E.
Qed.

Example count_boundary : immediate_fits S32 4294967295 = true /\
  file_decode [] (ins "mov" "l" [imm 4294967296; reg "ecx"]) = None.
Proof. split; reflexivity. Qed.

(** ## Where the collector finds the caller's pointers

    The collector needs to find the caller's pointers again if it runs
    while the getter fills in a global object. The first call passes an
    [[origin]] in a register. The next call reads it from the stack. *)

Lemma slot_counts w v t o i : metadata_kept w v t -> listed w o (word_at v o) ->
  ordinary v (word_at v o) i -> word_at t o = word_at v o /\ ordinary t (word_at t o) i.
Proof.
  intros Keep Entry Range. assert (Word : word_at t o = word_at v o).
  { apply read_at_agree. intros j R. change (0 <= j < 8) in R. eapply proj1. apply Keep.
    right. left. exists o,(word_at v o). split; [exact Entry|left; lia]. }
  split; [exact Word|]. rewrite Word. set (info := word_at v o) in *.
  assert (Count : forall off, off = 16 \/ off = 36 \/ off = 40 ->
    read_at S32 (bytes t) (info+off) = read_at S32 (bytes v) (info+off)).
  { intros off Offset. apply read_at_agree. intros j R. change (0 <= j < 4) in R.
    eapply proj1. apply Keep. right. left. exists o,info. split; [exact Entry|lia]. }
  unfold ordinary. now rewrite !Count by auto.
Qed.

Lemma move_roots w K v u origin m : rooted w K v origin m ->
  (forall b, traced_slot w v origin b -> traced_slot w u origin b) ->
  (forall b, aux_target w v origin b -> aux_target w u origin b) ->
  (forall n g flag, data_cache w n = Some (g,flag) -> published v g -> published u g) ->
  rooted w K u origin m.
Proof.
  intros (Auth & Marks & Objects) Slot Array Cache.
  assert (Lift : forall b, traced w K v origin m b -> traced w K u origin m b).
  { intros b Path. induction Path.
    - apply direct. now apply Slot.
    - apply auxiliary. now apply Array.
    - eapply registered; [eassumption|eapply Cache; eassumption].
    - eapply through_shadow; eassumption. }
  split; [exact Auth|]. split; [|intros; apply Lift; eapply Objects; eassumption].
  intros k i Held. destruct (Marks k i Held) as [S|[A|(b & obj & a & Trace & Rest)]].
  - left. now apply Slot.
  - right. left. now apply Array.
  - right. right. exists b,obj,a. split; [now apply Lift|exact Rest].
Qed.

Theorem begin_roots w c v t u K m :
  borrowed_storage w c begin_name v t -> tls v = tls (call_machine c) ->
  (forall p o, linked_frame v (passed v) p o -> stack v <= p /\ word_at v p <> top v) ->
  bytes u = bytes t -> mapped u = mapped t -> top u = top v -> word_at u (top u + 8) = passed v ->
  supported w v (tls (call_machine c)) (passed v) ->
  rooted w K v (passed v) m -> rooted w K u (word_at u (top u + 8)) m.
Proof.
  intros (_ & _ & _ & _ & Meta & Storage & _ & Caches) Thread Bounds Bytes Map Head Saved Support Roots.
  pose proof (proj1 Storage) as Frames.
  rewrite Saved. rewrite <- Thread in Frames.
  assert (Chain : forall p o, linked_frame v (passed v) p o -> linked_frame u (passed v) p o).
  { intros p o Link. induction Link as [N|p o Link IH Nonzero].
    - unfold linked_frame. rewrite Head. now apply current.
    - destruct (Bounds _ _ Link) as [Low Apart].
      destruct (Frames _ _ _ Link Low) as [[Next _] _].
      pose proof (parent _ _ _ _ _ Link Nonzero) as Older.
      destruct (Frames _ _ _ Older (proj1 (Bounds _ _ Older))) as (_ & Origin & _).
      destruct (Origin (or_introl Apart)) as [Old _].
      assert (Same : word_at u p = word_at v p) by (unfold word_at; rewrite Bytes; exact Next).
      pose proof (parent _ _ _ _ _ IH ltac:(now rewrite Same)) as After. rewrite Same in After.
      replace (word_at u (word_at v p + 8)) with (word_at v (word_at v p + 8)) in After;
        [exact After|unfold word_at; rewrite Bytes; symmetry; exact Old]. }
  eapply move_roots; [exact Roots| | |].
  - intros b (p & o & Link & Nonzero & Entry & i & Range & Read & Value).
    destruct (slot_counts _ _ _ _ _ Meta Entry Range) as [Info Count].
    destruct (Frames _ _ _ Link (proj1 (Bounds _ _ Link))) as (_ & _ & Words).
    destruct (Words Entry i Range) as [Same Access]. exists p,o.
    split; [now apply Chain|]. split; [exact Nonzero|].
    assert (Word : word_at u o = word_at v o) by (unfold word_at; rewrite Bytes; exact Info).
    rewrite Word. split; [exact Entry|]. exists i. split.
    + unfold ordinary. rewrite Bytes, <- Info. exact Count.
    + unfold accessible, word_at in *. rewrite Map,Bytes. now rewrite Access,Same.
  - intros b Array. eapply move_target; [exact Support| |exact Head|exact Chain| |exact Array].
    + intros x X. rewrite Bytes,Map. now apply Meta.
    + intros p o Link Hi i Cell q Q. assert (Lo : stack v <= top v).
      { assert (NZ : top v <> 0) by (clear -Link; induction Link; assumption). exact (proj1 (Bounds _ _ (current _ _ _ NZ))). }
      unfold same_word,word_at,accessible. rewrite Bytes,Map.
      exact (helper_arrays _ _ _ _ _ Storage Thread _ Bounds _ _ Link Hi Lo i Cell (proj1 Support) q Q).
  - intros n g flag Entry Hit.
    assert (Stable : forall p, p = address g \/ p = address g+8 ->
      word_at u p = word_at v p /\ accessible S64 p u = accessible S64 p v).
    { intros p At. specialize (Caches n g flag Entry). split.
      - unfold word_at. rewrite Bytes. apply read_at_agree. intros i R. cbn in R.
        exact (proj1 (Caches (p+i) ltac:(lia))).
      - unfold accessible. rewrite Map. apply eq_true_iff_eq. rewrite !all_mapped_spec.
        split; intros M i R; specialize (M i R); cbn in R; rewrite (proj2 (Caches (p+i) ltac:(lia))) in *; exact M. }
    destruct (Stable _ (or_introl eq_refl)) as [Left A]. destruct (Stable _ (or_intror eq_refl)) as [Right B].
    unfold published, cache_pair. now rewrite Left,Right,A,B.
Qed.

(** ## Either zero word enters the slow path

    The getter loads both cache words before testing the first.
    The first branch can therefore skip the second test without
    changing any register that the initializer needs. *)

Section Cold.
Context {OutsideStep : OpenIR.effect}.
Context {rt code} (a : addresses rt code) (mode : routing a) (ge : genv) (lo : layout)
  (cut : nat -> bool) (rep : function_call -> lconfig -> nat -> machine -> Prop)
  (c : function_call) (l : lconfig).
Context {result : FileCall.exit_contract}.
Let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut rep c.

Local Lemma cache_load d off dst pc op suf args u p :
  let line := Ins op suf args in let t := set_reg S64 dst (word_at u p) u in
  reaches mode c pc u -> nth_error code pc = Some line -> stays mode line u ->
  file_decode code line = Some (Extra (LoadLinked (local_cache d) off dst)) ->
  (off = 0 \/ off = 8) -> linked_word rt (local_cache d) off = Some p -> accessible S64 p u = true ->
  (exists before after, code = (before ++ Dir (DSection SBss) :: Dir (DP2align (LInt 4)) ::
    Label (LSym (local_cache d)) :: Dir (DZero (LInt 16)) :: after)%list) ->
  (reaches mode c (S pc) t -> run (cut (S pc)) l (S pc) t) -> run false l pc u.
Proof.
  intros line t Reach Here Local Decode Offset Link Map (before & after & Defined) Next.
  eapply routed_line; [exact Here|exact Local| |].
  - eexists. split; [exact Decode|]. intros x n need (At & -> & ->). right. left. left.
    left. split; [reflexivity|]. split; [reflexivity|]. exists (local_symbol d), off, before, after. auto.
  - intro h. assert (Go : file_step a h pc line u = Some (Go (S pc),t)).
    { rewrite (extra_decoded a h pc _ _ u Decode). cbn [extra_step]. now rewrite Link, Map. }
    unfold line in Go. rewrite Go. exists l. split; [apply rt_refl|]. apply Next. eapply reach_step; [eassumption|eassumption|exact Local|eassumption].
Qed.

Local Ltac row k := let E := fresh in let P := match goal with P : placed_at _ _ _ |- _ => P end in
  pose proof (P k _ eq_refl) as E; rewrite ?Nat.add_succ_r, ?Nat.add_0_r in E; exact E.

Theorem cache_miss_by d g pc u :
  let slow := (pc+8)%nat in
  reaches mode c pc u -> placed_at code pc (warm_lines d) ->
  label_pc code (local_slow d) = Some slow -> (forall j, (pc < j <= slow)%nat -> cut j = false) ->
  linked_word rt (local_cache d) 0 = Some (address g) -> linked_word rt (local_cache d) 8 = Some (address g+8) ->
  accessible S64 (address g) u = true -> accessible S64 (address g+8) u = true -> miss u g ->
  (exists before after, code = (before ++ Dir (DSection SBss) :: Dir (DP2align (LInt 4)) ::
    Label (LSym (local_cache d)) :: Dir (DZero (LInt 16)) :: after)%list) ->
  (forall t, reaches mode c slow t -> bytes t = bytes u -> mapped t = mapped u ->
    (forall r, r <> RAX -> r <> RDX -> reg64_at t r = reg64_at u r) -> run false l slow t) ->
  run false l pc u.
Proof.
  intros slow Reach Here Target Inside Left Right A B Cold Defined Next.
  eapply cache_load with (d:=d) (off:=0) (dst:=RAX); [exact Reach|row 0%nat|apply ordinary_here; discriminate|reflexivity|now left|exact Left|exact A|exact Defined|].
  intro R1. rewrite Inside by (unfold slow; lia).
  eapply cache_load with (d:=d) (off:=8) (dst:=RDX); [exact R1|row 1%nat|apply ordinary_here; discriminate|reflexivity|now right|exact Right|exact B|exact Defined|].
  intro R2. rewrite Inside by (unfold slow; lia).
  set (v := set_reg S64 RDX _ _) in R2 |- *.
  assert (X : get_reg S64 RAX v = word_at u (address g)).
  { unfold v. rewrite get_set_reg_other by discriminate. rewrite get_set_reg_same by reflexivity. apply wrap_small, read_at_range. }
  assert (Y : get_reg S64 RDX v = word_at u (address g+8)).
  { unfold v. rewrite get_set_reg_same by reflexivity. apply wrap_small, read_at_range. }
  eapply advance_by with (i:=Ordinary (IBinary BTest S64 (SReg RAX) RAX)); [exact R2|row 2%nat|apply ordinary_here; discriminate|reflexivity|reflexivity|discriminate|].
  intro h. exists None, (S (S (S pc))), (cache_test (get_reg S64 RAX v) v h).
  split; [reflexivity|]. split; [reflexivity|]. intros R3. exists l. split; [apply rt_refl|rewrite Inside by (unfold slow; lia)].
  eapply advance_by with (i:=Jump (Some CondE) (local_slow d)); [exact R3|row 3%nat|apply ordinary_here; discriminate|reflexivity|reflexivity|discriminate|].
  intro h1. cbn [audit_step]. change (condition_holds _ _) with (Z.land (get_reg S64 RAX v) (get_reg S64 RAX v) =? 0).
  rewrite Z.land_diag, X. destruct (Z.eqb_spec (word_at u (address g)) 0) as [Zero|Nonzero].
  - do 3 eexists. split; [reflexivity|]. split; [exact Target|]. intro At. exists l. split; [apply rt_refl|].
    rewrite Inside by (unfold slow; lia). apply Next; [exact At|reflexivity|reflexivity|].
    intros r P Q. unfold reg64_at, cache_test, v. now rewrite get_reg_set_flags, !get_set_reg_other by assumption.
  - do 3 eexists. split; [reflexivity|]. split; [reflexivity|]. intro R4. exists l. split; [apply rt_refl|rewrite Inside by (unfold slow; lia)].
    eapply advance_by with (i:=Ordinary (IBinary BTest S64 (SReg RDX) RDX)); [exact R4|row 4%nat|apply ordinary_here; discriminate|reflexivity|reflexivity|discriminate|].
    intro h2. set (t := cache_test _ v h) in R4 |- *.
    exists None, (S (S (S (S (S pc))))), (cache_test (get_reg S64 RDX t) t h2).
    split; [reflexivity|]. split; [reflexivity|]. intro R5. exists l. split; [apply rt_refl|rewrite Inside by (unfold slow; lia)].
    eapply advance_by with (i:=Jump (Some CondE) (local_slow d)); [exact R5|row 5%nat|apply ordinary_here; discriminate|reflexivity|reflexivity|discriminate|].
    intro h3. cbn [audit_step]. change (condition_holds _ _) with (Z.land (get_reg S64 RDX t) (get_reg S64 RDX t) =? 0).
    assert (Zero : get_reg S64 RDX t = 0) by (unfold t, cache_test; rewrite get_reg_set_flags, Y; destruct Cold; congruence).
    rewrite Z.land_diag, Zero. do 3 eexists. split; [reflexivity|]. split; [exact Target|]. intro At. exists l.
    split; [apply rt_refl|]. rewrite Inside by (unfold slow; lia). apply Next; [exact At|reflexivity|reflexivity|].
    intros r P Q. unfold reg64_at, t, cache_test, v. now rewrite !get_reg_set_flags, !get_set_reg_other by assumption.
Qed.

(** The second push saves RBX just below the return address.
    RBX then carries the thread pointer across each helper call. *)
Definition begin_args g u :=
  set_reg S64 RCX (payload_base g - 16) (set_reg S64 RDX (address g)
    (set_reg S64 RBX (reg64_at u RDI) (push_address u (reg64_at u RBX)))).

Lemma save_thread_by d pc g u :
  let s := call_machine c in let v := begin_args g u in
  reaches mode c pc u -> placed_at code pc (firstn 4 (skipn 1 (slow_lines d))) ->
  (forall j, (pc < j <= pc+4)%nat -> cut j = false) ->
  8 <= stack u <= stack s -> limit s - 32 <= stack u - 8 -> accessible S64 (stack u - 8) u = true ->
  symbol_address rt (local_cache d) = Some (address g) ->
  symbol_address rt (local_object d) = Some (payload_base g - 16) ->
  (reaches mode c (pc+4)%nat v -> run false l (pc+4)%nat v) -> run false l pc u.
Proof.
  intros s v Reach Here Inside Range Low Map Cache Object Next.
  assert (SP : wrap S64 (stack u - 8) = stack u - 8).
  { apply wrap_small. pose proof (get_reg_range S64 RSP u). unfold stack in *. lia. }
  eapply routed_line; [row 0%nat|apply ordinary_here; discriminate| |].
  - exists (Extra (PushReg RBX)). split; [reflexivity|]. intros p n r Touch.
    change (Some (wrap S64 (stack u - 8),8,Write) = Some (p,n,r)) in Touch.
    rewrite SP in Touch. injection Touch as <- <- <-. left. left. fold s. unfold stack_slack. intuition lia.
  - intro h. set (t := push_address u (reg64_at u RBX)).
    assert (Go : file_step a h pc (ins "push" "q" [reg "rbx"]) u = Some (Go (S pc),t)).
    { change (extra_step a h pc (PushReg RBX) u = Some (Go (S pc),t)). cbn [extra_step]. fold (stack u). rewrite SP, Map.
      unfold t, push_address. rewrite SP. reflexivity. }
    unfold ins in Go. rewrite Go. exists l. split; [apply rt_refl|rewrite Inside by lia].
    assert (R1 : reaches mode c (S pc) t) by (eapply reach_step; [exact Reach|row 0%nat|apply ordinary_here; discriminate|exact Go]).
    eapply advance_by with (i:=Ordinary (IMov S64 (SReg RDI) RBX)); [exact R1|row 1%nat|apply ordinary_here; discriminate|reflexivity|reflexivity|discriminate|].
    intro h1. exists None, (S (S pc)), (set_reg S64 RBX (reg64_at u RDI) t).
    split; [reflexivity|]. split; [reflexivity|]. intro R2. exists l. split; [apply rt_refl|rewrite Inside by lia].
    eapply advance_by with (i:=Rip (local_cache d) RDX); [exact R2|row 2%nat|apply ordinary_here; discriminate|reflexivity|reflexivity|discriminate|].
    intro h2. cbn [audit_step]. rewrite Cache. do 3 eexists. split; [reflexivity|]. split; [reflexivity|].
    intro R3. exists l. split; [apply rt_refl|rewrite Inside by lia].
    eapply advance_by with (i:=Rip (local_object d) RCX); [exact R3|row 3%nat|apply ordinary_here; discriminate|reflexivity|reflexivity|discriminate|].
    intro h3. cbn [audit_step]. rewrite Object. exists None, (S (S (S (S pc)))), v.
    split; [reflexivity|]. split; [reflexivity|]. intro R4. exists l. split; [apply rt_refl|rewrite Inside by lia].
    rewrite !Nat.add_succ_r, Nat.add_0_r in Next. now apply Next.
Qed.

(** A cold outermost call must run the initializer. A failed begin
    can stop only for stack overflow or exhaustion. A successful one
    falls through the conditional jump with the generation held. *)
Theorem start_generation_by d pc v w md K ro arrays n g flag :
  let s := call_machine c in
  SelectRuntime.ready w md c -> honest w rt -> compiles_to_amd64 md code -> returns_outside a c /\ services mode w md c ->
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

(** ## The initializer can run nested getters

    The helper receives the object header, the relocation table and
    a count in ECX. A nested getter can add pending objects, but it
    must return control to the same outer initializer. *)

Definition pass_thread t := set_reg S64 RDI (reg64_at t RBX) t.
Definition batch_args t base table count :=
  set_reg S32 RCX (wrap S32 count) (set_reg S64 RDX table (set_reg S64 RSI (base-16) (pass_thread t))).

Lemma restore_thread t : reg64_at (pass_thread t) RDI = reg64_at t RBX.
Proof. unfold pass_thread, reg64_at. rewrite get_set_reg_same by reflexivity. apply wrap_small, get_reg_range. Qed.

Theorem batch_lines_by d pc t base table r rs :
  let count := Zlength (r::rs) in let u := batch_args t base table count in
  reaches mode c pc t -> placed_at code pc (relocations_call (r::rs) (local_object d) (table_name d)) ->
  (forall j, (pc < j <= pc+4)%nat -> cut j = false) ->
  symbol_address rt (local_object d) = Some (base-16) -> symbol_address rt (table_name d) = Some table ->
  immediate_fits S32 count = true ->
  (reaches mode c (pc+4)%nat u -> nth_error code (pc+4)%nat = Some (ins0 "call" [plt relocator]) ->
    run false l (pc+4)%nat u) -> run false l pc t.
Proof.
  intros count u Reach Here Inside Object Table Fits Next.
  eapply advance_by with (i:=Ordinary (IMov S64 (SReg RBX) RDI)); [exact Reach|row 0%nat|apply ordinary_here; discriminate|reflexivity|reflexivity|discriminate|].
  intro h. exists None, (S pc), (pass_thread t). split; [reflexivity|]. split; [reflexivity|].
  intro R1. exists l. split; [apply rt_refl|rewrite Inside by lia].
  eapply advance_by with (i:=Rip (local_object d) RSI); [exact R1|row 1%nat|apply ordinary_here; discriminate|reflexivity|reflexivity|discriminate|].
  intro h1. cbn [audit_step]. rewrite Object. do 3 eexists. split; [reflexivity|]. split; [reflexivity|].
  intro R2. exists l. split; [apply rt_refl|rewrite Inside by lia].
  eapply advance_by with (i:=Rip (table_name d) RDX); [exact R2|row 2%nat|apply ordinary_here; discriminate|reflexivity|reflexivity|discriminate|].
  intro h2. cbn [audit_step]. rewrite Table. do 3 eexists. split; [reflexivity|]. split; [reflexivity|].
  intro R3. exists l. split; [apply rt_refl|rewrite Inside by lia].
  eapply advance_by with (i:=Ordinary (IMov S32 (SImm count) RCX)); [exact R3|row 3%nat|apply ordinary_here; discriminate| |reflexivity|discriminate|].
  { fold count. lazy -[immediate_fits count]. now rewrite Fits. }
  intro h3. exists None, (S (S (S (S pc)))), u. split; [reflexivity|]. split; [reflexivity|].
  intro R4. exists l. split; [apply rt_refl|rewrite Inside by lia].
  rewrite !Nat.add_succ_r, Nat.add_0_r in Next. apply Next; [exact R4|row 4%nat].
Qed.

(** The relocation call uses the origin saved by begin, even when
    the new arguments overwrite all the registers that held it. *)
Theorem run_batch_by pc v t u w md K ro arrays g :
  let s := call_machine c in
  SelectRuntime.ready w md c -> honest w rt -> compiles_to_amd64 md code -> returns_outside a c /\ services mode w md c ->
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
  { eapply retained_change; [exact Ready|exact Ret|exact Map|]. intros x _. now rewrite Bytes,Map. }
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

(** ## Publication and return

    The outermost initializer publishes every pending cache. The
    getter forms the result from the linked object address, without
    reloading the cache that the helper just filled. *)

Theorem finish_generation_by d pc t w md K ro arrays n g flag :
  let s := call_machine c in let v := pass_thread t in
  SelectRuntime.ready w md c -> honest w rt -> compiles_to_amd64 md code -> returns_outside a c /\ services mode w md c ->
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
  { eapply retained_change; [exact Ready|exact Ret|reflexivity|]. intros x _. split; reflexivity. }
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

Definition popped t := set_reg S64 RBX (word_at t (stack t)) (set_reg S64 RSP (stack t+8) t).
Definition answer t b := set_reg S64 RDX b (set_reg S64 RAX b (popped t)).

(** The saved RBX word belongs to the caller's stack loan. The
    continuation handles the return address, which can be arbitrary. *)
Theorem result_lines_by d pc t b :
  let s := call_machine c in let v := answer t b in
  reaches mode c pc t -> placed_at code pc (skipn 11 (slow_lines d)) ->
  (forall j, (pc < j <= pc+3)%nat -> cut j = false) ->
  limit s - 32 <= stack t <= stack s -> accessible S64 (stack t) t = true ->
  symbol_address rt (local_object d) = Some (b-16) -> 0 <= b < size_modulus S64 ->
  (reaches mode c (pc+3)%nat v -> nth_error code (pc+3)%nat = Some (ins0 "ret" []) ->
    run false l (pc+3)%nat v) -> run false l pc t.
Proof.
  intros s v Reach Here Inside Range Map Object Bound Next.
  eapply routed_line; [row 0%nat|apply ordinary_here; discriminate| |].
  - exists (Extra (PopReg RBX)). split; [reflexivity|]. intros p n r Touch.
    change (Some (stack t,8,Read) = Some (p,n,r)) in Touch. injection Touch as <- <- <-.
    left. left. fold s. unfold stack_slack. split; [lia|]. split; [lia|discriminate].
  - intro h. assert (Go : file_step a h pc (ins "pop" "q" [reg "rbx"]) t = Some (Go (S pc),popped t)).
    { change (extra_step a h pc (PopReg RBX) t = Some (Go (S pc),popped t)). cbn [extra_step]. fold (stack t). now rewrite Map. }
    unfold ins in Go. rewrite Go. exists l. split; [apply rt_refl|rewrite Inside by lia].
    assert (R1 : reaches mode c (S pc) (popped t)) by (eapply reach_step; [exact Reach|row 0%nat|apply ordinary_here; discriminate|exact Go]).
    eapply routed_line; [row 1%nat|apply ordinary_here; discriminate|exists (Extra (Payload (local_object d) RAX)); split; [reflexivity|discriminate]|].
    intro h1. set (u := set_reg S64 RAX b (popped t)).
    assert (Load : file_step a h1 (S pc) (ins "lea" "q" [ORip (EmitObject.payload_of (local_object d));reg "rax"]) (popped t) =
      Some (Amd64File.Go (S (S pc)),u)).
    { change (extra_step a h1 (S pc) (Payload (local_object d) RAX) (popped t) = Some (Amd64File.Go (S (S pc)),u)).
      cbn [extra_step]. rewrite Object. cbn [option_map]. now rewrite Z.sub_add. }
    unfold ins in Load. rewrite Load. exists l. split; [apply rt_refl|rewrite Inside by lia].
    assert (R2 : reaches mode c (S (S pc)) u) by (eapply reach_step; [exact R1|row 1%nat|apply ordinary_here; discriminate|exact Load]).
    eapply advance_by with (i:=Ordinary (IMov S64 (SReg RAX) RDX)); [exact R2|row 2%nat|apply ordinary_here; discriminate|reflexivity|reflexivity|discriminate|].
    intro h2. exists None, (S (S (S pc))), v. split.
    + change (Some (Continue None,set_reg S64 RDX (get_reg S64 RAX u) u) = Some (Continue None,v)).
      unfold u. rewrite get_set_reg_same by reflexivity. now rewrite wrap_small by exact Bound.
    + split; [reflexivity|]. intro R3. exists l. split; [apply rt_refl|rewrite Inside by lia].
      rewrite !Nat.add_succ_r, Nat.add_0_r in Next. apply Next; [exact R3|row 3%nat].
Qed.
End Cold.

(** ## The stack across all three calls

    When the getter returns, the caller must still find its saved
    registers and return address on the stack. We compare the bytes
    after each call with the bytes before the first call. The runtime
    may change the saved origin, but it must preserve the [[frame]] link. *)

(** An older frame may belong to the program that called this
    module. The collector follows its links even when those words
    lie above the stack space that the module borrowed. *)
Definition links_kept v t := forall origin,
  (forall p o, linked_frame v origin p o -> stack v <= p /\ word_at v p <> top v) ->
  forall p o, linked_frame v origin p o ->
    word_at t p = word_at v p /\ (p <> top v -> word_at t (p+8) = word_at v (p+8)).

Lemma follow_links v t origin : links_kept v t ->
  (forall p o, linked_frame v origin p o -> stack v <= p /\ word_at v p <> top v) ->
  forall p o, linked_frame v origin p o <-> frame_chain t (top v) origin p o.
Proof.
  intros Keep Bounds p o. specialize (Keep origin Bounds). split; intro Link;
    induction Link as [Nz|q a Link IH Nz]; try now apply current.
  - pose proof (parent _ _ _ _ _ Link Nz) as Older.
    pose proof (parent _ _ _ _ _ IH ltac:(now rewrite (proj1 (Keep _ _ Link)))) as Next.
    now rewrite (proj1 (Keep _ _ Link)), (proj2 (Keep _ _ Older) (proj2 (Bounds _ _ Link))) in Next.
  - rewrite (proj1 (Keep _ _ IH)) in Nz |- *. pose proof (parent _ _ _ _ _ IH Nz) as Older.
    now rewrite (proj2 (Keep _ _ Older) (proj2 (Bounds _ _ IH))).
Qed.

(** A getter can call several helpers before it returns. Each helper
    preserves the same ordinary slots, even above the stack loan.
    Only the youngest frame can change its saved origin. *)
Definition rows_kept w v t := forall origin,
  (forall p o, linked_frame v origin p o -> stack v <= p /\ word_at v p <> top v) ->
  row_storage w v t (top v) origin.

Record intact w c v t : Prop := {
  intact_regs : kept_regs v t caller_saved;
  intact_top : top_link (call_machine c) t = top v;
  intact_limit : word_at t (tls (call_machine c)) = word_at v (tls (call_machine c));
  intact_links : links_kept v t;
  intact_maps : forall x, lent c x -> mapped t x = mapped v x;
  intact_stack : forall x, lent c x /\ x < stack (call_machine c)+8 -> ~ (tls (call_machine c) <= x < tls (call_machine c)+24) ->
    stack v <= x -> (x < top v+8 \/ top v+16 <= x) -> bytes t x = bytes v x;
  intact_meta : metadata_kept w v t;
  intact_rows : rows_kept w v t;
  intact_arrays : arrays_kept w (tls (call_machine c)) v t
}.

(** The getter pushes two words and calls up to three helpers. None
    of those steps changes the links between suspended frames. *)
Lemma copy_prefix c v t : helper_prefix c v -> tls v = tls (call_machine c) ->
  stack t <= stack v -> top_link (call_machine c) t = top v ->
  (forall p o, linked_frame v (passed v) p o -> word_at t p = word_at v p) -> helper_prefix c t.
Proof.
  intros (SP & NZ & Low & ls & Prefix) Thread Depth Head Same.
  assert (Eq : top_link (call_machine c) v = top v) by (unfold top_link; rewrite <- Thread; reflexivity).
  rewrite Eq in NZ,Low,Prefix. unfold helper_prefix. cbn zeta. rewrite Head.
  split; [lia|]. split; [exact NZ|]. split; [exact Low|]. exists ls.
  enough (Copy : forall p o, linked_frame v (passed v) p o ->
    linked_prefix v (top (call_machine c)) (word_at v p) ls ->
    linked_prefix t (top (call_machine c)) (word_at t p) ls)
    by exact (Copy _ _ (current _ _ _ NZ) Prefix).
  clear Prefix. induction ls as [|a ls IH]; intros p o Link Pre;
    rewrite (Same _ _ Link); [exact Pre|].
  destruct Pre as [Eq' [Nonzero Tail]]. change (word_at v p = a) in Eq'. subst a.
  split; [reflexivity|]. split; [exact Nonzero|]. exact (IH _ _ (parent _ _ _ _ _ Link Nonzero) Tail).
Qed.

Lemma intact_sp w c v t : intact w c v t -> stack t = stack v.
Proof. intro Keep. apply (intact_regs _ _ _ _ Keep). simpl. intuition discriminate. Qed.

Lemma intact_prepare w c v t u : intact w c v t -> bytes u = bytes t -> mapped u = mapped t ->
  kept_regs t u caller_saved -> intact w c v u.
Proof.
  intros [Regs Head Limit Links Maps Stack Meta Rows Arrays] B M R. constructor.
  - intros r Saved. now rewrite R, Regs by assumption.
  - unfold top_link. rewrite B. exact Head.
  - unfold word_at. now rewrite B.
  - intros origin Bounds p o Link. unfold word_at. rewrite B. exact (Links _ Bounds _ _ Link).
  - intros x L. rewrite M. now apply Maps.
  - intros x L A Low Hole. rewrite B. now apply Stack.
  - intros x X. rewrite B,M. now apply Meta.
  - unfold rows_kept,row_storage,same_word,word_at,accessible in *. now rewrite B,M.
  - unfold arrays_kept,same_word,word_at,accessible in *. now rewrite B,M.
Qed.

Lemma intact_helper w c v u y name hole : intact w c v u -> reg64_at u RDI = tls (call_machine c) ->
  agree w v (word_at u (top v+8)) (word_at v (top v+8)) ->
  (name = begin_name \/ name = relocator \/ name = end_name \/ exists n, name = getter_symbol (name_text n)) ->
  borrowed_storage w c name u y ->
  thread_call 0 hole u y -> intact w c v y.
Proof.
  intros Keep Thread Match Kind (Map & Stack & _ & _ & Meta & Frames & Limit & _) (Conv & Head).
  assert (Same : top u = top v) by (unfold top at 1; rewrite Thread; exact (intact_top _ _ _ _ Keep)).
  constructor.
  - intros r Saved. rewrite (registers_kept _ _ _ _ Conv _ Saved). exact (intact_regs _ _ _ _ Keep _ Saved).
  - rewrite Thread, Same in Head. exact Head.
  - rewrite Limit. exact (intact_limit _ _ _ _ Keep).
  - intros origin Bounds p o Link. pose proof (intact_links _ _ _ _ Keep) as Links.
    pose proof (proj1 (follow_links v u origin Links Bounds p o) Link) as Path.
    unfold frame_storage in Frames. rewrite <- Thread in Frames. rewrite <- Same in Path.
    destruct (proj1 Frames _ _ _ Path ltac:(rewrite (intact_sp _ _ _ _ Keep); exact (proj1 (Bounds _ _ Link)))) as [[Next _] [Saved _]].
    rewrite Next. destruct (Links _ Bounds _ _ Link) as [Old Older]. split; [exact Old|].
    intro Apart. rewrite <- Same in Apart. rewrite (proj1 (Saved (or_introl Apart))). apply Older. now rewrite <- Same.
  - intros x L. rewrite Map by assumption. exact (intact_maps _ _ _ _ Keep x L).
  - intros x L A Low Hole. rewrite Stack; [exact (intact_stack _ _ _ _ Keep x L A Low Hole)|exact (proj1 L)|exact A|].
    rewrite <- Same in Hole. rewrite <- (intact_sp _ _ _ _ Keep) in Low.
    destruct Kind as [->|[->|[->|[n ->]]]]; split; try (change (stack u + 0 <= x); lia).
    all: split; [unfold hole_at; destruct (writes_origin _ _); [lia|exact I]|exact I].
  - exact (keep_metadata _ _ _ _ (intact_meta _ _ _ _ Keep) Meta).
  - intros origin Bounds p o Link.
    pose proof (proj1 (follow_links v u origin (intact_links _ _ _ _ Keep) Bounds p o) Link) as Path.
    unfold frame_storage in Frames. rewrite <- Thread in Frames. rewrite <- Same in Path.
    destruct (proj1 Frames _ _ _ Path ltac:(rewrite (intact_sp _ _ _ _ Keep); exact (proj1 (Bounds _ _ Link)))) as [P [Q Slots]].
    destruct (intact_rows _ _ _ _ Keep _ Bounds _ _ Link) as [A [B Old]].
    assert (Join : forall x, same_word v u x -> same_word u y x -> same_word v y x).
    { intros x [E F] [G J]. split; congruence. }
    split; [now apply Join|]. split.
    + intro Ne. apply Join; [now apply B|apply Q; left; change (p <> top u); now rewrite Same].
    + intros List i I. apply Join; [now apply Old|].
      destruct (counts_kept _ _ _ _ (intact_meta _ _ _ _ Keep) List) as (Eq & _ & Counts).
      apply Slots; [now rewrite Eq|]. unfold ordinary. now rewrite Eq,(proj1 (Counts 16 ltac:(auto))),
        (proj1 (Counts 36 ltac:(auto))),(proj1 (Counts 40 ltac:(auto))).
  - intros origin Bounds p o Link Hi Lo i Cell Test q Q.
    pose proof (intact_arrays _ _ _ _ Keep _ Bounds _ _ Link Hi Lo i Cell Test) as Old.
    pose proof (intact_meta _ _ _ _ Keep) as Init.
    destruct (move_cell _ _ _ _ _ _ _ _ Init Cell Old) as [New Loc].
    pose proof (proj1 (follow_links v u origin (intact_links _ _ _ _ Keep) Bounds p o) Link) as Path.
    rewrite <- Same in Path,New,Hi. rewrite <- Same in Lo. rewrite <- (intact_sp _ _ _ _ Keep) in Lo.
    pose proof (agree_kept _ _ _ _ _ Init (agree_join _ _ _ _ _ Test Match)) as Eq. rewrite <- Same in Eq.
    destruct (switch_cell _ _ _ _ _ _ _ _ _ Eq Path New) as (r & Seen & Good).
    destruct (helper_cell _ _ _ _ _ _ _ _ Frames Thread Lo Hi Seen Good q (Loc q Q)), (Old q Q). split; congruence.
Qed.

Lemma subrows {code pc xs} k ys : placed_at code pc xs -> firstn (List.length ys) (skipn k xs) = ys ->
  placed_at code (pc+k)%nat ys.
Proof.
  intros Here Part j line At. rewrite <- Nat.add_assoc. apply Here.
  assert (Bound : (k <= List.length xs)%nat).
  { destruct (le_dec k (List.length xs)); [assumption|]. rewrite skipn_all2 in Part by lia.
    rewrite firstn_nil in Part. rewrite <- Part, nth_error_nil in At. discriminate. }
  rewrite <- (firstn_skipn k xs), nth_error_app2 by (rewrite firstn_length; lia).
  rewrite firstn_length, Nat.min_l by lia.
  rewrite Nat.add_comm, Nat.add_sub. rewrite <- (firstn_skipn (List.length ys) (skipn k xs)), Part.
  rewrite nth_error_app1; [exact At|apply nth_error_Some; rewrite At; discriminate].
Qed.

Section Initialize.
Context {OutsideStep : OpenIR.effect}.
Context {rt code} (a : addresses rt code) (mode : routing a) (ge : genv) (lo : layout)
  (cut : nat -> bool) (rep : function_call -> lconfig -> nat -> machine -> Prop)
  (c : function_call) (l : lconfig) (w : world) (md : Syntax.module).
Context {result : FileCall.exit_contract}.
Let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut rep c.
Let s := call_machine c.
Hypothesis Ready : SelectRuntime.ready w md c.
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
  assert (End : forall t K' ro' arr, reaches mode c last t -> intact w c v t ->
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
        * destruct Grow as (_ & GH & GF & GS). destruct More as (_ & MH & MF & MS).
          split; [intros; apply GH; now apply MH|]. split.
          -- intros b obj Found Life. now rewrite (GF _ _ Found Life), (MF _ _ Found Life).
          -- intros b obj New Found Kind. apply (MS b obj); try assumption.
             exact (GS b obj New Found Kind). }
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
    eapply retained_change; [exact Ready|exact State|reflexivity|]. intros x _. split; reflexivity.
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

(** ## Restoring the caller

    The [[getter]] may write the saved origin and the word just
    below its return address. Every other borrowed stack byte must
    survive, including the return address itself. *)

Definition separate c u := stack (call_machine c) + 8 <= tls (call_machine c) \/
  tls (call_machine c) + 24 <= stack u - 8.

Lemma pushed_bytes u t g : bytes t = bytes u -> stack t = stack u -> reg64_at t RBX = reg64_at u RBX ->
  8 <= stack u -> bytes (begin_args g t) = write_at S64 (bytes u) (stack u-8) (reg64_at u RBX).
Proof.
  intros B P R Low. change (write_at S64 (bytes t) (wrap S64 (stack t-8)) (reg64_at t RBX) =
    write_at S64 (bytes u) (stack u-8) (reg64_at u RBX)).
  rewrite B,P,R,wrap_small; [reflexivity|]. pose proof (get_reg_range S64 RSP u). unfold stack in *. lia.
Qed.

(** The getter saves a register below its return address. The same
    argument recovers each of these two words when the getter pops it. *)
Lemma restore_word_by w md c u v y z x :
  let s := call_machine c in
  preservation w md c -> intact w c v y -> stack v = stack u-8 -> top v = top u -> mapped v = mapped u ->
  bytes v = write_at S64 (bytes u) (stack u-8) x -> 0 <= x < size_modulus S64 ->
  bytes z = bytes y -> mapped z = mapped y -> (word_at y (stack y) = x -> kept_regs u z caller_saved) ->
  limit s - 32 <= stack v -> stack u <= stack s -> stack u <= top u -> separate c u ->
  accessible S64 (stack u-8) u = true ->
  word_at y (stack y) = x /\ accessible S64 (stack y) y = true /\ intact w c u z.
Proof.
  intros s Ready Keep SP Head M B Size Bytes Maps Regs Low High Frame Sep Map.
  assert (Meta : metadata_kept w u v).
  { eapply private_metadata_by; [exact Ready|]. intros q Away. split; [|now rewrite M].
    rewrite B. apply write_bytes_outside. fold s in Away. unfold stack_slack in *. cbn. lia. }
  assert (Words : forall q, stack u <= q -> word_at v q = word_at u q).
  { intros q Q. apply read_at_agree. intros i I. rewrite B. apply write_bytes_outside. right. cbn. lia. }
  assert (Push : links_kept u v).
  { intros k Bound q a At. pose proof (proj1 (Bound _ _ At)). now rewrite !Words by lia. }
  assert (P : stack y = stack u-8) by now rewrite (intact_sp _ _ _ _ Keep).
  assert (L : forall i, 0 <= i < 8 -> lent c (stack u-8+i)) by (intros; apply lent_stack; fold s; unfold stack_slack; lia).
  assert (Word : word_at y (stack y) = x).
  { rewrite P. transitivity (word_at v (stack u-8)).
    - apply read_at_agree. intros i Range. change (0 <= i < 8) in Range.
      apply (intact_stack _ _ _ _ Keep); [split; [now apply L|fold s; lia]|unfold separate in Sep; fold s in Sep |- *; lia|lia|lia].
    - unfold word_at. rewrite B, read_write_at_same. now apply wrap_small. }
  split; [exact Word|]. split.
  - rewrite P. unfold accessible in *. rewrite all_mapped_spec in *. intros i Range.
    rewrite (intact_maps _ _ _ _ Keep _ (L i Range)), M. now apply Map.
  - constructor.
    + now apply Regs.
    + unfold top_link. rewrite Bytes, <- Head. exact (intact_top _ _ _ _ Keep).
    + unfold word_at. rewrite Bytes. etransitivity; [exact (intact_limit _ _ _ _ Keep)|].
      apply read_at_agree. intros i I. cbn in I. rewrite B. apply write_bytes_outside.
      unfold separate in Sep. fold s in Sep |- *. cbn. lia.
    + intros origin Bounds p o Link.
      pose proof (follow_links u v origin Push Bounds) as Path. rewrite <- Head in Path.
      assert (Safe : forall q a, linked_frame v origin q a -> stack v <= q /\ word_at v q <> top v).
      { intros q a At. destruct (Bounds _ _ (proj2 (Path _ _) At)). rewrite Head,Words by lia. auto with zarith. }
      destruct (intact_links _ _ _ _ Keep _ Safe _ _ (proj1 (Path _ _) Link)) as [Next Older].
      unfold word_at. rewrite Bytes.
      change (word_at y p = word_at u p /\ (p <> top u -> word_at y (p+8) = word_at u (p+8))).
      pose proof (proj1 (Bounds _ _ Link)). rewrite Head in Older. rewrite Next,Words by lia.
      split; [reflexivity|]. intro Apart. rewrite Older,Words by auto with zarith. reflexivity.
    + intros q Loan. now rewrite Maps,(intact_maps _ _ _ _ Keep _ Loan), M.
    + intros q Loan Apart Range Hole. rewrite Bytes.
      rewrite (intact_stack _ _ _ _ Keep q Loan Apart ltac:(lia) ltac:(lia)), B.
      apply write_bytes_outside. right. change (stack u-8+8 <= q). lia.
    + intros q At. rewrite Bytes,Maps. exact (keep_metadata _ _ _ _ Meta (intact_meta _ _ _ _ Keep) q At).
    + intros origin Bounds p o Link.
      pose proof (follow_links u v origin Push Bounds) as Path. rewrite <- Head in Path.
      assert (Safe : forall q a, linked_frame v origin q a -> stack v <= q /\ word_at v q <> top v).
      { intros q a At. destruct (Bounds _ _ (proj2 (Path _ _) At)). rewrite Head,Words by lia. auto with zarith. }
      destruct (intact_rows _ _ _ _ Keep _ Safe _ _ (proj1 (Path _ _) Link)) as [A [D Slots]].
      assert (Lift : forall q, stack u <= q -> same_word v y q -> same_word u z q).
      { intros q Q [E F]. split.
        - unfold word_at. rewrite Bytes. exact (eq_trans E (Words _ Q)).
        - unfold accessible in *. now rewrite Maps,F,M. }
      pose proof (proj1 (Bounds _ _ Link)). split; [now apply Lift|]. split.
      * intro Ne. apply Lift; [lia|apply D; now rewrite Head].
      * intros List i I. apply Lift; [unfold ordinary in I; lia|]. destruct (counts_kept _ _ _ _ Meta List) as (Eq & _ & Counts).
        apply Slots; [now rewrite Eq|]. unfold ordinary. now rewrite Eq,(proj1 (Counts 16 ltac:(auto))),
          (proj1 (Counts 36 ltac:(auto))),(proj1 (Counts 40 ltac:(auto))).
    + intros origin Bounds p o Link Hi Lo i Cell Test q Q.
      pose proof (follow_links u v origin Push Bounds) as Path. rewrite <- Head in Path.
      assert (Safe : forall a b, linked_frame v origin a b -> stack v <= a /\ word_at v a <> top v).
      { intros a b At. destruct (Bounds _ _ (proj2 (Path _ _) At)). rewrite Head,Words by lia. auto with zarith. }
      assert (Old : forall r, aux_locations u (p+16+8*i) r -> same_word u v r).
      { intros r R. pose proof (cell_floor _ _ _ _ _ _ _ Hi Cell R).
        split; [apply Words; lia|unfold accessible; now rewrite M]. }
      destruct (move_cell _ _ _ _ _ _ _ _ Meta Cell Old) as [New Loc].
      assert (Match : agree w v origin (word_at v (top v+8))).
      { rewrite Head,Words by lia. now apply (agree_kept _ u). }
      rewrite <- Head in New,Hi. destruct (intact_arrays _ _ _ _ Keep _ Safe _ _ (proj1 (Path _ _) Link)
        Hi ltac:(lia) i New Match q (Loc q Q)) as [A D].
      destruct (Old q Q) as [E F]. unfold same_word,word_at,accessible in *. rewrite Bytes,Maps. split; congruence.
Qed.

Corollary restore_word w md c u v y z x :
  let s := call_machine c in
  SelectRuntime.ready w md c -> intact w c v y -> stack v = stack u-8 -> top v = top u -> mapped v = mapped u ->
  bytes v = write_at S64 (bytes u) (stack u-8) x -> 0 <= x < size_modulus S64 ->
  bytes z = bytes y -> mapped z = mapped y -> (word_at y (stack y) = x -> kept_regs u z caller_saved) ->
  limit s - 32 <= stack v -> stack u <= stack s -> stack u <= top u -> separate c u ->
  accessible S64 (stack u-8) u = true ->
  word_at y (stack y) = x /\ accessible S64 (stack y) y = true /\ intact w c u z.
Proof. intros s R. exact (restore_word_by w md c u v y z x (fixed_preservation _ _ _ R)). Qed.

(** A stack push changes no links or slots above the old stack
    pointer. Even the counts that describe those slots lie outside
    the scratch space, by the origin table at entry. *)
Lemma push_roots_by w md c u v K m :
  let s := call_machine c in let links := fun t p o => linked_frame t (passed u) p o in
  preservation w md c -> limit s - 32 <= stack v -> stack u <= stack s ->
  top v = top u -> mapped v = mapped u ->
  (forall x, x < stack v \/ stack u <= x -> bytes v x = bytes u x) ->
  (forall p o, links u p o -> stack u <= p /\ word_at u p <> top u) ->
  stack u <= top u -> supported w u (tls s) (passed u) -> rooted w K u (passed u) m ->
  (forall p o, links v p o -> stack u <= p /\ word_at v p <> top v) /\
    supported w v (tls s) (passed u) /\ rooted w K v (passed u) m.
Proof.
  intros s links Ready Low High Head Map Bytes Bounds Frame Support Roots.
  assert (Word : forall p, stack u <= p -> word_at v p = word_at u p).
  { intros p P. apply read_at_agree. intros i Range. apply Bytes. right. lia. }
  assert (Chain : forall p o, links v p o <-> links u p o).
  { intros p o. unfold links, linked_frame. rewrite Head. split; intro Link; induction Link as [N|q a Link IH Nz];
      try now apply current.
    - rewrite Word in Nz |- * by exact (proj1 (Bounds _ _ IH)).
      pose proof (parent _ _ _ _ _ IH Nz) as Older.
      rewrite Word by (pose proof (proj1 (Bounds _ _ Older)); lia). exact Older.
    - pose proof (parent _ _ _ _ _ Link Nz) as Older.
      pose proof (parent _ _ _ _ _ IH ltac:(rewrite Word by exact (proj1 (Bounds _ _ Link)); exact Nz)) as After.
      rewrite (Word q (proj1 (Bounds _ _ Link))), Word in After by (pose proof (proj1 (Bounds _ _ Older)); lia).
      exact After. }
  split.
  - intros p o Link. apply Chain in Link. destruct (Bounds _ _ Link) as [P Q]. now rewrite Head, Word by assumption.
  - assert (Meta : metadata_kept w u v).
    { intros x M. split; [apply Bytes|now rewrite Map].
      pose proof (proj2 (proj2 (proj2 (entry_origins _ _ _ Ready)) _ M)) as Apart.
      unfold reserved,stack_slack in Apart. fold s in Apart. lia. }
    assert (KeepArray : forall p o, links u p o -> top u <= p -> forall i, cell w u (tls s) (top u+16) p o i ->
      forall q, aux_locations u (p+16+8*i) q -> same_word u v q).
    { intros p o Link Hi i Cell q Q. pose proof (cell_floor _ _ _ _ _ _ _ Hi Cell Q).
      split; [apply Word; lia|unfold accessible; now rewrite Map]. }
    split.
    { split; [rewrite Head,Word by lia; exact (agree_kept _ _ _ _ _ Meta (proj1 Support))|].
      intros p o Link. apply Chain in Link. destruct (proj2 Support _ _ Link) as (Hi & List & Slots).
      destruct (counts_kept _ _ _ _ Meta List) as (Eq & _ & C).
      rewrite Head. split; [exact Hi|]. split; [now rewrite Eq|]. intros i I. unfold aux_index in I.
      rewrite Eq,(proj1 (C 16 ltac:(auto))),(proj1 (C 36 ltac:(auto))),(proj1 (C 40 ltac:(auto))) in I.
      exact (proj1 (move_cell _ _ _ _ _ _ _ _ Meta (Slots i I) (KeepArray _ _ Link Hi i (Slots i I)))). }
    eapply move_roots; [exact Roots| | |].
    + intros b (p & o & Link & NZ & Entry & i & Range & Read & Value).
      destruct (slot_counts _ _ _ _ _ Meta Entry Range) as [Info Count].
      exists p,o. split; [now apply Chain|]. split; [exact NZ|]. rewrite Info. split; [exact Entry|].
      exists i. rewrite Info in Count. split; [exact Count|]. unfold accessible in *. rewrite Map, Word; [auto|].
      pose proof (proj1 (Bounds _ _ Link)). unfold ordinary in Range. lia.
    + intros b Array. eapply move_target; [exact Support|exact Meta|exact Head| |exact KeepArray|exact Array].
      intros p o Link. now apply Chain.
    + intros n g flag Entry Hit.
      assert (Stable : forall p, p = address g \/ p = address g+8 -> word_at v p = word_at u p).
      { intros p At. apply read_at_agree. intros i R. change (0 <= i < 8) in R. apply Bytes.
        pose proof (entry_cache _ _ _ Ready _ _ _ Entry (p+i) ltac:(lia)) as Apart.
        unfold reserved,stack_slack in Apart. fold s in Apart. lia. }
      unfold published, cache_pair, accessible in *. rewrite Map, !Stable by auto. exact Hit.
Qed.

Corollary push_roots w md c u v K m :
  let s := call_machine c in let links := fun t p o => linked_frame t (passed u) p o in
  SelectRuntime.ready w md c -> limit s - 32 <= stack v -> stack u <= stack s ->
  top v = top u -> mapped v = mapped u ->
  (forall x, x < stack v \/ stack u <= x -> bytes v x = bytes u x) ->
  (forall p o, links u p o -> stack u <= p /\ word_at u p <> top u) ->
  stack u <= top u -> supported w u (tls s) (passed u) -> rooted w K u (passed u) m ->
  (forall p o, links v p o -> stack u <= p /\ word_at v p <> top v) /\
    supported w v (tls s) (passed u) /\ rooted w K v (passed u) m.
Proof. intros s links R. exact (push_roots_by w md c u v K m (fixed_preservation _ _ _ R)). Qed.

(** The getter has no frame of its own. Its caller supplies the
    linked roots and the origin that describes the current slots. *)
Definition entry_roots w c l K u :=
  let s := call_machine c in
  reg64_at u RDI = tls s /\ lock_state w (bytes u) (tls s) = released /\
  stack u <= top u /\ (top u + 16 <= reg64_at u RBP + 16 /\ reg64_at u RBP + 8 <= stack s) /\
  (forall p o, linked_frame u (passed u) p o -> stack u <= p /\ word_at u p <> top u) /\
  helper_prefix c u /\ supported w u (tls s) (passed u) /\ rooted w K u (passed u) (lc_mem l).

Lemma push_facts_by w md c l K u v :
  let s := call_machine c in
  preservation w md c -> represents_memory w u (lc_mem l) -> entry_roots w c l K u ->
  limit s-32 <= stack v -> stack v = stack u-8 -> stack u <= stack s -> separate c u ->
  reg64_at v RDI = reg64_at u RDI -> reg64_at v RSI = reg64_at u RSI -> reg64_at v RBP = reg64_at u RBP ->
  mapped v = mapped u -> (forall x, x < stack v \/ stack u <= x -> bytes v x = bytes u x) ->
  top v = top u /\ passed v = passed u /\ entry_roots w c l K v /\ private_change s u v.
Proof.
  intros s Ready Hist (Thread & Free & Frame & High & Bounds & Prefix & Support & Roots) Low Range Limit Sep D I P Map Bytes.
  fold s in Thread,Free.
  assert (Head : top v = top u).
  { unfold top. rewrite D, Thread. apply read_at_agree. intros i R. change (0 <= i < 8) in R.
    apply Bytes. unfold separate in Sep. fold s in Sep. unfold thread_top_frame. lia. }
  assert (Arg : passed v = passed u).
  { unfold passed. rewrite I, Head. destruct (_ =? 0); [|reflexivity]. apply read_at_agree. intros i R. apply Bytes. right. lia. }
  assert (Private : private_change s u v) by (intros x Outside; unfold stack_slack in Outside; split; [apply Bytes; lia|now rewrite Map]).
  destruct (push_roots_by _ _ _ _ _ _ _ Ready Low Limit Head Map Bytes Bounds Frame Support Roots) as [Chain Traced].
  split; [exact Head|]. split; [exact Arg|]. split; [|exact Private]. unfold entry_roots. fold s. rewrite D, Arg, P.
  split; [exact Thread|]. split; [exact (eq_trans (proj2 (entry_stable _ _ _ Ready _ _ _ Hist Private)) Free)|].
  split; [lia|]. split; [rewrite Head; exact High|]. split; [intros p o Link; specialize (Chain p o Link); lia|].
  split; [|exact Traced]. eapply copy_prefix; [exact Prefix|exact Thread|lia| |].
  - rewrite <- Head. unfold top_link. fold s. rewrite <- Thread,<- D. reflexivity.
  - intros p o Link. apply read_at_agree. intros i R. apply Bytes. right. specialize (Bounds _ _ Link). lia.
Qed.

Corollary push_facts w md c l K u v :
  let s := call_machine c in
  SelectRuntime.ready w md c -> represents_memory w u (lc_mem l) -> entry_roots w c l K u ->
  limit s-32 <= stack v -> stack v = stack u-8 -> stack u <= stack s -> separate c u ->
  reg64_at v RDI = reg64_at u RDI -> reg64_at v RSI = reg64_at u RSI -> reg64_at v RBP = reg64_at u RBP ->
  mapped v = mapped u -> (forall x, x < stack v \/ stack u <= x -> bytes v x = bytes u x) ->
  top v = top u /\ passed v = passed u /\ entry_roots w c l K v /\ private_change s u v.
Proof. intros s R. exact (push_facts_by w md c l K u v (fixed_preservation _ _ _ R)). Qed.

Theorem cold_getter_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt code} (a : addresses rt code) (mode : routing a) ge lo cut rep c l w md K ro arrays n g flag align items pc u :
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
  destruct (push_facts w md c l K u v Ready (history_at _ _ _ _ _ _ _ _ State) Roots ltac:(fold s; lia) P (proj2 Range) Sep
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
      pose proof (proj2 (proj2 (initial_data _ _ _ Ready) _ _ _ Entry (p+i) ltac:(lia))) as Apart.
      unfold reserved,stack_slack in Apart. fold s in Apart. lia. }
    unfold miss. now rewrite !Stable by auto. }
  eapply (initialize_by a mode ge lo cut rep c l w md Ready H Comp Out d (pc+7)%nat v K ro arrays n g flag Here);
    [intros j J; change (pc+7 < j <= pc+7+8+List.length batch+3)%nat in J; apply Inside; lia|exact Table|exact Fits|exact Object|exact Start|fold s; lia|now rewrite P|
     exact Thread|exact BX|exact Entry|exact Pair|exact Miss|exact Free| | |exact Prefix|exact (proj2 High)| |exact Traced|exact Support|exact Bounds|].
  - eapply retained_change; [exact Ready|exact State|exact Maps|exact Private].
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
    destruct (restore_word w md c u v y (answer y b) _ Ready Intact P Head Maps B (get_reg_range _ _ _) eq_refl eq_refl Restores
      ltac:(fold s; lia) (proj2 Range) (proj1 (proj2 (proj2 Roots))) Sep Map) as (_ & Access & Restored).
    assert (Valid : 0 <= b < size_modulus S64) by (change (0 <= payload_base g < 2^64); lia).
    eapply (result_lines_by a mode ge lo cut rep c l d _ y b Arrive);
      [|intros j J; unfold batch,rs in Inside; cbn [d local_items] in J,Inside; apply Inside; lia|rewrite (intact_sp _ _ _ _ Intact); fold s; lia|exact Access|exact Object|exact Valid|].
    + rewrite <- (Nat.add_assoc _ _ 3), <- (Nat.add_assoc _ 8 _). eapply subrows; [exact Here|].
      unfold cold_lines. destruct (rev' (snd (payload_items (local_items d) 0 []))); reflexivity.
    + intros Return Line. eapply Next; [exact Return|exact Line|exact Restored|exact Saved|exact Release| | |exact More| |exact Kept|exact Root].
      * unfold answer, reg64_at. rewrite get_set_reg_other by discriminate. rewrite get_set_reg_same by reflexivity. now apply wrap_small.
      * unfold answer, reg64_at. rewrite get_set_reg_same by reflexivity. now apply wrap_small.
      * eapply retained_change; [exact Ready|exact After|reflexivity|]. intros x _. split; reflexivity.
Qed.

(** In a single file every instruction follows the file machine.
    We use its schedule and its original reachability test. *)
Definition cache_miss {OutsideStep : OpenIR.effect} {rt code} (a : addresses rt code) hs ge lo cut rep c l {result : FileCall.exit_contract} :=
  @cache_miss_by OutsideStep rt code a (FileRun a hs) ge lo cut rep c l result.
Definition save_thread {OutsideStep : OpenIR.effect} {rt code} (a : addresses rt code) hs ge lo cut rep c l {result : FileCall.exit_contract} :=
  @save_thread_by OutsideStep rt code a (FileRun a hs) ge lo cut rep c l result.
Definition start_generation {OutsideStep : OpenIR.effect} {rt code} (a : addresses rt code) hs ge lo cut rep c l {result : FileCall.exit_contract} :=
  @start_generation_by OutsideStep rt code a (FileRun a hs) ge lo cut rep c l result.
Definition batch_lines {OutsideStep : OpenIR.effect} {rt code} (a : addresses rt code) hs ge lo cut rep c l {result : FileCall.exit_contract} :=
  @batch_lines_by OutsideStep rt code a (FileRun a hs) ge lo cut rep c l result.
Definition run_batch {OutsideStep : OpenIR.effect} {rt code} (a : addresses rt code) hs ge lo cut rep c l {result : FileCall.exit_contract} :=
  @run_batch_by OutsideStep rt code a (FileRun a hs) ge lo cut rep c l result.
Definition finish_generation {OutsideStep : OpenIR.effect} {rt code} (a : addresses rt code) hs ge lo cut rep c l {result : FileCall.exit_contract} :=
  @finish_generation_by OutsideStep rt code a (FileRun a hs) ge lo cut rep c l result.
Definition result_lines {OutsideStep : OpenIR.effect} {rt code} (a : addresses rt code) hs ge lo cut rep c l {result : FileCall.exit_contract} :=
  @result_lines_by OutsideStep rt code a (FileRun a hs) ge lo cut rep c l result.
Definition initialize {OutsideStep : OpenIR.effect} {rt code} (a : addresses rt code) hs ge lo cut rep c l w md {result : FileCall.exit_contract} :=
  @initialize_by OutsideStep rt code a (FileRun a hs) ge lo cut rep c l w md result.
Definition cold_getter {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt code} (a : addresses rt code) hs :=
  @cold_getter_by OutsideStep result rt code a (FileRun a hs).
