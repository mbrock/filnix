(** The first request for a global can run other getters while it
    fills the object's pointer slots. Before the runtime can trace
    those pointers, it must still find every [[root]] that the
    caller supplied when it started initialization. *)

From Stdlib Require Import List String Bool ZArith Lia Relations.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics Dominance.
From Backend Require Plan Regs.
From Backend Require Import Asm Layout EmitData Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Asm
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64AuditDecode Amd64File Amd64Checks
  Amd64NativeHeap Amd64GetterLayout Amd64GetterCache Amd64GetterCold Located Gimso SelectTerms SelectRep SelectFile
  SelectDriver SelectRuntime SelectRetained SelectPoll SelectGetter SelectHelper SelectStack.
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

(** ## The next collection sees the same roots

    Begin may install a new [[origin]]. A relocation uses that origin
    from the frame instead of an argument register. We reconstruct
    the chain after the getter has restored the thread register. *)

Lemma slot_counts w v t o i : metadata_kept w v t -> listed w o (word_at v o) ->
  ordinary v (word_at v o) i -> word_at t o = word_at v o /\ ordinary t (word_at t o) i.
Proof.
  intros Keep Entry Range. assert (Word : word_at t o = word_at v o).
  { apply read_at_agree. intros j R. change (0 <= j < 8) in R. eapply proj1. apply Keep.
    exists o,(word_at v o). split; [exact Entry|left; lia]. }
  split; [exact Word|]. rewrite Word. set (info := word_at v o) in *.
  assert (Count : forall off, off = 16 \/ off = 36 \/ off = 40 ->
    read_at S32 (bytes t) (info+off) = read_at S32 (bytes v) (info+off)).
  { intros off Offset. apply read_at_agree. intros j R. change (0 <= j < 4) in R.
    eapply proj1. apply Keep. exists o,info. split; [exact Entry|lia]. }
  unfold ordinary. now rewrite !Count by auto.
Qed.

Theorem begin_roots w c v t u K m :
  borrowed_storage w c begin_name v t -> tls v = tls (call_machine c) ->
  (forall p o, linked_frame v (passed v) p o -> stack v <= p /\ word_at v p <> top v) ->
  bytes u = bytes t -> mapped u = mapped t -> top u = top v -> word_at u (top u + 8) = passed v ->
  rooted w K v (passed v) m -> rooted w K u (word_at u (top u + 8)) m.
Proof.
  intros (_ & _ & _ & _ & Meta & Frames & Caches) Thread Bounds Bytes Map Head Saved Roots.
  rewrite Saved. unfold frame_storage in Frames. rewrite <- Thread in Frames.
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
  intros b obj Kept Found. specialize (Roots b obj Kept Found). clear Kept Found obj.
  induction Roots as [b Slot|n g flag Entry Hit|b obj a d target Trace IH Keep Region Pos Cap Other Live].
  - destruct Slot as (p & o & Link & Nonzero & Entry & i & Range & Read & Value).
    destruct (slot_counts _ _ _ _ _ Meta Entry Range) as [Info Count].
    destruct (Frames _ _ _ Link (proj1 (Bounds _ _ Link))) as (_ & _ & Words).
    destruct (Words Entry i Range) as [Same Access]. apply direct. exists p,o.
    split; [now apply Chain|]. split; [exact Nonzero|].
    assert (Word : word_at u o = word_at v o) by (unfold word_at; rewrite Bytes; exact Info).
    rewrite Word. split; [exact Entry|]. exists i. split.
    + unfold ordinary. rewrite Bytes, <- Info. exact Count.
    + unfold accessible, word_at in *. rewrite Map,Bytes. now rewrite Access,Same.
  - eapply registered; [exact Entry|].
    assert (Stable : forall p, p = address g \/ p = address g+8 ->
      word_at u p = word_at v p /\ accessible S64 p u = accessible S64 p v).
    { intros p At. specialize (Caches n g flag Entry). split.
      - unfold word_at. rewrite Bytes. apply read_at_agree. intros i R. cbn in R.
        exact (proj1 (Caches (p+i) ltac:(lia))).
      - unfold accessible. rewrite Map. apply eq_true_iff_eq. rewrite !all_mapped_spec.
        split; intros M i R; specialize (M i R); cbn in R; rewrite (proj2 (Caches (p+i) ltac:(lia))) in *; exact M. }
    destruct (Stable _ (or_introl eq_refl)) as [Left A]. destruct (Stable _ (or_intror eq_refl)) as [Right B].
    unfold published, cache_pair. now rewrite Left,Right,A,B.
  - eapply through_shadow; eassumption.
Qed.

(** ## Either zero word enters the slow path

    The getter loads both cache words before testing the first.
    The first branch can therefore skip the second test without
    changing any register that the initializer needs. *)

Section Cold.
Context {rt code} (a : addresses rt code) (hs : nat -> nat -> havoc) (ge : genv) (lo : layout)
  (cut : nat -> bool) (rep : function_call -> lconfig -> nat -> machine -> Prop)
  (c : function_call) (l : lconfig).
Let run := segment FileCall.owned FileCall.result a hs ge lo cut rep c.

Local Lemma cache_load d off dst pc op suf args u p :
  let line := Ins op suf args in let t := set_reg S64 dst (word_at u p) u in
  amd64_reaches a c pc u -> nth_error code pc = Some line ->
  file_decode code line = Some (Extra (LoadLinked (local_cache d) off dst)) ->
  (off = 0 \/ off = 8) -> linked_word rt (local_cache d) off = Some p -> accessible S64 p u = true ->
  (exists before after, code = (before ++ Dir (DSection SBss) :: Dir (DP2align (LInt 4)) ::
    Label (LSym (local_cache d)) :: Dir (DZero (LInt 16)) :: after)%list) ->
  (amd64_reaches a c (S pc) t -> run (cut (S pc)) l (S pc) t) -> run false l pc u.
Proof.
  intros line t Reach Here Decode Offset Link Map (before & after & Defined) Next.
  eapply line_rule; [exact Here| |].
  - eexists. split; [exact Decode|]. intros x n need (At & -> & ->). right. left.
    split; [reflexivity|]. split; [reflexivity|]. exists (local_symbol d), off, before, after. auto.
  - intro h. assert (Go : file_step a h pc line u = Some (Go (S pc),t)).
    { rewrite (extra_decoded a h pc _ _ u Decode). cbn [extra_step]. now rewrite Link, Map. }
    unfold line in Go. rewrite Go. exists l. split; [apply rt_refl|]. apply Next. eapply reaches_step; eassumption.
Qed.

Local Ltac row k := let E := fresh in let P := match goal with P : placed_at _ _ _ |- _ => P end in
  pose proof (P k _ eq_refl) as E; rewrite ?Nat.add_succ_r, ?Nat.add_0_r in E; exact E.

Theorem cache_miss d g pc u :
  let slow := (pc+8)%nat in
  amd64_reaches a c pc u -> placed_at code pc (warm_lines d) ->
  label_pc code (local_slow d) = Some slow -> (forall j, (pc < j <= slow)%nat -> cut j = false) ->
  linked_word rt (local_cache d) 0 = Some (address g) -> linked_word rt (local_cache d) 8 = Some (address g+8) ->
  accessible S64 (address g) u = true -> accessible S64 (address g+8) u = true -> miss u g ->
  (exists before after, code = (before ++ Dir (DSection SBss) :: Dir (DP2align (LInt 4)) ::
    Label (LSym (local_cache d)) :: Dir (DZero (LInt 16)) :: after)%list) ->
  (forall t, amd64_reaches a c slow t -> bytes t = bytes u -> mapped t = mapped u ->
    (forall r, r <> RAX -> r <> RDX -> reg64_at t r = reg64_at u r) -> run false l slow t) ->
  run false l pc u.
Proof.
  intros slow Reach Here Target Inside Left Right A B Cold Defined Next.
  eapply cache_load with (d:=d) (off:=0) (dst:=RAX); [exact Reach|row 0%nat|reflexivity|now left|exact Left|exact A|exact Defined|].
  intro R1. rewrite Inside by (unfold slow; lia).
  eapply cache_load with (d:=d) (off:=8) (dst:=RDX); [exact R1|row 1%nat|reflexivity|now right|exact Right|exact B|exact Defined|].
  intro R2. rewrite Inside by (unfold slow; lia).
  set (v := set_reg S64 RDX _ _) in R2 |- *.
  assert (X : get_reg S64 RAX v = word_at u (address g)).
  { unfold v. rewrite get_set_reg_other by discriminate. rewrite get_set_reg_same by reflexivity. apply wrap_small, read_at_range. }
  assert (Y : get_reg S64 RDX v = word_at u (address g+8)).
  { unfold v. rewrite get_set_reg_same by reflexivity. apply wrap_small, read_at_range. }
  eapply advance with (i:=Ordinary (IBinary BTest S64 (SReg RAX) RAX)); [exact R2|row 2%nat|reflexivity|reflexivity|discriminate|].
  intro h. exists None, (S (S (S pc))), (cache_test (get_reg S64 RAX v) v h).
  split; [reflexivity|]. split; [reflexivity|]. intros R3. exists l. split; [apply rt_refl|rewrite Inside by (unfold slow; lia)].
  eapply advance with (i:=Jump (Some CondE) (local_slow d)); [exact R3|row 3%nat|reflexivity|reflexivity|discriminate|].
  intro h1. cbn [audit_step]. change (condition_holds _ _) with (Z.land (get_reg S64 RAX v) (get_reg S64 RAX v) =? 0).
  rewrite Z.land_diag, X. destruct (Z.eqb_spec (word_at u (address g)) 0) as [Zero|Nonzero].
  - do 3 eexists. split; [reflexivity|]. split; [exact Target|]. intro At. exists l. split; [apply rt_refl|].
    rewrite Inside by (unfold slow; lia). apply Next; [exact At|reflexivity|reflexivity|].
    intros r P Q. unfold reg64_at, cache_test, v. now rewrite get_reg_set_flags, !get_set_reg_other by assumption.
  - do 3 eexists. split; [reflexivity|]. split; [reflexivity|]. intro R4. exists l. split; [apply rt_refl|rewrite Inside by (unfold slow; lia)].
    eapply advance with (i:=Ordinary (IBinary BTest S64 (SReg RDX) RDX)); [exact R4|row 4%nat|reflexivity|reflexivity|discriminate|].
    intro h2. set (t := cache_test _ v h) in R4 |- *.
    exists None, (S (S (S (S (S pc))))), (cache_test (get_reg S64 RDX t) t h2).
    split; [reflexivity|]. split; [reflexivity|]. intro R5. exists l. split; [apply rt_refl|rewrite Inside by (unfold slow; lia)].
    eapply advance with (i:=Jump (Some CondE) (local_slow d)); [exact R5|row 5%nat|reflexivity|reflexivity|discriminate|].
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

Lemma save_thread d pc g u :
  let s := call_machine c in let v := begin_args g u in
  amd64_reaches a c pc u -> placed_at code pc (firstn 4 (skipn 1 (slow_lines d))) ->
  (forall j, (pc < j <= pc+4)%nat -> cut j = false) ->
  8 <= stack u <= stack s -> limit s - 16 <= stack u - 8 -> accessible S64 (stack u - 8) u = true ->
  symbol_address rt (local_cache d) = Some (address g) ->
  symbol_address rt (local_object d) = Some (payload_base g - 16) ->
  (amd64_reaches a c (pc+4)%nat v -> run false l (pc+4)%nat v) -> run false l pc u.
Proof.
  intros s v Reach Here Inside Range Low Map Cache Object Next.
  assert (SP : wrap S64 (stack u - 8) = stack u - 8).
  { apply wrap_small. pose proof (get_reg_range S64 RSP u). unfold stack in *. lia. }
  eapply line_rule; [row 0%nat| |].
  - exists (Extra (PushReg RBX)). split; [reflexivity|]. intros p n r Touch.
    change (Some (wrap S64 (stack u - 8),8,Write) = Some (p,n,r)) in Touch.
    rewrite SP in Touch. injection Touch as <- <- <-. left. left. fold s. intuition lia.
  - intro h. set (t := push_address u (reg64_at u RBX)).
    assert (Go : file_step a h pc (ins "push" "q" [reg "rbx"]) u = Some (Go (S pc),t)).
    { change (extra_step a h pc (PushReg RBX) u = Some (Go (S pc),t)). cbn [extra_step]. fold (stack u). rewrite SP, Map.
      unfold t, push_address. rewrite SP. reflexivity. }
    unfold ins in Go. rewrite Go. exists l. split; [apply rt_refl|rewrite Inside by lia].
    assert (R1 : amd64_reaches a c (S pc) t) by (eapply reaches_step; [exact Reach|row 0%nat|exact Go]).
    eapply advance with (i:=Ordinary (IMov S64 (SReg RDI) RBX)); [exact R1|row 1%nat|reflexivity|reflexivity|discriminate|].
    intro h1. exists None, (S (S pc)), (set_reg S64 RBX (reg64_at u RDI) t).
    split; [reflexivity|]. split; [reflexivity|]. intro R2. exists l. split; [apply rt_refl|rewrite Inside by lia].
    eapply advance with (i:=Rip (local_cache d) RDX); [exact R2|row 2%nat|reflexivity|reflexivity|discriminate|].
    intro h2. cbn [audit_step]. rewrite Cache. do 3 eexists. split; [reflexivity|]. split; [reflexivity|].
    intro R3. exists l. split; [apply rt_refl|rewrite Inside by lia].
    eapply advance with (i:=Rip (local_object d) RCX); [exact R3|row 3%nat|reflexivity|reflexivity|discriminate|].
    intro h3. cbn [audit_step]. rewrite Object. exists None, (S (S (S (S pc)))), v.
    split; [reflexivity|]. split; [reflexivity|]. intro R4. exists l. split; [apply rt_refl|rewrite Inside by lia].
    rewrite !Nat.add_succ_r, Nat.add_0_r in Next. now apply Next.
Qed.

(** A cold outermost call must run the initializer. A failed begin
    can stop only for stack overflow or exhaustion. A successful one
    falls through the conditional jump with the generation held. *)
Theorem start_generation d pc v w md K ro arrays n g flag :
  let s := call_machine c in
  SelectRuntime.ready w md c -> honest w rt -> compiles_to_amd64 md code -> returns_outside a c ->
  amd64_reaches a c pc v -> placed_at code pc (firstn 3 (skipn 5 (slow_lines d))) ->
  (forall j, (pc < j <= pc+3)%nat -> cut j = false) ->
  limit s - 16 <= stack v <= stack s -> stack v mod 16 = 0 -> reg64_at v RDI = tls s ->
  data_cache w n = Some (g,flag) -> begin_pair v = g -> miss v g ->
  lock_state w (bytes v) (tls s) = released -> retained_on w md c l v K ro arrays ->
  top v <> 0 -> rooted w K v (passed v) (lc_mem l) ->
  (forall t h, amd64_reaches a c (pc+3)%nat (init_test h t) ->
    borrowed_storage w c begin_name v t -> thread_call 0 (Some (top v + 8)) v t ->
    word_at t (top v + 8) = passed v -> retained_on w md c l t K ro arrays ->
    lock_state w (bytes t) (tls s) = Generation [g] [g] -> run false l (pc+3)%nat (init_test h t)) ->
  run false l pc v.
Proof.
  intros s Ready H Comp Out Reach Here Inside Range Align Thread Entry Pair Cold Free State Frame Roots Next.
  eapply (helper_line w md a hs ge lo cut rep c l pc v begin_name Ready H Comp Out Reach);
    [row 0%nat|reflexivity|unfold reporter; simpl; intuition discriminate| |exact (history_at _ _ _ _ _ _ _ _ State)|
     exact (locks_at _ _ _ _ _ _ _ _ State)| |].
  - split; [exact Range|]. split; [exact Align|]. split; [now left|]. right. right. now left.
  - intros why [->| ->]; now left.
  - intros t Valid Loan Call Storage At.
    destruct (begin_return _ _ _ _ _ _ _ _ _ _ H Valid Loan Call State Roots Frame) as (Conv & Saved & Ret).
    rewrite <- Thread in Free.
    destruct (first_owner _ _ _ _ _ _ _ _ H Valid Storage Call Entry Pair Cold Free) as [Own Held].
    rewrite Thread in Held. exists l. split; [apply rt_refl|rewrite Inside by lia].
    eapply advance with (i:=Ordinary (IBinary BTest S8 (SImm 1) RAX)); [exact At|row 1%nat|reflexivity|reflexivity|discriminate|].
    intro h. exists None, (S (S pc)), (init_test h t). split; [reflexivity|]. split; [reflexivity|].
    intro R2. exists l. split; [apply rt_refl|rewrite Inside by lia].
    eapply advance with (i:=Jump (Some CondE) (local_done d)); [exact R2|row 2%nat|reflexivity|reflexivity|discriminate|].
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

Theorem batch_lines d pc t base table r rs :
  let count := Zlength (r::rs) in let u := batch_args t base table count in
  amd64_reaches a c pc t -> placed_at code pc (relocations_call (r::rs) (local_object d) (table_name d)) ->
  (forall j, (pc < j <= pc+4)%nat -> cut j = false) ->
  symbol_address rt (local_object d) = Some (base-16) -> symbol_address rt (table_name d) = Some table ->
  immediate_fits S32 count = true ->
  (amd64_reaches a c (pc+4)%nat u -> nth_error code (pc+4)%nat = Some (ins0 "call" [plt relocator]) ->
    run false l (pc+4)%nat u) -> run false l pc t.
Proof.
  intros count u Reach Here Inside Object Table Fits Next.
  eapply advance with (i:=Ordinary (IMov S64 (SReg RBX) RDI)); [exact Reach|row 0%nat|reflexivity|reflexivity|discriminate|].
  intro h. exists None, (S pc), (pass_thread t). split; [reflexivity|]. split; [reflexivity|].
  intro R1. exists l. split; [apply rt_refl|rewrite Inside by lia].
  eapply advance with (i:=Rip (local_object d) RSI); [exact R1|row 1%nat|reflexivity|reflexivity|discriminate|].
  intro h1. cbn [audit_step]. rewrite Object. do 3 eexists. split; [reflexivity|]. split; [reflexivity|].
  intro R2. exists l. split; [apply rt_refl|rewrite Inside by lia].
  eapply advance with (i:=Rip (table_name d) RDX); [exact R2|row 2%nat|reflexivity|reflexivity|discriminate|].
  intro h2. cbn [audit_step]. rewrite Table. do 3 eexists. split; [reflexivity|]. split; [reflexivity|].
  intro R3. exists l. split; [apply rt_refl|rewrite Inside by lia].
  eapply advance with (i:=Ordinary (IMov S32 (SImm count) RCX)); [exact R3|row 3%nat| |reflexivity|discriminate|].
  { fold count. lazy -[immediate_fits count]. now rewrite Fits. }
  intro h3. exists None, (S (S (S (S pc)))), u. split; [reflexivity|]. split; [reflexivity|].
  intro R4. exists l. split; [apply rt_refl|rewrite Inside by lia].
  rewrite !Nat.add_succ_r, Nat.add_0_r in Next. apply Next; [exact R4|row 4%nat].
Qed.

(** The relocation call uses the origin saved by begin, even when
    the new arguments overwrite all the registers that held it. *)
Theorem run_batch pc v t u w md K ro arrays g :
  let s := call_machine c in
  SelectRuntime.ready w md c -> honest w rt -> compiles_to_amd64 md code -> returns_outside a c ->
  amd64_reaches a c pc u -> nth_error code pc = Some (ins0 "call" [plt relocator]) ->
  limit s - 16 <= stack u <= stack s -> stack u mod 16 = 0 -> reg64_at u RDI = tls s ->
  borrowed_storage w c begin_name v t -> reg64_at v RDI = tls s ->
  (forall p o, linked_frame v (passed v) p o -> stack v <= p /\ word_at v p <> top v) ->
  rooted w K v (passed v) (lc_mem l) -> bytes u = bytes t -> mapped u = mapped t ->
  thread_call 0 (Some (top v+8)) v t -> word_at t (top v+8) = passed v ->
  retained_on w md c l t K ro arrays -> lock_state w (bytes t) (tls s) = Generation [g] [g] ->
  (forall y K' ro' arr, amd64_reaches a c (S pc) y -> borrowed_storage w c relocator u y ->
    thread_call 0 (Some (top u+8)) u y -> word_at y (top v+8) = passed v ->
    active (lock_state w (bytes y) (tls s)) = [g] -> (forall b, K b -> K' b /\ ro' b = ro b) ->
    retained_on w md c l y K' ro' arr -> run (cut (S pc)) l (S pc) y) -> run false l pc u.
Proof.
  intros s Ready H Comp Out Reach Here Range Align Thread Storage Original Bounds Roots Bytes Map Conv Saved Ret Held Next.
  assert (Head : top u = top v).
  { unfold top at 1. rewrite Thread, <- Original. unfold word_at. rewrite Bytes. exact (proj2 Conv). }
  assert (Origin : word_at u (top u+8) = passed v) by (rewrite Head; unfold word_at; rewrite Bytes; exact Saved).
  assert (State : retained_on w md c l u K ro arrays).
  { eapply retained_change; [exact Ready|exact Ret|exact Map|]. intros x _. now rewrite Bytes,Map. }
  eapply (helper_line w md a hs ge lo cut rep c l pc u relocator Ready H Comp Out Reach);
    [exact Here|reflexivity|unfold reporter, relocator; simpl; intuition discriminate| |exact (history_at _ _ _ _ _ _ _ _ State)|
     exact (locks_at _ _ _ _ _ _ _ _ State)| |].
  - split; [exact Range|]. split; [exact Align|]. split; [now left|]. right. right. simpl. auto 6.
  - intros why [->| ->]; now left.
  - intros y Valid Loan Call Keep At.
    pose proof (begin_roots _ _ _ _ _ _ _ Storage Original Bounds Bytes Map Head Origin Roots) as Traced.
    destruct (relocation_return _ _ _ _ _ _ _ _ _ _ H Valid Loan Call State Traced)
      as (Preserve & Word & Active & K' & ro' & arr & More & After).
    rewrite Origin, Head in Word. rewrite Thread, Bytes, Held in Active.
    exists l. split; [apply rt_refl|]. eapply Next; eassumption.
Qed.
End Cold.
