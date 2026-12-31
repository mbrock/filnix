(** A local [[getter]] returns a function address or a data pointer.
    The caller resumes at the instruction after the call even if the
    getter had to initialize a global object first. *)
From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Backend Require Import Asm Layout EmitData Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64GetterLayout Amd64GetterCache Amd64GetterCold
  Amd64Checks Amd64NativeHeap Amd64File Amd64AuditDecode Amd64LoopGuard Amd64AuditTransfer
  Amd64AuditRegisters Amd64Labels Amd64AuditCompiler Amd64Compiled Located Gimso SelectTerms
  SelectRep SelectRuntime SelectRetained SelectFile SelectFragment SelectReturn SelectCall
  SelectDriver SelectStack SelectGetter SelectHelper SelectCold SelectFunctionGet SelectGetterForm SelectImportedReturn.
From Backend Require Import SelectRouting SelectInv.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
From Backend Require Import SelectGetterCall LocalGetterFacts LocalGetterCold.
From Backend Require BufferedEvent.
Theorem data_addresses md rt ge w c n lk align items linkage flags :
  environment_of md rt ge -> honest w rt -> facts w md c ->
  In (IData n lk align items) md -> linkage_flags lk = Some (linkage,flags) ->
  exists g, data_cache w n = Some (g,has_readonly flags) /\
    existsb (name_eqb n) (imported_data_names w) = false /\
    lookup n (ge_globals ge) = Some (mkPtr (payload_base g) (object_cap (global_id (payload_base g)) (has_readonly flags))).
Proof.
  intros Env H Ready Member Flags.
  destruct (proj1 (data _ _ _ Ready) _ _ _ _ _ _ Member Flags) as (g & Entry & Local).
  pose proof (linked_data _ _ H _ _ _ Entry) as Link. rewrite Local in Link. destruct Link as (_ & _ & Address & _).
  exists g. split; [exact Entry|]. split; [exact Local|].
  pose proof (linked_global _ _ _ Env _ _ _ _ _ _ _ Member Flags Address) as Global.
  now replace (payload_base g - 16 + 16) with (payload_base g) in Global by lia.
Qed.

Section Warm.
Context {rt code} (a : addresses rt code) (c : function_call) (ge : genv) (lo : layout)
  (post : option target -> lconfig -> machine -> Prop) (l : lconfig).

(** Neither conditional jump transfers control on a hit. The six
    lines leave the return address untouched. The continuation decides
    whether that address leads back into the file. *)
Theorem warm_getter {result : FileCall.exit_contract} d gp base u pc tail w md K ro arrays :
  facts w md c -> retained_on w md c l u K ro arrays -> warm_cache d rt gp base u ->
  (exists before after, code = (before ++ Dir (DSection SBss) :: Dir (DP2align (LInt 4)) ::
    Label (LSym (local_cache d)) :: Dir (DZero (LInt 16)) :: after)%list) ->
  (forall t, retained_on w md c l t K ro arrays -> bytes t = bytes u -> mapped t = mapped u ->
    reg64_at t RAX = base -> reg64_at t RDX = base ->
    (forall r, r <> RAX -> r <> RDX -> reg64_at t r = reg64_at u r) ->
    fragment result a c ge lo post tail (pc+6)%nat l t) ->
  fragment result a c ge lo post (firstn 6 (warm_lines d) ++ tail)%list pc l u.
Proof.
  intros Ready State Warm Defined Next.
  pose proof (proj2 (warm_value _ _ _ _ _ Warm)) as Nonzero.
  pose proof Warm as [Addr Obj Bounds _ Left Right A B].
  assert (Link : forall off, off = 0 \/ off = 8 -> linked_word rt (local_cache d) off = Some (gp + off)).
  { intros off Offset. unfold linked_word. rewrite Addr.
    assert (Check : ((0 <=? gp) && (0 <=? off) && (gp + off + 8 <=? size_modulus S64))%bool = true)
      by (rewrite !Bool.andb_true_iff, !Z.leb_le; lia). now rewrite Check. }
  pose proof (Link 0 (or_introl eq_refl)) as First. rewrite Z.add_0_r in First.
  unfold warm_lines. eapply SelectGetter.load_word with (d:=d) (off:=0) (dst:=RAX); [reflexivity|now left|exact First|exact Left|exact Defined|].
  unfold word_at. rewrite A. eapply SelectGetter.load_word with (d:=d) (off:=8) (dst:=RDX);
    [reflexivity|now right|exact (Link 8 (or_intror eq_refl))|exact Right|exact Defined|].
  change (word_at (set_reg S64 RAX base u) (gp+8)) with (read_at S64 (bytes u) (gp+8)). rewrite B.
  eapply SelectGetter.register_line with (next:=cache_test base (Amd64GetterCache.cache_pair base u));
    [reflexivity|reflexivity|reflexivity|intro h; exact (cache_test_address _ _ _ _ _ h Warm)|].
  intro first. set (v := cache_test base (Amd64GetterCache.cache_pair base u) first).
  eapply SelectGetter.register_line with (next:=fun _ => v);
    [reflexivity|reflexivity|reflexivity|intro h; exact (cache_nonzero rt base _ h first (local_slow d) Nonzero)|].
  intros _. eapply SelectGetter.register_line with (next:=cache_test base v);
    [reflexivity|reflexivity|reflexivity|intro h; exact (cache_test_lower _ _ _ _ _ h first Warm)|].
  intro second. eapply SelectGetter.register_line with (next:=fun _ => cache_test base v second);
    [reflexivity|reflexivity|reflexivity|intro h; exact (cache_nonzero rt base v h second (local_slow d) Nonzero)|].
  intros _. replace (S (S (S (S (S (S pc)))))) with (pc+6)%nat by lia. apply Next.
  - eapply retained_change_by; [exact (preserve _ _ _ Ready)|exact State|reflexivity|intros x _; split; reflexivity].
  - reflexivity.
  - reflexivity.
  - unfold reg64_at, v, cache_test, Amd64GetterCache.cache_pair.
    rewrite !get_reg_set_flags, get_set_reg_other by discriminate. rewrite get_set_reg_same by reflexivity.
    exact (proj1 (warm_value _ _ _ _ _ Warm)).
  - unfold reg64_at, v, cache_test, Amd64GetterCache.cache_pair.
    rewrite !get_reg_set_flags, get_set_reg_same by reflexivity. exact (proj1 (warm_value _ _ _ _ _ Warm)).
  - intros r X Y. unfold reg64_at, v, cache_test, Amd64GetterCache.cache_pair.
    now rewrite !get_reg_set_flags, !get_set_reg_other by assumption.
Qed.
End Warm.

(** We stop the physical execution just after the caller's instruction.
    A local getter cannot contain that instruction. Its own helper calls
    use the procedure linkage table instead of a local symbol. *)
Definition stop (cut : nat -> bool) pc j := (cut j || Nat.eqb j (S pc))%bool.

Lemma interior code pc n dst name body cut :
  nth_error code pc = Some (ins0 "call" [get_operand false n]) ->
  label_pc code name = Some dst -> placed_at code dst body ->
  ~ In (ins0 "call" [get_operand false n]) body ->
  forall j, cut j = false -> (dst <= j <= dst + List.length body)%nat -> stop cut pc j = false.
Proof.
  intros Here Label Lines Absent j Off Range. unfold stop. rewrite Off. apply Nat.eqb_neq.
  intros ->. destruct (Nat.eq_dec dst (S pc)) as [Eq|Ne].
  - subst dst. pose proof (BufferedEvent.label_at _ _ _ Label) as L. simpl in L. rewrite Here in L. discriminate.
  - destruct (nth_error body (pc-dst)%nat) as [line|] eqn:At.
    + pose proof (Lines _ _ At) as Found. replace (dst+(pc-dst))%nat with pc in Found by lia.
      rewrite Here in Found. injection Found as <-. exact (Absent (nth_error_In _ _ At)).
    + apply nth_error_None in At. lia.
Qed.

Theorem getter_call_run_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt outputs} (a : addresses rt (output_lines outputs)) c ge lo (mode : routing a) rep l pc u
    w md K ro arrays n (Route : stays mode (ins0 "call" [get_operand false n]) u) :
  let code := output_lines outputs in let cut := stop (cuts outputs md) pc in let s := call_machine c in
  let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut rep c in
  force_pieces (Regs.module_code_allocated md) = Some outputs -> unique_labels code = true ->
  environment_of md rt ge -> honest w rt -> facts w md c -> returns_outside a c /\ services mode w md c ->
  SelectWeak.object_value w md ge n ->
  retained_on w md c l u K ro arrays -> entry_roots w c l K u ->
  reaches mode c pc u -> nth_error code pc = Some (ins0 "call" [get_operand false n]) ->
  (S pc < List.length code)%nat -> 16 <= stack u <= stack s -> limit s - 16 <= stack u -> stack u mod 16 = 0 ->
  (stack s+8 <= tls s \/ tls s+24 <= stack u-16) ->
  accessible S64 (stack u-8) u = true -> accessible S64 (stack u-16) u = true ->
  (forall t b cap K' ro' arr, lookup n (ge_globals ge) = Some (mkPtr b cap) ->
    intact w c u t -> (word_at t (top u+8) = word_at u (top u+8) \/ word_at t (top u+8) = passed u) ->
    lock_state w (bytes t) (tls s) = released -> reg64_at t RAX = b -> reg64_at t RDX = b ->
    growth (lc_mem l) K K' ro ro' -> retained_on w md c l t K' ro' arr ->
    home_lower w K' (lc_mem l) ro' t b cap -> run (cut (S pc)) l (S pc) t) ->
  run false l pc u.
Proof.
  intros code cut s run Built Unique Env H Ready Out Test State Roots Reach Here Bound Range Low Align Sep Map Scratch Next.
  set (v := push_address u (address_of a (S pc))).
  assert (SP : stack v = stack u-8) by (apply pushed_stack; lia).
  assert (B : bytes v = write_at S64 (bytes u) (stack u-8) (address_of a (S pc))).
  { unfold v,push_address. cbn [set_reg bytes]. rewrite wrap_small; [reflexivity|].
    pose proof (get_reg_range S64 RSP u). unfold stack in *. lia. }
  assert (Away : separate c u) by (unfold separate; fold s; lia).
  destruct (push_facts_by w md c l K u v (preserve _ _ _ Ready) (history_at _ _ _ _ _ _ _ _ State) Roots ltac:(fold s; lia) SP
    (proj2 Range) Away eq_refl eq_refl eq_refl eq_refl ltac:(intros x X; rewrite B; apply write_bytes_outside; cbn; lia))
    as (Head & Arg & Enter & Private).
  assert (Kept : retained_on w md c l v K ro arrays) by (eapply retained_change_by; [exact (preserve _ _ _ Ready)|exact State|reflexivity|exact Private]).
  set (post := fun dst' l' t => dst' = Some (Resume (S pc)) /\ l' = l /\ run (cut (S pc)) l (S pc) t).
  assert (Exit : forall last dst' l' t j, lreachable ge lo l l' -> post dst' l' t ->
    destination code last dst' j -> run (cut j) l' j t).
  { intros last dst' l' t j _ (-> & -> & ResumeAt) Eq. change (j = S pc) in Eq. now subst j. }
  assert (Ret : forall b cap, lookup n (ge_globals ge) = Some (mkPtr b cap) -> forall j y K' ro' arr, intact w c v y ->
    (word_at y (top v+8) = word_at v (top v+8) \/ word_at y (top v+8) = passed v) ->
    lock_state w (bytes y) (tls s) = released -> reg64_at y RAX = b -> reg64_at y RDX = b ->
    growth (lc_mem l) K K' ro ro' -> retained_on w md c l y K' ro' arr ->
    home_lower w K' (lc_mem l) ro' (set_reg S64 RSP (stack y+8) y) b cap ->
    fragment result a c ge lo post [ins0 "ret" []] j l y).
  { intros b cap Global j y K' ro' arr Keep Origin Free X Y Grow After Root.
    set (t := set_reg S64 RSP (stack y+8) y).
    assert (Regs : kept_regs u t caller_saved).
    { intros r Safe. unfold t. assert (Dec : {r = RSP} + {r <> RSP}) by decide equality. destruct Dec as [->|Other].
      - rewrite get_set_reg_same by easy. rewrite (intact_sp _ _ _ _ Keep),SP,Z.sub_add. apply wrap_small,get_reg_range.
      - rewrite get_set_reg_other by assumption. rewrite (intact_regs _ _ _ _ Keep _ Safe). unfold v,push_address.
        now rewrite get_set_reg_other by assumption. }
    pose proof (proj1 (proj2 (proj2 Roots))) as Frame.
    destruct (restore_word_by w md c u v y t _ (preserve _ _ _ Ready) Keep SP Head eq_refl B (address_word _ _ a _ Bound) eq_refl eq_refl
      (fun _ => Regs) ltac:(fold s; lia) (proj2 Range) Frame Away Map) as (Word & Access & Restored).
    eapply return_inside with (entry:=y) (resume:=S pc) (next:=l);
      [unfold caller_pc; unfold word_at in Word; rewrite Word; exact (Amd64File.returns_to _ _ a _ _ _ Here Bound)|exact Access|reflexivity|rewrite (intact_sp _ _ _ _ Keep); fold s; unfold stack_slack; lia|apply rt_refl|].
    split; [reflexivity|]. split; [reflexivity|]. eapply Next;
      [exact Global|exact Restored| |exact Free| | |exact Grow| |exact Root].
    - rewrite Head,Arg in Origin. destruct Origin as [Same|Same]; [left|now right].
      change (word_at y (top u+8) = word_at u (top u+8)). rewrite Same. apply read_at_agree.
      intros k I. rewrite B. apply write_bytes_outside. right. change (stack u-8+8 <= top u+8+k). lia.
    - unfold reg64_at. rewrite get_set_reg_other by discriminate. exact X.
    - unfold reg64_at. rewrite get_set_reg_other by discriminate. exact Y.
    - eapply retained_change_by; [exact (preserve _ _ _ Ready)|exact After|reflexivity|intros; split; reflexivity]. }
  destruct Test as [Test|[Test [b [Row Global]]]].
  2: { destruct (function_position _ _ _ Built Unique Test) as (dst & Label & Lines & Off).
    assert (Interior : forall j, (dst <= j < dst+3)%nat -> cut j = false).
    { intros j J. eapply (interior _ _ _ _ _ _ _ Here Label Lines); [simpl; intuition discriminate|now apply Off|cbn; lia]. }
    destruct (linked_functions _ _ H _ _ Row) as [Symbol Header].
    specialize (Header _ _ (history_at _ _ _ _ _ _ _ _ Kept)).
    assert (Small : wrap S64 b = b) by (apply wrap_small; change (0 <= b < 2^64); pose proof (proj1 Header); lia).
    eapply (getter_call_by a c ge lo mode cut rep result l pc (getter_symbol (name_text n)) dst u _ Route (or_introl eq_refl)
      Here Label Bound Reach ltac:(fold s; lia) ltac:(fold s; unfold stack_slack; lia) Map).
    intros _ _. fold v. fold cut in Interior. rewrite Interior by lia.
    eapply (placed_local mode c ge lo cut rep post (dst+3)%nat l
      (Exit _) (getter_lines n) dst l v); [intros line Seen t; simpl in Seen; repeat (destruct Seen as [<-|Seen]; [apply ordinary_here; discriminate|]); contradiction|apply rt_refl|exact Lines|reflexivity|intros; apply Interior; lia|].
    eapply local_pair; [exact Symbol|exact Small|].
    set (y := set_reg S64 RDX b (set_reg S64 RAX b v)).
    eapply (Ret b _ Global _ y K ro arrays).
    - eapply intact_prepare with (t:=v); [|reflexivity|reflexivity|].
      + constructor; [intros r _; reflexivity|unfold top; now rewrite (proj1 Enter)|reflexivity|unfold links_kept; auto|intros; reflexivity|intros; reflexivity|intros; now split|unfold rows_kept; repeat split|unfold SelectAuxGetter.arrays_kept; repeat split].
      + intros r Safe. unfold y. rewrite !get_set_reg_other by (intro E; subst r; apply Safe; simpl; auto). reflexivity.
    - now left.
    - exact (proj1 (proj2 Enter)).
    - unfold y,reg64_at. rewrite get_set_reg_other, get_set_reg_same by discriminate. exact Small.
    - unfold y,reg64_at. rewrite get_set_reg_same by reflexivity. exact Small.
    - split; auto.
    - eapply retained_change_by; [exact (preserve _ _ _ Ready)|exact Kept|reflexivity|intros; split; reflexivity].
    - right. left. exists n. split; [reflexivity|now split]. }
  destruct (checked_getter _ _ Test) as (lk & align & items & linkage & flags & Member & Flags & Fits).
  destruct (In_nth_error _ _ Member) as [i At].
  destruct (getter_position _ _ _ _ _ _ _ _ _ Built Unique At Flags) as (dst & Label & Warm & Cold & Off & Table & Defined).
  destruct (data_addresses _ _ _ _ _ _ _ _ _ _ _ Env H Ready Member Flags) as (g & Entry & Local & Global).
  set (d := LocalData (name_text n) (has_readonly flags) align items) in *.
  assert (Interior : forall j, (dst <= j < dst+7+List.length (cold_lines d))%nat -> cut j = false).
  { intros j J. eapply (interior _ _ _ _ _ (warm_lines d ++ cold_lines d)%list _ Here Label).
    - intros k line AtLine. destruct (Nat.lt_ge_cases k 7) as [Small|Big].
      + rewrite nth_error_app1 in AtLine by exact Small. exact (Warm _ _ AtLine).
      + rewrite nth_error_app2 in AtLine by exact Big. replace (dst+k)%nat with (dst+7+(k-7))%nat by lia.
        exact (Cold _ _ AtLine).
    - unfold cold_lines. destruct (rev' (snd (payload_items (local_items d) 0 []))); simpl; intuition discriminate.
    - now apply Off.
    - rewrite length_app. change (dst <= j <= dst + (7 + List.length (cold_lines d)))%nat. lia. }
  set (b := payload_base g). specialize (Ret _ _ Global).
  eapply (getter_call_by a c ge lo mode cut rep result l pc (local_getter d) dst u _ Route (or_introl eq_refl)
    Here Label Bound Reach ltac:(fold s; lia) ltac:(fold s; unfold stack_slack; lia) Map).
  intros Arrive _. fold v in Arrive |- *. rewrite Interior by lia.
  assert (Case : miss v g \/ (word_at v (address g) <> 0 /\ word_at v (address g+8) <> 0)).
  { unfold miss. destruct (Z.eq_dec (word_at v (address g)) 0), (Z.eq_dec (word_at v (address g+8)) 0); tauto. }
  destruct Case as [Miss|[Left Right]].
  - eapply (cold_getter_by a mode ge lo cut rep c l w md K ro arrays n g _ align items dst v Ready H
      (ex_intro _ outputs (conj Built (conj eq_refl Unique))) Out Entry Local Kept Enter Miss Arrive Warm Cold Interior Table Fits Defined);
      [fold s; lia|fold s; lia|rewrite SP; replace (stack u-8-8) with (stack u-16) by lia; now rewrite Zminus_mod,Align|
       unfold separate; fold s; lia|rewrite SP; replace (stack u-8-8) with (stack u-16) by lia; exact Scratch|].
    intros j y K' ro' arr _ Line Keep Saved Free X Y Grow After Live Root.
    eapply (placed_local mode c ge lo cut rep post (j+1)%nat l
      (Exit _) [ins0 "ret" []] j l y); [intros line Seen t; simpl in Seen; repeat (destruct Seen as [<-|Seen]; [apply ordinary_here; discriminate|]); contradiction|apply rt_refl| |reflexivity|intros; lia|exact (Ret _ _ _ _ _ Keep (or_intror Saved) Free X Y Grow After (or_introl (or_introl (conj Root (SelectGetterCall.getter_member _ _ _ _ _ _ Root Live)))))].
    intros [|[|k]] row Eq; try discriminate. injection Eq as Eq. subst row. now rewrite Nat.add_0_r.
  - destruct (warm_hit _ _ _ _ _ _ _ _ _ _ _ _ align items H Kept Entry Local Left Right) as (Hit & Live & Root).
    eapply (placed_local mode c ge lo cut rep post (dst+7)%nat l
      (Exit _) (warm_lines d) dst l v); [intros line Seen t; simpl in Seen; repeat (destruct Seen as [<-|Seen]; [apply ordinary_here; discriminate|]); contradiction|apply rt_refl|exact Warm|reflexivity|intros; apply Interior; lia|].
    eapply (warm_getter a c ge lo post l d _ _ v dst [ins0 "ret" []] _ _ _ _ _ Ready Kept Hit Defined).
    intros y After Bytes Maps X Y Regs. eapply (Ret _ y K ro arrays);
      [|left; unfold word_at; now rewrite Bytes|rewrite Bytes; exact (proj1 (proj2 Enter))|exact X|exact Y|split; auto|exact After|left; left; split; [exact Root|eapply SelectGetterCall.getter_member; eassumption]].
    eapply intact_prepare; [|exact Bytes|exact Maps|intros r Safe; apply Regs; intro E; subst r; apply Safe; simpl; auto].
    constructor; [intros r _; reflexivity|unfold top; now rewrite (proj1 Enter)|reflexivity|unfold links_kept; auto|intros; reflexivity|intros; reflexivity|intros; now split|unfold rows_kept; repeat split|unfold SelectAuxGetter.arrays_kept; repeat split].
Qed.
