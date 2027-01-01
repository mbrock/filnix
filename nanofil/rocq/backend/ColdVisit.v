(** A cache miss takes the caller into a [[getter]] in another file.
    We follow its instructions until it stops or returns a published
    pointer, including the two stack words that it must restore. *)
From Stdlib Require Import List String Bool ZArith Lia Relations.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics Dominance.
From Backend Require Plan Regs.
From Backend Require Import Asm Layout EmitData Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Asm
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64AuditDecode Amd64File Amd64Checks
  Amd64NativeHeap Amd64GetterLayout Amd64GetterCache Amd64GetterCold Located Gimso SelectTerms SelectRep SelectFile
  SelectDriver SelectRuntime SelectRetained SelectPoll SelectGetter SelectHelper SelectStack
  Amd64AuditTransfer Amd64AuditRegisters SelectReturn SelectMapKeep SelectAuxGetter.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
From Stdlib Require Fin.
From Backend Require Import SelectCold SelectCrossEdge ImageViews FunctionImage FileCuts ImageCold.
From Backend Require Import ColdPath ColdViews ColdSteps ColdLines ColdInit.
From Backend Require ColdOrigin.
Section Cold.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable D : footprint.
Variable i : id.
Variable c : function_call.
Let A := files i.
Let w := active_world V i D.
Let s := call_machine c.
Variable j : id.
Let B := files j.
Let W := active_world V j D.
Variable p : nat.
Variable u : machine.
Variable q : nat.
Local Open Scope Z_scope.

(** Neither the return address nor the saved register can overwrite
    either cache word. The caller keeps the cache outside its stack. *)
Lemma push_miss n g flag x y : preservation w (program A) c -> data_cache w n = Some (g,flag) ->
  limit s - 32 <= stack y -> stack x <= stack s ->
  (forall a, a < stack y \/ stack x <= a -> bytes y a = bytes x a) -> miss x g -> miss y g.
Proof.
  intros Ready Entry Low High Outside Miss.
  assert (Stable : forall a, a = address g \/ a = address g+8 -> word_at y a = word_at x a).
  { intros a Q. apply read_at_agree. intros r R. change (0 <= r < 8) in R. apply Outside.
    pose proof (entry_cache _ _ _ Ready _ _ _ Entry (a+r) ltac:(lia)) as Apart.
    unfold reserved,stack_slack in Apart. fold s in Apart. lia. }
  unfold miss. now rewrite !Stable by auto.
Qed.

(** The provider runs its emitted [[getter]] with the caller's roots.
    On return the processor pops the same address that the call saved. *)
Definition body (names : list string) n flag := exists lk a items fs,
  In (IData n lk a items) (program B) /\ linkage_flags lk = Some (TAtom "export",fs) /\
  flag = has_readonly fs /\ let rs := rev' (snd (payload_items items 0 [])) in
  immediate_fits S32 (Zlength rs) = true /\
  (rs <> [] -> In relocator names /\ exists z, symbol_address (rt B)
    (table_name (LocalData (name_text n) flag a items)) = Some z).

Theorem visit_for (source : Prop) names n l K ro arrays g flag receive :
  (source -> ColdOrigin.preservation_and_separation w (program A) c) ->
  In begin_name names -> In end_name names ->
  request_for files locate relocate V D i c source (body names n flag)
    (permissions files locate relocate V D i c names j q p u) j q n p u l K ro arrays g flag receive ->
  exists state, visits_for files locate relocate V D i c names j p u receive state /\ state q (push_address u (address_of (addr A) (S p))).
Proof.
  intros Protect StartName EndName.
  intros (Line & Route & (log & Reach & Depth) & Source & (_ & _ & (os & Built & Code & Unique) & _) & H &
    (Ne & Label & _) & (Hit & Apart) & (Bound & Low & Page) & (Range & Align & _ & Limit & Sep & Maps) &
    Data & Import & Provider & (lk & a & items & fs & Member & Flags & Flag & Fits & Table) & Sites & Miss & State & Roots & Eq).
  subst receive. exists (ColdPath.path files locate relocate V D i c j p u (cold_result files w i c l K ro u g flag) names).
  split; [apply ColdPath.covers|]. fold A B w W s in Source,Code,Unique,H,Label,Bound,Range,Limit,Sep,Import,State,Roots,Member.
  apply Protect in Source. pose proof (proj1 Source) as Ready.
  assert (Comp : compiles_to_amd64 (program B) (code B)) by (exists os; now auto).
  destruct (Provider g flag Data Import) as [Cache Local].
  pose proof (linked_data _ _ H _ _ _ Cache) as Links.
  change (existsb (name_eqb n) (imported_data_names W) = false) in Local.
  cbv zeta in Links. fold W in Links. rewrite Local in Links.
  destruct Links as (First & Second & Object & Base).
  unfold imported_data in Import. destruct (existsb _ _) eqn:Imported; [|discriminate].
  destruct (SelectRetained.data_at _ _ _ _ _ _ _ _ State _ _ _ Import) as (Left & Right & _).
  destruct (In_nth_error _ _ Member) as [idx At]. rewrite Code in Label,Unique.
  destruct (SelectGetter.getter_position _ _ _ _ _ _ _ _ _ Built Unique At Flags)
    as (dst & Where & Warm & Slow & _ & _ & before & after & Defined).
  change (label_pc (Amd64AuditCompiler.output_lines os) (getter_symbol (name_text n)) = Some dst) in Where.
  rewrite Label in Where. injection Where as <-. rewrite <- Code in Warm,Slow,Defined.
  set (d := LocalData (name_text n) (has_readonly fs) a items) in *.
  set (rs := rev' (snd (payload_items items 0 []))) in *.
  set (batch := relocations_call rs (local_object d) (table_name d)).
  unfold cold_lines in Slow. cbn [local_items d] in Slow. fold rs batch in Slow. rewrite <- Code in Unique.
  assert (Target : label_pc (code B) (local_slow d) = Some (q+8)%nat).
  { replace (q+8)%nat with (S (q+7)) by lia. apply linked_label; [exact Unique|].
    pose proof (Slow 0%nat _ eq_refl) as L. now rewrite Nat.add_0_r in L. }
  set (k := address_of (addr A) (S p)). set (x := push_address u k).
  assert (Start : here files locate relocate i c j p u q q x).
  { exists log. split; [exact Depth|].
    eapply FunctionImage.execute with (change:=Some (into i p u j q)) (h:=fun _ => false); [exact Reach|exact Line|].
    unfold step. unfold ins0 in Route. rewrite Route. unfold enter_local,x,push_address,stack. unfold stack in Low,Page.
    pose proof (get_reg_range S64 RSP u). rewrite (wrap_small S64 (get_reg S64 RSP u - 8)) by lia.
    fold A. rewrite (proj2 (Nat.ltb_lt _ _) Bound),Page. reflexivity. }
  assert (X : stack x = stack u - 8) by now apply pushed_stack.
  assert (WriteX : bytes x = write_at S64 (bytes u) (stack u-8) k).
  { unfold x,push_address. cbn [bytes set_bytes set_reg]. unfold stack in *.
    pose proof (get_reg_range S64 RSP u). now rewrite wrap_small by lia. }
  assert (Far : forall r, r < stack x \/ stack u <= r -> bytes x r = bytes u r).
  { intros r R. rewrite WriteX. apply write_bytes_outside. cbn. lia. }
  assert (SepU : separate c u) by (unfold separate; fold s; lia).
  assert (SepX : separate c x) by (unfold separate; fold s; lia).
  destruct (push_facts_by w (program A) c l K u x Ready (history_at _ _ _ _ _ _ _ _ State) Roots
    ltac:(fold s; lia) X (proj2 Range) SepU eq_refl eq_refl eq_refl eq_refl Far) as (TopX & ArgX & RootsX & PrivateX).
  pose proof (retained_change_by _ _ _ _ _ x _ _ _ Ready State eq_refl PrivateX) as StateX.
  pose proof (push_miss n g flag u x Ready Import ltac:(lia) (proj2 Range) Far Miss) as MissX.
  eapply (ColdLines.cache _ _ _ _ _ _ _ _ _ _ _ names _ d g q x Start Warm Target First Second Left Right MissX);
    [now exists before,after|].
  intros t AtT Bytes M Regs.
  assert (SP : stack t = stack x) by (apply Regs; discriminate).
  assert (GP : symbol_address (rt B) (local_cache d) = Some (address g) /\ 0 <= address g < size_modulus S64).
  { change (linked_word (rt B) (local_cache d) 0 = Some (address g)) in First.
    unfold linked_word in First. destruct (symbol_address (rt B) (local_cache d)) as [z|]; [|discriminate].
    destruct (_ && _)%bool eqn:Test; [|discriminate]. rewrite !andb_true_iff, !Z.leb_le in Test. injection First as E.
    split; [f_equal; lia|lia]. }
  assert (PageX : accessible S64 (stack x-8) x = true).
  { rewrite X. replace (stack u-8-8) with (stack u-16) by lia. apply Maps. simpl. auto. }
  replace (q+8)%nat with (q+7+1)%nat in AtT |- * by lia.
  eapply (ColdSteps.save _ _ _ _ _ _ _ _ _ _ _ names _ d _ g t AtT);
    [eapply subrows; [exact Slow|reflexivity]|fold s; lia|fold s; lia|rewrite SP; unfold accessible; now rewrite M|exact (proj1 GP)|exact Object|].
  intro Begin. set (v := begin_args g t) in Begin |- *.
  replace (q+7+1+4)%nat with (q+7+5)%nat in Begin |- * by lia.
  assert (P : stack v = stack x-8) by (change (stack (push_address t (reg64_at t RBX)) = stack x-8); rewrite pushed_stack; lia).
  assert (WriteV : bytes v = write_at S64 (bytes x) (stack x-8) (reg64_at x RBX))
    by (apply pushed_bytes; [exact Bytes|exact SP|apply Regs; discriminate|lia]).
  assert (Keep : forall r, r <> RAX -> r <> RDX -> r <> RCX -> r <> RBX -> r <> RSP -> reg64_at v r = reg64_at x r).
  { intros r R Y C B' S'. unfold v, begin_args, push_address, reg64_at. rewrite !get_set_reg_other by assumption. now apply Regs. }
  assert (Outside : forall r, r < stack v \/ stack x <= r -> bytes v r = bytes x r).
  { intros r R. rewrite WriteV. apply write_bytes_outside. cbn. lia. }
  destruct (push_facts_by w (program A) c l K x v Ready (history_at _ _ _ _ _ _ _ _ StateX) RootsX
    ltac:(fold s; lia) P ltac:(fold s; lia) SepX ltac:(apply Keep; discriminate) ltac:(apply Keep; discriminate)
    ltac:(apply Keep; discriminate) M Outside) as (Head & Arg & RootsV & Private).
  assert (Pair : begin_pair v = g).
  { unfold begin_pair, v, begin_args, reg64_at. rewrite get_set_reg_other by discriminate.
    rewrite !get_set_reg_same by reflexivity. rewrite wrap_small by exact (proj2 GP).
    rewrite wrap_small by (change (0 <= payload_base g-16 < 2^64); lia). rewrite Z.sub_add. now destruct g. }
  assert (BX : reg64_at v RBX = tls s).
  { unfold s. rewrite <- (proj1 RootsX). unfold v, begin_args, reg64_at.
    rewrite !get_set_reg_other by discriminate. rewrite get_set_reg_same by reflexivity.
    rewrite wrap_small by apply get_reg_range. apply Regs; discriminate. }
  pose proof (proj1 (proj2 (proj2 Roots))) as Frame.
  eapply (ColdInit.initialize files locate relocate V D i c j p u _ names q d _ v l K ro arrays n g flag rs Source H Comp Sites StartName EndName Table Fits Object);
    [eapply subrows; [exact Slow|reflexivity]| | |exact Begin|lia|fold s; lia| |exact BX| |exact Import|exact Cache|exact Pair| | |exact RootsV|lia|].
  - rewrite <- Nat.add_assoc. eapply subrows; [exact Slow|]. unfold batch. destruct rs; reflexivity.
  - rewrite <- (Nat.add_assoc (q+7+5)), <- (Nat.add_assoc (q+7)). eapply subrows; [exact Slow|]. unfold batch. destruct rs; reflexivity.
  - rewrite P,X. replace (stack u-8-8) with (stack u + -1*16) by lia. now rewrite Z.mod_add by lia.
  - rewrite Keep by discriminate. reflexivity.
  - exact (push_miss n g flag x v Ready Import ltac:(lia) ltac:(lia) Outside MissX).
  - eapply retained_change_by; [exact Ready|exact StateX|exact M|exact Private].
  - intros y K' ro' arr Arrive Intact Saved Release Published More After Kept Readonly.
    rewrite Head,Arg,TopX,ArgX in Saved. set (b := payload_base g).
    assert (Restores : word_at y (stack y) = reg64_at x RBX -> kept_regs x (SelectCold.answer y b) caller_saved).
    { intros Word r Safe. unfold SelectCold.answer, popped. rewrite Word. fold (stack y). rewrite (intact_sp _ _ _ _ Intact), P, Z.sub_add.
      rewrite !get_set_reg_other by (intro E; subst r; apply Safe; simpl; auto 6).
      assert (Dec : forall z : gpr, {r = z} + {r <> z}) by decide equality.
      destruct (Dec RBX) as [->|NotBX].
      - rewrite get_set_reg_same by reflexivity. apply wrap_small, get_reg_range.
      - rewrite get_set_reg_other by assumption. destruct (Dec RSP) as [->|NotSP].
        + rewrite get_set_reg_same by reflexivity. apply wrap_small, get_reg_range.
        + rewrite get_set_reg_other by assumption. rewrite (intact_regs _ _ _ _ Intact _ Safe).
          apply Keep; try assumption; intro E; subst r; apply Safe; simpl; auto 10. }
    set (z := SelectCold.answer y b) in *.
    destruct (restore_word_by w (program A) c x v y z _ Ready Intact P Head M WriteV (get_reg_range _ _ _) eq_refl eq_refl Restores
      ltac:(fold s; lia) ltac:(fold s; lia) ltac:(lia) SepX PageX) as (_ & Access & Restored).
    assert (Valid : 0 <= b < size_modulus S64) by (change (0 <= payload_base g < 2^64); lia).
    fold batch in Arrive |- *.
    eapply (ColdSteps.result files locate relocate V D i c j p u _ names q d _ y b Arrive);
      [|rewrite (intact_sp _ _ _ _ Intact); fold s; lia|exact Access|exact Object|exact Valid|].
    { replace (q+7+5+3+List.length batch+3)%nat with (q+7+(11+List.length batch))%nat by lia.
      eapply subrows; [exact Slow|]. unfold batch. destruct rs; reflexivity. }
    intros ReturnAt Ret. fold z.
    set (out := set_reg S64 RSP (stack u) z).
    assert (RegsOut : word_at z (stack z) = k -> kept_regs u out caller_saved).
    { intros _ r Safe. unfold out. assert (Dec : {r = RSP} + {r <> RSP}) by decide equality.
      destruct Dec as [->|Other].
      - rewrite get_set_reg_same by reflexivity. apply wrap_small, get_reg_range.
      - rewrite get_set_reg_other by assumption. rewrite (intact_regs _ _ _ _ Restored _ Safe).
        unfold x,push_address. now rewrite get_set_reg_other by assumption. }
    destruct (restore_word_by w (program A) c u x z out k Ready Restored X TopX eq_refl WriteX
      (address_word _ _ (addr A) _ Bound) eq_refl eq_refl RegsOut ltac:(fold s; lia) (proj2 Range) Frame SepU Page)
      as (Word & Read & Done).
    assert (Zsp : stack z = stack u-8) by now rewrite (intact_sp _ _ _ _ Restored),X.
    eapply line_path with (effect:=Basic Return); [exact Ret|reflexivity| |discriminate|].
    + intros ir access Touch. injection Touch as Address Size Rights. left. left. rewrite <- Address, <- Size, <- Rights.
      change (limit s - stack_slack <= wrap S64 (stack z + 0) /\ wrap S64 (stack z + 0) + 8 <= stack s + 8 /\
        (Syntax.Read = Write -> wrap S64 (stack z + 0) + 8 <= stack s)).
      rewrite Z.add_0_r,wrap_small by apply get_reg_range. rewrite Zsp. unfold stack_slack. lia.
    + intro h. exists (next i (S p) (Some (back j i (S p) out))),out. split.
      * unfold step. rewrite SelectReturn.pop_address by exact Read. change (caller_pc z = k) in Word.
        rewrite Word,Zsp,Z.sub_add. unfold k,A. rewrite Apart,Hit. reflexivity.
      * right. left. split; [reflexivity|]. split; [now apply ColdOrigin.intact_weaker|]. split.
        -- intros r Priv. destruct (outside_at _ _ _ _ _ _ _ _ State) as [Old _ _ _ _].
           destruct (outside_at _ _ _ _ _ _ _ _ After) as [New _ _ _ _].
           destruct (Old r Priv) as [O1 O2]. destruct (New r Priv) as [N1 N2].
           change (bytes y r = bytes u r /\ mapped y r = mapped u r). now rewrite O1,O2.
        -- split; [exact Saved|]. split; [exact Release|]. split; [exact Published|]. split.
           ++ unfold out,z,SelectCold.answer,reg64_at. rewrite !get_set_reg_other by discriminate.
              rewrite get_set_reg_same by reflexivity. now apply wrap_small.
           ++ split.
              ** unfold out,z,SelectCold.answer,reg64_at. rewrite get_set_reg_other by discriminate.
                 rewrite get_set_reg_same by reflexivity. now apply wrap_small.
              ** exists K',ro',arr. split; [exact More|]. split; [|now split].
                 eapply retained_change_by; [exact Ready|exact After|reflexivity|]. intros r _. split; reflexivity.
Qed.

(** A getter without relocations needs neither a table address nor
    permission to call the relocation helper. *)
Theorem visit_by (source : Prop) n l K ro arrays g flag receive :
  (source -> ColdOrigin.preservation_and_separation w (program A) c) ->
  request_by files locate relocate V D i c source j q n p u l K ro arrays g flag receive ->
  exists state, visits files locate relocate V D i c j p u receive state /\ state q (push_address u (address_of (addr A) (S p))).
Proof.
  intros Protect Req. eapply (visit_for source [begin_name;end_name] n l K ro arrays g flag receive Protect);
    [simpl; auto|simpl; auto|].
  unfold request_by,request_for in *. repeat (destruct Req as [? Req]; split; [assumption|]).
  destruct Req as [(lk & a & items & fs & Member & Flags & Flag & Empty) [Sites Rest]].
  split; [|split; [intros log r name v m Depth Reach Line Name Memory Site Lock _; exact (Sites log r name v m Depth Reach Line Name Memory Site Lock)|exact Rest]].
  exists lk,a,items,fs. split; [exact Member|]. split; [exact Flags|]. split; [exact Flag|].
  rewrite Empty. split; [reflexivity|]. intros Bad. now elim Bad.
Qed.
Theorem visit n l K ro arrays g flag receive :
  cold_structure files locate relocate V D i c j q n p u l K ro arrays g flag receive.
Proof.
  intro Req. eapply visit_by; [|exact Req]. intro Src. split.
  - exact (ColdOrigin.source_preservation _ _ _ Src).
  - exact (ColdOrigin.private_outside _ _ _ Src).
Qed.
End Cold.
