(** An alias [[getter]] calls the getter of its target. The call saves
    a return address and the alias pushes a word for alignment. Both
    words must survive even when the target runs the collector. *)
From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Backend Require Import Asm Layout EmitData Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64GetterLayout Amd64GetterCache Amd64GetterCold
  Amd64Checks Amd64NativeHeap Amd64File Amd64AuditDecode Amd64LoopGuard Amd64AuditTransfer
  Amd64AuditRegisters Amd64Labels Amd64AuditCompiler Amd64Compiled Located Gimso SelectTerms
  SelectRep SelectRuntime SelectRetained SelectFile SelectFragment SelectReturn SelectCall
  SelectDriver SelectStack SelectGetter SelectHelper SelectCold SelectFunctionGet SelectGetterForm
  SelectRouting SelectInv SelectWeak SelectGetterCall SelectImportSegment.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Local Ltac row k := let E := fresh in let P := match goal with P : placed_at _ _ _ |- _ => P end in
  pose proof (P k _ eq_refl) as E; rewrite ?Nat.add_succ_r, ?Nat.add_0_r in E; exact E.

Theorem alias_run_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt outputs}
    (a : addresses rt (output_lines outputs)) c ge lo (mode : routing a) rep l pc u
    w md K ro arrays n remote target dst :
  let code := output_lines outputs in let cut := cuts outputs md in let s := call_machine c in
  let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut rep c in
  force_pieces (Regs.module_code_allocated md) = Some outputs -> unique_labels code = true ->
  environment_of md rt ge -> honest w rt -> SelectRuntime.ready w md c -> returns_outside a c /\ services mode w md c ->
  label_pc code (getter_symbol (name_text n)) = Some dst -> straight md outputs dst (alias_body md target) ->
  lookup n (ge_globals ge) = lookup target (ge_globals ge) -> object_value w md ge target ->
  stays mode (ins0 "call" [get_operand remote n]) u ->
  (forall t, stays mode (ins0 "call" [get_operand (negb (alias_target_local (Abi.module_symbols md) target)) target]) t) ->
  retained_on w md c l u K ro arrays -> entry_roots w c l K u ->
  reaches mode c pc u -> nth_error code pc = Some (ins0 "call" [get_operand remote n]) ->
  (S pc < List.length code)%nat -> 32 <= stack u <= stack s -> limit s <= stack u -> stack u mod 16 = 0 ->
  (stack s+8 <= tls s \/ tls s+24 <= stack u-32) ->
  accessible S64 (stack u-8) u = true -> accessible S64 (stack u-16) u = true ->
  accessible S64 (stack u-24) u = true -> accessible S64 (stack u-32) u = true -> limit u = limit s ->
  (forall t b cap K' ro' arr, lookup n (ge_globals ge) = Some (mkPtr b cap) ->
    intact w c u t -> (word_at t (top u+8) = word_at u (top u+8) \/ word_at t (top u+8) = passed u) ->
    lock_state w (bytes t) (tls s) = released -> reg64_at t RAX = b -> reg64_at t RDX = b ->
    growth (lc_mem l) K K' ro ro' -> retained_on w md c l t K' ro' arr ->
    home_lower w K' (lc_mem l) ro' t b cap -> run (cut (S pc)) l (S pc) t) ->
  run false l pc u.
Proof.
  intros code cut s run Built Unique Env H Ready Out Label [Lines Inside] Same Obj Route Inner State Roots Reach Here Bound Range Low Align Sep M1 M2 M3 M4 Limit Next.
  set (remote' := negb (alias_target_local (Abi.module_symbols md) target)) in *.
  assert (Body : alias_body md target = [ins "push" "q" [reg "rax"]; ins0 "call" [get_operand remote' target];
    ins "pop" "q" [reg "rcx"]; ins0 "ret" []]).
  { unfold alias_body,remote'. destruct (alias_target_local _ _); reflexivity. }
  rewrite Body in Lines.
  change (forall j, (dst <= j < dst+4)%nat -> cut j = false) in Inside. fold code in Lines.
  set (v := push_address u (address_of a (S pc))). set (p := push_address v (reg64_at v RAX)).
  assert (V : stack v = stack u-8) by (apply pushed_stack; lia).
  assert (P : stack p = stack v-8) by (apply pushed_stack; lia).
  assert (Small : wrap S64 (stack v-8) = stack v-8).
  { apply wrap_small. pose proof (get_reg_range S64 RSP v). unfold stack in *. lia. }
  assert (B : bytes v = write_at S64 (bytes u) (stack u-8) (address_of a (S pc))).
  { unfold v,push_address. cbn [set_reg bytes]. rewrite wrap_small; [reflexivity|].
    pose proof (get_reg_range S64 RSP u). unfold stack in *. lia. }
  assert (D : bytes p = write_at S64 (bytes v) (stack v-8) (reg64_at v RAX)).
  { unfold p,push_address. cbn [set_reg bytes]. now rewrite Small. }
  destruct (push_facts w md c l K u v Ready (history_at _ _ _ _ _ _ _ _ State) Roots ltac:(fold s; lia) V
    (proj2 Range) ltac:(unfold separate; fold s; lia) eq_refl eq_refl eq_refl eq_refl ltac:(intros x X; rewrite B; apply write_bytes_outside; cbn; lia))
    as (Head & Arg & Enter & Private).
  pose proof (retained_change _ _ _ _ _ v _ _ _ Ready State eq_refl Private) as Kept.
  destruct (push_facts w md c l K v p Ready (history_at _ _ _ _ _ _ _ _ Kept) Enter ltac:(fold s; lia) P
    ltac:(fold s; lia) ltac:(unfold separate; fold s; lia) eq_refl eq_refl eq_refl eq_refl ltac:(intros x X; rewrite D; apply write_bytes_outside; cbn; lia))
    as (Head' & Arg' & Enter' & Private').
  assert (After : retained_on w md c l p K ro arrays) by (eapply retained_change; [exact Ready|exact Kept|reflexivity|exact Private']).
  assert (Map : accessible S64 (stack v-8) v = true).
  { replace (stack v-8) with (stack u-16) by lia. exact M2. }
  assert (Here1 : nth_error code (S dst) = Some (ins0 "call" [get_operand remote' target])) by (row 1%nat).
  assert (Here2 : nth_error code (S (S dst)) = Some (ins "pop" "q" [reg "rcx"])) by (row 2%nat).
  assert (Here3 : nth_error code (S (S (S dst))) = Some (ins0 "ret" [])) by (row 3%nat).
  assert (Size : (S (S dst) < List.length code)%nat) by (apply nth_error_Some; congruence).
  eapply (getter_call_by a c ge lo mode cut rep result l pc (getter_symbol (name_text n)) dst u _ Route
    ltac:(destruct remote; [right|left]; reflexivity) Here Label Bound Reach ltac:(fold s; lia) ltac:(fold s; unfold stack_slack; lia) M1).
  intros At _. fold v in At |- *. rewrite Inside by lia.
  eapply routed_line; [row 0%nat|apply ordinary_here; discriminate| |].
  - exists (Extra (PushReg RAX)). split; [reflexivity|]. intros x n' r Touch.
    change (Some (wrap S64 (stack v - 8),8,Write) = Some (x,n',r)) in Touch.
    rewrite Small in Touch. injection Touch as <- <- <-. left. left. fold s. unfold stack_slack. intuition lia.
  - intro h. assert (Go : file_step a h dst (ins "push" "q" [reg "rax"]) v = Some (Go (S dst),p)).
    { change (extra_step a h dst (PushReg RAX) v = Some (Go (S dst),p)). cbn [extra_step]. fold (stack v). rewrite Small,Map.
      unfold p,push_address. rewrite Small. reflexivity. }
    unfold ins in Go. rewrite Go. exists l. split; [apply rt_refl|rewrite Inside by lia].
    assert (R1 : reaches mode c (S dst) p) by (eapply reach_step; [exact At|row 0%nat|apply ordinary_here; discriminate|exact Go]).
    refine (getter_call_run_by a c ge lo mode rep l (S dst) p w md K ro arrays target remote' (Inner p)
      Built Unique Env H Ready Out (or_intror Obj) After Enter' R1 Here1 Size ltac:(fold s; lia) ltac:(fold s; lia) _ ltac:(fold s; lia) _ _ _ _ _).
    + replace (stack p) with (stack u-16) by lia. now rewrite Zminus_mod,Align.
    + replace (stack p-8) with (stack u-24) by lia. exact M3.
    + replace (stack p-16) with (stack u-32) by lia. exact M4.
    + fold s. rewrite <- Limit. unfold limit. change (read_at S64 (bytes p) (tls u) = read_at S64 (bytes u) (tls u)).
      apply read_at_agree. intros i I. change (0 <= i < 8) in I.
      assert (T : tls u = tls s) by exact (proj1 Roots). rewrite D,B. unfold write_at. rewrite !write_bytes_outside; cbn; lia.
    + intro Absent. exfalso. destruct Obj as [Data|[Fn _]].
      * destruct (checked_getter _ _ Data) as (lk & al & items & link & flags & Member & Flags & _).
        destruct (In_nth_error _ _ Member) as [i At']. destruct (getter_position _ _ _ _ _ _ _ _ _ Built Unique At' Flags) as (j & Hit & _).
        discriminate (eq_trans (eq_sym Absent) Hit).
      * destruct (function_position _ _ _ Built Unique Fn) as (j & Hit & _). discriminate (eq_trans (eq_sym Absent) Hit).
    + intros y b cap K' ro' arr Lookup Keep Origin Free X Y Grow New Root.
      fold cut. rewrite Inside by lia.
      set (z := set_reg S64 RCX (word_at y (stack y)) (set_reg S64 RSP (stack y+8) y)).
      set (t := set_reg S64 RSP (stack z+8) z).
      assert (Regs : kept_regs v z caller_saved).
      { intros r Safe. unfold z. rewrite get_set_reg_other by (intro E; subst r; apply Safe; simpl; auto).
        assert (Dec : {r = RSP} + {r <> RSP}) by decide equality. destruct Dec as [->|Other].
        - rewrite get_set_reg_same by easy. rewrite (intact_sp _ _ _ _ Keep),P,Z.sub_add. apply wrap_small,get_reg_range.
        - rewrite get_set_reg_other by assumption. rewrite (intact_regs _ _ _ _ Keep _ Safe). unfold p,push_address.
          now rewrite get_set_reg_other by assumption. }
      destruct (restore_word w md c v p y z _ Ready Keep P Head' eq_refl D (get_reg_range S64 RAX v) eq_refl eq_refl
        (fun _ => Regs) ltac:(fold s; lia) ltac:(fold s; lia) (proj1 (proj2 (proj2 Enter))) ltac:(unfold separate; fold s; lia) Map)
        as (_ & Access & Back).
      assert (Saved : kept_regs u t caller_saved).
      { intros r Safe. unfold t. assert (Dec : {r = RSP} + {r <> RSP}) by decide equality. destruct Dec as [->|Other].
        - rewrite get_set_reg_same by easy. rewrite (intact_sp _ _ _ _ Back),V,Z.sub_add. apply wrap_small,get_reg_range.
        - rewrite get_set_reg_other by assumption. rewrite (Regs _ Safe). unfold v,push_address. now rewrite get_set_reg_other by assumption. }
      pose proof (proj1 (proj2 (proj2 Roots))) as Frame.
      destruct (restore_word w md c u v z t _ Ready Back V Head eq_refl B (address_word _ _ a _ Bound) eq_refl eq_refl
        (fun _ => Saved) ltac:(fold s; lia) (proj2 Range) Frame ltac:(unfold separate; fold s; lia) M1) as (Word & Ret & Restored).
      eapply routed_line; [exact Here2|apply ordinary_here; discriminate| |].
      * exists (Extra (PopReg RCX)). split; [reflexivity|]. intros q k r Touch.
        change (Some (stack y,8,Read) = Some (q,k,r)) in Touch. injection Touch as <- <- <-.
        left. left. fold s. unfold stack_slack. rewrite (intact_sp _ _ _ _ Keep). split; [lia|]. split; [lia|discriminate].
      * intro h'. assert (Pop : file_step a h' (S (S dst)) (ins "pop" "q" [reg "rcx"]) y = Some (Amd64File.Go (S (S (S dst))),z)).
        { change (extra_step a h' (S (S dst)) (PopReg RCX) y = Some (Amd64File.Go (S (S (S dst))),z)). cbn [extra_step]. fold (stack y). now rewrite Access. }
        unfold ins in Pop. rewrite Pop. exists l. split; [apply rt_refl|rewrite Inside by lia].
        set (post := fun ret l' q => ret = Some (Resume (S pc)) /\ l' = l /\ run (cut (S pc)) l (S pc) q).
        eapply (placed_local (OutsideStep:=OutsideStep) (result:=result) mode c ge lo cut rep post (S (S (S dst))+1)%nat l
          ltac:(intros dst' l' q j _ (-> & -> & ResumeAt) Eq; change (j = S pc) in Eq; now subst j)
          [ins0 "ret" []] (S (S (S dst))) l z).
        -- intros line Seen q. destruct Seen as [<-|[]]. apply ordinary_here; discriminate.
        -- apply rt_refl.
        -- intros [|[|k]] line Eq; try discriminate. injection Eq as <-. now rewrite Nat.add_0_r.
        -- reflexivity.
        -- intros; lia.
        -- eapply return_inside with (entry:=z) (resume:=S pc) (next:=l);
             [unfold caller_pc; unfold word_at in Word; rewrite Word; exact (Amd64File.returns_to _ _ a _ _ _ Here Bound)|exact Ret|reflexivity|rewrite (intact_sp _ _ _ _ Back); fold s; unfold stack_slack; lia|apply rt_refl|].
           split; [reflexivity|]. split; [reflexivity|]. apply (Next t b cap K' ro' arr);
             [now rewrite Same|exact Restored| |exact Free| | |exact Grow| |].
           ++ rewrite Head',Head,Arg',Arg in Origin. destruct Origin as [Old|Old]; [left|now right].
              change (word_at y (top u+8) = word_at u (top u+8)). rewrite Old. apply read_at_agree.
              intros k I. change (0 <= k < 8) in I. rewrite D,B. unfold write_at.
              rewrite !write_bytes_outside; [reflexivity|right; change (stack u-8+8 <= top u+8+k); lia|right; change (stack v-8+8 <= top u+8+k); lia].
           ++ unfold t,z,reg64_at. rewrite !get_set_reg_other by discriminate. exact X.
           ++ unfold t,z,reg64_at. rewrite !get_set_reg_other by discriminate. exact Y.
           ++ eapply retained_change; [exact Ready|exact New|reflexivity|intros; split; reflexivity].
           ++ eapply home_change; [exact Root|reflexivity|auto|auto|reflexivity|intros; now split].
Qed.
