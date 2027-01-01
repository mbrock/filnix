(** A generic adapter can turn three integer arguments into three
    pointers. The caller reserves no stack slots, but the callee must
    load two words before it can start its private prologue. *)
From Stdlib Require Import List Bool String ZArith Relations Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Emit Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64Labels
  Amd64AuditInterface Amd64AuditCompiler Amd64AuditDecode Amd64Survives Amd64Compiled Amd64File Located Gimso
  SelectRep SelectFile SelectLayout SelectFragment SelectMoves SelectDriver SelectInv SelectWindows
  Amd64StaticUsesLines SelectHomes SelectRouting SelectFamilies.
From Backend Require BufferEntry SelectBridge SelectRun.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Section Packet.
Context (os:list (list (list line))) (md:Syntax.module) (c:function_call).
Variable state : lconfig -> nat -> machine -> Prop.
Definition bridge l pc u := exists i f pl rc,
  let x := Item i f pl rc Entry in let y := Item i f pl rc PrivateEntry in
  let v := set_reg S64 RSI (read_at S64 (bytes u) (stack u+8)) u in
  let t := if 1 <? stack_words f then set_reg S64 RAX (read_at S64 (bytes u) (stack u+16)) v else v in
  site os md x l pc /\ lc_callers l <> [] /\ variadic_func f = false /\
  has_private_entry (entry_plan f pl) = true /\ 0 < stack_words f /\
  Forall (fun p => In (fst p) [W;L;P;Double]) (fn_params f) /\
  (forall d, d = 8 \/ (d = 16 /\ 1 < stack_words f) ->
    (limit (call_machine c) - stack_slack <= stack u+d /\ stack u+d+8 <= stack (call_machine c)) /\
    accessible S64 (stack u+d) u = true) /\
  site os md y l (start os y) /\ state l (start os y) t.
Definition post (enabled:Prop) (ordinary:function_call -> lconfig -> nat -> machine -> Prop) d l pc u :=
  ordinary d l pc u \/ enabled /\ d = c /\ bridge l pc u.
Context {rt} (a:addresses rt (output_lines os)) (ge:genv) (mode:routing a) (E:OpenIR.effect)
  (result:FileCall.exit_contract).
Let run := run_by mode (OutsideStep:=E) BufferEntry.owned result ge (layout_of md) (cuts os md).
Lemma lift enabled ordinary l p u : run ordinary c false l p u -> run (post enabled ordinary) c false l p u.
Proof. eapply settle_by. intros last j v _ H. exists last. split; [apply rt_refl|now left]. Qed.
Lemma one inv l pc u d r name :
  (d = 8 /\ r = RSI /\ name = "rsi") \/ (d = 16 /\ r = RAX /\ name = "rax") ->
  (limit (call_machine c) - stack_slack <= stack u+d /\ stack u+d+8 <= stack (call_machine c)) /\
    accessible S64 (stack u+d) u = true ->
  nth_error (output_lines os) pc = Some (ins "mov" "q" [mem d "rsp";reg name]) ->
  cuts os md (S pc) = false ->
  run inv c false l (S pc) (set_reg S64 r (read_at S64 (bytes u) (stack u+d)) u) -> run inv c false l pc u.
Proof.
  intros Case [Bounds Map] At Quiet Next.
  destruct (SelectBridge.load a c (layout_of md) l u d r name Case Bounds Map) as (op & suf & args & Line & _ & Step).
  injection Line as <- <- <-. eapply routed_line; [exact At|apply ordinary_here; discriminate| |].
  - exists (Basic (Ordinary (ILoad S64 (mkAddress RSP d) r))). split.
    + destruct Case as [(-> & -> & ->)|(-> & -> & ->)]; reflexivity.
    + intros p n need Touch. rewrite file_attempted_basic in Touch. injection Touch as <- <- <-. left.
      unfold effective_address. cbn [address_base address_displacement]. rewrite wrap_small.
      * apply BufferEntry.body_read; apply Bounds.
      * pose proof (get_reg_range S64 RSP u). pose proof (get_reg_range S64 RSP (call_machine c)).
        unfold stack in *. destruct Case as [[-> _]|[-> _]]; lia.
  - intro h. rewrite Step,Quiet. exists l. split; [apply rt_refl|exact Next].
Qed.
Hypothesis Built : force_pieces (module_code_allocated md) = Some os.
Lemma execute (inv:function_call -> lconfig -> nat -> machine -> Prop) l pc u :
  bridge l pc u ->
  (forall x j v, site os md x l j -> (pc < j)%nat -> state l j v -> inv c l j v) ->
  run inv c false l pc u.
Proof.
  intros (i & f & pl & rc & (X & _ & List & Match) & _ & Fixed & Private & Positive & Params & Slots & Y & State) Done.
  set (x := Item i f pl rc Entry) in *. set (y := Item i f pl rc PrivateEntry) in *.
  destruct (lf_at (lc_frame l)) as [|name [pred|]|]; try contradiction. destruct Match as [-> _].
  destruct (item_facts _ _ X) as (_ & _ & Lower & _). cbn [x fn lowered] in Lower.
  pose proof (SelectBridge.shim_lines _ _ _ rc Fixed Lower Private Positive Params) as Lines.
  assert (Code : emitted x = shim f pl rc) by (cbn [x emitted action fn lowered context]; now rewrite Private).
  assert (Next : (start os x + List.length (shim f pl rc))%nat = start os y).
  { cbn [x y start index fn lowered context action]. rewrite !length_app. lia. }
  assert (Here : placed_at (output_lines os) (start os x) (shim f pl rc)).
  { cbn [x index fn lowered context] in List. destruct List as [tail File]. unfold head in File.
    change (allocated_head f pl rc) with
      (symbol_lines (entry_plan f pl) (rc_cx rc) ++ shim f pl rc ++ rentry_lines rc (entry_plan f pl)) in File.
    rewrite File, <- !app_assoc,app_assoc. apply placed_in_piece. }
  assert (No : resumes os md x = []) by (unfold resumes; rewrite Code,Lines; destruct (1 <? stack_words f); reflexivity).
  pose proof (straight md os Built x _ X Code No) as Quiet.
  rewrite Next in Quiet. rewrite Lines in Here,Next.
  pose proof (cut_member os md y _ (proj1 Y) (or_introl eq_refl)) as End.
  pose proof (Here O _ eq_refl) as First. rewrite Nat.add_0_r in First.
  eapply one with (d:=8) (r:=RSI) (name:="rsi"); [left;auto|apply Slots;auto|exact First| |].
  { apply Quiet. destruct (1 <? stack_words f); cbn [app List.length] in Next; lia. }
  destruct (1 <? stack_words f) eqn:More; cbn [List.length app] in Next.
  - pose proof (Here 1%nat _ eq_refl) as Second. rewrite Nat.add_1_r in Second.
    eapply one with (d:=16) (r:=RAX) (name:="rax"); [right;auto| |exact Second|apply Quiet;lia|].
    { unfold stack. rewrite get_set_reg_other by discriminate. apply Slots. right. split; [reflexivity|now apply Z.ltb_lt]. }
    pose proof (Here 2%nat _ eq_refl) as Label. replace (start os x+2)%nat with (S (S (start os x))) in Label by lia.
    eapply routed_skip; [exact Label|]. replace (S (S (S (start os x)))) with (start os y) by lia.
    rewrite End. apply as_tree. apply SelectRun.leaf. unfold stack. rewrite get_set_reg_other by discriminate.
    exact (Done y _ _ Y ltac:(lia) State).
  - pose proof (Here 1%nat _ eq_refl) as Label. rewrite Nat.add_1_r in Label.
    eapply routed_skip; [exact Label|]. replace (S (S (start os x))) with (start os y) by lia.
    rewrite End. apply as_tree. apply SelectRun.leaf. exact (Done y _ _ Y ltac:(lia) State).
Qed.
Lemma again enabled ordinary settled
  (Settle : forall l p u, cuts os md p = true -> ordinary c l p u ->
    exists next, lreachable ge (layout_of md) l next /\ settled c next p u)
  (Include : forall x l p u, site os md x l p -> state l p u -> ordinary c l p u)
  (Normal : forall l p u, reaches mode c p u -> settled c l p u ->
    run (post enabled ordinary) c false l p u) l p u :
  reaches mode c p u -> post enabled settled c l p u -> run (post enabled settled) c false l p u.
Proof.
  intros Reach [Ready|[_ [_ Shim]]].
  - eapply settle_by; [|exact (Normal l p u Reach Ready)].
    intros last j v Cut [End|Wait].
    + destruct (Settle _ _ _ Cut End) as (next & Steps & At). exists next. split; [exact Steps|now left].
    + exists last. split; [apply rt_refl|now right].
  - apply lift. eapply settle_by; [exact Settle|].
    eapply execute; [exact Shim|]. intros x j v Site _ At. exact (Include x _ _ _ Site At).
Qed.
End Packet.
