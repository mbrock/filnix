(** The adapter writes the result into the thread buffer. The thunk
    checks the size before it reads either half. A void caller skips
    both the size check and the loads. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout EmitThunk Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode
  Amd64AuditEffect Amd64AuditDecodeProof Amd64AllocatedHome Amd64StaticUsesLines Amd64File
  Located Gimso SelectRep SelectFile SelectFragment SelectMoves SelectReturn SelectCall
  SelectPanic SelectInline SelectSpanGuard SelectJump SelectPacket SelectGenericRead
  Amd64Labels Amd64LoopGuard SelectRoutes EmitObject.
From Backend Require SelectResult SelectIndirectLink.
From Backend Require Import SelectRouting SelectInv.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section Read.
Context {result : FileCall.exit_contract} {rt code} (a : addresses rt code)
  (c : function_call) (ge : genv) (lo : layout) (l : lconfig).
Let s := call_machine c.

(** The unsigned comparison accepts any count large enough for one
    word. The caller never reads the rest of a longer reply. *)
Lemma checked_size pc v out retok dst :
  Z.land (get_reg S8 RAX v) 1 = 0 -> 8 <= get_reg S64 RDX v < 2^64 -> label_pc code retok = Some dst ->
  fragment result a c ge lo
    (fun t next u => t = Some (Named retok) /\ next = l /\
      exists h g, u = set_flags g (binary_flags BCmp S64 (get_reg S64 RDX v) 8) (tested h v))
    [ins "test" "b" [imm 1;reg "al"];ins0 "jnz" [sym out];
     ins "cmp" "q" [imm 8;reg "rdx"];ins0 "jae" [sym retok]] pc l v.
Proof.
  intros Clear Size Label. apply result_test; [exact Clear|]. intro h.
  eapply branch_test with (dst:=dst) (cc:=CondAE) (effect:=binary_flags BCmp S64 (get_reg S64 RDX (tested h v)) 8);
    [exact Label| |reflexivity|reflexivity|reflexivity|].
  - exists (Basic (Ordinary (IBinary BCmp S64 (SImm 8) RDX))). split; [reflexivity|].
    intros p n r E. rewrite file_attempted_basic in E. discriminate.
  - intro g. change (get_reg S64 RDX (tested h v)) with (get_reg S64 RDX v).
    assert (Jump : condition_holds CondAE (flags (set_flags g
      (binary_flags BCmp S64 (get_reg S64 RDX v) 8) (tested h v))) = true).
    { change (negb (get_reg S64 RDX v <? 8) = true). now apply Bool.negb_true_iff,Z.ltb_ge,Size. }
    cbv zeta. rewrite Jump.
    split; [reflexivity|]. split; [reflexivity|]. now exists h,g.
Qed.

Definition finish out := [ins "xor" "l" [reg "eax"; reg "eax"]; ins0 "jmp" [sym out]].

Lemma finish_jump pc v out dst : label_pc code out = Some dst ->
  fragment result a c ge lo
    (fun t next u => t = Some (Named out) /\ next = l /\ exists h, u = cleared h v)
    (finish out) pc l v.
Proof.
  intro Label. apply success_flag. intro h. eapply jump_line; [now exists dst|apply rt_refl|].
  split; [reflexivity|]. split; [reflexivity|]. now exists h.
Qed.

Definition words (pair : bool) x low v := let u := set_reg S64 RDX x v in
  if pair then set_reg S64 RCX low u else u.

Lemma read_words pc v out dst (pair : bool) x low :
  inline_space c -> backed c v -> get_reg S64 RBX v = tls s -> label_pc code out = Some dst ->
  read_at S64 (bytes v) (tls s + offset false 0) = x ->
  read_at S64 (bytes v) (tls s + offset true 0) = low ->
  fragment result a c ge lo
    (fun t next u => t = Some (Named out) /\ next = l /\ exists h, u = cleared h (words pair x low v))
    (thunk_reg_loads (if pair then [128;384] else [128]) ["rdx";"rcx"] ++ finish out) pc l v.
Proof.
  intros Space Back Base Label Data Shadow.
  pose proof (fetch_lane a c lo l Space v v 0 false x ("d",RDX) ltac:(right; now left)
    Back Base ltac:(reflexivity) ltac:(lia) Data) as Load.
  destruct pair; eapply before_report; [exact Load| |exact Load|now apply (finish_jump _ _ _ dst)].
  eapply before_report; [|apply (finish_jump _ _ _ dst Label)].
  exact (fetch_lane a c lo l Space v (set_reg S64 RDX x v) 0 true low ("c",RCX) ltac:(right; right; now left)
    Back Base ltac:(reflexivity) ltac:(lia) Shadow).
Qed.
End Read.

Local Open Scope nat_scope.
Section Tail.
Context {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt code}
  (a : addresses rt code) (route : routing a) (c : function_call) (ge : genv)
  (lo : layout) (cut : nat -> bool) (rep : function_call -> lconfig -> nat -> machine -> Prop)
  (l : lconfig).
Let run := run_by route (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut rep c.
Let s := call_machine c.

(** The jump target follows the label at the end of the size check.
    Uniqueness rules out an earlier label with the same name. *)
Lemma checked_words pc v out retok dst (pair : bool) x low :
  let prefix := [ins "test" "b" [imm 1;reg "al"];ins0 "jnz" [sym out]] ++ rets_check 8 retok in
  let tail := thunk_reg_loads (if pair then [128%Z;384%Z] else [128%Z]) ["rdx";"rcx"] ++ finish out in
  unique_labels code = true -> placed_at code pc (prefix ++ tail) ->
  (forall j, pc <= j < pc + List.length (prefix ++ tail) -> cut j = false) ->
  inline_space c -> backed c v -> get_reg S64 RBX v = tls s -> label_pc code out = Some dst ->
  Z.land (get_reg S8 RAX v) 1 = 0%Z -> (8 <= get_reg S64 RDX v < 2^64)%Z ->
  read_at S64 (bytes v) (tls s + offset false 0)%Z = x ->
  read_at S64 (bytes v) (tls s + offset true 0)%Z = low ->
  (forall h g k, run (cut dst) l dst (cleared k (words pair x low
    (set_flags g (binary_flags BCmp S64 (get_reg S64 RDX v) 8) (tested h v))))) -> run (cut pc) l pc v.
Proof.
  intros prefix tail Unique Here Inside Space Back Base Exit Clear Size Data Shadow Done.
  destruct (placed_split _ _ _ _ Here) as [First Rest].
  assert (Label : label_pc code retok = Some (pc + List.length prefix)).
  { assert (E : exists pre, prefix = pre ++ [label retok]).
    { exists (firstn 9 prefix). reflexivity. }
    destruct E as [pre E]. rewrite E in First |- *.
    destruct (placed_split _ _ _ _ First) as [_ Last].
    destruct (placed_cons _ _ _ _ Last) as [At _].
    rewrite length_app. cbn [List.length]. rewrite Nat.add_1_r,Nat.add_succ_r. now apply local_target. }
  rewrite length_app,Nat.add_assoc in Inside.
  rewrite Inside by (change (List.length prefix) with 10; lia).
  destruct (placed_split code pc (firstn 4 prefix) (skipn 4 prefix) First) as [Check _].
  refine (placed_local route c ge lo cut rep _ _ l _ _ _ _ _
    _ (rt_refl _ _ _) Check eq_refl _ (checked_size a c ge lo l pc v out retok _ Clear Size Label)).
  - intros t q u j _ (-> & -> & h & g & ->) Eq. cbn in Eq. rewrite Label in Eq. injection Eq as <-.
    set (z := set_flags g (binary_flags BCmp S64 (get_reg S64 RDX v) 8) (tested h v)).
    change (run (cut (pc + List.length prefix)) l (pc + List.length prefix) z).
    replace (cut (pc + List.length prefix)) with (match tail with [] => cut (pc + List.length prefix) | _ => false end)
      by (destruct tail; [reflexivity|symmetry; apply Inside; cbn [List.length]; lia]).
    refine (placed_local route c ge lo cut rep _ _ l _ _ _ _ _
      _ (rt_refl _ _ _) Rest eq_refl _ (read_words a c ge lo l _ z out dst pair x low Space Back Base Exit Data Shadow)).
    + intros t q u j _ (-> & -> & k & ->) Eq. cbn in Eq. rewrite Exit in Eq. injection Eq as <-. apply Done.
    + destruct pair; intros i Member u;
        repeat (destruct Member as [<-|Member]; [apply ordinary_here; discriminate|]); contradiction.
    + intros. apply Inside. lia.
  - intros i [<-|[<-|[<-|[<-|[]]]]] u; apply ordinary_here; discriminate.
  - intros. apply Inside. cbn [prefix firstn rets_check app List.length] in *. lia.
Qed.

(** The thunk returns each half in its usual register. The caller
    will release its outgoing arguments before copying either half. *)
Theorem thunk_result pc v out retok exc dst caller d res srcs x low :
  let need := fst (Abi.generic_result (SelectResult.result_binding caller d)) in
  let lines := [ins "test" "b" [imm 1;reg "al"]] ++
    thunk_generic_return Plan.Registers (ar_channel res) need srcs out retok exc in
  Abi.adapter_return (SelectResult.result_type caller d) = Some res ->
  channel_offsets (ar_copies res) = Some srcs -> unique_labels code = true ->
  placed_at code pc lines -> (forall j, pc <= j < pc + List.length lines -> cut j = false) ->
  inline_space c -> backed c v -> get_reg S64 RBX v = tls s -> label_pc code out = Some dst ->
  Z.land (get_reg S8 RAX v) 1 = 0%Z -> SelectIndirectLink.result_space (SelectResult.result_binding caller d) v ->
  read_at S64 (bytes v) (tls s + offset false 0)%Z = x ->
  read_at S64 (bytes v) (tls s + offset true 0)%Z = low ->
  (forall t, bytes t = bytes v -> mapped t = mapped v -> get_reg S64 RBP t = get_reg S64 RBP v ->
    (forall r, In r [R13;R14;R15;RBX;R12] -> get_reg S64 r t = get_reg S64 r v) ->
    get_reg S64 RAX t = 0%Z ->
    (match d with SelectResult.Plain None => True
     | SelectResult.Plain (Some _) => get_reg S64 RDX t = wrap S64 x
     | SelectResult.Pair _ => get_reg S64 RDX t = wrap S64 x /\ get_reg S64 RCX t = wrap S64 low end) ->
    run (cut dst) l dst t) -> run (cut pc) l pc v.
Proof.
  intros need lines Res Offsets Unique Here Inside Space Back Base Exit Clear Size Data Shadow Done.
  unfold lines,need,SelectResult.result_type,SelectResult.result_binding,destination_type,destination_result in *.
  destruct d as [[n|]|n].
  - destruct (temp_is_w caller n); injection Res as <-; injection Offsets as <-;
      refine (checked_words pc v out retok dst false x low Unique Here Inside Space Back Base Exit Clear Size Data Shadow _);
      intros h g k; apply Done; try reflexivity; try solve [intros r [<-|[<-|[<-|[<-|[<-|[]]]]]]; reflexivity];
      unfold cleared,words; rewrite get_reg_set_flags,get_set_reg_other,get_set_reg_same by easy; reflexivity.
  - injection Res as <-. injection Offsets as <-.
    assert (Run : fragment result a c ge lo
      (fun t next u => t = Some (Named out) /\ next = l /\ exists h k, u = cleared k (tested h v))
      ([ins "test" "b" [imm 1;reg "al"];ins0 "jnz" [sym out]] ++ finish out) pc l v).
    { apply result_test; [exact Clear|]. intro h. apply success_flag. intro k.
      eapply jump_line; [now exists dst|apply rt_refl|]. split; [reflexivity|]. split; [reflexivity|now exists h,k]. }
    rewrite Inside by (cbn; lia).
    refine (placed_local route c ge lo cut rep _ _ l _ _ _ _ _
      _ (rt_refl _ _ _) Here eq_refl _ Run).
    + intros t q u j _ (-> & -> & h & k & ->) Eq. cbn in Eq. rewrite Exit in Eq. injection Eq as <-.
      apply Done; try reflexivity; try exact I; intros r [<-|[<-|[<-|[<-|[<-|[]]]]]]; reflexivity.
    + intros i [<-|[<-|[<-|[<-|[]]]]] u; apply ordinary_here; discriminate.
    + intros. apply Inside. lia.
  - injection Res as <-. injection Offsets as <-.
    refine (checked_words pc v out retok dst true x low Unique Here Inside Space Back Base Exit Clear Size Data Shadow _).
    intros h g k. apply Done; try reflexivity; try solve [intros r [<-|[<-|[<-|[<-|[<-|[]]]]]]; reflexivity].
    unfold cleared,words. split; rewrite get_reg_set_flags; repeat rewrite get_set_reg_other by discriminate;
      now rewrite get_set_reg_same by easy.
Qed.
End Tail.
