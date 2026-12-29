(** A caller can pass too few arguments through a function pointer.
    We locate the instruction that reports the error and the call
    that runs the function when the caller supplies enough arguments. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs EmitObject Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Amd64Labels Amd64LoopGuard
  Amd64StaticUsesLines Amd64AuditCompiler Amd64Compiled Located Gimso SelectRep SelectFile SelectDriver
  SelectFragment SelectPacket SelectFastCall SelectGenericWords SelectGenericEntry SelectGenericLines
  SelectGenericPosition SelectGenericShort SelectGenericInvoke SelectRoutes SelectExternal.
From Backend Require SelectFunctionGet SelectGenericSend SelectTrace SelectRuntime.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma arity ps : (List.length ps <= List.length (Abi.fast_params ps))%nat.
Proof.
  unfold Abi.fast_params. induction ps as [|[k n] ps IH]; [reflexivity|]. destruct k; cbn; lia.
Qed.

Theorem route {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) c ge lo hs l u pc f args xs R n base tag entry target
    need ws res (after : function_call -> lconfig -> nat -> machine -> Prop) :
  let s := call_machine c in let ps := fn_params f in let code := output_lines os in
  let name := (".L" ++ name_text n ++ "..generic")%string in let impl := impl_symbol tag (name_text n) in
  let lines := prologue name need ws in let resume := (pc + List.length lines)%nat in
  let tail := epilogue name res in let cut := cuts os md in
  force_pieces (module_code_allocated md) = Some os -> unique_labels code = true ->
  SelectRuntime.ready w md c -> SelectRuntime.honest w rt -> SelectRuntime.function_lower w n = Some base ->
  SelectRuntime.fast_object w n = Some (tag,entry) -> SelectFunctionGet.function_ok md n = true ->
  find_direct n md = Some (Semantics.Defined f) -> Abi.public_object f = Some (FastAndGeneric tag need ws res) ->
  R 0 CNone -> Forall (fun p => In (fst p) [W;L;P]) ps -> In (fn_ret f) [RVoid;RClass W;RClass L;RClass P] ->
  (List.length args <= 32)%nat -> (List.length (Abi.fast_params ps) <= List.length bank)%nat ->
  inline_space c -> backed c u -> SelectGenericSend.packet_at c R u 0 args xs ->
  tls u = tls s -> get_reg S64 RDX u = 8 * Z.of_nat (List.length args) -> get_reg S64 RSI u = base ->
  16 <= stack u <= stack s -> limit s - stack_slack <= stack u - 16 ->
  label_pc code name = Some pc -> label_pc code impl = Some target -> cut target = true ->
  accessible S64 base u = true -> line_at a (read_at S64 (bytes u) base) = Some target ->
  ((List.length args < List.length ps)%nat -> lfinal ge lo l (Semantics.Trap ArgumentSize)) ->
  (forall h ys zs, (List.length ps <= List.length args)%nat -> variadic_func f = false ->
    Abi.adapter_return (fn_ret f) = Some res -> ar_return res = Plan.Registers ->
    convert ps args xs = Some ys -> delivered R ps ys zs -> Forall2 (fetch s u) (params 0 ps) zs ->
    (List.length zs <= List.length bank)%nat -> (resume < List.length code)%nat -> placed_at code resume tail ->
    (forall j, (resume <= j < resume + List.length tail)%nat -> cut j = false) ->
    exists next, lreachable ge lo l next /\ after c next target
      (push_address (place bank zs (ready_bank c u need h)) (address_of a resume))) ->
  segment FileCall.owned (FileCall.result (SelectRuntime.function_lower w)) a hs ge lo cut after c (cut pc) l pc u.
Proof.
  intros s ps code name impl lines resume tail cut Built Unique Ready Honest Pin Row Ok Find Object Zero Types Result
    Len Fit Space Back Packet TLS Size Base Range Floor Label Target Cut Map Addr Short Next.
  destruct (position _ _ _ _ _ _ _ _ Built Unique Ok Find Object) as (index & At & Body & Inside).
  fold name code in At. rewrite Label in At. injection At as <-.
  destruct (split_entry name _ _ _ _ _ Object Types Fit Result) as (Fixed & Need & Words & Width & Return & Reg & Split).
  fold name code cut in Body,Inside. rewrite Split in Body,Inside. fold lines tail in Body,Inside.
  set (fail := (name ++ ".short")%string) in *. set (dst := S (resume + List.length tail)) in *.
  destruct (placed_split _ _ _ _ Body) as [Prefix Both]. fold resume in Both.
  destruct (placed_split _ _ _ _ Both) as [Exit Report]. destruct (placed_cons _ _ _ _ Report) as [Mark Reporter].
  pose proof (local_target _ _ _ Unique Mark) as Fail. fold dst in Fail,Reporter.
  assert (Bound : (resume < List.length code)%nat).
  { assert (H : (resume + List.length tail < List.length code)%nat) by (apply nth_error_Some; congruence). lia. }
  rewrite !length_app in Inside. cbn [short_args List.length] in Inside.
  assert (Open : cut pc = false) by (apply Inside; lia). rewrite Open.
  set (result := FileCall.result (SelectRuntime.function_lower w)).
  destruct (Nat.lt_ge_cases (List.length args) (List.length ps)) as [Few|Enough].
  - pose proof (arity ps) as Count. change (List.length (Abi.fast_params ps) <= 4)%nat in Fit. fold ps in Need.
    assert (Small : 0 <= need <= 256) by lia.
    set (post := fun jump next v => jump = Some (Named fail) /\ next = l /\ stack v = stack u-8).
    assert (Run : fragment result a c ge lo post lines pc l u).
    { unfold lines,prologue. eapply size_test; [exact Small|fold s; lia|fold s; lia| |exact Fail|].
      - apply (SelectTrace.stack_word _ _ _ _ _ Ready Back); fold s; lia.
      - intro h. rewrite (proj2 (Z.ltb_lt (get_reg S64 RDX u) need) ltac:(lia)). split; [reflexivity|]. split; [reflexivity|].
        change (wrap S64 (wrap S64 (stack u - 8)) = stack u - 8). rewrite wrap_wrap.
        apply wrap_small. pose proof (get_reg_range S64 RSP u). unfold stack in *. lia. }
    refine (placed_continuation FileCall.owned result a hs c ge lo cut after post resume l _ lines pc l u
      (rt_refl _ _ _) Prefix eq_refl ltac:(unfold resume; intros; apply Inside; lia) Run).
    intros jump next v j _ (-> & -> & SP) To. change (label_pc code fail = Some j) in To. rewrite Fail in To. injection To as <-.
    rewrite Inside by (unfold dst,resume; lia).
    refine (placed_segment FileCall.owned result a hs c ge lo cut after (fun _ _ _ => False) _ l _
      (tl (short_args fail need)) dst l v (rt_refl _ _ _) Reporter eq_refl _ _).
    + intros until j. contradiction.
    + intros j J. apply Inside. unfold dst,resume in J. cbn [short_args tl List.length] in J. lia.
    + apply report_short; [exact Small|fold s; lia|fold s; lia|now apply (runtime_external md _ _ Built)|exact (Short Few)].
  - set (post := fun jump next v => jump = Some (Named impl) /\ after c next target v).
    refine (placed_segment FileCall.owned result a hs c ge lo cut after post resume l _ lines pc l u
      (rt_refl _ _ _) Prefix eq_refl ltac:(unfold resume; intros; apply Inside; lia) _).
    + intros jump next v j _ [-> End] To. change (label_pc code impl = Some j) in To.
      rewrite Target in To. injection To as <-. now split.
    + subst need ws. refine (invoke w md a c ge lo l u pc name dst f args xs R n base tag entry target post
        Ready Honest Pin Row Zero Types (conj Enough Len) Width Space Back Packet TLS Size Base Range Floor Fail
        Target Map Addr Bound _).
      intros h ys zs Conv Given Fetch Fits. destruct (Next h ys zs Enough Fixed Return Reg Conv Given Fetch Fits Bound Exit
        ltac:(unfold resume; intros; apply Inside; lia)) as (next & Reach & End).
      exists next. split; [exact Reach|now split].
Qed.
