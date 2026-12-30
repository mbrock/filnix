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
From Backend Require SelectFunctionGet SelectGenericSend SelectTrace SelectRuntime SelectVariadicSave SelectSpanGuard.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
(** A short call skips every instruction between the size comparison
    and the error label. Even a function with many stack arguments
    needs space only for the saved registers and the reporter's call.
    A generic-only adapter saves three registers instead of one. *)
Lemma early_stop {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) c ge lo hs l u pc name need ws res
    (only : bool) (after : function_call -> lconfig -> nat -> machine -> Prop) :
  let s := call_machine c in let code := output_lines os in let cut := cuts os md in
  let saved := if only then 24 else 8 in
  let body := if only then tl (tl (tl (variadic_adapter name (name ++ ".body")%string need ws res)))
              else tl (tl (generic_entry name need ws res)) in
  force_pieces (module_code_allocated md) = Some os -> unique_labels code = true ->
  SelectRuntime.ready w md c -> backed c u -> saved + 8 <= stack u <= stack s -> limit s - stack_slack <= stack u - (saved + 8) ->
  placed_at code pc body -> (forall j, (pc <= j < pc + List.length body)%nat -> cut j = false) ->
  0 <= need < 2147483648 -> get_reg S64 RDX u < need -> lfinal ge lo l (Semantics.Trap ArgumentSize) ->
  segment FileCall.owned result a hs ge lo cut after c (cut pc) l pc u.
Proof.
  intros s code cut saved body Built Unique Ready Back Range Floor Body Inside Small Few Short.
  set (fail := (name ++ ".short")%string).
  set (head := if only then SelectVariadicSave.check fail need else start fail need).
  assert (Split : exists mid, body = (head ++ mid) ++ short_args fail need).
  { unfold body,head,variadic_adapter,generic_entry. cbn zeta. destruct (typed_locations _ _) as [[ls ns] nx].
    destruct only; rewrite !app_assoc; cbn [tl app SelectVariadicSave.check SelectVariadicSave.saves start];
      unfold fail; repeat rewrite app_comm_cons; eexists; reflexivity. }
  destruct Split as [mid Split]. set (lines := head ++ mid) in *.
  rewrite Split in Body,Inside. set (resume := (pc + List.length lines)%nat). set (dst := S resume).
  destruct (placed_split _ _ _ _ Body) as [Prefix Report]. fold resume in Report.
  destruct (placed_cons _ _ _ _ Report) as [Mark Reporter].
  pose proof (local_target _ _ _ Unique Mark) as Fail. fold dst in Fail,Reporter.
  rewrite length_app in Inside. cbn [short_args List.length] in Inside.
  rewrite Inside by lia.
  set (post := fun jump next v => jump = Some (Named fail) /\ next = l /\ stack v = stack u-saved).
  assert (Run : fragment result a c ge lo post lines pc l u).
  { unfold lines,head,post,saved in *. destruct only.
    { unfold SelectVariadicSave.check. rewrite <- app_assoc.
      eapply SelectSpanGuard.prefix_trace; [eapply SelectVariadicSave.save; [fold s; lia|fold s; lia|]|].
      - intros. apply (SelectTrace.stack_word _ _ _ _ _ Ready Back); fold s; lia.
      - intros x ([SP _] & _ & Count). eapply compare_size; [exact Small|exact Fail|].
        intro h. cbn zeta. rewrite Count,(proj2 (Z.ltb_lt _ _) Few). now repeat split. }
    eapply size_test; [exact Small|fold s; lia|fold s; lia| |exact Fail|].
    - apply (SelectTrace.stack_word _ _ _ _ _ Ready Back); fold s; lia.
    - intro h. rewrite (proj2 (Z.ltb_lt _ _) Few). split; [reflexivity|]. split; [reflexivity|].
      change (wrap S64 (wrap S64 (stack u - 8)) = stack u - 8). rewrite wrap_wrap.
      apply wrap_small. pose proof (get_reg_range S64 RSP u). unfold stack in *. lia. }
  replace false with (match lines with [] => cut pc | _ => false end) by (now destruct only).
  refine (placed_continuation FileCall.owned result a hs c ge lo cut after post resume l _ lines pc l u
    (rt_refl _ _ _) Prefix eq_refl ltac:(unfold resume; intros; apply Inside; lia) Run).
  intros jump next v j _ (-> & -> & SP) To. change (label_pc code fail = Some j) in To. rewrite Fail in To. injection To as <-.
  rewrite Inside by (unfold dst,resume; lia).
  refine (placed_segment FileCall.owned result a hs c ge lo cut after (fun _ _ _ => False) _ l _
    (tl (short_args fail need)) dst l v (rt_refl _ _ _) Reporter eq_refl _ _).
  - intros until j. contradiction.
  - intros j J. apply Inside. unfold dst,resume in J. cbn [short_args tl List.length] in J. lia.
  - assert (0 <= saved) by (unfold saved; destruct only; lia).
    apply report_short; [exact Small|fold s; lia|fold s; lia|now apply (runtime_external md _ _ Built)|exact Short].
Qed.


Theorem route {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) c ge lo hs l u pc f args xs R n base tag entry target
    need ws res (after : function_call -> lconfig -> nat -> machine -> Prop) :
  let s := call_machine c in let ps := fn_params f in let code := output_lines os in
  let name := (".L" ++ name_text n ++ "..generic")%string in let impl := impl_symbol tag (name_text n) in
  let pop := stack_bytes (SelectHomes.stack_words f) in
  let lines := prologue name need ws pop in let resume := (pc + List.length lines)%nat in
  let tail := epilogue name res pop in let cut := cuts os md in
  force_pieces (module_code_allocated md) = Some os -> unique_labels code = true ->
  SelectRuntime.ready w md c -> SelectRuntime.honest w rt -> SelectRuntime.function_lower w n = Some base ->
  SelectRuntime.fast_object w n = Some (tag,entry) -> SelectFunctionGet.function_ok md n = true ->
  find_direct n md = Some (Semantics.Defined f) -> Abi.public_object f = Some (FastAndGeneric tag need ws res) ->
  R 0 CNone -> Forall (fun p => In (fst p) [W;L;P;Double]) ps -> In (fn_ret f) [RVoid;RClass W;RClass L;RClass P;RClass Double] ->
  (List.length args <= 32)%nat ->
  (((List.length args < List.length ps)%nat /\ 8 * Z.of_nat (List.length ps) < 2147483648) \/
    ((List.length ps <= 32)%nat /\ 0 <= pop /\ pop + 16 <= stack u /\ limit s - stack_slack <= stack u - pop - 16)) ->
  inline_space c -> backed c u -> SelectGenericSend.packet_at c R u 0 args xs ->
  tls u = tls s -> get_reg S64 RDX u = 8 * Z.of_nat (List.length args) -> get_reg S64 RSI u = base ->
  16 <= stack u <= stack s -> limit s - stack_slack <= stack u - 16 ->
  label_pc code name = Some pc -> label_pc code impl = Some target -> cut target = true ->
  accessible S64 base u = true -> line_at a (read_at S64 (bytes u) base) = Some target ->
  ((List.length args < List.length ps)%nat -> lfinal ge lo l (Semantics.Trap ArgumentSize)) ->
  (forall h ys zs t, (List.length ps <= List.length args)%nat -> variadic_func f = false ->
    Abi.adapter_return (fn_ret f) = Some res -> ar_return res = Plan.Registers ->
    convert ps args xs = Some ys -> List.length ys = List.length ps -> SelectGenericRead.receipt R ps ys zs t ->
    SelectGenericRead.installed (ready_bank c u need h) t pop -> line_at a (address_of a resume) = Some resume -> placed_at code resume tail ->
    (forall j, (resume <= j < resume + List.length tail)%nat -> cut j = false) ->
    exists next, lreachable ge lo l next /\ after c next target
      (push_address t (address_of a resume))) ->
  segment FileCall.owned result a hs ge lo cut after c (cut pc) l pc u.
Proof.
  intros s ps code name impl pop lines resume tail cut Built Unique Ready Honest Pin Row Ok Find Object Zero Types Result
    Len Fit Space Back Packet TLS Size Base Range Floor Label Target Cut Map Addr Short Next.
  destruct (position _ _ _ _ _ _ _ _ Built Unique Ok Find Object) as (_ & index & At & Body & Inside).
  fold name code in At. rewrite Label in At. injection At as <-.
  destruct (Nat.lt_ge_cases (List.length args) (List.length ps)) as [Few|Enough].
  { assert (Need : need = 8 * Z.of_nat (List.length ps)).
    { unfold Abi.public_object in Object. cbn zeta in Object. destruct (Abi.adapter_return _); [|discriminate].
      destruct (variadic_func f); [discriminate|]. destruct (Abi.signature _ _) as [sg|]; [|discriminate].
      destruct (Z.eqb sg Abi.never_signature); [discriminate|].
      injection Object as _ <- _ _. now rewrite Zlength_correct,length_map. }
    refine (early_stop w md os a c ge lo hs l u pc name need ws res false after Built Unique Ready Back Range Floor Body Inside _
      ltac:(lia) (Short Few)).
    destruct Fit as [[_ Small]|[Width _]]; lia. }
  destruct Fit as [[Few _]|(_ & Pos & Room & Safe)]; [lia|].
  destruct (split_entry name _ _ _ _ _ Object Result) as (Fixed & Need & Words & Return & Reg & Split).
  fold name code cut in Body,Inside. rewrite Split in Body,Inside. fold pop lines tail in Body,Inside.
  set (fail := (name ++ ".short")%string) in *. set (dst := S (resume + List.length tail)) in *.
  destruct (placed_split _ _ _ _ Body) as [Prefix Both]. fold resume in Both.
  destruct (placed_split _ _ _ _ Both) as [Exit Report]. destruct (placed_cons _ _ _ _ Report) as [Mark Reporter].
  pose proof (local_target _ _ _ Unique Mark) as Fail. fold dst in Fail,Reporter.
  assert (Bound : (resume < List.length code)%nat).
  { assert (H : (resume + List.length tail < List.length code)%nat) by (apply nth_error_Some; congruence). lia. }
  rewrite !length_app in Inside. cbn [short_args List.length] in Inside.
  assert (Open : cut pc = false) by (apply Inside; lia). rewrite Open.
  set (post := fun jump next v => jump = Some (Named impl) /\ after c next target v).
    refine (placed_segment FileCall.owned result a hs c ge lo cut after post resume l _ lines pc l u
      (rt_refl _ _ _) Prefix eq_refl ltac:(unfold resume; intros; apply Inside; lia) _).
    + intros jump next v j _ [-> End] To. change (label_pc code impl = Some j) in To.
      rewrite Target in To. injection To as <-. now split.
    + subst need ws. refine (invoke w md a c ge lo l u pc name dst f args xs R n base tag entry target post
        Ready Honest Pin Row Zero Types (conj Enough Len) Pos Space Back Packet TLS Size Base (conj Room (proj2 Range)) Safe Fail
        Target Map Addr Bound _).
      intros h ys zs t Conv Given Fetch Fits.
      assert (Lookup : line_at a (address_of a resume) = Some resume).
      { apply (placed_return a pc lines Prefix Bound). unfold lines,prologue. rewrite !app_assoc. do 3 eexists. reflexivity. }
      destruct (Next h ys zs t Enough Fixed Return Reg Conv Given Fetch Fits Lookup Exit
        ltac:(unfold resume; intros; apply Inside; lia)) as (next & Reach & End).
      exists next. split; [exact Reach|now split].
Qed.
