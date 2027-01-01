(** A fixed function checks the packet size before it reads any arguments.
    If the packet is large enough, the adapter loads the arguments and
    calls the fast entry in the same file. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Asm Amd64Flow SelectTerms Plan Layout Regs EmitObject Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64ProcedureLoop Amd64File Amd64Labels Amd64LoopGuard Amd64AuditCompiler Amd64Compiled Located
  SelectRep SelectDriver SelectFragment SelectFastCall SelectGenericWords SelectGenericEntry
  SelectGenericLines SelectGenericPosition SelectRoutes SelectRouting SelectInv LocalPrologue.
From Backend Require SelectFunctionGet SelectGenericSend SelectRuntime ImageLibraryLines.
From Backend Require BufferedBase BufferedBuffer BufferedSegment RootSegment BufferEntry.
From Backend Require SelectReturn.
From Backend Require PacketLocalShort PacketLocalPrologue.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Theorem route {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} public w md os {rt} (a : addresses rt (output_lines os)) c ge lo (mode:routing a) l u pc f args xs R n base tag entry target
    need ws res (after : function_call -> lconfig -> nat -> machine -> Prop) :
  let s := call_machine c in let ps := fn_params f in let code := output_lines os in
  let name := (".L" ++ name_text n ++ "..generic")%string in let impl := impl_symbol tag (name_text n) in
  let pop := stack_bytes (SelectHomes.stack_words f) in
  let lines := prologue name need ws pop in let resume := (pc + List.length lines)%nat in
  let tail := epilogue name res pop in let cut := cuts os md in
  force_pieces (module_code_allocated md) = Some os -> unique_labels code = true ->
  SelectCall.local_exit result -> (exists apc, line_at a (SelectReturn.caller_pc s) = Some apc) -> BufferedBase.setup w md public c -> SelectRuntime.honest w rt -> SelectRuntime.function_lower w n = Some base ->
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
  (forall t, line_at a (SelectRuntime.word_at t (get_reg S64 RSI t)) = Some target -> stays mode indirect_line t) ->
  ((List.length args < List.length ps)%nat -> lfinal ge lo l (Semantics.Trap ArgumentSize)) ->
  (forall h ys zs t, (List.length ps <= List.length args)%nat -> variadic_func f = false ->
    Abi.adapter_return (fn_ret f) = Some res -> ar_return res = Plan.Registers ->
    convert ps args xs = Some ys -> List.length ys = List.length ps -> SelectGenericRead.receipt R ps ys zs t ->
    SelectGenericRead.installed (ready_bank c u need h) t pop -> line_at a (address_of a resume) = Some resume -> placed_at code resume tail ->
    (forall j, (resume <= j < resume + List.length tail)%nat -> cut j = false) ->
    exists next, lreachable ge lo l next /\ after public next target
      (push_address t (address_of a resume))) ->
  run_by mode BufferEntry.owned result ge lo cut after public (cut pc) l pc u.
Proof.
  intros s ps code name impl pop lines resume tail cut Built Unique Exit [apc PC] Ready Honest Pin Row Ok Find Object Zero Types Result
    Len Fit Space Back Packet TLS Size Base Range Floor Label Target Cut Map Addr Stay Short Next.
  destruct (position _ _ _ _ _ _ _ _ Built Unique Ok Find Object) as (_ & index & At & Body & Inside).
  fold name code in At. rewrite Label in At. injection At as <-.
  destruct (Nat.lt_ge_cases (List.length args) (List.length ps)) as [Few|Enough].
  { assert (Need : need = 8 * Z.of_nat (List.length ps)).
    { unfold Abi.public_object in Object. cbn zeta in Object. destruct (Abi.adapter_return _); [|discriminate].
      destruct (variadic_func f); [discriminate|]. destruct (Abi.signature _ _) as [sg|]; [|discriminate].
      destruct (Z.eqb sg Abi.never_signature); [discriminate|].
      injection Object as _ <- _ _. now rewrite Zlength_correct,length_map. }
    refine (PacketLocalShort.early_stop public w md os a c ge lo mode l u pc name need ws res false after Built Unique Exit (ex_intro _ apc PC) Ready Back Range Floor Body Inside _
      ltac:(lia) (Short Few)).
    destruct Fit as [[_ Small]|[Width _]]; lia. }
  destruct Fit as [[Few _]|(_ & Pos & Room & Safe)]; [lia|].
  destruct (split_entry name _ _ _ _ _ Object Result) as (Fixed & Need & Words & Return & Reg & Split).
  fold name code cut in Body,Inside. rewrite Split in Body,Inside. fold pop lines tail in Body,Inside.
  set (fail := (name ++ ".short")%string) in *. set (dst := S (resume + List.length tail)) in *.
  destruct (placed_split _ _ _ _ Body) as [Prefix Both]. fold resume in Both.
  destruct (placed_split _ _ _ _ Both) as [ExitLines Report]. destruct (placed_cons _ _ _ _ Report) as [Mark Reporter].
  pose proof (local_target _ _ _ Unique Mark) as Fail. fold dst in Fail,Reporter.
  assert (Bound : (resume < List.length code)%nat).
  { assert (H : (resume + List.length tail < List.length code)%nat) by (apply nth_error_Some; congruence). lia. }
  rewrite !length_app in Inside. cbn [short_args List.length] in Inside.
  assert (Open : cut pc = false) by (apply Inside; lia). rewrite Open.
  set (post := fun jump next v => jump = Some (Named impl) /\ after public next target v).
  set (pre := LocalPrologue.prefix name need ws pop).
  set (atcall := (pc + List.length pre)%nat).
  assert (SplitAt : lines = pre ++ [indirect_line]).
  { unfold lines,prologue,pre,LocalPrologue.prefix. now rewrite !app_assoc. }
  pose proof Prefix as All. rewrite SplitAt in All. destruct (placed_split _ _ _ _ All) as [Head Call].
  assert (LenPre : atcall = (pc + 4 + List.length (reserve_stack pop ++ loads name ws))%nat).
  { unfold atcall,pre,LocalPrologue.prefix,start. cbn [app List.length]. lia. }
  assert (Top : resume = S atcall) by (unfold resume,atcall; rewrite SplitAt,length_app; cbn [List.length]; lia).
  refine (RootSegment.placed_local mode public ge lo cut after (fun jump cfg t => jump = None /\ cfg = l /\ stays mode indirect_line t /\
    fragment_with BufferEntry.owned result a public ge lo post [indirect_line] atcall cfg t) atcall l _ pre pc l u _ (rt_refl _ _ _) Head eq_refl _ _).
  - intros jump cfg t j _ (-> & -> & Here & Permit & Go) To. change (j = atcall) in To. subst j.
    rewrite Inside by (unfold resume in Top; unfold atcall in *; lia).
    specialize (Call 0%nat _ eq_refl). rewrite Nat.add_0_r in Call.
    eapply routed_line; [exact Call|exact Here|exact Permit|].
    intro h. specialize (Go h). match goal with |- context[file_step _ _ _ ?line _] =>
      change indirect_line with line in Go; destruct (file_step a h atcall line t) as [[[j|why] mid]|] eqn:Step; try exact Go end.
    destruct Go as (cfg & PathIR & [[_ [Bad _]]|(dest & To & Eq & End)]); [discriminate|].
    injection Eq as ->. change (label_pc code impl = Some j) in To. rewrite Target in To. injection To as <-.
    exists cfg. split; [exact PathIR|]. rewrite Cut. now apply RootSegment.local_leaf.
  - subst ws. apply ImageLibraryLines.plain. unfold pre,LocalPrologue.prefix. rewrite ImageLibraryLines.append. split; [reflexivity|].
    change (ImageLibraryLines.ordinary ([ins "mov" "q" [reg "rdi";reg "rbx"]] ++ reserve_stack pop ++ loads name (Abi.generic_params (map fst (fn_params f)))) = true).
    rewrite !ImageLibraryLines.append. split; [reflexivity|]. split; [unfold reserve_stack; destruct (_ >? _); reflexivity|apply LocalPrologue.plain_loads].
  - intros. apply Inside. unfold resume in Top. lia.
  - refine (BufferedSegment.adapter_fragment Exit public c a ge lo _ _ _ _ _ apc (BufferedBase.private_root _ _ _ _ Ready) PC _). rewrite LenPre. subst need ws. refine (PacketLocalPrologue.invoke public w md a mode c ge lo l u pc name dst f args xs R n base tag entry target post
        Exit (ex_intro _ apc PC) Ready Honest Pin Row Zero Types (conj Enough Len) Pos Space Back Packet TLS Size Base (conj Room (proj2 Range)) Safe Fail
        Target Map Addr Bound Stay _).
      intros h ys zs t Conv Given Fetch Fits.
      assert (Lookup : line_at a (address_of a resume) = Some resume).
      { apply (placed_return a pc lines Prefix Bound). unfold lines,prologue. rewrite !app_assoc. do 3 eexists. reflexivity. }
      destruct (Next h ys zs t Enough Fixed Return Reg Conv Given Fetch Fits Lookup ExitLines
        ltac:(unfold resume; intros; apply Inside; lia)) as (next & Reach & End).
      exists next. split; [exact Reach|now split].
Qed.
