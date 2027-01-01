(** We check each function from its first instruction to each return.
    For every operation the check accepts, we prove that the emitted
    code accesses only permitted memory and leaves the machine ready
    to run the next operation.

    The ordinary check rules out locals in suspended callers. The
    recursive check lets a caller keep its locals across a direct call
    once it has allocated them all. *)

From Stdlib Require Import List Bool String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Nanofil Require IRNotation.
From Backend Require Import Asm Plan Layout Emit Regs Fuse Amd64Word Amd64Memory Amd64Machine Amd64AllocatedHome
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64Labels
  Amd64AuditInterface Amd64AuditOperand Amd64AuditWorld Amd64AuditCompiler Amd64Survives Amd64StaticUsesLines
  Amd64Compiled Amd64File Amd64EmitSetup Amd64FlightAdd Amd64AuditDecode Located LocatedAllocation LocatedTyped Gimso SelectRep SelectFile
  SelectLayout SelectEdges SelectFragment SelectCopy SelectMoves SelectJump SelectReturn SelectEntry SelectDriver SelectInv SelectWindows.
From Backend Require Import SelectInstall SelectHomes SelectWire Amd64NativeHeap.
From Backend Require Import SelectIdentity.
From Backend Require Import SelectEndLocals SelectTrack SelectRouting.
From Backend Require SelectFileExit SelectScope SelectBridge ScalarSaved.
From Backend Require DispatchLocations DispatchWindow DispatchNormalize.
From Backend Require SelectLetRoute.
From Backend Require SelectMapActive SelectMapLocal SelectMapEntry SelectMapFlow SelectMapKeep SelectAuxEntry SelectAuxRow.
From Backend Require SelectLocalRun SelectLocalForm SelectLocalAccessRun SelectTouch SelectNullLoad.
From Backend Require SelectLocalStart SelectLocalJump SelectLocalInit SelectRuntime SelectGate SelectSegmentsExample SelectPacket SelectCall SelectFlight SelectAdjust LocatedCuts SelectLocal.
From Backend Require SelectCompare SelectExtend SelectArith SelectALU SelectCount SelectMemoryALU SelectThree SelectStaged SelectShortcut SelectDivide SelectChoice SelectFloat SelectTruncate
  SelectTyped SelectBranch SelectGoto SelectPhi SelectLoadForm SelectLoad SelectStoreForm SelectStore SelectCasForm SelectCas SelectSpan SelectUnsigned SelectRestore SelectFence SelectUnreachable.
From Backend Require SelectRoutes SelectFused SelectPair SelectFlags EmitOps Amd64EmitFusion SelectReport Amd64EmitListing.
From Backend Require SelectPollStep SelectPollRun SelectPollPath SelectPollWindow SelectRetained SelectEdgeState SelectPhiMoves.
From Backend Require SelectPointerForm SelectPointerLoad SelectConstPhi SelectAddress SelectWiden SelectPredicate.
From Backend Require SelectClearForm SelectClear.
From Backend Require SelectForwardForm SelectForward.
From Backend Require SelectBinaryFloat SelectSign SelectParity.
From Backend Require SelectGetterForm SelectGetterRun SelectDriverExample.
From Backend Require SelectAllocForm SelectAllocRun SelectOutermost SelectWideReturn SelectNumericReturn SelectPointerLane.
From Backend Require SelectCursorForm SelectSnapshot SelectConsume.
From Backend Require SelectBodyEntry SelectBodyShim SelectNamedTarget SelectNamedSpan SelectNamedRun SelectLibrarySpan SelectLibrary SelectLibraryRun.
From Backend Require SelectRest SelectReserved SelectLibraryRoom SelectLibrarySite SelectLibraryLocals SelectLocalPrefix Flavours.
From Backend Require SelectPromotedRun Amd64WordFile.
From Backend Require SelectLaneReturn SelectLongReturn.
From Backend Require SelectDataFrame SelectDataExit SelectDataRun SelectExternal SelectPanic.
From Backend Require Import SelectInvoke SelectCallee SelectDirect SelectReservation SelectImportLane.
From Backend Require SelectTransmit SelectMixed SelectMixedCaller SelectDirectPacket SelectDirectSend SelectMixedWire.
From Backend Require SelectAdapterCall SelectFastCall.
From Backend Require SelectAdapterReturn SelectThunkFinish.
From Backend Require SelectResult SelectImport SelectImportPacket SelectOutsideForm SelectStubGetter SelectImportRun SelectFree Amd64EmitAllocation.
From Backend Require Import Amd64Checks Text.
From Backend Require SelectFastSource SelectFastForm SelectFastWindow SelectFastTarget SelectFastPrefix SelectFastInvoke
  SelectFastStep SelectFunctionGet SelectAuxSlot.
From Backend Require SelectDynamicForm SelectDynamicEntry SelectDynamicWindow SelectDynamicTarget SelectDynamicReject
  SelectRejected SelectGenericLocal SelectGenericSetup SelectGenericStack SelectIndirectRun SelectFastSetup SelectAdapterFrame OpenIR.
From Backend Require SelectIndirectSetup SelectIndirectLocal SelectIndirectWords SelectGenericWords SelectGenericRead.
From Backend Require SelectSilentFlight SelectFlow SelectFlightInputs.
From Nanofil Require ExternalMachine.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** The prologue may save registers, link a frame and take stack
    arguments. We check its final image against the allocated homes. *)
Definition entry_ok f pl rc :=
  match fn_blocks f, pl_return pl with
  | mkBlock _ [] _ _ :: _, Plan.Registers =>
      (no_local_objects f || SelectLocalInit.locals_ok f pl rc) && negb (variadic_func f) &&
      (0 <=? depth rc) && fits_signed S32 (depth rc) && (0 <=? stack_words f) &&
      free_homes rc (allocated_placement f pl rc) && checked_image f pl rc
  | _,_ => false end.

Lemma entry_spec f pl rc : entry_ok f pl rc = true ->
  exists b bs im, fn_blocks f = b :: bs /\ b_phis b = [] /\ (no_local_objects f || SelectLocalInit.locals_ok f pl rc) = true /\
  pl_return pl = Plan.Registers /\ (exists rs, shim_regs f Original (shim f pl rc) = Some rs) /\
  variadic_func f = false /\ 0 <= depth rc /\ fits_signed S32 (depth rc) = true /\ 0 <= stack_words f /\
  free_homes rc (allocated_placement f pl rc) = true /\ final_image f pl rc = Some im /\
  saved_image rc im = true /\ origin_image f rc im = true /\
  SelectMapEntry.check_entry_slots rc pl im (args_of f) = true /\
  parameters im (allocated_placement f pl rc) (args_of f) (incoming_registers pl) = true.
Proof.
  unfold entry_ok,checked_image. destruct (fn_blocks f) as [|[n [|ph ps] ins j] bs]; try discriminate.
  destruct (pl_return pl); try discriminate.
  rewrite !andb_true_iff,!negb_true_iff,!Z.leb_le. destruct (final_image _ _ _) as [im|] eqn:Image; [|intros [_ Bad]; discriminate].
  rewrite !andb_true_iff. intros [[[[[[Locals B] C] D] E] F] [G [J [Slots H]]]]. do 3 eexists. repeat split; try assumption.
  unfold final_image in Image. destruct (shim_regs _ _ _) eqn:Shim; [eauto|discriminate].
Qed.

Lemma entry_lines f pl rc : pl_return pl = Plan.Registers ->
  rentry_lines rc (entry_plan f pl) = setup_lines rc ++ transfers f pl rc.
Proof.
  intro Ret. assert (E : pl_return (entry_plan f pl) = Plan.Registers).
  { unfold entry_plan,share_param_lowers. destruct (shared_flights f); exact Ret. }
  unfold transfers,rentry_lines. rewrite E. reflexivity.
Qed.

Lemma transfer_lines rc f names im ls last : compute rc f names im ls = Some last ->
  Forall (fun line => match line with Ins _ _ _ => True | _ => False end) ls /\
  forallb SelectLoadForm.no_local ls = true /\
  forall os md base, numbered (fun pc l => if plan_call os md l then [S pc] else []) base ls = [].
Proof.
  revert im. induction ls as [|l ls IH]; intros im Run; [repeat split; constructor|].
  cbn [compute] in Run. destruct (transfer _ _ _ _ _) as [mid|] eqn:Step; [|discriminate].
  destruct (IH mid Run) as (Forms & Helpers & NoneLeft). destruct l as [| |op [suf|] args|]; try discriminate.
  2: { cbn [transfer] in Step. destruct (_ || _) eqn:M; [|discriminate].
       split; [now constructor|]. apply orb_true_iff in M as [M|M]; apply String.eqb_eq in M as ->;
         split; try exact Helpers; intros; apply NoneLeft. }
  split; [now constructor|]. cbn [transfer] in Step.
  assert (Moves : op = "mov" \/ op = "lea" \/ op = "xor").
  { destruct (String.eqb op "mov") eqn:M; [left; now apply String.eqb_eq|].
    right. destruct (String.eqb op "lea" && _) eqn:L; [left; apply andb_true_iff in L as [L _]; now apply String.eqb_eq|].
    destruct (String.eqb op "xor" && _) eqn:X; [|discriminate]. apply andb_true_iff in X as [X _].
    right. now apply String.eqb_eq. }
  destruct Moves as [->|[->| ->]]; split; try exact Helpers; intros; apply NoneLeft.
Qed.

(** The collector cannot run while the callee still holds a [[lower]]
    in an argument register. The stack check can stop execution, but
    neither the check nor the moves that install the roots call a helper. *)
Lemma entry_no_calls f pl rc : entry_ok f pl rc = true ->
  forallb SelectLoadForm.no_local (rentry_lines rc (entry_plan f pl)) = true.
Proof.
  intro Ok. destruct (entry_spec _ _ _ Ok) as (_ & _ & im & _ & _ & _ & Ret & _ & _ & _ & _ & _ & _ & Image & _).
  unfold final_image in Image. destruct (shim_regs _ _ _); [|discriminate].
  rewrite (entry_lines _ _ _ Ret). exact (proj1 (proj2 (transfer_lines _ _ _ _ _ _ Image))).
Qed.

Lemma entry_nonempty x : action x = Entry \/ action x = PrivateEntry -> (0 < List.length (emitted x))%nat.
Proof.
  intros [A|A]; unfold emitted; rewrite A; [|apply Nat.lt_0_succ].
  destruct (has_private_entry _) eqn:E; [|apply Nat.lt_0_succ].
  unfold shim. rewrite E. destruct (typed_locations _ _) as [[ls n] m]. rewrite length_app. cbn [List.length]. lia.
Qed.

Lemma shim_no_calls f rs ls last : shim_regs f rs ls = Some last ->
  forall os md base, numbered (fun pc l => if plan_call os md l then [S pc] else []) base ls = [].
Proof.
  revert rs. induction ls as [|line rest IH]; intros rs Run os md base; [reflexivity|].
  destruct line as [[|name]| |op [suf|] args|]; try discriminate; [now apply (IH rs Run)|].
  cbn [shim_regs] in Run. destruct (_ && _) eqn:E; [|discriminate].
  apply andb_true_iff in E as [M _]. apply String.eqb_eq in M as ->.
  destruct (shim_load _) as [[d r]|]; [|discriminate]. destruct (_ && _); [exact (IH _ Run os md (S base))|discriminate].
Qed.

Lemma call_start {table} md c f b bs : FileCall.admitted_for table (fun _ _ => True) md c -> call_function c = f -> fn_blocks f = b :: bs ->
  variadic_func f = false ->
  call_frame f (call_arguments c) = Some (Semantics.mkFrame f (bindings f (call_arguments c)) (SelectLocalStart.pending f) None (Enter (b_label b) None)).
Proof.
  intros [_ [Args _]] F Blocks Var. rewrite F in Args. apply Forall2_length in Args.
  unfold call_frame. rewrite Blocks,Var,Args,Nat.ltb_irrefl,firstn_all. reflexivity.
Qed.
Definition fam_entry x := match action x with
  | Entry | PrivateEntry => entry_ok (fn x) (lowered x) (context x)
  | _ => false end.

Definition fam_body x := match action x with
  | Entry | PrivateEntry => SelectBodyEntry.body_ok (fn x) (lowered x) (context x)
  | _ => false end.
Definition placement_of x := allocated_placement (fn x) (lowered x) (context x).
Definition has_temp x n k := existsb (fun nk => name_eqb n (fst nk) && class_eqb k (snd nk)) (pm_temps (placement_of x)).

Definition register_input x k src := match src with
  | Const _ => true
  | Tmp n => match pm_home (placement_of x) n with
    | HReg _ => has_temp x n k
    | _ => false end
  | _ => false end.

Definition spilled x n := match pm_home (placement_of x) n with HSlot _ => true | _ => false end.

Definition word_input x k src := register_input x k src || match src with
  | Tmp n => spilled x n && has_temp x n k
  | _ => false end.

Definition integer_source x k src := word_input x k src || (class_eqb k W && word_input x L src).

Definition root_slot x n := match pm_lower (placement_of x) n with
  | HSlot _ => true
  | _ => false end.

Definition pointer_source x src := match src with
  | Tmp n => word_input x P src && root_slot x n
  | Const _ => true
  | Global _ => false end.

Definition exit_ok x p := match p, fn_ret (fn x) with
  | PReturnValue (RClass P) src Plan.Registers, RClass P => pointer_source x src
  | PReturnValue (RClass W) src Plan.Registers, RClass W => integer_source x W src
  | PReturnValue (RClass L) src Plan.Registers, RClass L => integer_source x L src
  | PReturnVoid Plan.Registers, RVoid => true
  | _,_ => false end.

Definition pointer_lane x k h v z := match k,h with
  | P,Single | P,Double => pointer_source x v && word_input x h z
  | Single,P | Double,P => pointer_source x z && word_input x k v
  | _,_ => false end.

Definition wide_exit x p := match p, fn_ret (fn x) with
  | PReturnValue (RClass Single) src Plan.Registers, RClass Single => word_input x Single src
  | PReturnValue (RClass Double) src Plan.Registers, RClass Double => word_input x Double src
  | PReturnRegisters [v;w], RTuple [L;L] => word_input x L v && word_input x L w
  | PReturnTyped [k;h] [v;z], RTuple [k';h'] =>
      class_eqb k k' && class_eqb h h' &&
      ((SelectNumericReturn.numeric k && SelectNumericReturn.numeric h && word_input x k v && word_input x h z) ||
        pointer_lane x k h v z)
  | _,_ => false end.

Definition fam_return x := match action x with
  | Terminator _ eb => match eb_jump eb with
    | EJumpPlain p => exit_ok x p || wide_exit x p
    | _ => false end
  | _ => false end.

(** A data return uses the thread's buffers even though its byte count
    travels in a register. Its failed checks share the word reporter. *)
Definition fam_data x := match action x with
  | Terminator _ eb => match eb_jump eb, fn_ret (fn x) with
    | EJumpPlain (PReturnData src), RData =>
      pointer_source x src && rc_framed (context x) &&
      (depth (context x) mod 16 =? 0) && SelectLoadForm.has_kind x 8 Syntax.Read 8 &&
      forallb (uninterrupted SelectExternal.runtime_name) (emitted x)
    | _,_ => false end
  | _ => false end.

(** A straight-line instruction must emit a line on which to take
    the located step. Neither a helper nor an indirect call can
    intervene between that line and the next cut. *)
Definition plain_line line := match line with
  | Ins op _ _ => (String.eqb op "mov" || String.eqb op "movabs" || String.eqb op "add" || String.eqb op "lea" ||
      String.eqb op "test" || String.eqb op "je" || String.eqb op "jne" || String.eqb op "jmp") &&
      match file_decode [] line with Some (Basic (Invoke _)) => false | Some (Basic _) => true | _ => false end
  | _ => false end.
Definition plain_lines x := match emitted x with [] => false | ls => forallb plain_line ls end.

Definition writes_reg x d := match pm_home (placement_of x) d with
  | HReg r => match r with HR10 | HR11 => true
              | _ => existsb (fun rd => hreg_eqb r (fst rd)) (rc_saves (context x)) end
  | _ => false end.

Definition flight_ok x p d delta :=
  match integer_immediate false delta with
  | Some iv => negb (iv =? 0) && register_input x P (Tmp p) && has_temp x d P && writes_reg x d &&
      root_slot x p && root_slot x d && plain_lines x
  | _ => false end.

Definition fam_flight x := match action x with
  | Instruction _ _ _ (EPlain _ (PInst (FPlain (Flight d Add [FAddress (Tmp p); FValue (Const delta)] (LowerOf (Tmp q)))))) =>
      name_eqb p q && flight_ok x p d delta
  | _ => false end.

Definition copy_ok x d k src := has_temp x d k && (writes_reg x d || spilled x d) &&
  integer_source x k src && plain_lines x.

Definition fam_copy x := match action x with
  | Instruction _ _ _ (EPlain _ (PInst (FPlain (Let d (W as k) Copy [src]))))
  | Instruction _ _ _ (EPlain _ (PInst (FPlain (Let d (L as k) Copy [src])))) => copy_ok x d k src
  | _ => false end.

(** A copy disappears only when the two names already hold the same
    word. We check the declared widths as well as the register because
    a word copy from a long register may need to clear its high bits. *)
Definition shared_register x d src := match pm_home (placement_of x) d, pm_home (placement_of x) src with
  | HReg r, HReg s => hreg_eqb r s
  | _, _ => false end.

Definition silent_word x d k src input := has_temp x d k && has_temp x src input && shared_register x d src &&
  match emitted x with [] => true | _ => false end.

Definition fam_silent x := match action x with
  | Instruction _ _ _ (EPlain _ (PInst (FPlain (Flight d o args lw)))) =>
      match SelectSilentFlight.source_arg o args with
      | Some arg => SelectSilentFlight.accepts x d arg lw
      | None => false end
  | Instruction _ _ _ (EPlain _ (PInst (FPlain (Let d W o args)))) =>
      match same_input true o args with Some src => silent_word x d W src W | None => false end
  | Instruction _ _ _ (EPlain _ (PInst (FPlain (Let d L o args)))) =>
      match same_input false o args with
      | Some src => silent_word x d L src L
      | None => match o,args with Ptoi,[Tmp src] => silent_word x d L src P | _,_ => false end end
  | _ => false end.

Definition simple_edge x eb t tag :=
  match find_block (edge_label t) (fn_blocks (fn x)), redge_moves (context x) (eb_label eb) t tag with
  | Some b, [] => forallb (SelectPhi.coalesced (placement_of x) (eb_label eb)) (b_phis b)
  | _,_ => false end.

Definition fam_jump x := match action x with
  | BlockEntry _ _ => true
  | Terminator n eb => match eb_jump eb with
    | EJumpPlain (PJump (JGoto t)) => simple_edge x eb t "j"
    | _ => false end
  | _ => false end.

(** The scheduler must implement every incoming assignment. We
    check the resulting lines against a schedule that reads only
    the low 32 bits of each W source. *)
Definition fam_phi x := match action x with
  | Terminator _ eb => match eb_jump eb with
    | EJumpPlain (PJump (JGoto (To l))) => match find_block l (fn_blocks (fn x)) with
      | Some b => let pm := placement_of x in let rc := context x in let p := eb_label eb in
          SelectPhi.complete pm rc p (b_phis b) &&
          SelectGoto.checked_moves (SelectPhi.moves_for pm rc p (b_phis b)) (redge_moves rc p (To l) "j") &&
          plain_lines x
      | None => false end
    | _ => false end
  | _ => false end.

Definition checked_edge x eb t tag := simple_edge x eb t tag || match t with
  | To l => match find_block l (fn_blocks (fn x)) with
    | Some b => let pm := placement_of x in let rc := context x in let p := eb_label eb in
        SelectPhi.complete pm rc p (b_phis b) &&
        SelectGoto.checked_moves (SelectPhi.moves_for pm rc p (b_phis b)) (redge_moves rc p t tag) ||
        SelectPhiMoves.edge_ok pm rc p (b_phis b) (redge_moves rc p t tag)
    | None => false end
  | Poll dst => SelectPollStep.accepts_edge x (eb_label eb) dst tag end.

Definition fam_branch x := match action x with
  | Terminator _ eb => match eb_jump eb with
    | EJumpPlain (PJump (JBranch src t f)) => integer_source x W src && checked_edge x eb t "t" &&
        checked_edge x eb f "f" && SelectFused.runtime_only x
    | _ => false end
  | _ => false end.

Definition fused_ok x n eb cc half q y t f :=
  match EmitOps.cond_code cc with
  | Some _ => let k := SelectCompare.int_class half in
      SelectFused.hidden_result (placement_of x) (fn_blocks (fn x)) n && integer_source x k q &&
      integer_source x k y && checked_edge x eb t "t" && checked_edge x eb f "f" && SelectFused.runtime_only x
  | _ => false end.

Definition fam_fused x := match action x with
  | Terminator n eb => match eb_jump eb with
    | EJumpCmp cc W q y t f => fused_ok x n eb cc true q y t f
    | EJumpCmp cc L q y t f => fused_ok x n eb cc false q y t f
    | _ => false end
  | _ => false end.

(** Calls through a function pointer and variadic imports use this
    check. Like direct calls and ordinary imports, they can take the
    low 32 bits of a 64-bit temporary for a word argument. *)
Definition argument_ok x a := match a with
  | Arg W v => integer_source x W v
  | Arg L v => word_input x L v
  | Arg P v => pointer_source x v
  | _ => false end.

Definition mixed_argument x a := match a with
  | Arg Single v => word_input x Single v
  | Arg Double v => word_input x Double v
  | _ => argument_ok x a end.

Definition destination_ok x d := match d with
  | SelectResult.Pair n => match nm_find n (rc_reg (context x)) with
    | Some r => same_home (pm_home (placement_of x) n) (HReg r) && has_temp x n P &&
        negb (temp_is_w (context x) n) && root_slot x n
    | None => false end
  | SelectResult.Plain None => true
  | SelectResult.Plain (Some n) => match nm_find n (rc_reg (context x)) with
    | Some r => same_home (pm_home (placement_of x) n) (HReg r) &&
        has_temp x n (if temp_is_w (context x) n then W else L)
    | None => false end end.

Definition call_destination x d := destination_ok x d || match d with
  | SelectResult.Plain None => false
  | SelectResult.Plain (Some n) => spilled x n && has_temp x n (if temp_is_w (context x) n then W else L)
  | SelectResult.Pair n => match pm_home (placement_of x) n, pm_lower (placement_of x) n with
    | HSlot e,HSlot off => negb (e =? off) && negb (temp_is_w (context x) n) && has_temp x n P
    | _,_ => false end end.

Definition import_destination x d := match d with
  | Longs _ _ => false
  | General n => call_destination x n
  | Lane p n => has_temp x n (SelectLanes.floating p) && negb (temp_is_w (context x) n) &&
      match nm_find n (rc_reg (context x)) with
      | Some r => same_home (pm_home (placement_of x) n) (HReg r)
      | None => spilled x n end end.
Definition wide_destination x n :=
  negb (temp_is_w (context x) n) && call_destination x (SelectResult.Plain (Some n)).

Definition local_destination x d := match d with
  | Longs i j => wide_destination x i && wide_destination x j &&
      negb (same_home (pm_home (placement_of x) i) (pm_home (placement_of x) j))
  | _ => import_destination x d end.

Definition done_call b eb off :=
  match SelectLocalPrefix.declarations (SelectDirect.call_suffix b eb off) with
  | [] => true | _ => false end.

Definition fam_call_for locals md x := match action x with
  | Instruction n eb off op =>
    match decode_scalar op, nth_error (fn_blocks (fn x)) n with
    | Some (_,d,name,sig,args),Some b =>
      let rc := context x in
      let target := if private_callee rc name then private_label (name_text name) else impl_symbol sig (name_text name) in
      (no_local_objects (fn x) || (locals && done_call b eb off)) &&
      rc_framed rc && (depth rc mod 16 =? 0) && local_destination x d && forallb (mixed_argument x) args &&
        SelectDirectPacket.supports (private_callee rc name) (Abi.fast_args args) &&
        ScalarSaved.direct_source (SelectDirect.call_suffix b eb off) rc d name args &&
        scalar_target md (private_callee rc name) target name args (type_of rc d)
    | _,_ => false end
  | _ => false end.

Definition fam_call md x := match action x with
  | Instruction n eb off op =>
    match decode_scalar op, nth_error (fn_blocks (fn x)) n,local_objects (fn x) with
    | Some (_,d,name,sig,args),Some b,[] =>
      let rc := context x in
      let target := if private_callee rc name then private_label (name_text name) else impl_symbol sig (name_text name) in
      rc_framed rc && (depth rc mod 16 =? 0) && local_destination x d && forallb (mixed_argument x) args &&
        SelectDirectPacket.supports (private_callee rc name) (Abi.fast_args args) &&
        ScalarSaved.direct_source (SelectDirect.call_suffix b eb off) rc d name args &&
        scalar_target md (private_callee rc name) target name args (type_of rc d)
    | _,_,_ => false end
  | _ => false end.

Lemma fam_call_false md x : fam_call_for false md x = fam_call md x.
Proof. unfold fam_call_for,fam_call,no_local_objects. destruct (action x); try reflexivity. match goal with |- context[decode_scalar ?op] => destruct (decode_scalar op) as [[[[[a b] c] d] e]|] end; try reflexivity. match goal with |- context[nth_error ?xs ?i] => destruct (nth_error xs i) end; try reflexivity. destruct (local_objects (fn x)); reflexivity. Qed.
Definition packet_ok x args := Nat.leb (List.length (Abi.fast_args args)) (List.length SelectPacket.bank) &&
  forallb (argument_ok x) args.


(** The planner brackets small copies with two markers. Neither marker
    emits an instruction, so the caller still executes the entire call. *)
Definition unmark op := match op with
  | EPlain i (PAbi [ACopyFilter _ _ _ _; AOrigin; AReserveResult r; AInvoke t a ws;
      AResult b result; AReleaseResult c; ACopyJoin]) =>
      EPlain i (PAbi [AOrigin; AReserveResult r; AInvoke t a ws; AResult b result; AReleaseResult c])
  | _ => op end.

Lemma unmark_spec op rc label : reinst_lines rc label op = reinst_lines rc label (unmark op) /\
  SelectAccessSource.source_count op = SelectAccessSource.source_count (unmark op).
Proof.
  unfold unmark. repeat match goal with
  | |- context [reinst_lines _ _ (match ?x with _ => _ end)] => destruct x; try now split end.
Qed.

(** A long call uses the same caller instructions as a numeric call.
    The two codes in its label choose the thunk that knows which
    saved words carry pointers. *)
Definition thunk_with (borrowed extended builtin variadic : bool) md x := match action x with
  | Instruction ord eb off op =>
    match decode_named (unmark op),nth_error (fn_blocks (fn x)) ord with
    | Some (_,d,TEntry name tag,args),Some b =>
      let rc := context x in let result := binding_of rc d in
      (match local_objects (fn x) with
       | [] => true
       | _ => borrowed && negb builtin &&
           (done_call b eb off || (negb variadic && SelectLibraryRoom.nesting md)) end) &&
      ((if builtin then match d,args with
       | General (SelectResult.Plain None),[Arg P src] => name_eqb name free_name && SelectFree.argument src
       | _,_ => false end else negb (is_free_name name)) &&
      rc_framed rc && (depth rc mod 16 =? 0) && import_destination x d &&
      forallb (mixed_argument x) args &&
      source_ok (SelectDirect.call_suffix b eb off) result name args && SelectImportPacket.import_room args &&
      match tag with
      | SigNever r k => extended && negb builtin && negb variadic &&
          match force_pieces (module_code_allocated md) with
          | Some os => SelectLibrarySpan.long_check os md name r k args rc d
          | None => false end
      | SigNumber sig => if variadic then match d with
        | General dest => SelectNamedTarget.accepts md name sig args rc dest
        | Lane _ _ | Longs _ _ => false end
      else match Abi.call_signature result args,force_pieces (module_code_allocated md) with
      | Some actual,Some os => (negb extended || negb (sig =? Abi.never_signature)) &&
          (sig =? actual) && SelectOutsideForm.thunk_spans os md name sig args &&
          (builtin || SelectLibrarySpan.check os md name sig args rc d)
      | _,_ => false end
      end)
    | _,_ => false end
  | _ => false end.

Definition thunk_for := thunk_with false.
Definition thunk_family := thunk_for false.
Definition fam_outside := thunk_family false false.
Definition fam_long md x := match action x with
  | Instruction _ _ _ op => match decode_named (unmark op) with
    | Some (_,_,TEntry _ (SigNever _ _),_) => thunk_for true false false md x
    | _ => false end
  | _ => false end.
Definition fam_free := thunk_family true false.
Definition fam_variadic := thunk_family false true.

Lemma ordinary_variadic md x : thunk_with false false false true md x = fam_variadic md x.
Proof. reflexivity. Qed.

Definition fast_at md x (choose : name -> Z -> option name) := match action x with
  | Instruction ord eb off op =>
    match SelectFastForm.decode op, nth_error (fn_blocks (fn x)) ord, local_objects (fn x) with
    | Some (idx,d,p,sig,args,_,_,_,_),Some b,[] =>
      let rc := context x in
      match choose p sig, slot (rc_cx rc) KAux with
      | Some n,Some aux =>
        rc_framed rc && (depth rc mod 16 =? 0) && call_destination x d && packet_ok x args &&
        pointer_source x (Tmp p) && SelectAuxSlot.aux_slot rc (placement_of x) aux &&
        SelectFastForm.source_ok (SelectDirect.call_suffix b eb off) (placement_of x) (SelectResult.result_binding rc d) p args &&
        SelectFastForm.callee md n sig args (SelectResult.result_type rc d) &&
        SelectFastWindow.single_resume (SelectFastWindow.invoke rc (eb_label eb) idx p sig args)
          (rfast_result rc Plan.Registers (SelectResult.result_slots d))
      | _,_ => false end
    | _,_,_ => false end
  | _ => false end.

Definition fam_fast md x := fast_at md x (fun p _ => SelectFastSource.copied_function (fn x) p).
Definition dynamic_packet x args := Nat.leb (List.length args) 32 &&
  forallb (fun arg => match arg with Arg Double v => word_input x Double v | _ => argument_ok x arg end) args &&
  (reservation (Abi.fast_args args) + 16 <=? stack_slack).
Definition fam_dynamic_for borrowed := SelectDynamicForm.admits borrowed import_destination dynamic_packet pointer_source placement_of.
Definition fam_dynamic := fam_dynamic_for false.

Definition family_with borrowed enabled (md : Syntax.module) x := fam_entry x || fam_body x || fam_return x || fam_flight x || SelectAdjust.fam_adjust x ||
  fam_copy x || SelectAddress.fam_address x || fam_jump x || fam_branch x || fam_phi x || SelectConstPhi.fam_goto_phi x ||
  SelectCompare.fam_compare x || SelectPredicate.fam_predicate x || SelectExtend.fam_extend x || SelectWiden.fam_widen x ||
  SelectArith.fam_add x || SelectALU.fam_alu x ||
  SelectCount.fam_shift x || SelectMemoryALU.fam_spill x || SelectThree.fam_three x || SelectStaged.fam_staged x || SelectShortcut.fam_shortcut x || SelectDivide.fam_divide x ||
  SelectChoice.family x || SelectFloat.fam_float x || SelectBinaryFloat.fam_binary_float x || SelectSign.fam_sign x || SelectParity.fam_parity x ||
  SelectTruncate.fam_truncate x || SelectSpan.fam_span x ||
  SelectUnsigned.fam_unsigned x || SelectRestore.fam_restore x || SelectFence.fam_fence x ||
  SelectUnreachable.fam_unreachable x || fam_fused x ||
  SelectPair.fam_pair checked_edge x || SelectLoadForm.fam_load x || SelectPointerForm.fam_pointer_load x || SelectStoreForm.fam_store x ||
  SelectCasForm.fam_cas x ||
  SelectNullLoad.fam_null_load x || SelectTouch.fam_touch x || SelectLocalInit.fam_local x || SelectLocalForm.fam_local_access x ||
  SelectClearForm.fam_clear x || SelectClearForm.fam_variable x || SelectClearForm.fam_atomic_store x || SelectForwardForm.fam_forward x ||
  SelectPollStep.accepts x || fam_call_for borrowed md x || thunk_with borrowed enabled false false md x || fam_free md x || thunk_with borrowed false false true md x || fam_fast md x || fam_dynamic_for borrowed md x ||
  SelectGetterForm.fam_get md x || SelectAllocForm.fam_alloc x ||
  SelectCursorForm.fam_snapshot x || SelectCursorForm.fam_consume x || fam_data x || fam_silent x.

Definition family_for := family_with false.

(** ## Entering the first block

    Where does the function start doing useful work? The assembly
    first sets up space on the stack. We count the last save as
    entry into the first block because its label does no work. *)
Local Open Scope Z_scope.

Lemma through_label {result : FileCall.exit_contract} {rt code} (a : addresses rt code) c ge lo (post : lconfig -> machine -> Prop)
    lines pc l u name next : lines <> [] ->
  Forall (fun line => match line with Ins _ _ _ => True | _ => False end) lines ->
  (forall last v, post last v -> lreachable ge lo last next) ->
  fragment result a c ge lo (fun dst last v => dst = None /\ post last v) lines pc l u ->
  fragment result a c ge lo (fun dst last v => dst = None /\ last = next /\ exists prev, post prev v)
    (lines ++ [label name]) pc l u.
Proof.
  revert pc l u. induction lines as [|line tail IH]; intros pc l u Nonempty Forms Advance Run; [contradiction|].
  inversion Forms as [|? ? Form More]; subst. destruct line; try contradiction.
  destruct Run as [Safe Run]. split; [exact Safe|]. intro h. specialize (Run h).
  match type of Run with context [file_step _ _ _ ?i _] => destruct (file_step a h pc i u) as [[[j|why] v]|] end;
    [|exact Run|contradiction].
  destruct Run as (last & Path & [[-> Rest]|(dst & _ & Bad & _)]); [|discriminate].
  destruct tail as [|x xs].
  - destruct Rest as [_ End]. exists next. split; [eapply rt_trans; [exact Path|eapply Advance; exact End]|].
    left. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|now exists last].
  - exists last. split; [exact Path|]. left. split; [reflexivity|]. now apply IH.
Qed.

Lemma enter ge lo f st b bs cs fuel m xs rest : fuel < 0 -> fn_blocks f = b :: bs -> b_phis b = [] ->
  b_insts b = xs ++ rest -> prepared_insts xs = [] ->
  local_path ge lo [] (entry_state f st b cs m fuel) (at_inst f st (SelectLocalStart.pending f) cs (b_label b) rest (b_jump b) m (fuel-1)).
Proof.
  intros Neg Blocks Phis Insts Empty. eapply rt_trans; [apply rt_step|exact (local_locations ge lo [] f st (SelectLocalStart.pending f) cs _ xs rest _ m (fuel-1) Empty)].
  split. 2: { split; [reflexivity|]. split; [reflexivity|]. cbn -[view name_eqb]. rewrite Blocks.
    cbn -[view name_eqb]. rewrite Walk.name_eqb_refl,Phis. intros n _ []. }
  unfold entry_state. eapply lstep_local with (s0:=st) (s1:=st) (s2:=st)
    (c':=config_of lo (at_inst f st (SelectLocalStart.pending f) cs (b_label b) (xs ++ rest) (b_jump b) m (fuel-1)));
    try apply loses_same; try reflexivity.
  - apply step_next. cbn -[view name_eqb]. rewrite Blocks. cbn -[view name_eqb].
    rewrite (proj2 (Z.eqb_neq fuel 0) ltac:(lia)),Walk.name_eqb_refl,Phis,Insts. reflexivity.
  - cbn -[view name_eqb]. rewrite Blocks. cbn -[view name_eqb]. rewrite Walk.name_eqb_refl,Phis. apply writes_same.
Qed.

Section Simulation.
Context {OutsideStep : OpenIR.effect}.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (hs : nat -> nat -> havoc).
Context (borrowed enabled : bool).
Let family := family_with borrowed enabled.
Let sy := Abi.module_symbols md.
Let lo := layout_of md.
Let rel := inv w md os a ge borrowed.
Let run := segment FileCall.owned (SelectFileExit.file_result OutsideStep w ge) a hs ge lo (cuts os md) (rep os md rel).
Hypothesis Built : force_pieces (module_code_allocated md) = Some os.
Hypothesis Unique : unique_labels (output_lines os) = true.

Lemma fresh_cut x : In x (items md) -> ~ resume_suffix md os (start os x).
Proof.
  intros X (y & Y & Here & Bound). pose proof (resume_bound os md _ _ Here) as Range.
  destruct (file_apart os md x y Built X Y) as [->|[A|A]]; unfold finish in *; lia.
Qed.

Lemma straight x lines : In x (items md) -> emitted x = lines -> resumes os md x = [] ->
  forall j, (start os x < j < start os x + List.length lines)%nat -> cuts os md j = false.
Proof.
  intros X <- Empty j Range. apply (window_interior os md x (start os x) j Built X (Nat.le_refl _)).
  unfold window. rewrite Empty,Nat.sub_diag. exact Range.
Qed.

Lemma entry_forms i f pl rc act : family md (Item i f pl rc act) = true ->
  (act = Entry \/ act = PrivateEntry) -> entry_ok f pl rc = true \/ SelectBodyEntry.body_ok f pl rc = true.
Proof.
  intros H [->| ->]; unfold family,family_with in H;
    repeat (apply orb_true_iff in H; destruct H as [H|H]; [|discriminate]);
    now apply orb_true_iff in H.
Qed.

Lemma checked_entry i f pl rc act : family md (Item i f pl rc act) = true ->
  (act = Entry \/ act = PrivateEntry) -> variadic_func f = false -> entry_ok f pl rc = true.
Proof.
  intros H Kind Fixed. destruct (entry_forms _ _ _ _ _ H Kind) as [Ok|Body]; [exact Ok|].
  destruct (SelectBodyEntry.body_spec _ _ _ Body) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Var & _). congruence.
Qed.


Lemma initial_item_on {table} s c pc : SelectScope.all_on family md s = true -> s (call_function c) = true ->
  FileCall.admitted_for table (fun _ _ => True) md c -> label_pc (output_lines os) (call_label c) = Some pc ->
  exists i pl rc world, let f := call_function c in
    call_machine c = initial world /\ FileCall.admission table (fun _ _ => True) f (bounds (from_plan pl (rc_cx rc))) world /\
    In (Item i f pl rc Entry) (items md) /\ listing os i f pl rc /\
    entry_ok f pl rc = true /\ pc = start os (Item i f pl rc Entry).
Proof.
  intros Checks Active [(Member & spec & world & Spec & Name & Mem & Machine & Call & Fixed) _] At.
  apply In_nth_error in Member as [i Index].
  unfold function_interface,selected_emitter in Spec.
  destruct (Abi.lower_function _ _) as [pl|] eqn:P; [|discriminate].
  assert (Plain : setjmp_func (call_function c) = false).
  { destruct (SelectScope.selected_piece _ _ _ _ _ Checks Index Active) as (xs & Piece & _).
    cbn [items_of] in Piece. now destruct (setjmp_func _). }
  destruct (pl_return pl) eqn:Ret; [|discriminate].
  destruct (allocated_context _ _ _) as [rc|] eqn:R; [|discriminate]. injection Spec as <-.
  set (f := call_function c) in *.
  assert (X : In (Item i f pl rc Entry) (items md)).
  { apply item_origin. exists i,f,pl,rc. repeat split; try assumption. now left. }
  pose proof (checked_entry _ _ _ _ _ (SelectScope.checked_on _ _ _ _ Checks X Active) (or_introl eq_refl) Fixed) as Ok.
  destruct (emitted_listing _ _ _ _ Built Index Plain) as (p & r & Lower & Ctx & List).
  rewrite P in Lower. injection Lower as <-. rewrite R in Ctx. injection Ctx as <-.
  exists i,pl,rc,world. split; [exact Machine|]. split.
  - exact Call.
  - split; [exact X|]. split; [exact List|]. split; [exact Ok|].
    rewrite Name in At. change (label_pc (output_lines os) (impl_symbol (pl_sig pl) (cx_name (rc_cx rc))) = Some pc) in At.
    rewrite (public_target _ _ _ _ _ List Unique) in At. congruence.
Qed.

Lemma origin_address x which : In x (items md) -> In which ["c";"n"] ->
  exists p, symbol_address rt (origin_label (cx_name (rc_cx (context x))) which) = Some p /\
    0 <= p < size_modulus S64.
Proof.
  intros X Kind. destruct (proj1 (SelectReport.tail_listing os md x Built X)) as [post Lines].
  assert (Bound : forall pre name l rest, exists pc,
    label_pc (pre ++ label name :: l :: rest) name = Some pc /\
    (pc < List.length (pre ++ label name :: l :: rest))%nat).
  { induction pre as [|line pre IH]; intros name l rest; cbn [label_pc List.length app].
    - cbn [label Amd64Flow.seek]. rewrite String.eqb_refl. exists 1%nat. split; auto; lia.
    - destruct (Amd64Flow.seek name line).
      + destruct (IH name l rest) as (pc & Eq & Lt). rewrite Eq. exists (S pc). split; auto; lia.
      + exists 1%nat. split; auto. rewrite length_app. cbn [List.length]. lia. }
  unfold Amd64EmitListing.allocated_tail,origins in Lines. cbn zeta in Lines.
  rewrite <- !app_assoc in Lines.
  assert (InFile : exists pre l rest, output_lines os = pre ++ label (origin_label (cx_name (rc_cx (context x))) which) :: l :: rest).
  { rewrite Lines. destruct Kind as [<-|[<-|[]]];
    match goal with |- context [label (origin_label _ ?kind)] =>
      match goal with |- context [function_origin ?n ?nm kind ?roots ?flag ?sites ?locals] =>
        rewrite <- (firstn_skipn 11 (function_origin n nm kind roots flag sites locals)) end end;
    rewrite <- !app_assoc; repeat first [solve [eexists; eexists; eexists; reflexivity] | rewrite app_assoc]. }
  destruct InFile as (pre & l & rest & E). destruct (Bound pre (origin_label (cx_name (rc_cx (context x))) which) l rest) as (pc & At & Lt).
  rewrite <- E in At,Lt. exists (address_of a pc). split; [exact (linked _ _ a _ _ At)|now apply address_word].
Qed.

(** A variadic function saves registers and sets up its stack just
    like an ordinary function. We can use the same proof once we
    know where the caller left each argument. *)
Lemma outer_bank c fr m : balance w borrowed c fr [] m -> SelectBank.base_spare w c (lf_locals fr) m.
Proof.
  unfold balance. destruct borrowed; [|now intros [_ Bank]].
  cbn [flat_map]. rewrite app_nil_r. intros Bank H S n N Room. apply (Bank H S _ n (Z.le_refl _) N).
  now destruct (SelectRuntime.local_space w).
Qed.

Section EntryRoute.
Context {result : FileCall.exit_contract} (LocalExit : SelectCall.local_exit result).
Context (route : routing a).
Let current_entry := inv_by w md os a ge borrowed route.
Let entry_steps initial := run_by route (OutsideStep:=OutsideStep) FileCall.owned
  result ge lo (cuts os md) (region_post initial (rep os md current_entry)).

(** The entry decoder accepts moves and address calculations. It
    rejects a call before the first instruction of the function body. *)
Let local_line x := match x with Ins op _ _ => op <> "call" | _ => True end.

Lemma local_transfers rc f names im ls last : compute rc f names im ls = Some last -> Forall local_line ls.
Proof.
  revert im. induction ls as [|x xs IH]; intros im Run; [constructor|].
  cbn [compute] in Run. destruct (transfer _ _ _ _ _) eqn:Step; [|discriminate].
  constructor; [|eapply IH; exact Run]. destruct x as [| |op suf args|]; try exact I.
  intro Eq. subst op. destruct suf; discriminate.
Qed.

Lemma local_shim f rs lines last : shim_regs f rs lines = Some last -> Forall local_line lines.
Proof.
  revert rs. induction lines as [|x xs IH]; intros rs Run; [constructor|].
  destruct x as [[|n]| |op [suf|] args|]; try discriminate.
  - constructor; [exact I|exact (IH rs Run)].
  - cbn [shim_regs] in Run. destruct (_ && _) eqn:Move; [|discriminate].
    destruct (shim_load _) as [[d r]|]; [|discriminate]. destruct (movable r && stack_arg f (d+8)); [|discriminate].
    constructor; [|eapply IH; exact Run]. apply andb_true_iff in Move as [Eq _].
    apply String.eqb_eq in Eq. subst op. discriminate.
Qed.

(** Both the public argument moves and the private prologue end at
    a label. Only the instructions before that label consult the router. *)
Lemma entry_segment c post last start
    (exit_at : forall dst m v j, OpenLocated.open_lreachable OutsideStep ge lo start m ->
      post dst m v -> destination (output_lines os) last dst j ->
      cuts os md j = true /\ region_post (lc_mem start) (rep os md current_entry) c m j v)
    lines pc l u : Forall local_line lines -> lreachable ge lo start l ->
  placed_at (output_lines os) pc lines -> (pc + List.length lines)%nat = last ->
  (forall j, (pc < j < last)%nat -> cuts os md j = false) ->
  fragment result a c ge lo post lines pc l u ->
  entry_steps (lc_mem start) c (match lines with [] => cuts os md pc | _ => false end) l pc u.
Proof.
  intros Local Path Here Size Interior Run.
  refine (placed_by route FileCall.owned result ge lo (cuts os md)
    (region_post (lc_mem start) (rep os md current_entry)) c post last start _ lines pc l u (OpenLocated.lift_run _ _ _ _ _ Path) Here Size Interior _).
  - intros dst m v j Reach Out Target. destruct (exit_at dst m v j Reach Out Target) as [Cut State].
    rewrite Cut. now apply local_leaf.
  - apply SelectRun.instruction_fragment_lift; [|exact Run]. eapply Forall_impl; [|exact Local].
    intros [| |op suf args|] HereLine; try exact I. intro state. now apply (ordinary_here route).
Qed.

Lemma nested_space c s f cs st b m fuel pl rc u ls :
  let l := entry_state f st b cs m fuel in
  SelectRuntime.ready w md c -> SelectRuntime.nested md ->
  SelectLocalState.body_credit w md c s f cs ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc -> chain md (call_machine c) cs s u ls ->
  SelectRetained.resident w md c l u -> program_ok md ge -> reached md ge c l ->
  balance w borrowed c (lc_frame l) cs m ->
  SelectLocalSpace.room (SelectLocalState.local_cursor (fst (SelectRuntime.local_space w)) cs,
    snd (SelectRuntime.local_space w)) m (SelectLocalState.cost f).
Proof.
  intros l Ready Nested Credit P R Chain (K & ro & arrays & _ & _ & _ & [nodes [Wait _]] & _)
    (Valid & Plain & Reads & Env) Path Bank.
  specialize (Credit Nested pl rc P R). unfold SelectLocalState.paid_end in Credit.
  pose proof (SelectReserved.older_names _ _ _ _ _ Valid Plain Reads Env Ready Path) as Names.
  pose proof (SelectRest.older_cells w md K m ro u cs _ s ls nodes Chain Wait Names) as Older.
  pose proof (SelectRuntime.initial_locals _ _ _ Ready) as Init.
  pose proof (SelectRuntime.local_high _ _ _ Init Nested) as High.
  pose proof (SelectRuntime.local_stable _ _ _ Init (or_intror Nested)) as Stable.
  pose proof (SelectRuntime.nested_room _ _ _ Init Nested) as Room.
  assert (Base : SelectBank.base_spare w c (SelectLocalStart.pending f ++ flat_map (fun p => lf_locals (fst p)) cs) m).
  { unfold balance in Bank. destruct borrowed.
    - intros H S n N Free. apply (Bank H S _ n (Z.le_refl _) N). now destruct (SelectRuntime.local_space w).
    - intros H S n N Free. destruct (proj2 Bank H S n N Free) as (Pos & Mod & End & Bound & Clear).
      repeat split; try assumption. intros x X i r At Life. destruct (Clear x X i r At Life) as [InRow|Outside]; [|now right].
      left. rewrite map_app. apply in_or_app. now left. }
  pose proof (SelectLocalSpace.budget_nonnegative (local_objects (call_function c))).
  destruct (Base High Stable (SelectRuntime.local_credit c) ltac:(unfold SelectRuntime.local_credit; lia) Room)
    as (Pos & Align & End & Top & Free).
  destruct (SelectRest.cursor_bounds (fst (SelectRuntime.local_space w)) cs) as [Low Mod].
  repeat split; try lia. intros x Range i r Found Life.
  destruct (Free x ltac:(lia) i r Found Life) as [Member|Outside]; [|exact Outside].
  rewrite map_app,in_app_iff in Member. destruct Member as [Pending|Saved].
  - unfold SelectLocalStart.pending in Pending. rewrite map_map in Pending. apply in_map_iff in Pending as [z [Bad _]]. discriminate.
  - destruct (Older i Saved) as (Below & e & Bound & At). rewrite At in Found. injection Found as <-. right. cbn. lia.
Qed.

Lemma setup_run_by c inner i f pl rc act b bs st cs fuel v0 g start_regs actual world regs ls srcs checked :
  let s := call_machine inner in let xs := call_arguments inner in
  let l := entry_state f st b cs (call_memory inner) fuel in
  SelectRuntime.honest w rt -> In (Item i f pl rc act) (items md) -> listing os i f pl rc ->
  act = (if has_private_entry (entry_plan f pl) then PrivateEntry else Entry) ->
  current_entry c l (start os (Item i f pl rc act)) v0 ->
  fn_blocks f = b::bs -> b_phis b = [] -> (no_local_objects f || SelectLocalInit.locals_ok f pl rc) = true ->
  SelectLocalState.entry_credit w md c s f cs -> (cs <> [] -> local_objects f <> [] -> SelectRuntime.nested md) ->
  pl_return pl = Plan.Registers -> 0 <= depth rc -> fits_signed S32 (depth rc) = true -> 0 <= stack_words g ->
  free_homes rc (allocated_placement f pl rc) = true ->
  call_function inner = g -> before_setup rt inner start_regs v0 ->
  compute rc g (symbolic_labels (Amd64EmitListing.allocated_tail f pl rc)) (start_image start_regs) (transfers f pl rc) = Some actual ->
  saved_image rc actual = true -> origin_image f rc actual = true ->
  SelectMapEntry.check_entry_slots rc pl actual srcs = true ->
  parameters actual (allocated_placement f pl rc) srcs (root_registers checked) = true ->
  st = seed rt inner actual (allocated_placement f pl rc) srcs (bindings g xs) ->
  loaded (lo_place lo f) (bindings g xs) st ->
  (match cs with
   | [] => inner = c /\ g = f /\ srcs = args_of f /\ checked = bounds (from_plan pl (rc_cx rc))
   | _::_ => fn_params g = Abi.body_params f /\
       (if variadic_func f then SelectRetained.body_sources f else direct_args md f) = srcs /\
       SelectCall.packet_at g xs srcs s /\
       forall K ro, SelectRetained.incoming_roots w md K (call_memory inner) ro v0 (lc_frame l) ->
         SelectRetained.incoming_roots w md K (call_memory inner) ro s (lc_frame l)
   end) ->
  fuel < 0 -> (inner = c \/ SelectStack.borrowed c inner /\ exists pc, line_at a (caller_pc s) = Some pc) ->
  chain md (call_machine c) cs s s ls -> Forall2 (SelectSuspended.caller md rt s) cs ls ->
  callers_linked w (call_machine c) s s -> returns_to w md os a c s f cs -> stack s mod 16 = 8 ->
  s = initial world -> entry_inputs (call_function inner) (initial world) ->
  depth rc + 8 <= Amd64AuditWorld.sp world -> limit (initial world) - stack_slack + 8 <= Amd64AuditWorld.sp world ->
  Amd64AuditWorld.sp world + 8 <= size_modulus S64 -> Amd64AuditWorld.thread world + 24 <= size_modulus S64 ->
  backing (limit (initial world) - stack_slack) world ->
  (limit (initial world) < Amd64AuditWorld.sp world - 8 - depth rc ->
    placed_call (SelectRuntime.function_lower w) (CallBounds (depth rc + 8 + 16) regs) world) ->
  entry_steps (lc_mem l) c false l (start os (Item i f pl rc act)) v0.
Proof.
  intros s xs l Honest X List BodyEntry [Ready Outside Origin Path Replay Map Phase Roots Program StateLocals ReserveSpace]
    Blocks Phis Locals Credit TargetSize Ret Pos Fits Words Free F Setup Run Saves ActualOrigin SlotTest Checked Store Load Args
    Negative Local Chain Callers Links Cont Align Machine Stack Extent Room Top Thread Mapping Place.
  subst s xs. rename srcs into sources.
  destruct (item_facts _ _ X) as (Index & Plain & P & R & MemberItem).
  cbn [index fn lowered context] in Index,Plain,P,R,MemberItem.
  assert (Member : In (IFunc f) md) by (now apply nth_error_In in Index).
  assert (PublicItem : In (Item i f pl rc Entry) (items md)).
  { apply item_origin. exists i,f,pl,rc. repeat split; try assumption. now left. }
  pose proof (SelectRuntime.ready_at _ _ _ Ready) as FileReady.
  assert (Backed : backed c (call_machine inner)) by (intros p H; rewrite <- (proj1 (proj2 (proj1 Setup))); now apply Map).
  pose proof (entry_lines f pl rc Ret) as Lines.
  set (x := Item i f pl rc act) in *.
  set (body := setup_lines rc ++ transfers f pl rc).
  assert (Code : emitted x = body).
  { unfold x. rewrite BodyEntry. destruct (has_private_entry _) eqn:H; cbn [emitted fn action lowered context]; now rewrite ?H,Lines. }
  destruct (transfer_lines _ _ _ _ _ _ Run) as (Forms & _ & No).
  assert (NoCall : resumes os md x = []) by (unfold resumes; rewrite Code; apply No).
  assert (Pm : lo_place lo f = allocated_placement f pl rc).
  { change (function_placement (Abi.module_symbols md) f = allocated_placement f pl rc). unfold function_placement. now rewrite P,R. }
  set (root := match cs with [] => SelectRetained.public_root w inner world | _::_ => SelectPacket.lower_argument g (call_arguments inner) sources end).
  set (mode := match cs with
    | [] => SelectRetained.public_bits w inner
    | _::_ => fun cap lw => exists low, SelectPacket.lower_argument g (call_arguments inner) sources low cap /\ incoming world low = Some lw end).
  assert (Pair : paired world root sources (bindings g (call_arguments inner))).
  { unfold root. destruct cs; [|destruct Args as (_ & _ & Packet & _); now apply Packet].
    destruct Args as (Eq & Same & Src & _). subst inner sources. rewrite <- Same,<- F.
    destruct (SelectRuntime.initial_packet _ _ _ Ready) as (K & ro & Packet).
    exact (SelectRetained.public_pair _ _ _ _ _ (eq_sym Machine) Packet). }
  assert (Sent : delivers rt inner checked root mode).
  { intros loc cap src From Allowed At. unfold root in At. unfold mode. destruct cs.
    - destruct At as (lw & Word & Root). rewrite (location_value rt inner world loc src (eq_sym Machine) From) in Word.
      injection Word as ->. exact Root.
    - exists loc. split; [exact At|now apply location_value]. }
  set (bound := CallBounds (depth rc + 8 + 16) regs).
  assert (Moves : forall u, placed_call (SelectRuntime.function_lower w) bound world ->
    opened rc v0 u -> installs rt rc inner (fun v => origin_set rt f rc (call_machine inner) v /\ frame rc (call_machine inner) v /\
      homes (lo_place lo f) rc (call_machine inner) st v /\
      (installed_bits mode (lo_place lo f) (call_machine inner) st v /\ agrees rt rc inner actual v)) (transfers f pl rc) u).
  { intros u Placed Open. rewrite Store,Pm. rewrite F in Stack.
    refine (install_image rt rc inner f pl actual world u start_regs v0 regs root mode _ _ F (eq_sym Machine) Pos Placed Pair Sent _
      (linked_tail _ _ _ a _ _ _ Built Member Plain P R) Free Run Saves ActualOrigin (origin_address x "c" X (or_introl eq_refl)) Checked Setup Open).
    intros k InK. rewrite Machine. destruct (Stack k InK) as (Nonneg & Bound & Granted).
    split; [exact Nonneg|]. split; [exact Bound|]. intros p Inside. exact (proj2 (Granted p Inside)). }
  destruct (prologue (functions:=SelectRuntime.function_lower w) (result:=result) md inner a ge i f pl rc b bs st cs fuel (start os x) (transfers f pl rc)
    bound v0 world (fun v => installed_bits mode (lo_place lo f) (call_machine inner) st v /\ agrees rt rc inner actual v) Machine Stack Extent Room
    Top Thread Mapping Place P R List Blocks eq_refl Pos Fits (proj1 Setup) Lines Moves)
    as (Label & _ & Steps). rewrite Lines in Steps.
  destruct (first_site os md i f pl rc b bs PublicItem List Blocks) as ([End Begin] & locs & rest & Insts & Empty & Site).
  set (next := at_inst f st (SelectLocalStart.pending f) cs (b_label b) rest (b_jump b) (call_memory inner) (fuel-1)).
  set (lines := body ++ [label (target_name rc b)]).
  set (pre := output_lines (firstn i os) ++ symbol_lines (entry_plan f pl) (rc_cx rc) ++ shim f pl rc).
  assert (Start : start os x = List.length pre).
  { unfold x,pre. rewrite BodyEntry. destruct (has_private_entry _) eqn:H; [reflexivity|].
    unfold shim. rewrite H,app_nil_r. reflexivity. }
  assert (Head : head os i f pl rc = pre ++ body).
  { unfold head,allocated_head,pre,shim,body. rewrite Lines. now rewrite <- !app_assoc. }
  assert (Here : placed_at (output_lines os) (start os x) lines).
  { destruct List as [tail File]. rewrite File,nth_error_app2,Nat.sub_diag in Label by lia.
    destruct (reblocks_lines_acc _ _ [] ++ tail) as [|line more] eqn:E; [discriminate|].
    injection Label as ->. rewrite File,Head, <- app_assoc,Start.
    pose proof (placed_in_piece pre lines more) as H. unfold lines in H. rewrite <- app_assoc in H. exact H. }
  assert (Len : List.length (head os i f pl rc) = (start os x + List.length body)%nat) by (rewrite Head,length_app,Start; reflexivity).
  set (post := fun (last : lconfig) v => last = l /\ mapped v = mapped (call_machine inner) /\
    untouched (call_machine inner) v /\ origin_set rt f rc (call_machine inner) v /\ active md (call_machine inner) l v /\
    (installed_bits mode (lo_place lo f) (call_machine inner) st v /\ agrees rt rc inner actual v) /\ frame_space (SelectRuntime.function_lower w) bound world).
  pose proof (enter ge lo f st b bs cs fuel (call_memory inner) locs rest Negative Blocks Phis Insts Empty) as EntrySteps.
  refine (entry_segment c
    (fun dst last v => dst = None /\ last = next /\ exists prev, post prev v) (S (List.length (head os i f pl rc))) l _ lines
    (start os x) l v0 _ (rt_refl _ _ _) Here _ _ _).
  - intros dst last v j Reach [-> [-> (prev & _ & M & Safe & Installed & Active & [Bits Agrees] & Space)]] Dst.
    change (j = S (List.length (head os i f pl rc))) in Dst. subst j.
    destruct (SelectLocal.setup_chain _ _ _ _ _ _ _ _ Ready Chain Callers Links
      ltac:(rewrite Machine; exact Room) M Safe) as (Older & Parents & Linked & Private).
    split; [exact End|]. split; [reflexivity|]. split; [now apply Site|]. constructor; try assumption.
    + destruct Path as (ticks & init & first & Neg & Starts & Prev). exists ticks,init,first.
      split; [exact Neg|]. split; [exact Starts|eapply append_core; [exact Prev|exact (local_run _ _ _ _ _ EntrySteps)]].
    + exact (replay_local _ _ _ _ _ _ _ Program Ready Replay EntrySteps).
    + intros p H. rewrite M. now apply Backed.
    + apply running; [| |exact Begin].
      { split; [reflexivity|]. split; [intro Absent; change (local_objects f = []) in Absent;
          unfold next,at_inst,SelectLocalStart.pending; now rewrite Absent|].
        split; [change (fuel-1 < 0); lia|intros; discriminate]. }
      exists (call_machine inner). assert (Back : backed inner v) by (intros p _; now rewrite M).
      rewrite <- F in Words. fold sy in P,R. constructor.
      * exact Active.
      * refine (SelectRest.credit_after_check _ _ _ _ _ _ v Credit _).
        intros plan ctx Plan Context. fold sy in Plan,Context. rewrite P in Plan. injection Plan as <-.
        rewrite R in Context. injection Context as <-.
        exact (exit_image rc inner world regs v actual Pos Fits Saves Words Machine Space Back).
      * intros plan ctx Plan Context. change (Abi.lower_function sy f = Some plan) in Plan.
        rewrite P in Plan. injection Plan as <-. change (allocated_context sy f pl = Some ctx) in Context.
        rewrite R in Context. injection Context as <-.
        exact (exit_image rc inner world regs v actual Pos Fits Saves Words Machine Space Back).
      * intros plan ctx temp k d func pm Plan Context Member' Home.
        change (Abi.lower_function sy f = Some plan) in Plan. rewrite P in Plan. injection Plan as <-.
        change (allocated_context sy f pl = Some ctx) in Context. rewrite R in Context. injection Context as <-. subst pm func.
        pose proof (free_at _ _ _ _ _ Free Member' Home) as Test. apply andb_true_iff in Test as [_ Spare].
        exact (spare_ok _ _ _ regs _ _ Spare Words Machine Space Back).
      * now exists ls.
      * exact Linked.
      * exact Cont.
      * exact Align.
      * apply read_at_agree. intros i' I. cbn in I. apply Safe; destruct Mapping as [_ [Apart _]];
          rewrite Machine; unfold tls,stack; fold (Amd64AuditWorld.sp world) (Amd64AuditWorld.thread world); lia.
      * intros plan ctx func Plan Context Framed. change (Abi.lower_function sy f = Some plan) in Plan.
        rewrite P in Plan. injection Plan as <-. change (allocated_context sy f pl = Some ctx) in Context.
        rewrite R in Context. injection Context as <-. exists "c". split; [right; now left|now apply Installed].
    + destruct Setup as [(Bytes & M0 & _) _]. eapply change_roots; [exact Ready|exact Roots|reflexivity|congruence| |reflexivity|reflexivity| |].
      { intros p Ex. rewrite Bytes,M0. now apply Private. }
      { intros K ro Meta Homes pl' rc' P' C' F' y n base obj slotY MemberY Lookup.
        change (lookup y (SelectLocalStart.pending f) = Some (Some base)) in Lookup.
        now rewrite (SelectLocalStart.undeclared f y n MemberY) in Lookup. }
      intros K ro Meta [Inputs _] Waiting InitMeta Scan. split.
      { pose proof Roots as (K0 & ro0 & arrays & Heap & _).
        pose proof (SelectRetained.links_held _ _ _ _ _ _ _ _ (SelectRetained.outside_at _ _ _ _ _ _ _ _ Heap)) as Survive.
        destruct Active as (p & q & Plan & Ctx & Body). change (Abi.lower_function sy f = Some p) in Plan.
        fold sy in P,R. rewrite P in Plan. injection Plan as <-. change (allocated_context sy f pl = Some q) in Ctx.
        rewrite R in Ctx. injection Ctx as <-.
        assert (Back : backed inner v) by (intros p _; now rewrite M).
        rewrite <- F in Words.
        refine (SelectMapActive.install_map w md rt c inner cs ls f pl rc actual v K ro sources (bindings g (call_arguments inner)) (proj1 Program) Ready
          (SelectRuntime.linked_origins _ _ Honest) Backed _ _ Chain Callers _ _ _ M Safe Member P (body_frame _ _ _ _ _ Body)
          (exit_image rc inner world regs v actual Pos Fits Saves Words Machine Space Back) Align Installed _ Agrees SlotTest).
        - intros p o Link. specialize (Survive p o Link). unfold SelectRuntime.same_word,SelectRuntime.word_at,accessible in *.
          now rewrite Bytes,M0 in Survive.
        - intros p H. rewrite <- Bytes,<- M0. now apply InitMeta.
        - pose proof (proj1 (proj2 (SelectStack.chain_bounds _ _ _ _ _ _ Chain))) as Lim.
          change (limit (initial world) - stack_slack + 8 <= stack (initial world)) in Room. rewrite <- Machine in Room. lia.
        - exact (SelectMapLocal.same_words _ _ _ _ _ _ (eq_sym Bytes) (eq_sym M0) Scan).
        - intros p H. rewrite <- Bytes,<- M0. now apply Meta.
        - destruct cs.
          + destruct Args as (Eq & Same & Src & _). subst inner sources. rewrite <- Same,<- F. exact Inputs.
          + destruct Args as (Params & Src & Packet & Direct).
            exact (SelectMapActive.body_values w md K ro (call_machine inner) (call_memory inner) f g (call_arguments inner)
              st (SelectLocalStart.pending f) (Enter (b_label b) None) sources Params Src Packet Load (Direct K ro Inputs)). }
      split.
      * apply SelectRetained.at_cut.
        { intros pm' i' j' Win. eapply (SelectForwardWindow.arrival _ _ _ None Blocks pm' i' j').
          eapply (SelectForwardWindow.block_start f (b_label b) b locs rest); [rewrite Blocks; cbn [find_block]; now rewrite Walk.name_eqb_refl|exact Insts|exact Empty|exact Win]. }
        destruct Active as (plan & ctx & _ & _ & Body).
        pose proof (proj1 (body_frame _ _ _ _ _ Body)) as BP.
        change (SelectRetained.demands w md K (call_memory inner) ro v
          (mkLFrame f st [] None (Exec (b_label b) rest (b_jump b))) (get_reg S64 RBP v) []).
        unfold mode in Bits. destruct cs.
        -- destruct Args as (Eq & Same & _). rewrite <- Same,<- F. eapply SelectRetained.installed_roots; [| |now rewrite F,Same|exact BP].
           ++ now subst inner.
           ++ intros p0 H. rewrite <- Bytes,<- M0. now apply Meta.
        -- intros n [addr cap] Class _ _ Read d Low. rewrite BP.
           assert (T : In (n,Syntax.P) (pm_temps (lo_place lo f))) by (unfold lo,layout_of; now rewrite LocatedNeed.allocated_inventory).
           specialize (Bits n d T Low). pose proof (LocatedLive.lower_read (lo_place lo f) st n addr cap Read) as Cell.
           change (pm_lower (lo_place lo f) n = HSlot d) in Low. rewrite Low in Cell. rewrite Cell in Bits.
           destruct Bits as (low & (nm & primary & ptr & Param & Src & Value & ->) & Word).
           destruct Args as (Params & Srcs & Packet & Direct). apply (Direct K ro) in Inputs. rewrite Params in Param.
           change (SelectRetained.incoming_roots w md K (call_memory inner) ro (call_machine inner) (mkLFrame f st (SelectLocalStart.pending f) None (Enter (b_label b) None))) in Inputs.
           unfold SelectRetained.incoming_roots in Inputs. cbn [lf_fn] in Inputs.
           rewrite Srcs in Inputs.
           destruct (Inputs nm Param) as (a' & low' & p' & lw & Src' & Value' & Word' & Root).
           cbn [lf_fn lc_frame placed fr_fn entry_state] in Src'. rewrite Src in Src'. injection Src' as <- <-.
           assert (Temp : In (nm,Syntax.P) (pm_temps (lo_place lo f))).
           { unfold lo,layout_of. rewrite LocatedNeed.allocated_inventory. unfold function_temps.
             apply in_or_app. left. apply in_map_iff. now exists (Syntax.P,nm). }
           pose proof (Load nm Syntax.P _ Temp Value) as ReadArg.
           change (read_temp (lo_place lo f) st nm Syntax.P = Some (WPtr p')) in Value'.
           pose proof (eq_trans (eq_sym ReadArg) Value') as SamePtr. injection SamePtr as <-.
           unfold incoming,root_word,Amd64AuditWorld.sp in Word,Word'.
           cbn [initial] in Word'. rewrite Machine in Word'. rewrite Word in Word'. injection Word' as <-.
           eapply SelectRetained.home_change; [exact Root|reflexivity|auto|auto|auto|].
           intros z InZ. rewrite <- Bytes,<- M0. now apply Meta.
      * destruct Waiting as (nodes & Wait & Read).
        pose proof (chain_bytes _ _ _ _ _ _ v0 Chain Bytes) as Chain0.
        pose proof (SelectStack.chain_links _ _ _ _ _ _ Chain0) as Seen.
        unfold top_link in Read,Seen. rewrite Bytes in Read.
        rewrite (proj2 (proj2 (SelectStack.chain_bounds _ _ _ _ _ _ Chain))) in Seen.
        rewrite <- (SelectRetained.prefix_unique _ _ _ _ _ Seen Read
          (eq_trans (eq_sym (Forall2_length Callers)) (Forall2_length (SelectRetained.waiting_all_temps _ _ _ _ _ _ _ _ Wait)))) in Wait.
        eapply SelectRetained.waiting_intro; [exact Older|exact Active|].
        eapply SelectRetained.waiting_change; [exact Chain0|exact Wait|reflexivity|apply SelectRetained.same_rows|exact Meta|].
        intros addr Range. rewrite Bytes. apply Safe; [lia|].
        destruct FileReady as [[_ (spec & env & _ & _ & _ & Init0 & (_ & _ & _ & _ & Sep & _) & _)] _].
        change (tls (initial env) + 24 <= limit (initial env) - stack_slack \/ stack (initial env) + 8 <= tls (initial env)) in Sep.
        rewrite <- Init0 in Sep. unfold stack_slack in Sep. destruct (SelectStack.chain_bounds _ _ _ _ _ _ Chain) as (_ & Lim & TLS).
        change (limit (initial world) - stack_slack + 8 <= stack (initial world)) in Room.
        rewrite <- Machine in Room. unfold stack_slack in Room. lia.
    + eapply SelectLocalStart.start_live; [exact Active|exact Blocks|exact Insts|exact Empty|].
      intro Has. destruct (StateLocals Has) as (Outer & SameFn & Mem).
      apply orb_true_iff in Locals as [NoneHere|Layout].
      { unfold no_local_objects in NoneHere. destruct (local_objects f); congruence. }
      split; [exact Outer|]. split; [exact SameFn|]. split.
      { destruct cs as [|caller cs].
        - destruct Args as [Eq [Same _]]. rewrite Eq,Same in F. rewrite Eq. rewrite <- F in Has |- *.
          pose proof (SelectRuntime.local_room _ _ _ (SelectRuntime.initial_locals _ _ _ Ready) Has) as FirstRoom.
          now destruct (SelectRuntime.local_space w).
        - pose proof (TargetSize ltac:(discriminate) Has) as Nested.
          assert (Back : backed inner v) by (intros p _; now rewrite M).
          rewrite <- F in Words.
          refine (nested_space c (call_machine inner) f _ st b _ fuel pl rc v0 ls Ready Nested _ P R
            (chain_bytes _ _ _ _ _ _ v0 Chain (proj1 (proj1 Setup))) Roots Program Path ReserveSpace).
          + refine (SelectRest.credit_after_check _ _ _ _ _ _ v Credit _).
            intros plan ctx Plan Context. unfold sy in P,R. rewrite P in Plan. injection Plan as <-.
            rewrite R in Context. injection Context as <-.
            exact (exit_image rc inner world regs v actual Pos Fits Saves Words Machine Space Back).
          }
      split; [now apply andb_true_iff in Layout as [Once _]|].
      intros plan ctx Plan Context. unfold sy in P,R. rewrite P in Plan. injection Plan as <-.
      rewrite R in Context. injection Context as <-. split; [exact Layout|].
      intros id n Decl. eapply SelectAuxEntry.fresh_name; eassumption || exact (proj1 Program).
  - unfold lines,body. apply Forall_app. split; [|repeat constructor].
    apply Forall_app. split; [repeat constructor; discriminate|eapply local_transfers; exact Run].
  - unfold lines. rewrite length_app. cbn [List.length]. lia.
  - intros j Range. destruct (Nat.eq_dec j (List.length (head os i f pl rc))) as [->|Ne].
    + eapply prologue_label; [exact Built|exact PublicItem|exact Blocks|rewrite <- BodyEntry; exact NoCall].
    + apply (straight _ _ X Code NoCall). lia.
  - apply (through_label a c ge lo post body); [discriminate| | |].
    + unfold body. apply Forall_app. split; [repeat constructor|exact Forms].
    + intros last v [-> _]. exact (local_run _ _ _ _ _ EntrySteps).
    + destruct Local as [->|[Borrow [resume Target]]]; [exact Steps|].
      eapply (SelectCall.nested_fragment LocalExit); eassumption.
Qed.
Theorem entry_run_by : SelectRuntime.honest w rt -> preserving_by w md os a ge borrowed route (result:=result) fam_entry.
Proof.
  intros Honest [i f pl rc act] c l pc u Ok (X & Fn & List & Match) Cut _ Inv.
  assert (Kind : act = Entry \/ act = PrivateEntry) by (destruct act; try discriminate; auto).
  assert (Check : entry_ok f pl rc = true) by (destruct Kind as [-> | ->]; exact Ok).
  destruct (item_facts _ _ X) as (Index & Plain & P & R & MemberItem).
  cbn [index fn lowered context] in Fn,List,Index,Plain,P,R,MemberItem.
  assert (PublicItem : In (Item i f pl rc Entry) (items md)).
  { apply item_origin. exists i,f,pl,rc. repeat split; try assumption. now left. }
  assert (Start : pc = start os (Item i f pl rc act) /\ exists n, lf_at (lc_frame l) = Enter n None).
  { destruct Kind as [-> | ->]; destruct (lf_at _) as [|name [pred|]|]; try contradiction;
      split; [exact (proj1 Match)|eauto|exact (proj1 Match)|eauto]. }
  destruct Start as [Start [name Entered]].
  pose proof Inv as [Ready Outside Origin Path Replay Map Phase Roots Program StateLocals ReserveSpace].
  destruct Phase as [inner fr st cs fuel pc v0 Fr Load Seed Incoming (other & Other & Same & Before)|l pc u (_ & _ & _ & Block) State _|l pc u r d Resume _ _|inner g first st cs fuel pc v0 (_ & _ & Var & _)].
  4: { change (g = f) in Fn. subst g. destruct (entry_spec _ _ _ Check) as (_ & _ & _ & _ & _ & _ & _ & _ & Fixed & _). congruence. }
  2: { now elim (Block name None Entered). }
  2: { subst pc. now elim (fresh_cut _ X). }
  subst pc.
  assert (Eq : Item i f pl rc act = other).
  { pose proof (entry_nonempty (Item i f pl rc act) Kind).
    assert (K : action other = Entry \/ action other = PrivateEntry) by (destruct (action other); contradiction || auto).
    pose proof (entry_nonempty other K). destruct (file_apart os md _ _ Built X Other) as [Eq|[A|A]];
      unfold finish in *; assumption || lia. }
  subst other. cbn [action fn lowered context] in Before.
  assert (F : call_function inner = f).
  { unfold call_frame in Fr. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks _) as [|b bs]; [discriminate|].
    injection Fr as <-. exact Fn. }
  pose proof (SelectRuntime.ready_at _ _ _ Ready) as FileReady.
  destruct (entry_spec _ _ _ Check) as (b & bs & im & Blocks & Phis & Locals & Ret & [rs Shim] & Var & Pos & Fits & Words & Free & Image & Saved & OriginTest & PublicSlots & Params).
  assert (LenArgs : List.length (call_arguments inner) = List.length (fn_params f)).
  { rewrite <- F. destruct (proj2 Incoming) as [(-> & _)|(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Len)]; [|exact Len].
    symmetry. exact (Forall2_length (proj1 (proj2 FileReady))). }
  assert (First : call_frame f (call_arguments inner) = Some (Semantics.mkFrame f (bindings f (call_arguments inner)) (SelectLocalStart.pending f) None (Enter (b_label b) None))).
  { unfold call_frame. rewrite Blocks,Var,<- LenArgs,Nat.ltb_irrefl,firstn_all. reflexivity. }
  rewrite F,First in Fr. injection Fr as <-.
  assert (Spec : function_interface sy f = Some (from_plan pl (rc_cx rc))).
  { unfold function_interface,selected_emitter,sy. rewrite P,Ret,R. reflexivity. }
  assert (Member : In (IFunc f) md) by (now apply nth_error_In in Index).
  assert (BodyEntry : act = (if has_private_entry (entry_plan f pl) then PrivateEntry else Entry) \/
    (act = Entry /\ has_private_entry (entry_plan f pl) = true)).
  { destruct (has_private_entry (entry_plan f pl)) eqn:H; destruct Kind as [-> | ->]; auto.
    unfold function_items in MemberItem. cbn zeta in MemberItem. rewrite H in MemberItem.
    destruct MemberItem as [Bad|Rest]; [discriminate|]. apply numbered_in in Rest as (n & eb & _ & Rest).
    apply in_app_iff in Rest as [Lab|More].
    - destruct (targeted _ _); [destruct Lab as [Bad|[]]; discriminate|contradiction].
    - apply in_app_iff in More as [Ops|[Bad|[]]]; [|discriminate].
      apply numbered_in in Ops as (k & op & _ & [Bad|[]]). discriminate. }
  destruct BodyEntry as [BodyEntry|[-> Private]].
  2: { destruct Before as [-> Outer].
       set (x := Item i f pl rc Entry) in *.
       set (y := Item i f pl rc PrivateEntry).
       assert (Y : In y (items md)).
       { apply item_origin. exists i,f,pl,rc. repeat split; try assumption. right. apply in_or_app. left. rewrite Private. now left. }
       assert (Code : emitted x = shim f pl rc) by (cbn [x emitted action fn lowered context]; now rewrite Private).
       assert (Next : (start os x + List.length (shim f pl rc))%nat = start os y).
       { cbn [x y start index fn lowered context action]. rewrite !length_app. lia. }
       assert (Here : placed_at (output_lines os) (start os x) (shim f pl rc)).
       { destruct List as [tail File]. unfold head in File. change (allocated_head f pl rc) with
           (symbol_lines (entry_plan f pl) (rc_cx rc) ++ shim f pl rc ++ rentry_lines rc (entry_plan f pl)) in File.
         rewrite File, <- !app_assoc,app_assoc. apply placed_in_piece. }
       destruct (Outer Private) as [(-> & -> & ->)|[Nested Only]].
       2: { rewrite Only in Next,Here. specialize (Here 0%nat _ eq_refl). rewrite Nat.add_0_r in Here.
            cbn [List.length] in Next. rewrite Nat.add_1_r in Next.
            eapply routed_skip; [exact Here|]. rewrite Next,(cut_member os md y _ Y (or_introl eq_refl)).
            apply local_leaf. split; [reflexivity|]. split.
            - exists y. split; [exact Y|]. split; [reflexivity|]. split; [exact List|]. split; [reflexivity|now exists b,bs].
            - constructor; try assumption. apply arriving; try assumption; [now rewrite F,First|].
              exists y. split; [exact Y|]. split; [reflexivity|]. destruct cs; [contradiction|].
              unfold before_setup,same_base. repeat split; reflexivity. }
       pose proof FileReady as [(_ & spec & world & Iface & _ & _ & Machine & (_ & (K & _ & _ & Stack & _) & _) & _) _].
       rewrite F in Iface. fold sy in Iface. rewrite Spec in Iface. injection Iface as <-.
       assert (No : resumes os md x = []) by (unfold resumes; rewrite Code; exact (shim_no_calls _ _ _ _ Shim _ _ _)).
       pose proof Shim as S0. rewrite <- F in S0 at 1.
       set (l := mkLConfig (placed (Semantics.mkFrame f (bindings f (call_arguments c)) (SelectLocalStart.pending f) None (Enter (b_label b) None)) st) [] (call_memory c) (-1)).
       pose proof (shim_correct (result:=result) rt c a ge lo l _ Original rs (start os x) (call_machine c)
         ltac:(rewrite Machine; exact (admitted_inputs _ _ _ Stack))
         ltac:(repeat split; reflexivity) S0) as Steps.
       pose proof (entry_segment c
         (fun dst next v => dst = None /\ next = l /\ before_setup rt c rs v) (start os y) l) as Bridge.
       assert (Exit : forall dst last v j, OpenLocated.open_lreachable OutsideStep ge lo l last -> dst = None /\ last = l /\ before_setup rt c rs v ->
         destination (output_lines os) (start os y) dst j -> cuts os md j = true /\ region_post (lc_mem l) (rep os md current_entry) c last j v).
       { intros dst last v j _ [-> [-> Setup]] Dst. change (j = start os y) in Dst. subst j. split.
         { apply existsb_exists. exists y. split; [assumption|]. cbn [existsb]. now rewrite Nat.eqb_refl. }
         split; [reflexivity|]. split.
         + exists y. split; [exact Y|]. split; [reflexivity|]. split; [exact List|]. split; [reflexivity|now exists b,bs].
         + constructor; try assumption.
           * intros p _. now rewrite (proj1 (proj2 (proj1 Setup))).
           * apply arriving; try assumption; [now rewrite F,(call_start _ _ _ _ _ FileReady F Blocks Var)|].
             exists y. split; [exact Y|]. split; [reflexivity|]. now exists rs.
           * destruct Setup as [(Bytes & M & _ & BP & _) _]. eapply register_roots; try eassumption. intros; now left. }
       specialize (Bridge Exit (shim f pl rc) _ _ _ (local_shim _ _ _ _ Shim) (rt_refl _ _ _) Here Next ltac:(rewrite <- Next; exact (straight _ _ X Code No)) Steps).
       pose proof (entry_nonempty x (or_introl eq_refl)) as NE. rewrite Code in NE.
       destruct (shim f pl rc); [inversion NE|exact Bridge]. }
  set (start_regs := match cs with [] => rs | _::_ => Original end).
  assert (Setup : before_setup rt inner start_regs v0).
  { destruct Kind as [-> | ->].
    - destruct Before as [-> _]. destruct (has_private_entry _) eqn:E; [discriminate|]. unfold shim in Shim. rewrite E in Shim.
      injection Shim as <-. unfold start_regs. destruct cs; repeat split; reflexivity.
    - unfold start_regs. destruct cs; [|exact Before].
      destruct Before as [rs' [Eq A]]. rewrite Shim in Eq. now injection Eq as <-. }
  assert (Backed : backed c (call_machine inner)) by (intros p H; rewrite <- (proj1 (proj2 (proj1 Setup))); now apply Map).
  destruct (SelectLocal.entry_domain _ _ _ a _ _ _ _ _ _ rc Ready Incoming Backed F R P Spec Pos)
    as (Negative & Local & (ls & Chain & Callers) & Links & Cont & Align & world & regs & Machine & Stack & Args & Extent & Room & Top & Thread & Mapping & Place).
  rewrite <- F in Stack.
  assert (Pm : lo_place lo f = allocated_placement f pl rc).
  { change (function_placement (Abi.module_symbols md) f = allocated_placement f pl rc). unfold function_placement. now rewrite P,R. }
  set (sources := match cs with [] => args_of f | _::_ => direct_args md f end).
  set (checked := match cs with [] => bounds (from_plan pl (rc_cx rc))
    | _::_ => CallBounds (depth rc + 24) (RSI :: RAX :: incoming_registers pl) end).
  assert (ImageAt : exists actual,
    compute rc f (symbolic_labels (Amd64EmitListing.allocated_tail f pl rc)) (start_image start_regs) (transfers f pl rc) = Some actual /\
    saved_image rc actual = true /\ origin_image f rc actual = true /\
    SelectMapEntry.check_entry_slots rc pl actual sources = true /\
    parameters actual (allocated_placement f pl rc) sources (root_registers checked) = true /\
    st = seed rt inner actual (allocated_placement f pl rc) sources (bindings f (call_arguments inner))).
  { unfold start_regs,sources,checked. destruct cs.
    - unfold initial_store in Seed. rewrite F,P,R,Image in Seed. unfold final_image in Image. rewrite Shim in Image. exists im. repeat split; assumption.
    - destruct Seed as (pl0 & rc0 & actual & Lower & Alloc & I & CheckAt & Store).
      rewrite F,P in Lower. injection Lower as <-. rewrite F,R in Alloc. injection Alloc as <-.
      rewrite F in I,CheckAt,Store. unfold direct_check in CheckAt. rewrite !andb_true_iff in CheckAt.
      exists actual. split; [exact I|]. split; [apply CheckAt|]. split; [apply CheckAt|]. split; [apply CheckAt|]. split; [apply CheckAt|exact Store]. }
  destruct ImageAt as (actual & Run & Saves & ActualOrigin & SlotTest & Checked & Store).
  rewrite F in Load.
  refine (setup_run_by c inner i f pl rc act b bs st cs fuel v0 f start_regs actual world regs ls sources checked
    Honest X List BodyEntry Inv Blocks Phis Locals ltac:(rewrite <- F; exact (proj1 Incoming)) _ Ret Pos Fits Words Free F Setup Run Saves ActualOrigin SlotTest Checked
    Store Load _ Negative Local Chain Callers Links Cont Align Machine Stack Extent Room Top Thread Mapping Place).
  { intros Nonempty Has. destruct (proj1 (StateLocals Has) Nonempty) as [Bad|(_ & Nested & Paid)].
    - change (variadic_func f = true) in Bad. congruence.
    - exact Nested. }
  unfold sources,checked. destruct cs; [now repeat split|].
  rewrite Var,(SelectRetained.fixed_body_params _ Var). split; [reflexivity|]. split; [reflexivity|].
  split; [exact Args|]. intros K ro. apply (proj1 (SelectGenericStack.setup_roots rt inner v0 w md K _ ro _ Setup)).
Qed.
Theorem body_run_by : SelectRuntime.honest w rt -> preserving_by w md os a ge borrowed route (result:=result) fam_body.
Proof.
  intros Honest [i f pl rc act] c l pc u Ok (X & Fn & List & Match) Cut _ Inv.
  assert (Kind : act = Entry \/ act = PrivateEntry) by (destruct act; try discriminate; auto).
  assert (Check : SelectBodyEntry.body_ok f pl rc = true) by (destruct Kind as [-> | ->]; exact Ok).
  destruct (item_facts _ _ X) as (Index & Plain & P & R & MemberItem).
  cbn [index fn lowered context] in Fn,List,Index,Plain,P,R,MemberItem.
  assert (PublicItem : In (Item i f pl rc Entry) (items md)).
  { apply item_origin. exists i,f,pl,rc. repeat split; try assumption. now left. }
  assert (Start : pc = start os (Item i f pl rc act) /\ exists n, lf_at (lc_frame l) = Enter n None).
  { destruct Kind as [-> | ->]; destruct (lf_at _) as [|name [pred|]|]; try contradiction;
      split; [exact (proj1 Match)|eauto|exact (proj1 Match)|eauto]. }
  destruct Start as [Start [name Entered]].
  pose proof Inv as [Ready Outside Origin Path Replay Map Phase Roots Program StateLocals ReserveSpace].
  destruct (SelectBodyEntry.body_spec _ _ _ Check) as (b & bs & im & rs & Blocks & Phis & [Layout TargetSize] & Ret & Image & Shim & Var & Pos & Fits & Words & Free & Saved & OriginTest & Slots & Params & Stable).
  destruct Phase as [inner fr st cs fuel pc v0 Fr Load Seed Incoming Before|l pc u (_ & _ & _ & Block) State _|l pc u r d Resume _ _|inner g first st cs fuel pc v0 Promotion].
  { unfold call_frame in Fr. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks _) as [|h tl]; [discriminate|].
    injection Fr as <-. change (call_function inner = f) in Fn. rewrite Fn,Var in Entered. discriminate. }
  { now elim (Block name None Entered). }
  { subst pc. now elim (fresh_cut _ X). }
  change (g = f) in Fn. subst g. subst pc.
  destruct Promotion as (Credit & F & _ & Nonempty & Negative & [tail First] & Nested & Typed & Load & Packet & Borrow & [ls [Chain Callers]] & Links & Cont & Room & Align & Inputs & other & actual & Other & _ & Same & Extent & Img & Store & Before).
  rewrite Blocks in First. injection First as <- <-.
  assert (Eq : Item i f pl rc act = other).
  { pose proof (entry_nonempty (Item i f pl rc act) Kind).
    assert (K : action other = Entry \/ action other = PrivateEntry) by (destruct Before as [[E _]|[E _]]; auto).
    pose proof (entry_nonempty other K). destruct (file_apart os md _ _ Built X Other) as [Eq|[A|A]];
      unfold finish in *; assumption || lia. }
  subst other. cbn [action fn lowered context] in Before,Img,Extent.
  rewrite Image in Img. injection Img as <-.
  pose proof (SelectRuntime.ready_at _ _ _ Ready) as FileReady.
  assert (Backed : backed c (call_machine inner)).
  { destruct Before as [[_ ->]|[_ [r [_ Before]]]]; [exact Map|].
    intros p H. rewrite <- (proj1 (proj2 (proj1 Before))). now apply Map. }
  assert (Stack : entry_inputs (call_function inner) (call_machine inner)).
  { eapply SelectLocal.borrowed_inputs; [exact FileReady|exact (SelectRuntime.initial_cc _ _ _ Ready)|exact Chain|exact Backed|exact Borrow|now rewrite F]. }
  destruct (SelectBodyEntry.nested_pc _ _ _ _ _ _ _ _ _ Cont Nonempty) as [resume Target].
  assert (BodyEntry : act = (if has_private_entry (entry_plan f pl) then PrivateEntry else Entry) \/
    (act = Entry /\ has_private_entry (entry_plan f pl) = true)).
  { destruct (has_private_entry (entry_plan f pl)) eqn:H; destruct Kind as [-> | ->]; auto.
    unfold function_items in MemberItem. cbn zeta in MemberItem. rewrite H in MemberItem.
    destruct MemberItem as [Bad|Rest]; [discriminate|]. apply numbered_in in Rest as (n & eb & _ & Rest).
    apply in_app_iff in Rest as [Lab|More].
    - destruct (targeted _ _); [destruct Lab as [Bad|[]]; discriminate|contradiction].
    - apply in_app_iff in More as [Ops|[Bad|[]]]; [|discriminate].
      apply numbered_in in Ops as (k & op & _ & [Bad|[]]). discriminate. }
  destruct BodyEntry as [BodyEntry|[-> Private]].
  2: { destruct Before as [[_ ->]|[Bad _]]; [|discriminate].
       set (x := Item i f pl rc Entry) in *.
       set (y := Item i f pl rc PrivateEntry).
       assert (Y : In y (items md)).
       { apply item_origin. exists i,f,pl,rc. repeat split; try assumption. right. apply in_or_app. left. rewrite Private. now left. }
       assert (Code : emitted x = shim f pl rc) by (cbn [x emitted action fn lowered context]; now rewrite Private).
       assert (Next : (start os x + List.length (shim f pl rc))%nat = start os y).
       { cbn [x y start index fn lowered context action]. rewrite !length_app. lia. }
       assert (Here : placed_at (output_lines os) (start os x) (shim f pl rc)).
       { destruct List as [tail File]. unfold head in File. change (allocated_head f pl rc) with
           (symbol_lines (entry_plan f pl) (rc_cx rc) ++ shim f pl rc ++ rentry_lines rc (entry_plan f pl)) in File.
         rewrite File, <- !app_assoc,app_assoc. apply placed_in_piece. }
       assert (No : resumes os md x = []) by (unfold resumes; rewrite Code; exact (shim_no_calls _ _ _ _ Shim _ _ _)).
       pose proof Shim as S0. rewrite <- F in S0 at 1.
       set (l := entry_state f st b cs (call_memory inner) fuel) in *.
       pose proof (shim_correct (result:=result) rt inner a ge lo l _ Original rs (start os x) (call_machine inner)
         Stack ltac:(repeat split; reflexivity) S0) as Local.
       pose proof (SelectCall.nested_fragment LocalExit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Chain Borrow Target Local) as Steps.
       pose proof (entry_segment c
         (fun dst next v => dst = None /\ next = l /\ before_setup rt inner rs v) (start os y) l) as Bridge.
       assert (Exit : forall dst last v j, OpenLocated.open_lreachable OutsideStep ge lo l last -> dst = None /\ last = l /\ before_setup rt inner rs v ->
         destination (output_lines os) (start os y) dst j -> cuts os md j = true /\ region_post (lc_mem l) (rep os md current_entry) c last j v).
       { intros dst last v j _ [-> [-> Setup]] Dst. change (j = start os y) in Dst. subst j. split.
         { apply existsb_exists. exists y. split; [assumption|]. cbn [existsb]. now rewrite Nat.eqb_refl. }
         split; [reflexivity|]. split.
         + exists y. split; [exact Y|]. split; [reflexivity|]. split; [exact List|]. split; [reflexivity|now exists b,bs].
         + constructor; try assumption.
           * intros p H. rewrite (proj1 (proj2 (proj1 Setup))). now apply Backed.
           * apply promoted with (inner:=inner). unfold promoted_entry. cbn zeta.
             split; [exact Credit|]. split; [exact F|]. split; [exact Var|]. split; [assumption|]. split; [assumption|]. split; [eauto|].
             split; [exact Nested|]. split; [exact Typed|]. split; [exact Load|]. split; [exact Packet|].
             split; [exact Borrow|]. split; [now exists ls|]. split; [exact Links|]. split; [exact Cont|].
             split; [exact Room|]. split; [exact Align|]. split; [exact Inputs|].
             exists y,im. split; [exact Y|]. split; [reflexivity|]. split; [reflexivity|].
             split; [exact Extent|]. split; [exact Image|]. split; [exact Store|]. right. split; [reflexivity|now exists rs].
           * pose proof Setup as [(Bytes & M & _ & BP & _) _]. eapply register_roots; try eassumption.
             intros label _. right. unfold l,entry_state. cbn [lc_frame lc_mem].
             intros K ro. exact (SelectBodyShim.preserve _ _ _ _ _ _ _ _ _ _ _ _ Var Setup Stable). }
       specialize (Bridge Exit _ _ _ _ (local_shim _ _ _ _ Shim) (rt_refl _ _ _) Here Next ltac:(rewrite <- Next; exact (straight _ _ X Code No)) Steps).
       pose proof (entry_nonempty x (or_introl eq_refl)) as NE. rewrite Code in NE.
       destruct (shim f pl rc); [inversion NE|exact Bridge]. }
  assert (Setup : before_setup rt inner rs v0).
  { destruct Before as [[-> ->]|[_ [r [Eq Before]]]].
    - destruct (has_private_entry _) eqn:E; [discriminate|]. unfold shim in Shim. rewrite E in Shim.
      injection Shim as <-. repeat split; reflexivity.
    - rewrite Shim in Eq. now injection Eq as <-. }
  set (world := World (call_machine inner) (call_memory inner) (fun _ => false) (fun _ => CNone)).
  destruct (SelectLocal.nested_placement _ _ _ _ _ world rc FileReady Chain eq_refl Backed Pos Extent Room Align)
    as (Size & Space & Top & Thread & Mapping & Place).
  unfold body_image in Image. rewrite Shim in Image.
  assert (Pm : lo_place lo f = allocated_placement f pl rc).
  { change (function_placement (Abi.module_symbols md) f = allocated_placement f pl rc). unfold function_placement. now rewrite P,R. }
  fold lo in Store. rewrite Pm in Store.
  refine (setup_run_by c inner i f pl rc act b bs st cs fuel v0 (private_body f) rs im world [] ls (SelectRetained.body_sources f)
    (CallBounds (depth rc + 24) (incoming_registers pl)) Honest X List BodyEntry Inv Blocks Phis Layout Credit _ Ret Pos Fits Words Free F Setup Image Saved OriginTest Slots Params
    Store Load _ Negative (or_intror (conj Borrow (ex_intro _ resume Target))) Chain Callers Links Cont Align eq_refl Stack Size Space Top Thread Mapping Place).
  - intros _ Has. now apply Nested.
  - destruct cs; [contradiction|]. rewrite Var. split; [reflexivity|]. split; [reflexivity|]. split; [exact Packet|].
    unfold entry_state. cbn [lc_frame]. intros K ro. eapply SelectBodyShim.recover; eassumption.
Qed.
End EntryRoute.

Theorem entry_run : SelectRuntime.honest w rt -> preserving w md os a ge borrowed hs (result:=SelectFileExit.file_result OutsideStep w ge) fam_entry.
Proof. exact (entry_run_by (SelectFileExit.local_result OutsideStep w ge) (FileRun a hs)). Qed.

Theorem body_run : SelectRuntime.honest w rt -> preserving w md os a ge borrowed hs (result:=SelectFileExit.file_result OutsideStep w ge) fam_body.
Proof. exact (body_run_by (SelectFileExit.local_result OutsideStep w ge) (FileRun a hs)). Qed.

Lemma exit_spec x : fam_return x = true -> exists n eb p, action x = Terminator n eb /\
  eb_jump eb = EJumpPlain p /\ (exit_ok x p || wide_exit x p) = true.
Proof.
  unfold fam_return. repeat match goal with |- context [match ?t with _ => _ end] =>
    destruct t eqn:?; try discriminate end. intro H.
  do 3 eexists. repeat split; eauto.
Qed.

Lemma exit_jump x r p j q : q = Abi.lower_jump r p j -> exit_ok x q = true ->
  (q = PReturnVoid Plan.Registers /\ j = JRetVoid) \/
  (exists src, q = PReturnValue (RClass P) src Plan.Registers /\ j = JRet src /\
    fn_ret (fn x) = RClass P /\ pointer_source x src = true) \/
  exists (half : bool) src, let k := if half then W else L in
    q = PReturnValue (RClass k) src Plan.Registers /\ j = JRet src /\ fn_ret (fn x) = RClass k /\
    integer_source x k src = true.
Proof.
  intros ->. destruct j; try discriminate; destruct r,p; cbn [Abi.lower_jump];
    repeat match goal with |- context [if ?t then _ else _] => destruct t end; try discriminate;
    try solve [intros; now left].
  all: unfold exit_ok; destruct k; try discriminate; destruct (fn_ret _) as [t| | |]; try discriminate;
    destruct t; try discriminate; intro Ok; right;
    first [left; eexists; repeat split; exact Ok|right; exists true; eexists; repeat split; exact Ok|
      right; exists false; eexists; repeat split; exact Ok].
Qed.

Lemma wide_jump x r p j q : q = Abi.lower_jump r p j -> wide_exit x q = true ->
  (exists (half : bool) src, let k := if half then Single else Double in
    q = PReturnValue (RClass k) src Plan.Registers /\ j = JRet src /\ fn_ret (fn x) = RClass k /\
    word_input x k src = true) \/
  (exists v z k h, (q = PReturnTyped [k;h] [v;z] \/ (q = PReturnRegisters [v;z] /\ k = L /\ h = L)) /\
    j = JRets [v;z] /\ fn_ret (fn x) = RTuple [k;h] /\
    SelectNumericReturn.numeric k = true /\ SelectNumericReturn.numeric h = true /\
    word_input x k v = true /\ word_input x h z = true) \/
  exists front half src z, let k := SelectPointerLane.kind half in
    q = PReturnTyped (SelectPointerLane.order front P k) (SelectPointerLane.order front src z) /\
    j = JRets (SelectPointerLane.order front src z) /\ fn_ret (fn x) = RTuple (SelectPointerLane.order front P k) /\
    pointer_source x src = true /\ word_input x k z = true.
Proof.
  intros ->. destruct j; try discriminate; destruct r,p; cbn [Abi.lower_jump];
    repeat match goal with |- context [if ?t then _ else _] => destruct t end; try discriminate.
  all: unfold wide_exit; repeat match goal with |- (match ?t with _ => _ end = true -> _) => destruct t; try discriminate end.
  all: intro Ok; try solve [left; exists true; eexists; repeat split; exact Ok|
    left; exists false; eexists; repeat split; exact Ok].
  all: right; rewrite !andb_true_iff in Ok.
  all: try solve [left; do 2 eexists; exists L,L; split; [right; now repeat split|]; repeat split; tauto].
  destruct Ok as [[E F] Ok]. apply Interval.class_eqb_true in E,F. subst. apply orb_true_iff in Ok as [Ok|Ok].
  - left. rewrite !andb_true_iff in Ok. do 4 eexists. split; [now left|]. repeat split; tauto.
  - right. unfold pointer_lane in Ok. repeat match goal with Ok : match ?t with _ => _ end = true |- _ => destruct t end;
      try discriminate; apply andb_true_iff in Ok as [Ptr Float];
      first [exists true,true; do 2 eexists; repeat split; assumption|
        exists true,false; do 2 eexists; repeat split; assumption|
        exists false,true; do 2 eexists; repeat split; assumption|
        exists false,false; do 2 eexists; repeat split; assumption].
Qed.

(** A register return cannot have a saved buffer. The two words of a
    pointer fit when the other result uses a floating register. *)
Lemma register_cases x r p j q {A B C : Prop} {outer base lf pd cs prior} :
  q = Abi.lower_jump r p j -> (exit_ok x q = true \/ wide_exit x q = true) ->
  A \/ B \/ C \/ buffered_case w md os a outer base (fn x) lf pd cs prior -> A \/ B \/ C.
Proof.
  intros J Form [H|[H|[H|(n & Buf & _)]]]; [now left|right; now left|right; now right|].
  destruct Form as [Ok|Wide].
  - destruct (exit_jump _ _ _ _ _ J Ok) as [[-> _]|[(src & _ & _ & Ty & _)|(half & src & _ & _ & Ty & _)]].
    + unfold exit_ok in Ok. destruct (fn_ret (fn x)); discriminate.
    + rewrite Ty in Buf. discriminate.
    + rewrite Ty in Buf. destruct half; discriminate.
  - destruct (wide_jump _ _ _ _ _ J Wide) as [(half & src & _ & _ & Ty & _)|
      [(v & z & k & h & _ & _ & Ty & K & H & _)|(front & half & src & z & _ & _ & Ty & _)]];
      rewrite Ty in Buf.
    + destruct half; discriminate.
    + destruct k,h; discriminate.
    + destruct front,half; discriminate.
Qed.

Lemma reg_at x n r : pm_home (placement_of x) n = HReg r -> nm_find n (rc_reg (context x)) = Some r.
Proof.
  cbn [placement_of allocated_placement pm_home]. unfold temp_home,key_pm_loc.
  destruct (has_home _ _ _); [|discriminate]. destruct (nm_find _ _); [congruence|].
  destruct (slot _ _); discriminate.
Qed.

Lemma spill_at x n d : pm_home (placement_of x) n = HSlot d -> nm_find n (rc_reg (context x)) = None /\
  slot (rc_cx (context x)) (KTmp n) = Some d.
Proof.
  cbn [placement_of allocated_placement pm_home]. unfold temp_home,key_pm_loc.
  destruct (has_home _ _ _); [|discriminate]. destruct (nm_find _ _); [discriminate|].
  destruct (slot _ _); [injection 1 as ->; auto|discriminate].
Qed.

Lemma lower_at x n : root_slot x n = true -> exists d,
  slot (rc_cx (context x)) (KLower (KTmp n)) = Some d /\ pm_lower (placement_of x) n = HSlot d.
Proof.
  unfold root_slot. cbn [placement_of allocated_placement pm_lower]. unfold lower_home.
  destruct (has_home _ _ _); [|discriminate]. destruct (slot _ _) as [d|]; [|discriminate]. now exists d.
Qed.

Lemma word_member x n k : word_input x k (Tmp n) = true -> In (n,k) (pm_temps (placement_of x)).
Proof.
  unfold word_input,register_input,spilled. intro Input.
  assert (Test : has_temp x n k = true) by (destruct (pm_home _ _), (has_temp _ _ _); reflexivity || discriminate).
  unfold has_temp in Test. apply existsb_exists in Test as ([t cls] & Member & Test). apply andb_true_iff in Test as [N K].
  cbn [fst snd] in N,K. apply name_eqb_true in N. subst t.
  assert (cls = k) by (destruct cls,k; discriminate || reflexivity). now subst cls.
Qed.

Hypothesis Typed : forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands lo l.

Lemma scalar_at x entry st locals cs b rest j m fuel u (half : bool) k src :
  let l := at_inst (fn x) st locals cs b rest j m fuel in
  class_half k = Some half -> In x (items md) -> word_input x k src = true ->
  (forall n d, src = Tmp n -> In (n,k) (pm_temps (placement_of x)) -> pm_home (placement_of x) n = HSlot d ->
    slot_ok (context x) entry u d) ->
  (forall n, src = Tmp n -> In n (next_uses (lf_at (lc_frame l)))) ->
  active md entry l u -> located_operands lo l ->
  exists z, input_word half (context x) entry u (view (lo_place lo (fn x)) st) src z.
Proof.
  intros l Width X Input Slot Use (pl & rc & Plan & Ctx & Body) Reads.
  destruct src as [n|z|]; [|exists z; reflexivity|discriminate].
  destruct (item_facts _ _ X) as (_ & _ & P & R & _).
  change (Abi.lower_function (Abi.module_symbols md) (fn x) = Some pl) in Plan. rewrite P in Plan. injection Plan as <-.
  change (allocated_context (Abi.module_symbols md) (fn x) (lowered x) = Some rc) in Ctx.
  rewrite R in Ctx. injection Ctx as <-.
  assert (Pm : function_placement (Abi.module_symbols md) (fn x) = placement_of x) by (unfold function_placement; now rewrite P,R).
  pose proof (word_member _ _ _ Input) as Member. unfold word_input,register_input,spilled in Input.
  change (located_operands lo (at_inst (fn x) st locals cs b rest j m fuel)) in Reads.
  assert (At : lo_place lo (fn x) = placement_of x) by exact Pm.
  specialize (Reads n k (Use n eq_refl)). cbn [at_inst lc_frame lf_fn lf_store] in Reads. rewrite At in Reads |- *.
  destruct (Reads Member) as (v & Lookup & Read & _).
  pose proof (body_homes _ _ _ _ _ Body) as Homes.
  cbn [l at_inst lc_frame lf_fn lf_store] in Homes. rewrite Pm in Homes.
  specialize (Homes n k _ Member (or_introl eq_refl)).
  assert (Kind : SelectLet.scalar_class k) by (unfold SelectLet.scalar_class; destruct k; discriminate || auto).
  pose proof (fun z => SelectLet.scalar_read _ _ _ _ _ z Kind Read) as Decode.
  assert (Value : forall z, v = WInt (integer_bits k z) -> forall g,
      value_x g (view (placement_of x) st) (if half then W else L) (Tmp n) = Some (WInt (wrap (width half) z))).
  { intros z Eq g. unfold value_x. rewrite Lookup,Eq. destruct k,half; try discriminate; try reflexivity.
    exact (f_equal (fun z => Some (WInt z)) (wrap_wrap S32 z)). }
  destruct (pm_home _ _) as [r|d|] eqn:Home; try discriminate.
  - specialize (Decode (get_reg S64 (home_register r) u) (proj2 Homes)).
    eexists. split; [exact (Value _ Decode)|]. now rewrite (reg_at _ _ _ Home).
  - specialize (Decode (contents entry u d) (proj2 (proj2 (proj2 Homes)))).
    eexists. split; [exact (Value _ Decode)|]. destruct (spill_at _ _ _ Home) as [No Place]. rewrite No.
    exists d. split; [exact Place|]. split; [exact (Slot n d eq_refl Member Home)|reflexivity].
Qed.

Definition input_at x entry st locals cs b rest j m fuel u (half : bool) src :=
  scalar_at x entry st locals cs b rest j m fuel u half (if half then W else L) src ltac:(destruct half; reflexivity).

(** A word result can take its low bits from a long temporary. The
    source home still has the width declared by the temporary. *)
Lemma integer_at x entry st locals cs b rest j m fuel u (half : bool) src :
  let l := at_inst (fn x) st locals cs b rest j m fuel in
  In x (items md) -> integer_source x (if half then W else L) src = true ->
  (forall n k d, In (n,k) (pm_temps (placement_of x)) -> pm_home (placement_of x) n = HSlot d ->
    slot_ok (context x) entry u d) ->
  (forall n, src = Tmp n -> In n (next_uses (lf_at (lc_frame l)))) ->
  active md entry l u -> located_operands lo l ->
  exists z, input_word half (context x) entry u (view (lo_place lo (fn x)) st) src z.
Proof.
  intros l X Input Slot Use State Reads. unfold integer_source in Input.
  apply orb_true_iff in Input as [Input|Input].
  - eapply input_at; [exact X|exact Input|intros; eapply Slot; eassumption|exact Use|exact State|exact Reads].
  - apply andb_true_iff in Input as [Narrow Long]. destruct half; [|discriminate].
    destruct (input_at x entry st locals cs b rest j m fuel u false src X Long (fun n d _ => Slot n L d) Use State Reads)
      as [z Raw]. exists z. now apply narrow_input.
Qed.

(** Reading a pointer takes two words. One gives the address, and
    the other identifies the object that the program must keep alive. *)
Lemma pair_at x s st locals cs b xs j m fuel u src :
  let l := at_inst (fn x) st locals cs b xs j m fuel in
  In x (items md) -> pointer_source x src = true -> active md s l u -> located_operands lo l ->
  (forall n, src = Tmp n -> In n (next_uses (lf_at (lc_frame l)))) ->
  exists addr lw cap, pair_input (context x) s u src addr lw /\
    (forall env, value_x env (view (lo_place lo (fn x)) st) P src = Some (WPtr (mkPtr (wrap S64 addr) cap))) /\
    wrap S64 lw = lw /\ (forall K ro, SelectRetained.demands w md K m ro u (lc_frame l) (get_reg S64 RBP u) [] ->
    SelectRuntime.home_lower w K m ro u lw cap).
Proof.
  intros l X Input (pl & rc & Plan & Ctx & Body) Reads Use.
  destruct src as [n|z|]; [|exists z,0,CNone; repeat split; intros; left; left; split; [constructor|now left]|discriminate].
  apply andb_true_iff in Input as [Input Lower]. destruct (lower_at _ _ Lower) as (off & Slot & Low).
  pose proof (word_member _ _ _ Input) as Member.
  destruct (item_facts _ _ X) as (_ & _ & Pl & R & _).
  change (Abi.lower_function (Abi.module_symbols md) (fn x) = Some pl) in Plan. rewrite Pl in Plan. injection Plan as <-.
  change (allocated_context (Abi.module_symbols md) (fn x) (lowered x) = Some rc) in Ctx.
  rewrite R in Ctx. injection Ctx as <-.
  assert (Pm : function_placement (Abi.module_symbols md) (fn x) = placement_of x) by (unfold function_placement; now rewrite Pl,R).
  assert (At : lo_place lo (fn x) = placement_of x) by exact Pm.
  specialize (Reads n P (Use n eq_refl)). cbn [l at_inst lc_frame lf_fn lf_store] in Reads. rewrite At in Reads |- *.
  destruct (Reads Member) as (v & Lookup & Read & _).
  pose proof (body_homes _ _ _ _ _ Body) as Homes.
  cbn [l at_inst lc_frame lc_mem lf_fn lf_store] in Homes. rewrite Pm in Homes.
  destruct (Homes n P _ Member (or_intror (conj eq_refl (eq_sym Low)))) as (_ & Range & _ & Bits).
  specialize (Homes n P _ Member (or_introl eq_refl)).
  pose proof Read as Exact. unfold read_temp in Read. rewrite Low in Read.
  destruct (st (pm_home _ _)) as [[addr| |]| |] eqn:Word; try discriminate.
  destruct (st (HSlot off)) as [| |cap] eqn:Cell; try discriminate. injection Read as <-.
  exists addr,(contents s u off),cap. assert (Wide : wrap S64 addr = addr).
  { unfold word_input,register_input,spilled in Input. destruct (pm_home _ _) as [r|d|]; try discriminate.
    - destruct Homes as [_ Eq]. cbn [encodes] in Eq. rewrite <- Eq. unfold get_reg. apply wrap_wrap.
    - destruct Homes as (_ & _ & _ & Eq). cbn [encodes] in Eq. rewrite <- Eq. apply wrap_small,read_at_range. }
  split.
  - split; [|exists off; auto]. unfold word_input,register_input,spilled in Input.
    destruct (pm_home _ _) as [r|d|] eqn:H; try discriminate.
    + rewrite (reg_at _ _ _ H). exact (eq_sym (proj2 Homes)).
    + destruct (spill_at _ _ _ H) as [No Here]. rewrite No. destruct Homes as (_ & Size & _ & Eq).
      exists d. split; [exact Here|]. split; [exact Size|exact (eq_sym Eq)].
  - split; [intro env; unfold value_x; now rewrite Lookup,Wide|]. split; [apply wrap_small,read_at_range|].
    intros K ro Roots. pose proof (Roots n (mkPtr addr cap) Member ltac:(apply LocatedNeed.operand; exact (Use n eq_refl)) ltac:(simpl; tauto)) as Root.
    cbn [l at_inst lc_frame lf_fn lf_store] in Root. fold lo in Root. rewrite At in Root.
    specialize (Root Exact off Low). rewrite (proj1 (body_frame _ _ _ _ _ Body)) in Root. exact Root.
Qed.

Lemma stop_segment_by {result : FileCall.exit_contract} {leaf} (route : routing a) c l u x : stays_on route (emitted x) -> In x (items md) -> resumes os md x = [] -> emitted x <> [] ->
  placed_at (output_lines os) (start os x) (emitted x) -> backed c u -> represents md (call_machine c) l u ->
  implements result md c a ge lo (emitted x) l u (fun _ _ => False) ->
  run_by route (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts os md)
    leaf c false l (start os x) u.
Proof.
  intros Stay X NoCall Nonempty Here Map State Impl. specialize (Impl Map State).
  pose proof (straight _ _ X eq_refl NoCall) as Interior.
  destruct (emitted x) as [|line lines]; [contradiction|].
  refine (segment_local (OutsideStep:=OutsideStep) (result:=result) route c ge lo (cuts os md) leaf
    (fun _ last v => False /\ represents md (call_machine c) last v)
    (start os x + List.length (line :: lines))%nat l _ (line :: lines) (start os x) l u Stay (rt_refl _ _ _) Here eq_refl
    Interior (Impl _ Here)). intros dst last v j Reach [Bad _]. contradiction.
Qed.

Lemma stop_segment c l u x : In x (items md) -> resumes os md x = [] -> emitted x <> [] ->
  placed_at (output_lines os) (start os x) (emitted x) -> backed c u -> represents md (call_machine c) l u ->
  implements (SelectFileExit.file_result OutsideStep w ge) md c a ge lo (emitted x) l u (fun _ _ => False) -> run c false l (start os x) u.
Proof. exact (stop_segment_by (result:=SelectFileExit.file_result OutsideStep w ge) (FileRun a hs) c l u x (file_stays a hs _)). Qed.

(** Restoring registers adds instructions to the epilogue. None of
    them calls a function, so none creates a return address. *)
Lemma exit_lines rc j :
  numbered (fun pc line => if plan_call os md line then [S pc] else []) j
    (rframe_pop rc ++ rsuccess rc Plan.Registers) = [].
Proof.
  assert (Rest : forall saves k, numbered (fun pc line => if plan_call os md line then [S pc] else []) k
      (callee_save_restores saves ++ leave_ret) = []).
  { induction saves as [|[r d] tail IH]; intro k; [reflexivity|apply (IH (S k))]. }
  unfold rframe_pop. destruct (rc_framed rc); [|apply (Rest _ (S j))].
  unfold frame_pop,slot_load,with_slot. destruct (slot _ _); apply (Rest _ (S (S (S (S j))))).
Qed.

Lemma return_move rc src k name half : class_half k = Some half ->
  exists line, rload rc src k name = [line] /\ plan_call os md line = false.
Proof.
  intro Width. unfold rload. rewrite Width. destruct src; unfold with_slot,load_const_reg;
    repeat match goal with |- context [match ?t with _ => _ end] => destruct t end;
    eexists; split; reflexivity.
Qed.

Lemma numeric_code rc b k h v z q : SelectNumericReturn.numeric k = true -> SelectNumericReturn.numeric h = true ->
  (q = PReturnTyped [k;h] [v;z] \/ (q = PReturnRegisters [v;z] /\ k = L /\ h = L)) ->
  rejump_lines rc b None (EJumpPlain q) = rejump_lines rc b None (EJumpPlain (PReturnTyped [k;h] [v;z])).
Proof.
  intros K H [->|(-> & -> & ->)]; [reflexivity|]. rewrite SelectNumericReturn.emitted by reflexivity. reflexivity.
Qed.

Lemma numeric_lines rc k v g lane tail : SelectNumericReturn.numeric k = true ->
  (forall j, numbered (fun pc line => if plan_call os md line then [S pc] else []) j tail = []) ->
  forall j, let ls := SelectNumericReturn.lines rc k v g lane ++ tail in
  numbered (fun pc line => if plan_call os md line then [S pc] else []) j ls = [] /\ ls <> [].
Proof.
  intros Kind End j. destruct k; try discriminate;
    match goal with |- context [SelectNumericReturn.lines _ ?k _ _ _] =>
      destruct (return_move rc v k (if class_eqb k L then if g then "c" else "d" else "a")
        (SelectNumericReturn.short k) eq_refl) as (i & Load & No) end;
    cbn [class_eqb] in Load; cbn [SelectNumericReturn.lines]; rewrite Load; cbn [app numbered]; rewrite No;
    split; try discriminate; first [apply (End (S j))|apply (End (S (S j)))].
Qed.

Lemma pointer_lines rc src tail :
  (forall j, numbered (fun pc line => if plan_call os md line then [S pc] else []) j tail = []) ->
  forall j, let ls := SelectPointerLane.pointer rc src ++ tail in
  numbered (fun pc line => if plan_call os md line then [S pc] else []) j ls = [] /\ ls <> [].
Proof.
  intros End j. unfold SelectPointerLane.pointer. destruct (return_move rc src L "d" false eq_refl) as (i & Load & No).
  rewrite Load. cbn [app numbered]. rewrite No. unfold rlower_load,lower_load,slot_load,with_slot.
  destruct src; try destruct (slot _ _); split; try discriminate; exact (End (S (S j))).
Qed.

Lemma numeric_packet k y : SelectNumericReturn.numeric k = true ->
  OpenIR.result_word k (WInt (SelectNumericReturn.bits k y)).
Proof.
  destruct k; try discriminate; intro; (split; [first [exact (wrap_range S32 y)|exact (wrap_range S64 y)]|split; exact I]).
Qed.

Definition outer_view c l :=
  lf_fn (lc_frame l) = call_function c /\
  SelectLifetime.bindings_ok (lf_fn (lc_frame l)) (lf_locals (lc_frame l)) /\
  Runtime.objects_fit (m_regions (lc_mem l)) /\
  forall next, lreachable ge lo l next -> located_operands lo next /\
    exists D, LocatedLive.ready (lf_fn (lc_frame next)) D (lf_at (lc_frame next)).

(** Erasing a source location leaves the store alone. The validator's
    scope at that point lets us carry a later use back across it. *)
Lemma location_demands f st ls b xs j m fuel K ro u :
  prepared_insts xs = [] ->
  (forall next, lreachable ge lo (at_inst f st ls [] b xs j m fuel) next ->
    located_operands lo next /\ exists D, LocatedLive.ready (lf_fn (lc_frame next)) D (lf_at (lc_frame next))) ->
  SelectRetained.demands w md K m ro u (mkLFrame f st ls None (Exec b xs j)) (get_reg S64 RBP u) [] ->
  SelectRetained.demands w md K m ro u (mkLFrame f st ls None (Exec b [] j)) (get_reg S64 RBP u) [].
Proof.
  induction xs as [|i xs IH]; intros Empty View Old; [exact Old|].
  destruct i; try discriminate. apply IH; [exact Empty| |].
  - intros next Tail. apply View. eapply rt_trans; [|exact Tail].
    eapply local_run. exact (local_locations ge lo [] f st ls [] b [Loc _ _] xs j m fuel eq_refl).
  - intros n p Class Need Free Read d Slot. refine (Old n p Class _ Free Read d Slot).
    destruct (View _ (rt_refl _ _ _)) as [_ [D Scope]].
    eapply LocatedNeed.carry; [exact Scope|apply LocatedLive.instr|exact Need|simpl; tauto].
Qed.

(** The compiler emits no code for source locations, so the IR skips
    them before it returns. If a caller is waiting on the stack, its
    saved return address identifies the next instructions in this file.
    The caller may still have to copy the result to its destination.
    Both paths keep the regions that remain after the callee releases
    its local objects. *)
Theorem return_preserving_from paths located replayed (route : routing a) (Origins : SelectRuntime.origin_links w rt) (V : validated md) (Plain : plain_module md) (Keep : no_dropped_reads md)
    (Env : program_environment md ge) : forall x c l pc u, fam_return x = true -> site os md x l pc ->
  cuts os md pc = true -> reaches route c pc u ->
  inv_using w md os a ge borrowed located replayed (services route w md) [] c l pc u ->
  (match lc_callers l with
   | [] => outer_view c l
   | _ :: _ => reached md ge c l /\ LocatedReplay.replay md ge c l
   end) ->
  SelectFileExit.replay paths md ge c l ->
  stays_on route (emitted x) -> forall result : FileCall.exit_contract, SelectCall.local_exit result ->
  (forall why v o, SelectFileExit.cleanup_by paths w ge (lf_locals (lc_frame l)) c why v o (lc_mem l) -> result c why v o (lc_mem l)) ->
  match lc_callers l with
  | [] => forall leaf, run_by route (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts os md) leaf c false l pc u
  | _ :: _ => exists after, invalidate_locals (lf_locals (lc_frame l)) (lc_mem l) = Some after /\
    (run_by route (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts os md)
      (region_post after (rep os md (inv_by w md os a ge borrowed route))) c false l pc u \/
     exists d, run_by route (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts os md)
      (region_post after (rep os md (inv_at_by w md os a ge borrowed route [d]))) c false l pc u)
  end.
Proof.
  intros x c l pc u Ok (X & Fn & List & Match) Cut _ [Ready Outside [entry At] _ _ Map Phase Roots Program LiveState Bank] View Actual Stay result LocalExit Project.
  destruct (exit_spec x Ok) as (n & eb & q & Act & Jump & Form).
  unfold matches in Match. rewrite Act in Match.
  destruct Phase as [inner fr st cs fuel pc u Fr _ _ _ _|l pc u Control State _|l pc u r d Resume _ _|].
  4: { contradiction. }
  - unfold call_frame in Fr. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks _); [discriminate|].
    injection Fr as <-. cbn [lc_frame placed lf_at fr_at] in Match. now destruct (variadic_func _).
  - destruct Control as (Doom & Locals & Negative & _). destruct State as [base [State _ Areas Slots [ls [Chain Count]] Links Cont _ Limit _]].
    destruct (item_facts _ _ X) as (_ & _ & P & R & _). rewrite Fn in Areas,Slots,Cont.
    pose proof (Areas _ _ P R) as Area.
    assert (Slot : forall n k d, In (n,k) (pm_temps (placement_of x)) -> pm_home (placement_of x) n = HSlot d ->
      slot_ok (context x) base u d).
    { intros t k d InT Home. exact (Slots _ _ t k d P R InT (or_introl (eq_sym Home))). }
    destruct l as [[f st locals doom pt] cs m fuel].
    cbn [lc_frame lc_callers lf_doomed lf_locals lf_fn lf_at] in Fn,Match,Doom,Locals.
    subst f doom. destruct pt as [|name [pred|]|]; try contradiction.
    destruct Match as (-> & b & pre & post & B & E & Aligned & Prefix & Empty & Point).
    injection Point as -> -> ->.
    pose proof Aligned as (Name & _ & _ & Body & _ & End & Groups).
    unfold ending in End. rewrite Jump in End. destruct End as [J Tail].
    apply Forall_app in Groups as [_ Groups]. apply intervals_cover in Groups. rewrite Empty in Groups.
    assert (Erased : prepared_insts (flat_map source post ++ residual b (pre ++ post)) = []).
    { unfold prepared_insts in *. rewrite flat_map_app,Tail,app_nil_r. inversion Groups. reflexivity. }
    pose proof (executing os (index x) (fn x) (lowered x) (context x) n b eb (pre ++ post) [] B E) as Pos.
    rewrite app_nil_r in Pos. specialize (Pos Aligned). cbn [flat_map app] in Pos.
    unfold group_lines,jump_lines in Pos. rewrite <- Body,Jump,length_app in Pos.
    cbn [List.length] in Pos. rewrite Nat.add_succ_r in Pos.
    assert (Here : placed_at (output_lines os) (start os x) (emitted x)).
    { unfold start,emitted. rewrite Act,Jump, <- Name. exact (position_lines _ _ _ _ _ List _ _ _ Pos). }
    set (xs := flat_map source post ++ residual b (pre ++ post)) in *.
    pose proof (local_locations ge lo [] (fn x) st locals cs (b_label b) xs [] (b_jump b) m fuel Erased) as ReturnPath.
    rewrite app_nil_r in ReturnPath. pose proof (local_run _ _ _ _ _ ReturnPath) as Skip.
    apply orb_true_iff in Form.
    assert (Code : emitted x = rejump_lines (context x) (b_label b) None (EJumpPlain q)).
    { unfold emitted. rewrite Act,Jump, <- Name. destruct Form as [Form|Wide].
      2: { destruct (wide_jump _ _ _ _ _ J Wide) as [(half & src & -> & _)|[(v & z & k & h & [->|[-> _]] & _)|(front & half & src & z & -> & _)]]; reflexivity. }
      destruct (exit_jump _ _ _ _ _ J Form)
        as [[-> _]|[(src & -> & _)|(half & src & -> & _)]]; reflexivity. }
    assert (Lines : resumes os md x = [] /\ emitted x <> []).
    { unfold resumes. rewrite Code.
      destruct Form as [Form|Wide].
      2: { destruct (wide_jump _ _ _ _ _ J Wide) as [(half & src & -> & _)|[(v & z & k & h & Q & _ & _ & K & H & _)|(front & half & src & z & -> & _)]].
           - unfold rejump_lines,rpjump_lines. destruct (return_move (context x) src (if half then Single else Double) "a" half
               ltac:(destruct half; reflexivity)) as (i & Load & No).
             destruct half; cbn [rret_value]; rewrite Load; cbn [app numbered]; rewrite No; split;
               try discriminate; apply (exit_lines _ (S (S (start os x)))).
           - rewrite (numeric_code _ _ _ _ _ _ _ K H Q),SelectNumericReturn.emitted by assumption.
             apply numeric_lines; [exact K|]. intro i. exact (proj1 (numeric_lines _ _ _ _ _ _ H (exit_lines _) i)).
           - rewrite SelectPointerLane.emitted. destruct front.
             + apply pointer_lines. intro i. exact (proj1 (numeric_lines _ (SelectPointerLane.kind half) _ _ _ _ ltac:(destruct half; reflexivity) (exit_lines _) i)).
             + apply numeric_lines; [destruct half; reflexivity|]. intro i. exact (proj1 (pointer_lines _ _ _ (exit_lines _) i)). }
      unfold rejump_lines,rpjump_lines.
      destruct (exit_jump _ _ _ _ _ J Form) as [[-> _]|[(src & -> & _ & _ & Input)|(half & src & -> & _ & _ & Input)]].
      - split; [apply exit_lines|intro Bad; apply app_eq_nil in Bad as [_ Bad]; discriminate].
      - destruct src as [v|z|]; [| |discriminate].
        + cbn [rret_value rload class_half]. unfold rlower_load,lower_load,slot_load,with_slot.
          destruct (nm_find _ _); repeat match goal with |- context [slot ?cx ?key] => destruct (slot cx key) end;
            split; try discriminate; apply (exit_lines _ (S (S (start os x)))).
        + cbn [rret_value rload class_half]. unfold load_const_reg.
          repeat match goal with |- context [if ?t then _ else _] => destruct t end; split;
            try discriminate; apply (exit_lines _ (S (S (start os x)))).
      - destruct src as [v|z|]; [| |destruct half; discriminate].
        + destruct half; cbn [rret_value rload class_half]; unfold with_slot; destruct (nm_find _ _);
            try destruct (slot _ _); split;
            try discriminate; apply (exit_lines _ (S (start os x))).
        + destruct half; cbn [rret_value rload class_half]; unfold load_const_reg;
            repeat match goal with |- context [if ?t then _ else _] => destruct t end; split;
            try discriminate; apply (exit_lines _ (S (start os x))). }
    cbn [lc_callers] in View. destruct cs as [|[lf pd] cs].
    2: { destruct View as [Path Replay].
         assert (Refund : forall after, invalidate_locals locals m = Some after -> balance w borrowed c lf cs after).
         { intros after Pop. unfold balance in *. destruct borrowed.
           - exact (SelectBank.pop_spare w c locals _ m after Bank Pop).
           - destruct Bank as [NoFrames Before]. inversion NoFrames; subst. split; [assumption|].
             exact (SelectBank.resume _ _ _ _ (SelectBank.refund w c locals m after Before Pop)). }
         assert (Free : variadic_func (fn x) = false -> SelectLocalState.local_return (fn_ret (fn x)) = false -> locals = []).
         { intros Fixed Other. apply Locals. destruct (local_objects (fn x)) eqn:Eq; [reflexivity|].
           exfalso. specialize (LiveState ltac:(change (local_objects (fn x) <> []); rewrite Eq; discriminate)).
           destruct (proj1 LiveState ltac:(discriminate)) as [Var|[Kind _]]; cbn [lc_frame lf_fn] in *; congruence. }
         destruct Roots as (K & ro & arrays & Kept & [Out _] & [Cells _] & Parents & (Pages & Scan & Aux) & Released).
         pose proof (straight _ _ X eq_refl (proj1 Lines)) as Interior. rewrite Code in Here,Interior,Lines,Stay.
         pose proof (SelectRetained.waiting_at w md c _ u K ro _ ls Chain State Count Parents) as Waiting.
         pose proof State as (pl & ctx & Plan & Ctx & Body0). cbn [lc_frame lf_fn] in Plan,Ctx.
         rewrite P in Plan. injection Plan as <-. rewrite R in Ctx. injection Ctx as <-.
         assert (SavedMap : SelectMapLocal.return_map w K m (call_machine c) base u).
         { destruct (SelectStack.chain_bounds _ _ _ _ _ _ Chain) as (_ & Lim & TLS).
           pose proof (body_frame _ _ _ _ _ Body0) as Frame.
           assert (NZ : rc_framed (context x) = true -> frame_link (context x) base <> 0).
           { intro Framed. pose proof (proj1 (exit_link _ _ _ Area Framed)). pose proof (exit_low _ _ _ Area).
             unfold frame_link,at_slot. lia. }
           split; [exact Pages|]. split; [exact TLS|]. split; [split|].
           - refine (SelectMapActive.caller_shape _ _ _ _ _ _ _ _ V Ready Origins Map
               (SelectRetained.links_held _ _ _ _ _ _ _ _ (SelectRetained.outside_at _ _ _ _ _ _ _ _ Kept)) Pages
               (SelectRetained.metadata_at _ _ _ _ _ _ _ _ Kept) Chain Count _).
             pose proof (exit_limit _ _ _ Area). pose proof (exit_nonneg _ _ _ Area). unfold at_slot,stack_slack in *. lia.
           - refine (proj2 (proj1 (SelectMapLocal.frame_words w K m (call_machine c) base u u (context x)
               TLS Frame eq_refl NZ) Scan)).
           - exact (proj2 (proj1 (SelectAuxRow.frame_arrays _ _ _ _ _ _ _ _ TLS Frame eq_refl NZ) Aux)). }
         destruct Cont as [Direct|Adapter].
         2: { apply (register_cases _ _ _ _ _ J Form) in Adapter.
              assert (Only : wide_exit x q = true -> fn_ret (fn x) = RClass Double).
              { intro Wide. destruct Adapter as [Adapter|[Thunk|Promoted]].
                   2: { destruct Thunk as (inner & caller & d & resume & parent & before & ls' & entry' & mid & outgoing & alloc & pop & _ & _ & _ & _ & Return & _).
                        cbn [lc_frame lf_fn] in Return. unfold wide_exit in Wide. rewrite Return in Wide.
                        destruct d as [[dest|]|]; cbn [SelectResult.result_type SelectCall.destination_type] in Wide;
                          try destruct (temp_is_w _ _); destruct q; repeat match goal with
                          | Wide : match ?t with _ => _ end = true |- _ => destruct t end; discriminate. }
                   1: destruct Adapter as (_ & inner & caller & d & resume & parent & before & ls' & _ & _ & _ & _ & _ & _ & Window & _);
                      unfold adapter_window in Window.
                   2: destruct Promoted as (inner & caller & d & resume & parent & before & ls' & _ & _ & _ & _ & _ & _ & _ & Window & _);
                      unfold promoted_window in Window.
                   all: destruct (Abi.generic_result _) in Window.
                   1: { destruct Window as (_ & _ & res & done & retok & exc & finish & last & _ & _ & Kind & _).
                        cbn [lc_frame lf_fn] in Kind. destruct Kind as [Ty|[Ty|[Ty|[Ty|[Ty|[]]]]]]; [ | | | |now symmetry];
                          unfold wide_exit in Wide; rewrite <- Ty in Wide; destruct q; repeat match goal with
                          | Wide : match ?t with _ => _ end = true |- _ => destruct t end; discriminate. }
                   all: destruct Window as (res & done & retok & exc & finish & last & _ & _ & Kind & _);
                   cbn [lc_frame lf_fn] in Kind; unfold wide_exit in Wide;
                   destruct Kind as [Ty|[Ty|[Ty|[Ty|[]]]]]; rewrite <- Ty in Wide;
                     destruct q; repeat match goal with
                     | Wide : match ?t with _ => _ end = true |- _ => destruct t end; discriminate. }
              destruct (end_locals w md ge c (fn x) st locals ((lf,pd)::cs) (b_label b) xs (b_jump b) m fuel u _ _ K
                Program Ready Path P R Locals LiveState Out) as [[_ HiddenRows] Release].
              destruct (Release u (SelectRetained.history_at _ _ _ _ _ _ _ _ Kept)) as (after & Pop & History & Gone).
              exists after. split; [exact Pop|].
              refine (SelectAdapterReturn.nested_adapter_by w md os a ge route LocalExit c base _ u (fn x) st locals after (b_label b) (b_jump b) xs lf pd cs m fuel
                (context x) ls q K ro arrays Stay Unique (conj V (conj Plain (conj Keep Env))) ReturnPath Pop Gone (HiddenRows after Pop) History (Refund after Pop) Ready Outside (ex_intro _ entry At)
                Path Replay Map Kept Waiting Origins SavedMap Released Chain Links Limit Negative (body_frame _ _ _ _ _ Body0) Area _ _ (proj2 Lines) Here Interior).
              { destruct Adapter as [[_ Adapter]|Other]; [now left|now right]. }
              destruct Form as [Form|Wide].
              2: { specialize (Only Wide).
                   destruct (wide_jump _ _ _ _ _ J Wide) as [(half & src & Q & Ret & Sig & Input)|[(v & z & k & h & _ & _ & Sig & _)|(front & half & src & z & _ & _ & Sig & _)]]; try congruence.
                   destruct half; [congruence|]. rewrite Ret in Skip,Path |- *.
                   pose proof Path as (t & init & first & Neg & Start & Reach).
                   destruct (scalar_at x base st locals _ (b_label b) [] (JRet src) m fuel u false Double src eq_refl X Input
                     (fun n off _ => Slot n _ off) ltac:(intros nm ->; now left) State
                     (Typed _ _ Ready (ex_intro _ t (ex_intro _ init (ex_intro _ first
                       (conj Neg (conj Start (append_core _ _ _ _ _ Reach Skip)))))))) as [z Value].
                   right. right. left. exists src,z. exact (conj Q (conj eq_refl (conj Only Value))). }
              destruct (exit_jump _ _ _ _ _ J Form) as [[-> Void]|[(src & -> & Ret & RetType & Input)|(half & src & -> & Ret & RetType & Input)]].
              - left. split; [reflexivity|]. split; [exact Void|]. unfold exit_ok in Form. destruct (fn_ret (fn x)); discriminate || reflexivity.
              - rewrite Ret in Path,ReturnPath,Cells |- *.
                destruct (SelectPollPath.follow _ _ _ _ _ _ K m ro u V Plain Keep Env Ready Path ReturnPath Cells) as (_ & Live & Current).
                destruct (pair_at x base st locals _ (b_label b) [] (JRet src) m fuel u src X Input State
                  (Typed _ _ Ready Live) ltac:(intros nm ->; now left)) as (addr & lw & cap & Pair & Value & _ & Root).
                right. left. exists src,addr,lw,cap. exact (conj eq_refl (conj eq_refl (conj RetType (conj Pair (conj (Value ge) (Root K ro Current)))))).
              - rewrite Ret in Skip,Path |- *. pose proof Path as (t & init & first & Neg & Start & Reach).
                destruct (integer_at x base st locals _ (b_label b) [] (JRet src) m fuel u half src X Input Slot
                  ltac:(intros v ->; now left) State (Typed _ _ Ready (ex_intro _ t (ex_intro _ init (ex_intro _ first
                    (conj Neg (conj Start (append_core _ _ _ _ _ Reach Skip)))))))) as [z Value].
                right. right. right. exists half,src,z. exact (conj eq_refl (conj eq_refl (conj RetType Value))). }
         destruct Direct as (inner & caller & d & resume & Eq & Borrow & Apart & Pending & Return & Saved & Fixed & _ &
           parent & before & rest & Suspended & Framed & NZ & Back & Normal & EmptyLocals & Old).
         specialize (Free Fixed). pose proof (proj1 (proj1 EmptyLocals)) as Names.
         cbn [lc_frame lf_fn] in Return. subst base pd.
         destruct d as [d|p d|d e].
         3: { destruct Return as [Return|[[_ Bad]|[_ Bad]]]; try discriminate.
              change (fn_ret (fn x) = RTuple [L;L]) in Return.
              specialize (Free ltac:(now rewrite Return)). subst locals.
              exists m. split; [reflexivity|]. left.
              pose proof (Refund m eq_refl) as ReturnedSpace.
              destruct Form as [Form|Wide].
              { destruct (exit_jump _ _ _ _ _ J Form) as [[Q _]|[(src & _ & _ & Ty & _)|(half & src & _ & _ & Ty & _)]]; try congruence.
                unfold exit_ok in Form. now rewrite Q,Return in Form. }
              destruct (wide_jump _ _ _ _ _ J Wide) as [(half & src & _ & _ & Sig & _)|[(v & z & k & h & Q & Ret & Sig & Nk & Nh & A & B0)|(front & half & src & z & _ & _ & Sig & _)]]; try congruence.
              2: { rewrite Return in Sig. destruct front; discriminate. }
              rewrite Return in Sig. injection Sig as <- <-.
              rewrite (numeric_code _ _ _ _ _ _ _ Nk Nh Q) in Here,Interior,Lines,Stay.
              rewrite Ret in Path,Skip,ReturnPath,Replay,Kept |- *.
              pose proof Path as (t & init & first & Neg & Start & Reach).
              pose proof (Typed _ _ Ready (ex_intro _ t (ex_intro _ init (ex_intro _ first
                (conj Neg (conj Start (append_core _ _ _ _ _ Reach Skip))))))) as Reads.
              destruct (scalar_at x (call_machine inner) st [] _ (b_label b) [] (JRets [v;z]) m fuel u false L v
                eq_refl X A (fun n off _ => Slot n L off) ltac:(intros nm ->; now left) State Reads) as [y Left].
              destruct (scalar_at x (call_machine inner) st [] _ (b_label b) [] (JRets [v;z]) m fuel u false L z
                eq_refl X B0 (fun n off _ => Slot n L off) ltac:(intros nm ->; destruct v; cbn; auto) State Reads) as [y' Right].
              refine (SelectLongReturn.nested_longs_by w md os a ge route LocalExit c inner _ u resume (fn x) st (b_label b) v z xs lf cs m fuel caller d e
                (context x) ls K ro arrays y y' Stay (conj V (conj Plain (conj Keep Env))) ReturnPath ReturnedSpace EmptyLocals Ready Outside (ex_intro _ entry At)
                Path Replay Map Kept Waiting Origins SavedMap Released (Saved m fuel) _ _ Links Limit Chain Borrow
                (body_frame _ _ _ _ _ Body0) Area Apart Return Left Right (proj2 Lines) Here Interior).
              - destruct (Saved m fuel) as (_ & _ & _ & _ & Point & _). exact (conj Normal (conj Names (conj Negative Point))).
              - exists parent,before,rest. exact (conj Suspended (conj Framed (conj NZ (conj Back (Old m fuel))))). }
         2: { destruct Return as [Return|[[_ Bad]|[_ Bad]]]; try (destruct p; discriminate).
              change (fn_ret (fn x) = RClass (lane_class p)) in Return.
              specialize (Free ltac:(rewrite Return; destruct p; reflexivity)). subst locals.
              exists m. split; [reflexivity|]. left.
              pose proof (Refund m eq_refl) as ReturnedSpace.
              destruct Form as [Form|Wide].
              { destruct (exit_jump _ _ _ _ _ J Form) as [[Q _]|[(src & _ & _ & Ty & _)|(half & src & _ & _ & Ty & _)]].
                - unfold exit_ok in Form. now rewrite Q,Return in Form.
                - rewrite Return in Ty. destruct p; discriminate.
                - rewrite Return in Ty. destruct p,half; discriminate. }
              destruct (wide_jump _ _ _ _ _ J Wide) as [(half & src & Q & Ret & Sig & Input)|[(v & z & k & h & _ & _ & Sig & _)|(front & half & src & z & _ & _ & Sig & _)]]; try congruence.
              rewrite Q in Here,Interior,Lines,Stay.
              assert (Half : half = SelectLanes.short p) by (destruct half,p; try reflexivity; rewrite Return in Sig; discriminate).
              subst half. rewrite Ret in Path,Skip,ReturnPath,Replay,Kept |- *.
              pose proof Path as (t & init & first & Neg & Start & Reach).
              destruct (scalar_at x (call_machine inner) st [] _ (b_label b) [] (JRet src) m fuel u (SelectLanes.short p)
                (if SelectLanes.short p then Single else Double) src ltac:(destruct p; reflexivity) X Input
                (fun n off _ => Slot n _ off) ltac:(intros nm ->; now left) State
                (Typed _ _ Ready (ex_intro _ t (ex_intro _ init (ex_intro _ first
                  (conj Neg (conj Start (append_core _ _ _ _ _ Reach Skip)))))))) as [y Value].
              replace (if SelectLanes.short p then Single else Double) with (lane_class p) in Here,Interior,Lines,Stay by (destruct p; reflexivity).
              refine (SelectLaneReturn.nested_lane_by w md os a ge route LocalExit c inner _ u resume (fn x) st (b_label b) src xs lf cs m fuel caller p d
                (context x) ls K ro arrays y Stay (conj V (conj Plain (conj Keep Env))) ReturnPath ReturnedSpace EmptyLocals Ready Outside (ex_intro _ entry At)
                Path Replay Map Kept Waiting Origins SavedMap Released (Saved m fuel) _ _ Links Limit Chain Borrow
                (body_frame _ _ _ _ _ Body0) Area Apart Return Value (proj2 Lines) Here Interior).
              - destruct (Saved m fuel) as (_ & _ & _ & _ & Point & _). exact (conj Normal (conj Names (conj Negative Point))).
              - exists parent,before,rest. exact (conj Suspended (conj Framed (conj NZ (conj Back (Old m fuel))))). }
         cbn [type_of] in Return. destruct Form as [Form|Wide].
         2: { unfold wide_exit in Wide. destruct Return as [Return|[[Return _]|[Return _]]]; rewrite Return in Wide;
                destruct d as [[dest|]|]; cbn [SelectResult.result_type SelectCall.destination_type] in Wide;
                try destruct (temp_is_w _ _); destruct q; repeat match goal with
                | Wide : match ?t with _ => _ end = true |- _ => destruct t end; discriminate. }
         destruct d as [d|d].
         2: { destruct Return as [Return|[[_ Bad]|[_ Bad]]]; try discriminate.
              change (fn_ret (fn x) = RClass Syntax.P) in Return.
              specialize (Free ltac:(now rewrite Return)). subst locals.
              exists m. split; [reflexivity|]. right. exists d.
              pose proof (Refund m eq_refl) as ReturnedSpace.
              destruct (exit_jump _ _ _ _ _ J Form) as [[-> Void]|[(src & -> & Ret & RetType & Input)|(half & src & -> & Ret & RetType & Input)]].
              - unfold exit_ok in Form. now rewrite Return in Form.
              - rewrite Ret in Path,Skip,ReturnPath,Cells,Replay,Kept |- *.
                destruct (SelectPollPath.follow _ _ _ _ _ _ K m ro u V Plain Keep Env Ready Path ReturnPath Cells)
                  as (_ & Live & Current).
                destruct (pair_at x (call_machine inner) st [] _ (b_label b) [] (JRet src) m fuel u src X Input State
                  (Typed _ _ Ready Live) ltac:(intros nm ->; now left)) as (addr & lw & cap & Pair & Value & _ & Root).
                refine (nested_pair_by w md os a ge borrowed (fun _ _ _ => false) route
                  (DispatchNormalize.direct w md os a ge borrowed route) LocalExit c inner _ u resume (fn x) st (b_label b) src xs lf cs m fuel caller d
                  (context x) ls K ro arrays addr lw cap Stay (conj V (conj Plain (conj Keep Env))) ReturnPath Ready Outside ReturnedSpace EmptyLocals
                  (ex_intro _ entry At) Path Replay Map Kept Waiting SavedMap Released (Saved m fuel) _ _ Links Limit Chain Borrow
                  (body_frame _ _ _ _ _ Body0) Area Apart Return Pair (Value ge) (Root K ro Current) (proj2 Lines) Here Interior).
                + destruct (direct_window _ _ _ _ _ _ _ _ _ _ _ _ (Saved m fuel)) as (_ & _ & Point & _).
                  exact (conj Normal (conj Names (conj Negative Point))).
                + exists parent,before,rest. exact (conj Suspended (conj Framed (conj NZ (conj Back (Old m fuel))))).
              - destruct half; congruence. }
         cbn [SelectResult.result_type] in Return.
         destruct (end_locals w md ge c (fn x) st locals _ (b_label b) xs (b_jump b) m fuel u _ _ K
           Program Ready Path P R Locals LiveState Out) as [[_ HiddenRows] Release].
         destruct (Release u (SelectRetained.history_at _ _ _ _ _ _ _ _ Kept)) as (after & Pop & History & Gone).
         exists after. split; [exact Pop|]. left.
         destruct (SelectThunkFinish.pop_roots w md c _ _ m after fuel u K ro arrays ls Gone (HiddenRows after Pop) History Kept Waiting)
           as (Older & Held & Grow).
         refine (nested_return_by w md os a ge borrowed (fun _ _ _ => false) route
           (ScalarSaved.direct md os a w ge borrowed _ route) LocalExit c inner _ u resume (fn x) st locals (b_label b) (b_jump b) xs lf cs m after fuel caller d
           (context x) ls q K ro arrays Stay V Plain Keep Env ReturnPath Pop Gone Grow (Refund after Pop) EmptyLocals Ready Outside (ex_intro _ entry At) Path Replay Map Held Older SavedMap Released
           (Saved after fuel) _ _ Links Limit Chain Borrow (body_frame _ _ _ _ _ Body0) Area Apart _ (proj2 Lines) Here Interior).
         - destruct (direct_window _ _ _ _ _ _ _ _ _ _ _ _ (Saved after fuel)) as (_ & _ & Point & _).
           exact (conj Normal (conj Names (conj Negative Point))).
         - exists parent,before,rest. exact (conj Suspended (conj Framed (conj NZ (conj Back (Old after fuel))))).
         - destruct (exit_jump _ _ _ _ _ J Form) as [[-> Void]|[(src & -> & Ret & RetType & Input)|(half & src & -> & Ret & RetType & Input)]].
           + unfold exit_ok in Form. destruct Return as [Return|[[Return _]|[Return _]]]; rewrite Return in Form; destruct d; discriminate || auto.
           + destruct Return as [Return|[[Return _]|[Return _]]]; rewrite Return in RetType; destruct d as [dest|]; cbn [SelectCall.destination_type] in RetType;
               try discriminate; destruct (temp_is_w caller dest); congruence.
           + destruct d as [dest|]; [|destruct Return as [Return|[[_ Bad]|[_ Bad]]]; try discriminate; rewrite Return in RetType; discriminate].
             rewrite Ret in Skip,Path. pose proof Path as (t & init & first & Neg & Start & Reach).
             destruct (integer_at x (call_machine inner) st locals _ (b_label b) [] (JRet src) m fuel u _ src X Input Slot
               ltac:(intros v ->; now left) State (Typed _ _ Ready (ex_intro _ t (ex_intro _ init (ex_intro _ first
                 (conj Neg (conj Start (append_core _ _ _ _ _ Reach Skip)))))))) as [z Value].
             exists half,src,z. split; [exact Ret|]. split; [reflexivity|exact (conj RetType Value)]. }
    intro leaf. change (base = call_machine c) in Cont. subst base.
    destruct Roots as (K & ro & arrays & Kept & [Out _] & [Cells _] & Parents & Pages & Released).
    destruct View as (First & Bindings & Fit & TailView).
    destruct (end_bound_locals w md c (fn x) st locals [] (b_label b) xs (b_jump b) m fuel u _ _ K Ready Bindings P R Locals
      LiveState Out) as [[Away _] Release].
    pose proof (SelectRetained.objects_at _ _ _ _ _ _ _ _ Kept) as Heap.
    assert (Free : exists m', invalidate_locals locals m = Some m').
    { destruct (Release u (SelectRetained.history_at _ _ _ _ _ _ _ _ Kept)) as (t & Ended & _). now exists t. }
    assert (Entry : call_function c = fn x) by (symmetry; exact First).
    pose proof State as (pl & ctx & Plan & Ctx & Body0). cbn [lc_frame lf_fn] in Plan,Ctx.
    rewrite P in Plan. injection Plan as <-. rewrite R in Ctx. injection Ctx as <-.
    pose proof (body_frame _ _ _ _ _ Body0) as Frame.
    pose proof (proj1 (TailView _ Skip)) as Live.
    pose proof (location_demands (fn x) st locals (b_label b) xs (b_jump b) m fuel K ro u Erased TailView Cells) as Current.
    assert (Report : forall o lw, SelectFileExit.packet (fn_ret (fn x)) o ->
      (match FileCall.returned_pointer o with Some p => SelectRuntime.home_lower w K m ro u lw (ptr_cap p) | _ => True end) ->
      reports (SelectRuntime.function_lower w) result ge lo c (at_inst (fn x) st locals [] (b_label b) [] (b_jump b) m fuel) u K ro o lw).
    { intros o lw Packet Root v Final Exit M Same Old Regs Low.
      rewrite <- Entry in Packet. apply Project.
      refine (SelectFileExit.finish_by paths w md ge c (context x) _ u K ro arrays Ready Program (SelectFileExit.later _ _ _ _ _ _ Actual Skip) eq_refl _ Release Away Frame Area Pages Links Limit Released Map (outer_bank _ _ _ Bank) o v Fit Packet Final Exit M Same Old _).
      - destruct Kept. constructor; assumption.
      - split; [exact Regs|]. destruct (FileCall.returned_pointer o); [|exact I]. rewrite Low.
        eapply SelectRetained.home_change; [exact Root|reflexivity|auto|auto|auto|].
        eapply SelectRetained.private_metadata; [exact Ready|]. intros byte Outside0. split; [apply Same; lia|now rewrite M]. }
    clear Body0. destruct Form as [Form|Wide].
    2: { rename Live into Reads.
         assert (Outer : represents md (call_machine c) (at_inst (fn x) st locals [] (b_label b) xs (b_jump b) m fuel) u)
           by (split; [reflexivity|exact State]).
         refine (stop_segment_by route c _ u x Stay X (proj1 Lines) (proj2 Lines) Here Map Outer _).
         rewrite Code.
         destruct (wide_jump _ _ _ _ _ J Wide) as [(half & src & -> & Ret & Sig & Input)|[(v & z & k & h & Q & Ret & Sig & Nk & Nh & A & B0)|(front & half & src & z & -> & Ret & Sig & Input & Float)]].
         - rewrite Ret in Reads,Skip,Report |- *.
           destruct (scalar_at x (call_machine c) st locals [] (b_label b) [] (JRet src) m fuel u half (if half then Single else Double) src
             ltac:(destruct half; reflexivity) X Input (fun n d _ => Slot n _ d) ltac:(intros t ->; now left) State Reads) as [y Value].
           pose proof (SelectWideReturn.floating (functions:=SelectRuntime.function_lower w) md c a ge lo (context x) (fn x) st locals (b_label b) m fuel u
             Area Frame Entry (proj1 Outside) K ro arrays Heap xs half src y Free Sig Value Skip
               (Report (Semantics.Ret (WInt (wrap (width half) y))) (get_reg S64 RCX u)
                 ltac:(rewrite Sig; apply SelectFileExit.single; split; [destruct half; [exact (wrap_range S32 y)|exact (wrap_range S64 y)]|split; exact I]) I)) as Run.
           destruct half; exact Run.
         - rewrite Ret in Reads,Skip,Report |- *.
           rewrite (numeric_code _ _ _ _ _ _ _ Nk Nh Q).
           destruct (scalar_at x (call_machine c) st locals [] (b_label b) [] (JRets [v;z]) m fuel u (SelectNumericReturn.short k) k v
             ltac:(destruct k; discriminate || reflexivity) X A (fun n d _ => Slot n k d) ltac:(intros t ->; now left) State Reads) as [y Left].
           destruct (scalar_at x (call_machine c) st locals [] (b_label b) [] (JRets [v;z]) m fuel u (SelectNumericReturn.short h) h z
             ltac:(destruct h; discriminate || reflexivity) X B0 (fun n d _ => Slot n h d) ltac:(intros t ->; destruct v; cbn; auto) State Reads) as [y' Right].
           exact (SelectNumericReturn.numbers md c a ge lo (context x) (fn x) st locals (b_label b) m fuel u
             Area Frame Entry (proj1 Outside) K ro arrays Heap xs k h v z y y' Free Nk Nh Sig Left Right Skip
               (Report (Rets [WInt (SelectNumericReturn.bits k y);WInt (SelectNumericReturn.bits h y')]) 0
                 ltac:(rewrite Sig; apply SelectFileExit.pair; now apply numeric_packet) I)).
         - rewrite Ret in Current,Skip,Reads,Report |- *.
           set (j := JRets (SelectPointerLane.order front src z)) in *.
           set (k := SelectPointerLane.kind half) in *.
           destruct (pair_at x (call_machine c) st locals [] (b_label b) [] j m fuel u src X Input State Reads
             ltac:(intros nm ->; destruct front,z; cbn; auto)) as (addr & lw & cap & Pair & Value & Bound & Root).
           specialize (Root K ro Current).
           destruct (scalar_at x (call_machine c) st locals [] (b_label b) [] j m fuel u (SelectNumericReturn.short k) k z
             ltac:(destruct half; reflexivity) X Float (fun n d _ => Slot n k d)
             ltac:(intros nm ->; destruct front,src; cbn; auto) State Reads) as [y Number].
           refine (SelectPointerLane.pointer_lane (functions:=SelectRuntime.function_lower w) md c a ge lo (context x) (fn x) st locals (b_label b) m fuel u
             Area Frame Entry (proj1 Outside) K ro arrays Heap xs front half src z addr lw cap y Free Sig Pair (Value ge) Bound Number Skip _ _ _).
           + intros v Change. refine (proj1 (SelectRetained.home_evidence w K m ro v lw cap _)).
             eapply SelectRetained.home_change; [exact Root|reflexivity|auto|auto|auto|].
             exact (SelectRetained.private_metadata _ _ _ _ _ Ready Change).
           + destruct Root as [Root|[(name & -> & Pin & _)|[(zbase & -> & Eq & _)|(tag & id & -> & Eq & _)]]]; [|exact Pin|exact Eq|exact Eq].
             destruct Root as [[Root _]|(root_base & root_obj & _ & _ & _ & -> & _)];
               [destruct Root as [|root_base root_obj root_found]; [exact I|]|]; unfold Amd64Checks.object_cap; destruct (ro root_base); exact I.
           + apply Report; [|destruct front; exact Root]. rewrite Sig. destruct front; apply SelectFileExit.pair;
               first [apply numeric_packet; destruct half; reflexivity|split; [exact I|split; [exact (wrap_range S64 addr)|exact I]]]. }
    assert (Outer : represents md (call_machine c) (at_inst (fn x) st locals [] (b_label b) xs (b_jump b) m fuel) u)
      by (split; [reflexivity|exact State]).
    refine (stop_segment_by route c _ u x Stay X (proj1 Lines) (proj2 Lines) Here Map Outer _). rewrite Code.
    destruct (exit_jump _ _ _ _ _ J Form) as [[-> Void]|[(src & -> & Ret & RetType & Input)|(half & src & -> & Ret & RetType & Input)]].
    + assert (Signature : fn_ret (call_function c) = RVoid).
      { rewrite Entry. unfold exit_ok in Form. destruct (fn_ret (fn x)); discriminate || reflexivity. }
      rewrite Void in Skip,Report |- *. refine (void_return (functions:=SelectRuntime.function_lower w) md c a ge lo (context x) (fn x) st locals (b_label b) m fuel u xs Free
        (ex_intro _ _ (conj P R)) Area Signature (proj1 Outside) Skip _). exists K,ro,arrays. split; [exact Heap|apply Report; [|exact I]].
      rewrite <- Entry,Signature. intros [|dst kind|tuple] Shape; try discriminate. now exists [].
    + rewrite Ret in Current,Skip,Live,Report |- *.
      destruct (pair_at x (call_machine c) st locals [] (b_label b) [] (JRet src) m fuel u src X Input (proj2 Outer)
        Live ltac:(intros nm ->; now left)) as (addr & lw & cap & Pair & Value & _ & Root).
      specialize (Value ge). specialize (Root K ro Current).
      refine (pair_exit md c a ge lo (context x) (fn x) st locals (b_label b) m fuel u src addr lw cap xs K ro arrays Free
        Area _ Entry RetType Pair Value Skip (proj1 Outside) Heap _ _ (Report (Semantics.Ret (WPtr (mkPtr (wrap S64 addr) cap))) lw
          ltac:(rewrite RetType; apply SelectFileExit.single; split; [exact I|split; [exact (wrap_range S64 addr)|exact I]]) Root)).
      3: { destruct Root as [Root|[(name & -> & Pin & _)|[(zbase & -> & Eq & _)|(tag & id & -> & Eq & _)]]]; [|exact Pin|exact Eq|exact Eq].
           destruct Root as [[Root _]|(root_base & root_obj & _ & _ & _ & -> & _)];
             [destruct Root as [|root_base root_obj root_found]; [exact I|]|]; unfold Amd64Checks.object_cap; destruct (ro root_base); exact I. }
      2: { intros v Change. refine (proj1 (SelectRetained.home_evidence w K m ro v lw cap _)).
           eapply SelectRetained.home_change; [exact Root|reflexivity|auto|auto|auto|].
           exact (SelectRetained.private_metadata _ _ _ _ _ Ready Change). }
      destruct State as (pl & rc & Plan & Ctx & Body0).
      change (Abi.lower_function (Abi.module_symbols md) (fn x) = Some pl) in Plan. rewrite P in Plan. injection Plan as <-.
      change (allocated_context (Abi.module_symbols md) (fn x) (lowered x) = Some rc) in Ctx.
      rewrite R in Ctx. injection Ctx as <-. exact (body_frame _ _ _ _ _ Body0).
    + rewrite Ret in Skip,Live,Report |- *.
      destruct (integer_at x (call_machine c) st locals [] (b_label b) [] (JRet src) m fuel u half src X Input Slot
        ltac:(intros v ->; now left) State Live) as [z Value].
      refine (scalar_return (functions:=SelectRuntime.function_lower w) md c a ge lo (context x) (fn x) st locals (b_label b) m fuel u src z half xs Free
        (ex_intro _ _ (conj P R)) Area Entry RetType (proj1 Outside) Value Skip _). exists K,ro,arrays. split; [exact Heap|apply Report; [|exact I]].
      rewrite RetType. apply SelectFileExit.single. split; [destruct half; [exact (wrap_range S32 z)|exact (wrap_range S64 z)]|split; exact I].
  - destruct (lf_at (lc_frame l)) as [|name [pred|]|]; try contradiction. destruct Match as [-> _]. now elim (fresh_cut _ X).
Qed.

Theorem return_preserving_by paths (route : routing a) (Origins : SelectRuntime.origin_links w rt) (V : validated md) (Plain : plain_module md) (Keep : no_dropped_reads md)
    (Env : program_environment md ge) : forall x c l pc u, fam_return x = true -> site os md x l pc ->
  cuts os md pc = true -> reaches route c pc u -> (inv_by w md os a ge borrowed route) c l pc u ->
  SelectFileExit.replay paths md ge c l ->
  stays_on route (emitted x) -> forall result : FileCall.exit_contract, SelectCall.local_exit result ->
  (forall why v o, SelectFileExit.cleanup_by paths w ge (lf_locals (lc_frame l)) c why v o (lc_mem l) -> result c why v o (lc_mem l)) ->
  match lc_callers l with
  | [] => forall leaf, run_by route (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts os md) leaf c false l pc u
  | _ :: _ => exists after, invalidate_locals (lf_locals (lc_frame l)) (lc_mem l) = Some after /\
    (run_by route (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts os md)
      (region_post after (rep os md (inv_by w md os a ge borrowed route))) c false l pc u \/
     exists d, run_by route (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts os md)
      (region_post after (rep os md (inv_at_by w md os a ge borrowed route [d]))) c false l pc u)
  end.
Proof.
  intros x c l pc u Ok Site Cut Prefix Inv.
  refine (return_preserving_from paths _ _ route Origins V Plain Keep Env x c l pc u Ok Site Cut Prefix Inv _).
  destruct Inv as [Ready _ _ Path Replay]. destruct (lc_callers l) eqn:Stack; [|now split].
  split; [exact (SelectOutermost.entry_function _ _ _ _ Path Stack)|].
  split; [exact (SelectLifetime.reached_names _ _ _ _ _ V Plain Keep Env Ready Path)|].
  split; [exact (proj1 Replay)|]. intros next Steps.
  destruct Path as (fuel & init & first & Neg & Start & Run).
  assert (Later : reached md ge c next).
  { exists fuel,init,first. exact (conj Neg (conj Start (append_core _ _ _ _ _ Run Steps))). }
  exact (conj (Typed _ _ Ready Later) (proj2 (reached_ready _ _ _ _ _ V Plain Keep Env Ready Later))).
Qed.

Theorem return_preserving (route : routing a) (Origins : SelectRuntime.origin_links w rt) (V : validated md) (Plain : plain_module md) (Keep : no_dropped_reads md)
    (Env : program_environment md ge) : forall x c l pc u, fam_return x = true -> site os md x l pc ->
  cuts os md pc = true -> reaches route c pc u -> (inv_by w md os a ge borrowed route) c l pc u ->
  OpenLocated.open_reached OutsideStep md ge c l ->
  stays_on route (emitted x) -> forall result : FileCall.exit_contract, SelectCall.local_exit result ->
  (forall why v o, SelectFileExit.cleanup_result OutsideStep w ge (lf_locals (lc_frame l)) c why v o (lc_mem l) -> result c why v o (lc_mem l)) ->
  match lc_callers l with
  | [] => forall leaf, run_by route (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts os md) leaf c false l pc u
  | _ :: _ => exists after, invalidate_locals (lf_locals (lc_frame l)) (lc_mem l) = Some after /\
    (run_by route (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts os md)
      (region_post after (rep os md (inv_by w md os a ge borrowed route))) c false l pc u \/
     exists d, run_by route (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts os md)
      (region_post after (rep os md (inv_at_by w md os a ge borrowed route [d]))) c false l pc u)
  end.
Proof.
  intros x c l pc u Ok Site Cut Machine Inv Actual.
  exact (return_preserving_by (ir_runs OutsideStep) route Origins V Plain Keep Env x c l pc u Ok Site Cut Machine Inv
    (SelectFileExit.named _ _ _ _ _ Actual)).
Qed.

Corollary return_run_at_by paths (route : routing a) (Origins : SelectRuntime.origin_links w rt) (V : validated md) (Plain : plain_module md) (Keep : no_dropped_reads md)
    (Env : program_environment md ge) : forall x c l pc u, fam_return x = true -> site os md x l pc ->
  cuts os md pc = true -> reaches route c pc u -> inv_by w md os a ge borrowed route c l pc u ->
  SelectFileExit.replay paths md ge c l ->
  stays_on route (emitted x) -> forall result : FileCall.exit_contract, SelectCall.local_exit result ->
  (forall why v o, SelectFileExit.cleanup_by paths w ge (lf_locals (lc_frame l)) c why v o (lc_mem l) -> result c why v o (lc_mem l)) ->
  match lc_callers l with
  | [] => forall leaf, run_by route (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts os md) leaf c false l pc u
  | _ :: _ => run_by route (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts os md)
    (rep os md (inv_by w md os a ge borrowed route)) c false l pc u \/
  exists d, run_by route (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts os md)
    (rep os md (inv_at_by w md os a ge borrowed route [d])) c false l pc u
  end.
Proof.
  intros x c l pc u Ok Site Cut Machine Inv Actual Stay result LocalExit Project.
  pose proof (return_preserving_by paths route Origins V Plain Keep Env x c l pc u Ok Site Cut Machine Inv Actual Stay result LocalExit Project) as Run.
  destruct (lc_callers l); [exact Run|]. destruct Run as (after & _ & [Next|[d Next]]).
  - left. now apply (forget_regions_from route after).
  - right. exists d. now apply (forget_regions_from route after).
Qed.

Corollary return_run_at (route : routing a) (Origins : SelectRuntime.origin_links w rt) (V : validated md) (Plain : plain_module md) (Keep : no_dropped_reads md)
    (Env : program_environment md ge) : forall x c l pc u, fam_return x = true -> site os md x l pc ->
  cuts os md pc = true -> reaches route c pc u -> inv_by w md os a ge borrowed route c l pc u ->
  OpenLocated.open_reached OutsideStep md ge c l ->
  stays_on route (emitted x) -> forall result : FileCall.exit_contract, SelectCall.local_exit result ->
  (forall why v o, SelectFileExit.cleanup_result OutsideStep w ge (lf_locals (lc_frame l)) c why v o (lc_mem l) -> result c why v o (lc_mem l)) ->
  match lc_callers l with
  | [] => forall leaf, run_by route (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts os md) leaf c false l pc u
  | _ :: _ => run_by route (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts os md)
    (rep os md (inv_by w md os a ge borrowed route)) c false l pc u \/
  exists d, run_by route (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts os md)
    (rep os md (inv_at_by w md os a ge borrowed route [d])) c false l pc u
  end.
Proof.
  intros x c l pc u Ok Site Cut Machine Inv Actual.
  exact (return_run_at_by (ir_runs OutsideStep) route Origins V Plain Keep Env x c l pc u Ok Site Cut Machine Inv
    (SelectFileExit.named _ _ _ _ _ Actual)).
Qed.


(** With no caller left in this file, the return ends the run. The
    driver can choose any invariant for the next cut because the
    machine never reaches one. *)
Corollary return_top_at_by paths leaf (route : routing a) (Origins : SelectRuntime.origin_links w rt) (V : validated md) (Plain : plain_module md) (Keep : no_dropped_reads md)
    (Env : program_environment md ge) : forall x c l pc u, fam_return x = true -> site os md x l pc ->
  cuts os md pc = true -> reaches route c pc u -> inv_by w md os a ge borrowed route c l pc u ->
  SelectFileExit.replay paths md ge c l -> lc_callers l = [] ->
  stays_on route (emitted x) -> forall result : FileCall.exit_contract, SelectCall.local_exit result ->
  (forall why v o, SelectFileExit.cleanup_by paths w ge (lf_locals (lc_frame l)) c why v o (lc_mem l) -> result c why v o (lc_mem l)) ->
  run_by route (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts os md) leaf c false l pc u.
Proof.
  intros x c l pc u Ok Site Cut Machine Inv Actual Empty Stay result LocalExit Project.
  pose proof (return_run_at_by paths route Origins V Plain Keep Env x c l pc u Ok Site Cut Machine Inv Actual Stay result LocalExit Project) as Run.
  rewrite Empty in Run. exact (Run leaf).
Qed.

Corollary return_top_at leaf (route : routing a) (Origins : SelectRuntime.origin_links w rt) (V : validated md) (Plain : plain_module md) (Keep : no_dropped_reads md)
    (Env : program_environment md ge) : forall x c l pc u, fam_return x = true -> site os md x l pc ->
  cuts os md pc = true -> reaches route c pc u -> inv_by w md os a ge borrowed route c l pc u ->
  OpenLocated.open_reached OutsideStep md ge c l -> lc_callers l = [] ->
  stays_on route (emitted x) -> forall result : FileCall.exit_contract, SelectCall.local_exit result ->
  (forall why v o, SelectFileExit.cleanup_result OutsideStep w ge (lf_locals (lc_frame l)) c why v o (lc_mem l) -> result c why v o (lc_mem l)) ->
  run_by route (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts os md) leaf c false l pc u.
Proof.
  intros x c l pc u Ok Site Cut Machine Inv Actual.
  exact (return_top_at_by (ir_runs OutsideStep) leaf route Origins V Plain Keep Env x c l pc u Ok Site Cut Machine Inv
    (SelectFileExit.named _ _ _ _ _ Actual)).
Qed.


(** A caller that accepts cleanup in any memory can use the memory
    at the return instruction in particular. *)
Corollary return_run_for (route : routing a) (Origins : SelectRuntime.origin_links w rt) (V : validated md) (Plain : plain_module md) (Keep : no_dropped_reads md)
    (Env : program_environment md ge) : forall x c l pc u, fam_return x = true -> site os md x l pc ->
  cuts os md pc = true -> reaches route c pc u -> (inv_by w md os a ge borrowed route) c l pc u ->
  OpenLocated.open_reached OutsideStep md ge c l ->
  stays_on route (emitted x) -> forall result : FileCall.exit_contract, SelectCall.local_exit result ->
  (forall why v o m, SelectFileExit.cleanup_result OutsideStep w ge (lf_locals (lc_frame l)) c why v o m -> result c why v o m) ->
  run_by route (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts os md)
    (rep os md (inv_by w md os a ge borrowed route)) c false l pc u \/
  exists d, run_by route (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts os md)
    (rep os md (inv_at_by w md os a ge borrowed route [d])) c false l pc u.
Proof.
  intros x c l pc u Ok Site Cut Machine Inv Actual Stay result LocalExit Project.
  pose proof (return_run_at route Origins V Plain Keep Env x c l pc u Ok Site Cut Machine Inv Actual Stay result LocalExit
    (fun why v o => Project why v o (lc_mem l))) as Run.
  destruct (lc_callers l); [left; apply Run|exact Run].
Qed.

(** A caller that needs only the returned words and heap can forget
    which locals the callee freed. *)
Corollary return_run_by (route : routing a) (Origins : SelectRuntime.origin_links w rt) (V : validated md) (Plain : plain_module md) (Keep : no_dropped_reads md)
    (Env : program_environment md ge) : forall x c l pc u, fam_return x = true -> site os md x l pc ->
  cuts os md pc = true -> reaches route c pc u -> (inv_by w md os a ge borrowed route) c l pc u ->
  OpenLocated.open_reached OutsideStep md ge c l ->
  stays_on route (emitted x) ->
  run_by route (OutsideStep:=OutsideStep) FileCall.owned (SelectFileExit.file_result OutsideStep w ge) ge lo (cuts os md)
    (rep os md (inv_by w md os a ge borrowed route)) c false l pc u \/
  exists d, run_by route (OutsideStep:=OutsideStep) FileCall.owned (SelectFileExit.file_result OutsideStep w ge) ge lo (cuts os md)
    (rep os md (inv_at_by w md os a ge borrowed route [d])) c false l pc u.
Proof.
  intros x c l pc u Ok Site Cut Machine Inv Actual Stay.
  exact (return_run_for route Origins V Plain Keep Env x c l pc u Ok Site Cut Machine Inv Actual Stay _
    (SelectFileExit.local_result OutsideStep w ge) (SelectFileExit.forget_cleanup OutsideStep w ge _ c)).
Qed.

Theorem return_run (Origins : SelectRuntime.origin_links w rt) (V : validated md) (Plain : plain_module md) (Keep : no_dropped_reads md)
    (Env : program_environment md ge) : forall x c l pc u, fam_return x = true -> site os md x l pc ->
  cuts os md pc = true -> amd64_reaches a c pc u -> rel c l pc u ->
  OpenLocated.open_reached OutsideStep md ge c l ->
  run c false l pc u \/ exists d, segment FileCall.owned (SelectFileExit.file_result OutsideStep w ge) a hs ge lo (cuts os md)
    (rep os md (inv_at w md os a ge borrowed [d])) c false l pc u.
Proof.
  intros x c l pc u Ok Site Cut Machine Inv Actual.
  exact (return_run_by (FileRun a hs) Origins V Plain Keep Env x c l pc u Ok Site Cut Machine Inv Actual
    (file_stays a hs _)).
Qed.

(** A data return ends a call from outside the file. The three kinds
    of suspended caller all expect a fixed result, so none can await
    a data return. The current call still has to restore its caller's
    registers and roots when the packet is empty. *)
Theorem data_run_by (mode : routing a) (H : SelectRuntime.honest w rt) x c l pc u :
  OpenLocated.open_reached OutsideStep md ge c l -> fam_data x = true -> site os md x l pc ->
  reaches mode c pc u -> inv_by w md os a ge borrowed mode c l pc u ->
  run_by mode (OutsideStep:=OutsideStep) FileCall.owned (SelectFileExit.file_result OutsideStep w ge) ge lo
    (cuts os md) (rep os md (inv_by w md os a ge borrowed mode)) c false l pc u.
Proof.
  intros Actual Ok (X & Fn & List & Match) Machine [Ready Outside _ Path Replay Map Phase Roots Program LiveState Bank].
  unfold fam_data in Ok. destruct (action x) as [| | |n eb|] eqn:Act; try discriminate.
  destruct (eb_jump eb) as [q| |] eqn:Jump; try discriminate.
  destruct q; try discriminate. rename v into src. destruct (fn_ret (fn x)) eqn:Sig; try discriminate.
  rewrite !andb_true_iff,Z.eqb_eq in Ok. destruct Ok as [[[[Input Framed] Depth] Kind] No].
  assert (Empty : resumes os md x = []).
  { apply SelectALU.no_resumes. apply Forall_forall. intros line InL. apply forallb_forall with (x:=line) in No; [|exact InL].
    exact (uninterrupted_outside _ _ _ (fun name => SelectExternal.runtime_external _ _ name Built) No). }
  unfold matches in Match. rewrite Act in Match.
  destruct Phase as [inner fr st cs fuel pc u Fr _ _ _ _|l pc u Control State _|l pc u r d Resume _ _|].
  4: { contradiction. }
  { unfold call_frame in Fr. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks _); [discriminate|].
    injection Fr as <-. cbn [lc_frame placed lf_at fr_at] in Match. now destruct (variadic_func _). }
  2: { destruct (lf_at (lc_frame l)) as [|name [pred|]|]; try contradiction. destruct Match as [-> _]. now elim (fresh_cut _ X). }
  destruct Control as (Doom & Locals & _). destruct State as [base Active].
  destruct (item_facts _ _ X) as (Member & _ & P & R & _). apply nth_error_In in Member.
  destruct l as [[f st locals doom pt] cs m fuel].
  cbn [lc_frame lf_doomed lf_locals lf_fn lf_at] in Fn,Match,Doom,Locals. subst f doom.
  destruct pt as [|name [pred|]|]; try contradiction.
  destruct Match as (-> & b & pre & post & B & E & Aligned & Prefix & Nil & Point). injection Point as -> -> ->.
  pose proof Aligned as (Name & _ & _ & Body & _ & End & Groups).
  unfold ending in End. rewrite Jump in End. destruct End as [J Tail].
  assert (Ret : b_jump b = JRet src).
  { destruct (b_jump b); try discriminate; unfold Abi.lower_jump in J;
      repeat match type of J with context [match ?z with _ => _ end] => destruct z end; congruence. }
  apply Forall_app in Groups as [_ Groups]. apply intervals_cover in Groups. rewrite Nil in Groups.
  set (xs := flat_map source post ++ residual b (pre ++ post)) in *.
  assert (Erased : prepared_insts xs = []).
  { unfold xs,prepared_insts in *. rewrite flat_map_app,Tail,app_nil_r. inversion Groups. reflexivity. }
  pose proof (executing os (index x) (fn x) (lowered x) (context x) n b eb (pre ++ post) [] B E) as Pos.
  rewrite app_nil_r in Pos. specialize (Pos Aligned). cbn [flat_map app] in Pos.
  unfold group_lines,jump_lines in Pos. rewrite <- Body,Jump,length_app in Pos.
  cbn [List.length] in Pos. rewrite Nat.add_succ_r in Pos.
  assert (Here : placed_at (output_lines os) (start os x) (emitted x)).
  { unfold start,emitted. rewrite Act,Jump, <- Name. exact (position_lines _ _ _ _ _ List _ _ _ Pos). }
  pose proof (straight _ _ X eq_refl Empty) as Inside.
  unfold emitted in Here,Inside. rewrite Act,Jump,<- Name in Here,Inside.
  pose proof (continuation _ _ _ _ _ _ _ _ Active) as Cont.
  destruct cs as [|[lf pd] cs].
  2: { destruct Cont as [(inner & caller & d & resume & _ & _ & _ & _ & Ty & _)|[Adapter|[Thunk|[Promoted|(n' & Buf & _)]]]].
       5: { cbn [lc_frame lf_fn] in Buf. rewrite Sig in Buf. discriminate. }
       - cbn [lc_frame lf_fn] in Ty. rewrite Sig in Ty. destruct Ty as [Ty|[[Ty _]|[Ty _]]]; try discriminate.
         destruct d as [[[dst|]|]| |]; discriminate.
       - destruct Adapter as (_ & inner & caller & d & resume & parent & before & ls & _ & _ & _ & _ & _ & _ & Window & _).
         unfold adapter_window in Window. destruct (Abi.generic_result _) in Window.
         destruct Window as (_ & _ & res & done & retok & exc & finish & last & _ & _ & Ty & _).
         cbn [lc_frame lf_fn] in Ty. rewrite Sig in Ty. simpl in Ty. intuition discriminate.
       - destruct Thunk as (inner & caller & d & resume & parent & before & ls & entry & mid & outgoing & alloc & pop & _ & _ & _ & _ & Ty & _).
         cbn [lc_frame lf_fn] in Ty. rewrite Sig in Ty. destruct d as [[dst|]|]; discriminate.
       - destruct Promoted as (inner & caller & d & resume & parent & before & ls & _ & _ & _ & _ & _ & _ & _ & Window & _).
         unfold promoted_window in Window. destruct (Abi.generic_result _) in Window.
         destruct Window as (res & done & retok & exc & finish & last & _ & _ & Ty & _).
         cbn [lc_frame lf_fn] in Ty. rewrite Sig in Ty. simpl in Ty. intuition discriminate. }
  change (base = call_machine c) in Cont. subst base.
  destruct Roots as (K & ro & arr & Kept & [Out _] & [Cells _] & _ & Pages & Lock).
  pose proof Program as (V & Plain & Reads & Env).
  rewrite Ret in Path,Active,Kept,Cells,Replay,Actual,LiveState,Out |- *.
  set (first := at_inst (fn x) st locals [] (b_label b) xs (JRet src) m fuel).
  set (last := at_inst (fn x) st locals [] (b_label b) [] (JRet src) m fuel).
  pose proof (local_locations ge lo [] (fn x) st locals [] (b_label b) xs [] (JRet src) m fuel Erased) as Strip.
  rewrite app_nil_r in Strip. pose proof (local_run _ _ _ _ _ Strip) as Skip.
  destruct (SelectPollPath.follow _ _ _ _ _ _ K m ro u V Plain Reads Env Ready Path Strip Cells) as (_ & Live & Current).
  pose proof (here _ _ _ _ _ _ _ _ Active) as State.
  destruct (pair_at x (call_machine c) st locals [] (b_label b) [] (JRet src) m fuel u src X Input State
    (Typed _ _ Ready Live) ltac:(intros nm ->; now left)) as (addr & lw & cap & Pair & Value & Fits & Root).
  specialize (Value ge). specialize (Root K ro Current).
  destruct (end_locals w md ge c (fn x) st locals [] (b_label b) xs (JRet src) m fuel u _ _ K Program Ready Path P R Locals
    LiveState Out) as [[Away _] Release].
  assert (Entry : call_function c = fn x) by (symmetry; exact (SelectOutermost.entry_function _ _ _ _ Path eq_refl)).
  destruct State as (pl & ctx & Plan & Ctx & Body0). cbn [lc_frame lf_fn] in Plan,Ctx.
  rewrite P in Plan. injection Plan as <-. rewrite R in Ctx. injection Ctx as <-.
  pose proof (body_frame _ _ _ _ _ Body0) as Frame.
  pose proof (area _ _ _ _ _ _ _ _ Active _ _ P R) as Area.
  assert (New : SelectDataFrame.returning w md c last (context x) K ro arr u).
  { constructor; try assumption; [destruct Kept; constructor; assumption|exact (links _ _ _ _ _ _ _ _ Active)|exact (current_limit _ _ _ _ _ _ _ _ Active)]. }
  assert (Answer : forall r, returned_data m (WPtr (mkPtr (wrap S64 addr) cap)) = Some r ->
    lfinal ge lo last (match r with inl ys => RetData ys | inr why => Semantics.Trap why end)).
  { intros r Result. exists st. split; [apply loses_same|].
    unfold final,Semantics.step,jump_step. cbn -[value_x view returned_data invalidate_locals]. rewrite Sig.
    cbn -[value_x view returned_data invalidate_locals]. unfold lo in Value. cbn [layout_of lo_place allocated_layout] in Value.
    rewrite Value. cbn -[returned_data invalidate_locals]. rewrite Result.
    destruct r; [|reflexivity]. destruct (Release u (SelectRetained.history_at _ _ _ _ _ _ _ _ Kept)) as (t & Free & _).
    unfold return_step. cbn -[invalidate_locals]. now rewrite Free. }
  assert (Operand : SelectTerms.guard_operand lo last lw cap).
  { intros OpKind. destruct src as [nm|z|g]; [| |contradiction].
    2: { destruct OpKind as [(tag & id & -> & _)| ->]; discriminate. }
    exists nm,(wrap S64 addr). split.
    - cbn [last at_inst lc_frame lf_fn lf_at SelectTerms.checked_operand]. now rewrite Sig.
    - unfold value_x in Value. destruct (lookup nm (view (lo_place lo (fn x)) st)) eqn:Lookup; [|discriminate].
      injection Value as ->. exact Lookup. }
  refine (SelectDataRun.execute a mode ge lo (cuts os md) _ w md c last (context x) K ro arr Ready Outside
    (eq_trans (f_equal fn_ret Entry) Sig) _ first _ u src addr lw cap (b_label b) (ex_intro _ os (conj Built (conj eq_refl Unique)))
    H Framed (proj1 Replay) New _ _ Pair Fits Root Operand (fun ys => Answer (inl ys)) _ Skip Here Inside Machine).
  - intros t ys [Heap Back Exit Scanned Links Limit Released Mapping] v Final ExitType M Same Old Words _.
    apply (SelectFileExit.forget_cleanup _ _ _ (lf_locals (lc_frame last))).
    refine (SelectFileExit.finish OutsideStep w md ge c (context x) last t K ro arr Ready Program
      (extend_run _ _ _ _ _ _ Actual (OpenLocated.lift_run _ _ _ _ _ Skip)) eq_refl Heap Release Away Back Exit Scanned Links Limit
      Released Mapping (outer_bank _ _ _ Bank) _ v (proj1 Replay) _ Final ExitType M Same Old (conj Words I)).
    rewrite Entry,Sig. intros [| |] Bad; discriminate.
  - exact (proj1 (SelectMapActive.active_shape w md os rt a c (call_machine c) first u K ro arr V Ready (SelectRuntime.linked_origins _ _ H)
      Map Member Active Kept (proj1 Pages))).
  - rewrite (proj1 (proj2 Frame)). unfold at_slot.
    rewrite Zminus_mod,Depth,(Zminus_mod (stack (call_machine c)) 8),(entry_aligned _ _ _ _ _ _ _ _ Active). reflexivity.
  - intros t why New' B' M A C Err.
    refine (SelectReport.failure_segment_by (SelectFileExit.failure OutsideStep w ge) os md x a mode ge lo _ w c last last u t
      K ro arr cap 8 Syntax.Read 8 why (call_machine c) Built Unique X _ (SelectLoad.kind_member _ _ _ _ Kind) Ready
      (conj (Z.le_refl _) eq_refl) eq_refl (SelectDataFrame.registers _ _ _ _ _ _ _ _ _ New')
      (SelectDataFrame.area _ _ _ _ _ _ _ _ _ New') (SelectDataFrame.heap _ _ _ _ _ _ _ _ _ New) M B' _ _ _
      (rt_refl _ _ _) eq_refl (Answer (inr why) Err)).
    + unfold SelectPanic.link_ok. now rewrite Framed.
    + now rewrite C.
    + unfold supported_check. split; [lia|auto].
    + right. now rewrite A.
Qed.

(** ## Falling through to another item

    The next source instruction can have location annotations in
    front of it. The last machine instruction takes these extra
    located steps before handing control to the next cut. *)
Lemma plain_facts x : plain_lines x = true -> emitted x <> [] /\ resumes os md x = [] /\
  forall route : routing a, stays_on route (emitted x).
Proof.
  unfold plain_lines,resumes. generalize (start os x). destruct (emitted x) as [|line lines]; [discriminate|].
  intros base Test. split; [discriminate|].
  assert (Facts : forall l, In l (line :: lines) -> uninterrupted (outside_code (output_lines os)) l = true /\
    forall (route : routing a) u, stays route l u).
  { intros l Here. apply forallb_forall with (x:=l) in Test; [|exact Here].
    destruct l as [| |op suf args|]; try discriminate. cbn [plain_line] in Test.
    apply andb_true_iff in Test as [Names _]. rewrite !orb_true_iff,!String.eqb_eq in Names.
    destruct Names as [[[[[[[->| ->]| ->]| ->]| ->]| ->]| ->]| ->];
      (split; [reflexivity|intros route u; apply ordinary_here; discriminate]). }
  split.
  - clear Test. revert Facts base. generalize (line :: lines) as ls.
    induction ls as [|first rest IH]; intros Facts base; [reflexivity|]. cbn [numbered].
    rewrite (uninterrupted_line _ md _ (proj1 (Facts first (or_introl eq_refl)))). apply IH. intros; apply Facts; now right.
  - intros route l H. exact (proj2 (Facts l H) route).
Qed.

Lemma settle {result : FileCall.exit_contract} c lines pc l u (post done : option target -> lconfig -> machine -> Prop) :
  forallb plain_line lines = true -> lines <> [] ->
  (forall dst last v, lreachable ge lo l last -> post dst last v -> exists next, lreachable ge lo last next /\ done dst next v) ->
  fragment result a c ge lo post lines pc l u -> fragment result a c ge lo done lines pc l u.
Proof.
  revert pc l u. induction lines as [|line tail IH]; intros pc l u Test Nonempty End Run; [contradiction|].
  cbn [forallb] in Test. apply andb_true_iff in Test as [Form More]. destruct line; try discriminate.
  destruct Run as [Safe Run]. split; [exact Safe|]. intro h. specialize (Run h).
  match type of Run with context [file_step _ _ _ ?i _] => destruct (file_step a h pc i u) as [[[j|why] v]|] end;
    [|exact Run|contradiction].
  destruct Run as (last & Reach & [[-> Rest]|(dst & At & Final)]).
  - destruct tail as [|t ts].
    + destruct (End None last v Reach Rest) as (next & Path & Ready). exists next.
      split; [eapply rt_trans; eassumption|left; auto].
    + exists last. split; [exact Reach|]. left. split; [reflexivity|].
      apply IH; [exact More|discriminate| |exact Rest]. intros dst final w' Path. apply End. eapply rt_trans; eassumption.
  - destruct (End _ _ _ Reach Final) as (next & Path & Ready). exists next.
    split; [eapply rt_trans; eassumption|right; now exists dst].
Qed.

Lemma fallthrough_by {result : FileCall.exit_contract} (route : routing a) (Origins : SelectRuntime.origin_links w rt) x c l pc u n eb k op i : action x = Instruction n eb k op -> plain_lines x = true ->
  (forall xs, source_shape op xs -> xs = [i]) ->
  site os md x l pc -> inv_by w md os a ge borrowed route c l pc u ->
  (forall s0 st locals cs b rest j m fuel, let curr := at_inst (fn x) st locals cs b (i::rest) j m fuel in
    active_frame w md os a c s0 curr u -> active md s0 curr u -> located_operands lo curr ->
    private_impl result md c s0 a ge lo (reinst_lines (context x) b op) curr u
      (fun dst next => dst = None /\ exists last, next = at_inst (fn x) last locals cs b rest j m fuel)) ->
  run_by route (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts os md)
    (region_post (lc_mem l) (rep os md (inv_by w md os a ge borrowed route))) c false l pc u.
Proof.
  intros Act Plain Shape Site Inv Local. pose proof Site as (X & Fn & List & Match).
  destruct (plain_facts x Plain) as (Nonempty & No & Stay).
  unfold matches in Match. rewrite Act in Match. pose proof Inv as [Ready Outside Origin Path Replay Back Phase].
  destruct Phase as [inner fr st cs fuel pc u Fr _ _ _ _|l pc u Control [s0 CurrentFrame] _|l pc u r d Resume _ _|].
  4: { contradiction. }
  - unfold call_frame in Fr. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks _); [discriminate|].
    injection Fr as <-. cbn [lc_frame placed lf_at fr_at] in Match. now destruct (variadic_func _).
  - destruct l as [[f st locals doom pt] cs m fuel]. pose proof Control as (Doom & Locals & NegFuel & _).
    cbn [lc_frame lc_callers lf_doomed lf_locals lf_fn lf_at] in Fn,Match,Doom,Locals.
    subst f doom. destruct pt as [|name [pred|]|]; try contradiction.
    destruct Match as [[-> At]|[Bad _]]; [|rewrite No in Bad; contradiction].
    pose proof (instruction_position os _ _ _ _ _ _ Act At) as Pos.
    pose proof At as (b & pre & g & post & B & E & Aligned & Prefix & Pick & Point & Form).
    pose proof (Shape _ Form) as Src. rewrite Src in Point. injection Point as -> -> ->.
    assert (Al : aligned (lowered x) b eb ((pre ++ [g]) ++ post)) by (rewrite <- app_assoc; exact Aligned).
    destruct (suffix_site os md x X List n b eb (pre ++ [g]) post B E Al) as (Cut & locs & rest & Parts & Empty & Next).
    rewrite <- app_assoc in Parts. cbn [app] in Parts. rewrite Parts in *.
    rewrite flat_map_app,Prefix in Cut,Next. cbn [flat_map] in Cut,Next. rewrite Pick,!app_nil_r,flat_map_app,length_app,Nat.add_assoc in Cut,Next.
    cbn [flat_map] in Cut,Next. rewrite app_nil_r in Cut,Next.
    set (here := at_inst (fn x) st locals cs (b_label b) (i :: locs ++ rest) (b_jump b) m fuel).
    set (successor := fun (dst : option target) last => dst = None /\ exists s,
      last = at_inst (fn x) s locals cs (b_label b) rest (b_jump b) m fuel).
    assert (Code : emitted x = reinst_lines (context x) (b_label b) op) by (unfold emitted; now rewrite Act,(proj1 Aligned)).
    refine (run_position_by w md os a ge borrowed route x c s0 here _ u (emitted x) successor (Stay route) Origins Site Inv Pos Nonempty CurrentFrame ltac:(discriminate) _
      (straight _ _ X eq_refl No) _).
    + pose proof (Local s0 st locals cs (b_label b) (locs ++ rest) (b_jump b) m fuel CurrentFrame (SelectInv.here _ _ _ _ _ _ _ _ CurrentFrame) (Typed _ _ Ready Path) (bounds_at _ _ _ _ _ _ _ _ CurrentFrame) (SelectInv.here _ _ _ _ _ _ _ _ CurrentFrame)) as Impl.
      rewrite <- Code in Impl. intros _ _ end_at. unfold plain_lines in Plain.
      destruct (emitted x) as [|line tail]; [contradiction|]. intros j Placed.
      eapply settle; [exact Plain|discriminate| |exact (Impl j Placed)].
      intros dst last v _ [[[-> [s ->]] Rep] Effect]. exists (at_inst (fn x) s locals cs (b_label b) rest (b_jump b) m fuel).
      split; [now apply skip_locations|]. split; [split; [split; [reflexivity|now exists s]|exact Rep]|].
      destruct Effect as [Same (ds & Steps & (Names & Later & Words) & Flow)]. split; [exact Same|].
      exists ds. split; [eapply rt_trans; [exact Steps|now apply local_locations]|].
      split; [|exact Flow]. split; [exact Names|]. split; [|exact Words].
      etransitivity; [|exact Later]. symmetry. exact (skip_declarations _ rest Empty).
    + intros dst last j Reach [-> [s ->]] Dst. unfold destination in Dst. subst j.
      unfold start,emitted. rewrite Act. split; [exact Cut|]. split; [now apply Next|].
      split; [reflexivity|]. split; [exact Locals|]. split; [exact NegFuel|intros; discriminate].
  - destruct (lf_at (lc_frame l)) as [|name [pred|]|]; try contradiction.
    destruct Match as [[-> _]|[Bad _]]; [now elim (fresh_cut _ X)|rewrite No in Bad; contradiction].
Qed.

Hypothesis Valid : validated md.

Lemma temp_at x n k : In x (items md) -> has_temp x n k = true ->
  In (n,k) (pm_temps (placement_of x)) /\ (forall j, In (n,j) (pm_temps (placement_of x)) -> j = k).
Proof.
  intros X Test. unfold has_temp in Test. apply existsb_exists in Test as ([t cls] & Member & Test).
  apply andb_true_iff in Test as [N K]. cbn [fst snd] in N,K. apply name_eqb_true in N. subst t.
  assert (cls = k) by (destruct cls,k; discriminate || reflexivity). subst cls. split; [exact Member|].
  intros j J. eapply LocatedCuts.unique_class; [|exact J|exact Member]. apply (valid_function_temps md _ Valid).
  apply nth_error_In with (index x). exact (proj1 (item_facts _ _ X)).
Qed.

Lemma dest_reg x d s u : writes_reg x d = true -> exists r, nm_find d (rc_reg (context x)) = Some r /\
  output_home (placement_of x) (context x) s u d.
Proof.
  unfold writes_reg,output_home. destruct (pm_home _ _) as [r| |] eqn:Home; try discriminate.
  intro Saved. exists r. rewrite (reg_at _ _ _ Home). repeat split. intro CS.
  assert (Found : existsb (fun rd => hreg_eqb r (fst rd)) (rc_saves (context x)) = true)
    by (destruct r; try exact Saved; cbn in CS; intuition discriminate).
  apply existsb_exists in Found as ([t off] & Member & Eq). exists off.
  assert (r = t) by (destruct r,t; reflexivity || discriminate). now subst t.
Qed.

(** A function can write a temporary to its stack slot without
    overwriting a saved register. The caller supplies the space even
    for slots that the function has yet to read. *)
Lemma free_slot x c s l u n k d : In x (items md) -> active_frame w md os a c s l u ->
  lf_fn (lc_frame l) = fn x -> In (n,k) (pm_temps (placement_of x)) -> occupies (placement_of x) n k (HSlot d) ->
  slot_ok (context x) s u d.
Proof.
  intros X State Fn InT Occ. destruct (item_facts _ _ X) as (_ & _ & Plan & Ctx & _).
  pose proof (SelectInv.slots _ _ _ _ _ _ _ _ State) as Access. rewrite Fn in Access. exact (Access _ _ n k d Plan Ctx InT Occ).
Qed.

Lemma flight_spec x : fam_flight x = true -> exists n eb k idx p d delta,
  action x = Instruction n eb k (EPlain idx (PInst (FPlain (flight_add p d delta)))) /\ flight_ok x p d delta = true.
Proof.
  unfold fam_flight. repeat match goal with |- context [match ?t with _ => _ end] =>
    destruct t eqn:?; try discriminate end. rewrite andb_true_iff,name_eqb_true. intros [-> Test].
  do 7 eexists. split; [reflexivity|exact Test].
Qed.

(** Both pointer words have physical homes. Only a change of root
    slot needs a memory transfer before the address calculation. *)
Theorem flight_run_by {result : FileCall.exit_contract} (route : routing a) (Origins : SelectRuntime.origin_links w rt) : preserving_by w md os a ge borrowed route (result:=result) fam_flight.
Proof.
  intros x c l pc u Ok Site Cut Machine Inv. pose proof (proj1 Site) as X.
  destruct (flight_spec x Ok) as (n & eb & k & idx & p & d & delta & Act & Test).
  unfold flight_ok in Test. destruct (integer_immediate _ _) as [iv|] eqn:Imm; [|discriminate].
  rewrite !andb_true_iff,negb_true_iff in Test.
  destruct Test as [[[[[[NZ Input] Dest] Write] From] To] Plain].
  refine (fallthrough_by route Origins x c l pc u _ _ _ _ (flight_add p d delta) Act Plain (fun _ H => H) Site Inv _).
  intros s0 st locals cs b rest j m fuel curr CurrentFrame State Reads.
  destruct (item_facts _ _ X) as (_ & _ & Plan & Ctx & _).
  assert (Pm : lo_place lo (fn x) = placement_of x).
  { change (function_placement (Abi.module_symbols md) (fn x) = placement_of x). unfold function_placement. now rewrite Plan,Ctx. }
  unfold register_input in Input. destruct (pm_home _ _) as [src| |] eqn:Home; try discriminate.
  destruct (temp_at _ _ _ X Input) as [PI PK]. destruct (temp_at _ _ _ X Dest) as [DI DK].
  destruct (dest_reg x d s0 u Write) as (dst & Dst & Out).
  destruct (lower_at _ _ From) as (from & SlotP & LowP). destruct (lower_at _ _ To) as (dest & SlotD & LowD).
  specialize (Reads p P (or_introl eq_refl)). cbn [curr at_inst lc_frame lf_fn lf_store] in Reads. rewrite Pm in Reads.
  destruct (Reads PI) as (v & _ & Read & _).
  assert (Ptr : exists addr cap, v = WPtr (mkPtr addr cap)).
  { unfold read_temp in Read. destruct (st (pm_home _ _)) as [[addr| |]| |]; try discriminate.
    destruct (st (pm_lower _ _)) as [| |cap]; try discriminate. injection Read as <-. now exists addr,cap. }
  destruct Ptr as (addr & cap & ->).
  refine (SelectFlight.immediate_flight md c s0 a ge (lowered x) (context x) idx (fn x) st locals cs b rest j m fuel
    p d delta iv src dst from dest addr cap u Plan Ctx _ _ _ _ (reg_at _ _ _ Home) _ Dst _ SlotP _ SlotD _ _ _ Imm NZ).
  all: unfold lo,layout_of in Pm; try rewrite Pm; try assumption.
  intros _. split.
  - exact (free_slot _ _ _ _ _ _ _ _ X CurrentFrame eq_refl PI (or_intror (conj eq_refl (eq_sym LowP)))).
  - exact (free_slot _ _ _ _ _ _ _ _ X CurrentFrame eq_refl DI (or_intror (conj eq_refl (eq_sym LowD)))).
Qed.

Lemma copy_spec x : fam_copy x = true -> exists n eb k idx d (half : bool) src,
  let cls := if half then W else L in
  action x = Instruction n eb k (EPlain idx (PInst (FPlain (Let d cls Copy [src])))) /\ copy_ok x d cls src = true.
Proof.
  unfold fam_copy. repeat match goal with |- context [match ?t with _ => _ end] =>
    destruct t eqn:?; try discriminate end; intro Test; do 5 eexists; [exists true|exists false].
  all: eexists; split; [reflexivity|exact Test].
Qed.

(** A coalesced copy emits no instruction, so it cannot take a
    machine step here. The nonempty listing rules out that case
    when both operands occupy registers. *)
Theorem copy_run_by {result : FileCall.exit_contract} (route : routing a) (Origins : SelectRuntime.origin_links w rt) : preserving_by w md os a ge borrowed route (result:=result) fam_copy.
Proof.
  intros x c l pc u Ok Site Cut Machine Inv. pose proof (proj1 Site) as X.
  destruct (copy_spec x Ok) as (n & eb & k & idx & d & half & src & Act & Test).
  unfold copy_ok in Test. rewrite !andb_true_iff in Test. destruct Test as [[[Dest Write] Input] Plain].
  refine (fallthrough_by route Origins x c l pc u _ _ _ _ (Let d (if half then W else L) Copy [src]) Act Plain _ Site Inv _).
  { destruct half; auto. }
  intros s0 st locals cs b rest j m fuel curr CurrentFrame State Reads.
  destruct (item_facts _ _ X) as (_ & _ & Plan & Ctx & _).
  assert (Pm : lo_place lo (fn x) = placement_of x).
  { change (function_placement (Abi.module_symbols md) (fn x) = placement_of x). unfold function_placement. now rewrite Plan,Ctx. }
  destruct (temp_at _ _ _ X Dest) as [DI DK].
  destruct (integer_at x s0 st locals cs b (Let d (if half then W else L) Copy [src] :: rest) j m fuel u half src X Input
    (fun t k off InT Home => free_slot _ _ _ _ _ _ _ _ X CurrentFrame eq_refl InT (or_introl (eq_sym Home)))
    ltac:(intros v ->; now left) State Reads) as [z Value].
  assert (Out : output_home (placement_of x) (context x) s0 u d).
  { apply orb_true_iff in Write as [Reg|Slot].
    - now destruct (dest_reg x d s0 u Reg) as (? & _ & Out).
    - unfold spilled in Slot. destruct (pm_home _ _) as [|off|] eqn:Home; try discriminate.
      destruct (spill_at _ _ _ Home) as [No Place]. unfold output_home. rewrite No. exists off.
      split; [exact Place|]. split; [exact Home|]. exact (free_slot _ _ _ _ _ _ _ _ X CurrentFrame eq_refl DI (or_introl (eq_sym Home))). }
  rewrite <- Pm in DI,DK,Out.
  pose proof (memory_copy (result:=result) md c s0 a ge _ _ idx _ st locals cs b rest j m fuel d half src u z Plan Ctx DI DK Value Out) as Move.
  destruct src as [t| |]; [|apply Move; discriminate|contradiction].
  destruct (nm_find d (rc_reg (context x))) as [r|] eqn:Dst; [|apply Move; congruence].
  destruct (nm_find t (rc_reg (context x))) as [s|] eqn:Src; [|apply Move; congruence].
  unfold output_home in Out. rewrite Dst in Out. destruct Out as [Home Saved].
  unfold input_word in Value. rewrite Src in Value. destruct Value as [Lookup ->].
  refine (register_copy md c s0 a ge _ _ idx _ st locals cs b rest j m fuel d half t u s r Plan Ctx Src Dst _ DI DK Home Saved (Lookup ge)).
  destruct (String.eqb (hreg64 s) (hreg64 r) && (negb half || temp_is_w (context x) t)) eqn:Erased; [|reflexivity].
  unfold plain_lines,emitted in Plain. rewrite Act in Plain.
  destruct half; unfold reinst_lines,rpinst_lines,rlet_lines in Plain; rewrite Dst in Plain;
    unfold rint_op_into,rload_into in Plain; rewrite Src in Plain; cbn [class_half] in Plain; rewrite Erased in Plain; discriminate.
Qed.

Definition flight_run := flight_run_by (result:=SelectFileExit.file_result OutsideStep w ge) (FileRun a hs).
Definition copy_run := copy_run_by (result:=SelectFileExit.file_result OutsideStep w ge) (FileRun a hs).

(** ## Passing control to another block

    A jump needs no moves when each [[phi]] result shares a register
    or stack slot with its input. We skip source locations to find
    the first instruction that the processor will execute. *)
Section Direct.
Hypothesis SimpleModule : plain_module md.
Hypothesis ReadsKept : no_dropped_reads md.
Hypothesis Environment : program_environment md ge.

Lemma goto_local f st locals cs b xs t m fuel : prepared_insts xs = [] ->
  local_path ge lo [] (at_inst f st locals cs b xs (JGoto t) m fuel) (enter_at f st locals cs b t m fuel).
Proof.
  intro Empty. pose proof (local_locations ge lo [] f st locals cs b xs [] (JGoto t) m fuel Empty) as Strip.
  rewrite app_nil_r in Strip. eapply rt_trans; [exact Strip|]. apply rt_step. split; [|split; [reflexivity|split; [reflexivity|intros n _ []]]].
  eapply lstep_local with (s0:=st) (s1:=st) (s2:=st) (c':=config_of lo (enter_at f st locals cs b t m fuel));
    try apply loses_same; try reflexivity; [apply step_next; destruct t; reflexivity|apply writes_same].
Qed.

Let needs K ro l v := SelectRetained.body_demands w md l v K ro.

(** A jump can rename a pointer without moving its lower word. We
    first follow the instructions up to the label, then use the
    incoming edge to find the name the block will read. *)
Lemma fixed_row K m rc s u v : bytes v = bytes u -> SelectRuntime.metadata_kept w u v ->
  SelectMapFlow.keeps_row w K m rc s u v.
Proof.
  intros Bytes Meta d _ _ Old. unfold contents. rewrite Bytes.
  eapply SelectMapKeep.classified_more; [exact Meta| |intros k0 i0 h0; exact h0|exact Old].
  intros x obj Live Found. split; [exact Live|now exists obj].
Qed.

Lemma edge_roots_by (route : routing a) (Origins : SelectRuntime.origin_links w rt) c s l pc u mid v next :
  inv_by w md os a ge borrowed route c l pc u -> active_frame w md os a c s l u ->
  (forall b, lf_at (lc_frame l) <> Enter b None) -> active md s mid v ->
  (private_effect s l u mid v /\ exists results, local_path ge lo results l mid /\ slot_flow lo s l u (lf_store (lc_frame mid)) v results) ->
  active md s next v -> private_effect s l u next v -> frame_ready next ->
  lf_locals (lc_frame next) = lf_locals (lc_frame l) ->
  untouched_words (lo_place lo (lf_fn (lc_frame l))) s u v ->
  (forall K ro, needs K ro mid v -> needs K ro next v) -> SelectRetained.resident w md c next v.
Proof.
  intros [Ready _ _ Path _ _ _ Roots Program Alive] State Start Mid [Effect (results & Steps & Slots)] New Eff Frame Same Words Transfer.
  eapply private_roots; [exact Ready|exact State|exact New|exact Roots|exact Eff|exact Same|exact Start|exact (fun b => proj2 (proj2 (proj2 Frame)) b None)|exact Origins|exact Program|exact Path|exact Alive|exact Words| |].
  { intros K ro pl rc f Lower Ctx Meta BP [Live _]. rewrite BP in Live. eapply SelectMapFlow.flow_row; eassumption. }
  intros K ro Meta Old. apply Transfer. eapply local_demands; [exact Valid|exact SimpleModule|exact ReadsKept|exact Environment|
    exact Ready|exact Path|exact Steps|exact Slots|exact (here _ _ _ _ _ _ _ _ State)|exact Mid|exact Meta|exact (proj1 Effect)|exact Old].
Qed.

Definition edge_roots := edge_roots_by (FileRun a hs).

Lemma landing x eb t tag st locals cs m fuel : In x (items md) ->
  listing os (index x) (fn x) (lowered x) (context x) -> simple_edge x eb t tag = true ->
  fuel < 0 -> (local_objects (fn x) = [] -> locals = []) ->
  redge_moves (context x) (eb_label eb) t tag = [] /\ exists pc next,
    label_pc (output_lines os) (edge_name (context x) t) = Some pc /\
    (forall c, SelectRuntime.ready w md c -> reached md ge c (enter_at (fn x) st locals cs (eb_label eb) t m fuel) ->
      lreachable ge lo (enter_at (fn x) st locals cs (eb_label eb) t m fuel) next /\
      (LocatedReplay.replay md ge c (enter_at (fn x) st locals cs (eb_label eb) t m fuel) -> LocatedReplay.replay md ge c next) /\
      forall K ro v, needs K ro (enter_at (fn x) st locals cs (eb_label eb) t m fuel) v -> needs K ro next v) /\
    ordinary_cut os md pc /\ (exists y, site os md y next pc) /\ frame_ready next /\
    lf_locals (lc_frame next) = locals /\
    (SelectLocalJump.clear (fn x) (edge_label t) -> SelectLocalPrefix.once (fn x) = true -> pending_locals next = []) /\
    (forall s u, active md s (enter_at (fn x) st locals cs (eb_label eb) t m fuel) u -> active md s next u) /\
    forall s l u v, private_effect s l u (enter_at (fn x) st locals cs (eb_label eb) t m fuel) v -> private_effect s l u next v.
Proof.
  intros X Listed Test Neg Locals. unfold simple_edge in Test.
  destruct (find_block _ _) as [b|] eqn:Found; [|discriminate].
  destruct (redge_moves _ _ _ _); [|discriminate]. split; [reflexivity|].
  destruct (SelectPhi.target_site os md Unique x _ b X Listed Found) as (pc & locs & rest & Label & Cut & Insts & Empty & Site).
  exists pc,(at_inst (fn x) st locals cs (edge_label t) rest (b_jump b) m (fuel-1)).
  split; [exact Label|]. split.
  - intros c Ready Reach. destruct (item_facts _ _ X) as (At & _ & Plan & Ctx & _).
    assert (Home : lo_place lo (fn x) = placement_of x).
    { change (function_placement (Abi.module_symbols md) (fn x) = placement_of x). unfold function_placement. now rewrite Plan,Ctx. }
    rewrite <- Home in Test.
    destruct (SelectPhi.silent_phis w md ge c (fn x) st locals cs (edge_label t) (eb_label eb) m fuel b
      Valid SimpleModule ReadsKept Environment Ready (nth_error_In _ _ At) Reach Found Test) as (e & Phis & Writes).
    set (first := at_inst (fn x) st locals cs (edge_label t) (locs ++ rest) (b_jump b) m (fuel-1)).
    assert (Step : lstep ge lo (enter_at (fn x) st locals cs (eb_label eb) t m fuel) first).
    2: { pose proof (local_locations ge lo [] (fn x) st locals cs (edge_label t) locs rest (b_jump b) m (fuel-1) Empty) as Strip.
         split; [eapply rt_trans; [apply rt_step; exact Step|exact (local_run _ _ _ _ _ Strip)]|].
         split. { intro Old. pose proof (conj Valid (conj SimpleModule (conj ReadsKept Environment))) as Program.
           exact (replay_local _ _ _ _ _ _ _ Program Ready (replay_one _ _ _ _ _ _ Program Ready Old Step eq_refl) Strip). }
         intros K ro v Old. destruct (reached_ready _ _ _ _ _ Valid SimpleModule ReadsKept Environment Ready Reach) as (Member & D & R).
         pose proof (SelectPollDemand.phi_demands w md K m ro v (fn x) st locals (edge_label t) (eb_label eb) b D
           Valid Member R Found Test (proj1 Old)) as Live. rewrite Insts in Live.
         assert (Here : reached md ge c first).
         { destruct Reach as (z & init & start & Neg' & Begin & Run). exists z,init,start.
           split; [exact Neg'|]. split; [exact Begin|]. eapply append_core; [exact Run|now apply rt_step]. }
         split; [exact (proj2 (proj2 (SelectPollPath.follow _ _ _ _ _ _ K m ro v Valid SimpleModule ReadsKept Environment Ready Here Strip Live)))|].
         destruct Old as (_ & Roots & Homes). split; intros p q ptr [Win Data].
         - apply (Roots p q ptr). split; [exact (SelectForwardWindow.block_start _ _ _ _ _ Found Insts Empty _ _ _ Win)|exact Data].
         - exact (Homes p q ptr (conj (SelectForwardWindow.block_start _ _ _ _ _ Found Insts Empty _ _ _ Win) Data)). }
    eapply lstep_local with (s0:=st) (s1:=st) (s2:=st)
      (c':=mkConfig (Semantics.mkFrame (fn x) e locals None (Exec (edge_label t) (locs ++ rest) (b_jump b))) (callers_of lo cs) m (fuel-1));
      try apply loses_same; try reflexivity.
    + apply step_next. cbn -[find_block view phis_env lo_place]. rewrite (proj2 (Z.eqb_neq fuel 0) ltac:(lia)),Found.
      cbn -[view phis_env lo_place]. unfold lo. now rewrite Phis,Insts.
    + cbn -[find_block view]. rewrite Found. exact Writes.
  - split; [exact Cut|]. split; [now apply Site|]. split.
    + split; [reflexivity|]. split; [exact Locals|]. split; [change (fuel-1 < 0); lia|intros; discriminate].
    + split; [reflexivity|]. split; [|split; auto]. intros Clear Once.
      specialize (Clear Once b Found). now rewrite Insts,(skip_declarations _ _ Empty) in Clear.
Qed.

Lemma jump_start_by (route : routing a) x c l pc u n eb j : action x = Terminator n eb -> eb_jump eb = EJumpPlain (PJump j) ->
  (match j with JGoto _ | JBranch _ _ _ => True | _ => False end) ->
  site os md x l pc -> inv_by w md os a ge borrowed route c l pc u ->
  exists s0 st locals cs xs m fuel b gs, pc = start os x /\
    l = at_inst (fn x) st locals cs (eb_label eb) xs j m fuel /\
    fuel < 0 /\ (local_objects (fn x) = [] -> locals = []) /\
    active_frame w md os a c s0 l u /\ prepared_insts xs = [] /\
    nth_error (allocated_blocks (lowered x)) n = Some eb /\ aligned (lowered x) b eb gs /\
    placed_at (output_lines os) pc (emitted x).
Proof.
  intros Act Jump Kind (X & Fn & List & Match) [_ _ _ _ _ _ Phase]. unfold matches in Match. rewrite Act in Match.
  destruct Phase as [inner fr st cs fuel pc u Fr _ _ _ _|l pc u Control [s0 CurrentFrame] _|l pc u r d Resume _ _|].
  4: { contradiction. }
  - unfold call_frame in Fr. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks _); [discriminate|].
    injection Fr as <-. cbn [lc_frame placed lf_at fr_at] in Match. now destruct (variadic_func _).
  - destruct l as [[f st locals doom pt] cs m fuel]. destruct Control as (Doom & Locals & Neg & _).
    cbn [lc_frame lc_callers lf_doomed lf_locals lf_fn lf_at] in Fn,Match,Doom,Locals.
    subst f doom. destruct pt as [|name [pred|]|]; try contradiction.
    destruct Match as (-> & b & pre & post & B & E & Aligned & Prefix & Empty & Point).
    injection Point as -> -> ->. pose proof Aligned as (Name & _ & _ & Body & _ & End & Groups).
    unfold ending in End. rewrite Jump in End. destruct End as [J Tail].
    assert (Same : b_jump b = j).
    { destruct (b_jump b),j; try contradiction; cbn [Abi.lower_jump] in J;
        repeat match type of J with context [match ?q with _ => _ end] => destruct q end; congruence. }
    exists s0,st,locals,cs,(flat_map source post ++ residual b (pre ++ post)),m,fuel,b,(pre ++ post).
    split; [reflexivity|]. split; [now rewrite Same,Name|]. split; [exact Neg|]. split; [exact Locals|]. split; [exact CurrentFrame|].
    split.
    + apply Forall_app in Groups as [_ Groups]. apply intervals_cover in Groups. rewrite Empty in Groups.
      unfold prepared_insts in *. rewrite flat_map_app,Tail,app_nil_r. inversion Groups. reflexivity.
    + split; [exact E|]. split; [exact Aligned|].
      destruct (terminator _ _ _ _ _ List _ _ _ _ B E Aligned) as (_ & Here & _).
      unfold jump_pc,group_lines,jump_lines in Here. rewrite length_app, <- Body,Name in Here.
      cbn [List.length] in Here. rewrite Nat.add_succ_r in Here. unfold start,emitted. rewrite Act. exact Here.
  - destruct (lf_at (lc_frame l)) as [|name [pred|]|]; try contradiction. destruct Match as [-> _]. now elim (fresh_cut _ X).
Qed.

Definition jump_start := jump_start_by (FileRun a hs).

Theorem jump_run_by {result : FileCall.exit_contract} (route : routing a) (Origins : SelectRuntime.origin_links w rt) :
  preserving_by w md os a ge borrowed route (result:=result) fam_jump.
Proof.
  intros x c l pc u Ok Site Cut Machine Inv. pose proof Site as (X & _ & Listed & Match).
  unfold fam_jump in Ok. destruct (action x) as [| | |n eb|n eb] eqn:Act; try discriminate.
  2: { unfold matches in Match. rewrite Act in Match.
    destruct Inv as [_ _ _ _ _ _ Phase].
    destruct Phase as [inner fr st cs fuel pc u Fr _ _ _ _|l pc u (_ & _ & _ & Block) _ _|l pc u r d _ _ Block|].
  4: { contradiction. }
    - unfold call_frame in Fr. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks _); [discriminate|].
      injection Fr as <-. cbn [lc_frame placed lf_at fr_at] in Match. now destruct (variadic_func _).
    - destruct (lf_at (lc_frame l)) as [|name [pred|]|]; try contradiction. now elim (Block name (Some pred) eq_refl).
    - destruct (lf_at (lc_frame l)) as [|name [pred|]|]; try contradiction. now elim (Block name (Some pred) eq_refl). }
  destruct (eb_jump eb) as [p| |] eqn:Jump; try discriminate. destruct p; try discriminate.
  match type of Jump with context [PJump ?j] => destruct j as [t| | | | |] end; try discriminate.
  rename Ok into Simple.
  destruct (jump_start_by route x c l pc u n eb (JGoto t) Act Jump I Site Inv)
    as (s0 & st & locals & cs & xs & m & fuel & b & gs & -> & -> & Neg & Locals & CurrentFrame & Empty & E & Aligned & Here).
  pose proof (here _ _ _ _ _ _ _ _ CurrentFrame) as State. pose proof (bounds_at _ _ _ _ _ _ _ _ CurrentFrame) as Bounds.
  destruct (landing x eb t "j" st locals cs m fuel X Listed Simple Neg Locals)
    as (Moves & dst & next & Label & Enter & [Boundary StartItem] & Next & Frame & SameLocal & Pending & New & Effect).
  pose proof (skip_locations ge lo (fn x) st locals cs (eb_label eb) xs [] (JGoto t) m fuel Empty) as Skip.
  rewrite app_nil_r in Skip. pose proof Inv as [Ready Outside Origin Path Replay Map _ Roots Program LocalState ReserveSpace].
  pose proof (goto_local _ _ _ _ _ _ _ _ _ Empty : local_path ge lo [] (at_inst (fn x) st locals cs (eb_label eb) xs (JGoto t) m fuel) _) as Local.
  destruct (carry_path _ _ _ _ _ _ _ Valid SimpleModule ReadsKept Environment Ready Path Local) as [Reached _].
  destruct (Enter c Ready Reached) as (Run & Advance & Transfer).
  pose proof (Advance (replay_local _ _ _ _ _ _ _ Program Ready Replay Local)) as NewReplay.
  pose proof (SelectLocalJump.target_of _ _ _ _ _ _ _ _ _ _ _ _ _ t Program Ready Path (or_introl eq_refl)) as Clear.
  destruct Path as (z & init & first & Zneg & Start & Path).
  assert (Continue : lreachable ge lo (at_inst (fn x) st locals cs (eb_label eb) [] (JGoto t) m fuel)
    (enter_at (fn x) st locals cs (eb_label eb) t m fuel) ->
    lreachable ge lo (at_inst (fn x) st locals cs (eb_label eb) xs (JGoto t) m fuel) next).
  { intro Jumped. eapply rt_trans; [exact Skip|]. eapply rt_trans; [exact Jumped|exact Run]. }
  assert (Eff : private_effect s0 (at_inst (fn x) st locals cs (eb_label eb) xs (JGoto t) m fuel) u next u).
  { apply Effect. split; [reflexivity|]. split; [reflexivity|]. split; [intros h cap At _; now exists h|].
    split; [reflexivity|]. split; [reflexivity|intros p Away; reflexivity]. }
  assert (After : SelectRetained.resident w md c next u).
  { eapply (edge_roots_by route Origins); [exact Inv|exact CurrentFrame|discriminate| | |exact (New _ _ State)|exact Eff|exact Frame|exact SameLocal|apply unchanged_words; reflexivity|exact (fun K ro => Transfer K ro u)].
    - exact State.
    - split; [|exists []; split; [exact Local|now apply fixed_slots]].
      split; [reflexivity|]. split; [reflexivity|]. split; [intros h cap At _; now exists h|].
      split; [reflexivity|]. split; [reflexivity|intros p Away; reflexivity]. }
  pose proof (keep_frame _ _ _ _ _ _ _ _ _ _ Ready CurrentFrame (New _ _ State) Eff) as Later.
  assert (Bank : balance w borrowed c (lc_frame next) (lc_callers next) (lc_mem next))
    by (unfold balance; rewrite SameLocal,(proj1 Eff),(proj1 (proj2 Eff)); exact ReserveSpace).
  assert (Alive : SelectLocalState.live w md c next u).
  { destruct Eff as (Mem & CS & _ & _ & Fn & _).
    eapply SelectLocalJump.by_moves; [exact CurrentFrame|exact LocalState|discriminate|
      exact (fun b => proj2 (proj2 (proj2 Frame)) b None)|exact Mem|exact CS|exact Fn|exact SameLocal| |intros d _ _; reflexivity|exact (New _ _ State)].
    intro Once. rewrite (Pending Clear Once). change ([] = SelectLocalPrefix.declarations xs).
    now rewrite SelectLocalJump.prepared,Empty. }
  assert (Rep0 : represents md (call_machine c) (at_inst (fn x) st locals cs (eb_label eb) [] (JGoto t) m fuel) u).
  { destruct CurrentFrame as [_ _ _ _ [ls [Chain _]] _ Cont]. destruct cs as [|[lf pd] cs].
    - change (s0 = call_machine c) in Cont. subst s0. split; [reflexivity|exact State].
    - exists s0,ls. exact (conj Chain State). }
  pose proof (direct_goto (result:=result) md c a ge lo (context x) (fn x) st locals cs (eb_label eb) t (following (lowered x) n)
    m fuel u Moves (ex_intro _ dst Label) Map Rep0) as Impl.
  unfold emitted in Here. rewrite Act,Jump in Here. unfold rejump_lines,rpjump_lines,rselected_edge,redge in Here,Impl.
  rewrite Moves in Here,Impl. destruct (to_next t (following (lowered x) n)) eqn:Fall.
  { destruct Impl as (last & Reach & [_ ->] & Rep).
    pose proof (SelectEdges.fallthrough _ _ _ _ _ Listed n b eb gs t Unique E Aligned Fall) as Edge.
    pose proof Aligned as (Name & _ & _ & Body & _).
    unfold jump_pc,group_lines,jump_lines in Edge. rewrite length_app, <- Body,Name,Jump in Edge.
    cbn [List.length] in Edge. rewrite Nat.add_succ_r in Edge.
    unfold rejump_lines,rpjump_lines,rselected_edge in Edge. fold (following (lowered x) n) in Edge.
    rewrite Fall,Moves,Nat.add_0_r in Edge. destruct Edge as [At Target].
    unfold edge_name in Label. rewrite Label in Target. injection Target as Eq. subst dst.
    pose proof (Continue Reach) as Steps.
    unfold start. rewrite Act. eapply routed_label; [exact At|exact Steps|].
    replace (cuts os md _) with true by (symmetry; exact Boundary).
    apply local_leaf. split; [now rewrite (proj1 Eff)|]. split; [exact Next|]. constructor; try assumption.
    - exists z,init,first. split; [exact Zneg|]. split; [exact Start|eapply append_core; eassumption].
    - apply running; [assumption|now exists s0|exact StartItem]. }
  specialize (Impl _ Here).
  pose proof (Here O _ eq_refl) as At. rewrite Nat.add_0_r in At.
  destruct Impl as [Safe Step]. eapply routed_line; [exact At|apply ordinary_here; discriminate| |].
  - exists (Basic (Amd64AuditDecode.Jump None (edge_name (context x) t))). split; [reflexivity|].
    intros p size need Touch. rewrite file_attempted_basic in Touch. discriminate.
  - intro h. specialize (Step h).
    assert (Go : file_step a h (start os x) (ins0 "jmp" [sym (edge_name (context x) t)]) u = Some (Go dst,u)).
    { change (option_map (fun j => (Go j,u)) (label_pc (output_lines os) (edge_name (context x) t)) = Some (Go dst,u)). now rewrite Label. }
    unfold edge_name in Go. rewrite Go in Step. unfold ins0 in Go. rewrite Go.
    destruct Step as (last & Reach & [[_ [[Bad _] _]]|(name & _ & [[_ ->] Rep])]); [discriminate|].
    pose proof (Continue Reach) as Steps.
    exists next. split; [exact Steps|]. rewrite Boundary. apply local_leaf. split; [now rewrite (proj1 Eff)|]. split; [exact Next|]. constructor; try assumption.
    + exists z,init,first. split; [exact Zneg|]. split; [exact Start|eapply append_core; eassumption].
    + apply running; [assumption|now exists s0|exact StartItem].
Qed.

Definition jump_run := jump_run_by (result:=SelectFileExit.file_result OutsideStep w ge) (FileRun a hs).

Section Arms.
Context {result : FileCall.exit_contract}.
Context (route : routing a).
Let current := inv_by w md os a ge borrowed route.

(** A direct arm uses the original store. A scheduled arm first
    changes the homes of its phi results. Both arms hand control to
    the first instruction after the target label. *)
Lemma checked_arm_by (Honest : SelectRuntime.honest w rt) x eb t tag base stop next c s0 curr pc u :
  In x (items md) -> listing os (index x) (fn x) (lowered x) (context x) -> checked_edge x eb t tag = true ->
  current c curr pc u -> active_frame w md os a c s0 curr u -> (forall j, (base < j < stop)%nat -> cuts os md j = false) ->
  (forall j, label_pc (output_lines os) (edge_name (context x) t) = Some j -> to_next t next = true ->
    cuts os md stop = false /\ nth_error (output_lines os) stop = Some (label (edge_name (context x) t)) /\ j = S stop) ->
  exists j, label_pc (output_lines os) (edge_name (context x) t) = Some j /\
    forall st locals cs m fuel v, let entry := enter_at (fn x) st locals cs (eb_label eb) t m fuel in
    fuel < 0 -> (local_objects (fn x) = [] -> locals = []) -> local_path ge lo [] curr entry ->
    bytes v = bytes u -> (forall b, lf_at (lc_frame curr) <> Enter b None) ->
    locals = lf_locals (lc_frame curr) -> pending_locals curr = [] -> SelectLocalJump.clear (fn x) (edge_label t) ->
    active md s0 entry v -> private_effect s0 curr u entry v ->
    SelectRoutes.arm_by (result:=result) a route ge lo (cuts os md) (region_post (lc_mem curr) (rep os md current)) c entry base stop v
      (redge_moves (context x) (eb_label eb) t tag) (edge_name (context x) t) j (to_next t next).
Proof.
  intros X Listed Ok Inv CurrentFrame Inside Fall.
  pose proof Inv as [Ready Outside Origin Original Replay Map _ Roots Program LocalState ReserveSpace].
  pose proof Original as (z & init & first & Zneg & Start & Path).
  pose proof (bounds_at _ _ _ _ _ _ _ _ CurrentFrame) as Bounds.
  assert (Reached : forall e, lreachable ge lo curr e -> reached md ge c e).
  { intros e Steps. exists z,init,first. split; [exact Zneg|]. split; [exact Start|]. eapply append_core; eassumption. }
  apply orb_true_iff in Ok as [Simple|Moves].
  - pose proof Simple as Check. unfold simple_edge in Check. destruct (find_block _ _) as [b|] eqn:Found; [|discriminate].
    destruct (SelectPhi.target_site os md Unique x _ b X Listed Found) as (j & _ & _ & Label & _).
    exists j. split; [exact Label|]. intros st locals cs m fuel v entry Neg Objects Local Bytes0 Point Same Pending Clear State Effect.
    pose proof (local_run _ _ _ _ _ Local) as Reach.
    destruct (landing x eb t tag st locals cs m fuel X Listed Simple Neg Objects)
      as (Empty & dst & out & D & Steps & [Cut StartItem] & Site & Frame & Ls & Left & New & Keep).
    change (label_pc (output_lines os) (edge_name (context x) t) = Some j) in Label. rewrite Label in D. injection D as <-.
    destruct (Steps c Ready (Reached entry Reach)) as (Run & Advance & Transfer).
    pose proof (Advance (replay_local _ _ _ _ _ _ _ Program Ready Replay Local)) as NewReplay.
    assert (Done : run_by route (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts os md)
      (region_post (lc_mem curr) (rep os md current)) c (cuts os md j) out j v).
    { rewrite Cut. apply local_leaf. split; [now rewrite (proj1 (Keep _ _ _ _ Effect))|]. split; [exact Site|]. constructor; try assumption.
      - apply Reached. eapply rt_trans; eassumption.
      - unfold backed. rewrite (proj1 (proj2 (proj2 (proj2 Effect)))). exact Map.
      - apply running; [exact Frame|exists s0; eapply keep_frame; [exact Ready|exact CurrentFrame|now apply New|now apply Keep]|exact StartItem].
      - eapply (edge_roots_by route (SelectRuntime.linked_origins _ _ Honest)); [exact Inv|exact CurrentFrame|exact Point|exact State| |now apply New|now apply Keep|exact Frame|exact (eq_trans Ls Same)|apply unchanged_words; exact Bytes0|exact (fun K ro => Transfer K ro v)].
        split; [exact Effect|exists []; split; [exact Local|now apply fixed_slots]].
      - destruct (Keep _ _ _ _ Effect) as (Mem & CS & _ & _ & Fn & _).
        eapply SelectLocalJump.by_moves; [exact CurrentFrame|exact LocalState|exact Point|
          exact (fun b => proj2 (proj2 (proj2 Frame)) b None)|exact Mem|exact CS|exact Fn|exact (eq_trans Ls Same)| |intros d _ _; unfold contents; now rewrite Bytes0|now apply New].
        intro Once. rewrite Pending. apply Left; [exact Clear|]. rewrite <- (proj1 (proj2 (proj2 (proj2 (proj2 Effect))))) in Once. exact Once.
      - unfold balance; rewrite Ls,Same,(proj1 (Keep _ _ _ _ Effect)),(proj1 (proj2 (Keep _ _ _ _ Effect))). exact ReserveSpace. }
    rewrite Empty. split; [exact Label|]. split; [intros _ _; now exists out|].
    intros k skip Begin Taken Here Bound _. rewrite Nat.add_0_r in Bound. exists entry. split; [apply rt_refl|].
    destruct skip.
    + destruct (Fall j Label (Taken eq_refl)) as (Open & At & Eq). subst k j. rewrite Open. eapply routed_label; eassumption.
    + rewrite (Inside k ltac:(lia)). destruct (SelectRoutes.placed_cons _ _ _ _ Here) as [At _].
      eapply routed_line; [exact At|apply ordinary_here; discriminate| |].
      * exists (Basic (Amd64AuditDecode.Jump None (edge_name (context x) t))). split; [reflexivity|].
        intros p size need Touch. rewrite file_attempted_basic in Touch. discriminate.
      * intro h. assert (GoTo : file_step a h k (ins0 "jmp" [sym (edge_name (context x) t)]) v = Some (Go j,v)).
        { change (option_map (fun dst => (Go dst,v)) (label_pc (output_lines os) (edge_name (context x) t)) = Some (Go j,v)).
          now rewrite Label. }
        unfold ins0 in GoTo. rewrite GoTo. now exists out.
  - destruct (find_block (edge_label t) (fn_blocks (fn x))) as [target|] eqn:Found.
    2: { destruct t; cbn [edge_label] in Found; try unfold SelectPollStep.accepts_edge in Moves; rewrite Found in Moves; discriminate. }
    destruct (SelectPhi.target_site os md Unique x _ target X Listed Found)
      as (j & locs & rest & Label & [Boundary StartItem] & Insts & Skip & Next).
    exists j. split; [exact Label|]. intros st locals cs m fuel v entry Neg Objects Local Bytes0 Point SameLocal Pending Clear State Effect.
    assert (Bank : balance w borrowed c (lc_frame entry) (lc_callers entry) (lc_mem entry))
      by (unfold balance in ReserveSpace; rewrite <- SameLocal,<- (proj1 Effect),<- (proj1 (proj2 Effect)) in ReserveSpace; exact ReserveSpace).
    pose proof (local_run _ _ _ _ _ Local) as Reach.
    pose proof (replay_local _ _ _ _ _ _ _ Program Ready Replay Local) as AtReplay.
    pose proof (keep_frame _ _ _ _ _ _ _ _ _ _ Ready CurrentFrame State Effect) as AtEntry.
    assert (Back : backed c v) by (unfold backed; rewrite (proj1 (proj2 (proj2 (proj2 Effect)))); exact Map).
    assert (Live : SelectRetained.resident w md c entry v).
    { eapply private_roots; [exact Ready|exact CurrentFrame|exact State|exact Roots|exact Effect|exact SameLocal|exact Point|discriminate|
        exact (SelectRuntime.linked_origins _ _ Honest)|exact Program|exact Original|exact LocalState|apply unchanged_words; exact Bytes0| |].
      { intros. now apply fixed_row. }
      intros K ro Meta Old. eapply local_demands with (results:=[]) (u:=u); [exact Valid|exact SimpleModule|exact ReadsKept|exact Environment|
        exact Ready|exact Original|exact Local|now apply fixed_slots|
        exact (here _ _ _ _ _ _ _ _ CurrentFrame)|exact State|exact Meta|exact (proj1 Effect)|exact Old]. }
    assert (EntryLive : SelectLocalState.live w md c entry v).
    { destruct Effect as (Mem & CS & _ & _ & Fn & _).
      eapply SelectLocalJump.by_moves; [exact CurrentFrame|exact LocalState|exact Point|discriminate|exact Mem|exact CS|exact Fn|exact SameLocal|now rewrite Pending|intros d _ _; unfold contents; now rewrite Bytes0|exact State]. }
    destruct t as [dst|dst]; cbn [edge_label] in Found,Label,Insts,Next.
    2: {
      assert (Positive : (0 < List.length (redge_moves (context x) (eb_label eb) (Poll dst) tag))%nat).
      { rewrite SelectPollWindow.poll_lines. unfold rpollcheck. rewrite !length_app. cbn [List.length app]. lia. }
      split; [exact Label|]. split; [intro Nil; rewrite Nil in Positive; now elim (Nat.lt_irrefl 0%nat)|].
      intros k skip Begin Taken Here Bound Machine. exists entry. split; [apply rt_refl|].
      rewrite (Inside k ltac:(destruct skip; lia)), <- (proj1 Effect).
      refine (SelectPollRun.poll_run_by w md os a ge route x c s0 v k (eb_label eb) tag dst st locals cs
        (Enter dst (Some (eb_label eb))) m fuel Bank Program Honest Built Unique X Listed Moves _ (fun which => origin_address x which X)
        Neg Objects ltac:(discriminate) (rt_refl _ _ _) Ready Outside Origin (Reached entry Reach) AtReplay Machine Back AtEntry Live EntryLive eq_refl Clear).
      intros dstpc d Slot Target. exact (SelectPollWindow.arm_window_by os md a ge route Unique (context x) (eb_label eb) tag dst
        dstpc d c _ base stop k skip Slot Target Inside (Nat.lt_le_incl _ _ Begin) (fun E => Fall _ Target (Taken E)) Here Bound). }
    assert (AdvanceLocal : forall last y, untouched_words (lo_place lo (fn x)) s0 v y ->
      active md s0 (at_inst (fn x) last locals cs dst rest (b_jump target) m (fuel-1)) y ->
      SelectLocalState.live w md c (at_inst (fn x) last locals cs dst rest (b_jump target) m (fuel-1)) y).
    { intros last y Words After. eapply SelectLocalJump.by_moves; [exact AtEntry|exact EntryLive|discriminate|discriminate|reflexivity|reflexivity|reflexivity|reflexivity| |exact Words|exact After].
      intro Once. specialize (Clear Once target Found). now rewrite Insts,(skip_declarations _ _ Skip) in Clear. }
    rewrite Found in Moves. apply orb_true_iff in Moves as [Moves|Literal].
    2: { destruct (SelectEdgeState.edge_trace w md os rt a ge c s0 x st locals cs (eb_label eb) dst m fuel target v
        (Enter dst (Some (eb_label eb))) _ (SelectRuntime.linked_origins _ _ Honest) Program Ready X Found Neg ltac:(discriminate) (Reached entry Reach)
        (rt_refl _ _ _) AtEntry Live Back EntryLive Literal) as (post & Trace & End).
      eapply SelectRoutes.scheduled_arm_by with (post:=post); [exact Label|exact Inside|apply Fall; exact Label| | |].
      - intro Nil. rewrite Nil in Trace. exact Trace.
      - intros k Here Open. eapply SelectPair.run_trace_by; [apply SelectPollRun.edge_stays|exact Trace|exact Here|exact Open].
      - intros y Done. destruct (End y Done) as (last & Mapped & Frame & Roots' & Words & Step).
        set (first' := at_inst (fn x) last locals cs dst (b_insts target) (b_jump target) m (fuel-1)).
        set (out := at_inst (fn x) last locals cs dst rest (b_jump target) m (fuel-1)).
        assert (One : lstep ge lo entry first') by (apply Step,loses_same).
        assert (EnterStep : lreachable ge lo entry first') by now apply rt_step.
        assert (Strip : local_path ge lo [] first' out) by (unfold first'; rewrite Insts; now apply local_locations).
        destruct Roots' as (K & ro & arrays & Kept & Exclude & Active & Parents & Free).
        pose proof (local_run _ _ _ _ _ Strip) as Steps.
        destruct (SelectForwardKeep.follow_body w md ge c first' out K ro y Valid SimpleModule ReadsKept Environment Ready
          (Reached first' (rt_trans _ _ _ _ _ Reach EnterStep)) Strip Active) as (Final & Last).
        exists out. split; [eapply rt_trans; eassumption|]. rewrite Boundary. apply local_leaf. split; [now rewrite <- (proj1 Effect)|]. split; [now apply Next|].
        constructor; try assumption.
        + exact (replay_local _ _ _ _ _ _ _ Program Ready (replay_one _ _ _ _ _ _ Program Ready AtReplay One eq_refl) Strip).
        + apply running; [|exists s0; destruct Frame; now constructor|exact StartItem].
          split; [reflexivity|]. split; [exact Objects|]. split; [change (fuel-1 < 0); lia|intros; discriminate].
        + exists K,ro,arrays. split; [destruct Kept; now constructor|]. split; [exact Exclude|]. split; [|now split].
          exact Last.
        + apply AdvanceLocal; [exact Words|exact (here _ _ _ _ _ _ _ _ Frame)]. }
    apply andb_true_iff in Moves as [Complete Check].
    eapply SelectRoutes.move_arm_by; [exact Label|exact Check|exact Inside|apply Fall; exact Label|].
    intros last Same Sim. unfold SelectGoto.checked_moves in Check. apply andb_true_iff in Check as [Check _].
    apply andb_true_iff in Check as [Independent _].
    destruct (SelectPhi.phi_enter w md ge c s0 x st locals cs (eb_label eb) dst m fuel target v last Valid SimpleModule ReadsKept Environment
      Ready X Neg Found Complete Independent (Reached entry Reach) State Same Sim) as [Enter New].
    set (after := SelectPhi.after_moves st v (SelectPhi.moves_for (placement_of x) (context x) (eb_label eb) (b_phis target))).
    set (out := at_inst (fn x) after locals cs dst rest (b_jump target) m (fuel-1)).
    assert (Steps : local_path ge lo [] entry out).
    { eapply rt_trans; [exact Enter|]. rewrite Insts. now apply local_locations. }
    assert (Eff : private_effect s0 curr u out last).
    { destruct Effect as (Mem & CS & Inh & M & Fn & Private).
      split; [exact Mem|]. split; [exact CS|]. split.
      * intros h cap Cell. apply (Inh h cap). change (after h = CCap cap) in Cell. unfold after,SelectPhi.after_moves in Cell.
        destruct h; try assumption. destruct (RegsProof.find_pmove_dst _ _) as [mv|]; [destruct (pmv_half mv); discriminate|assumption].
      * destruct Same as (Bytes & M' & _). split; [congruence|]. split; [exact Fn|]. intros addr Limit. rewrite Bytes. now apply Private. }
    exists out. split; [exact (local_run _ _ _ _ _ Steps)|]. rewrite Boundary. apply local_leaf. split; [now rewrite <- (proj1 Effect)|]. split; [now apply Next|]. constructor; try assumption.
    + apply Reached. eapply rt_trans; [exact Reach|exact (local_run _ _ _ _ _ Steps)].
    + exact (replay_local _ _ _ _ _ _ _ Program Ready AtReplay Steps).
    + unfold backed. rewrite (proj1 (proj2 Same)),(proj1 (proj2 (proj2 (proj2 Effect)))). exact Map.
    + apply running; [|exists s0; eapply keep_frame; [exact Ready|exact CurrentFrame|exact New|exact Eff]|exact StartItem].
      split; [reflexivity|]. split; [exact Objects|]. split; [change (fuel-1 < 0); lia|intros; discriminate].
    + eapply private_roots; [exact Ready|exact CurrentFrame|exact (New : active md s0 out last)|exact Roots|exact Eff|exact SameLocal|exact Point|discriminate|
        exact (SelectRuntime.linked_origins _ _ Honest)|exact Program|exact Original|exact LocalState|apply unchanged_words; now rewrite (proj1 Same)| |].
      { intros. apply fixed_row; [now rewrite (proj1 Same)|assumption]. }
      intros K ro Meta Old. eapply local_demands with (results:=[]) (u:=u); [exact Valid|exact SimpleModule|exact ReadsKept|exact Environment|
        exact Ready|exact Original|eapply rt_trans; eassumption|apply fixed_slots; now rewrite (proj1 Same)|
        exact (here _ _ _ _ _ _ _ _ CurrentFrame)|exact New|exact Meta|exact (proj1 Eff)|exact Old].
    + apply AdvanceLocal; [|exact New]. intros d _ _. unfold contents. now rewrite (proj1 Same).
Qed.

Lemma branch_locals_by c f st locals cs b xs src yes no m fuel pc u :
  current c (at_inst f st locals cs b xs (JBranch src yes no) m fuel) pc u ->
  SelectLocalPrefix.declarations (prepared_insts xs) = [] ->
  SelectLocalPrefix.declarations xs = [] /\ SelectLocalJump.clear f (edge_label yes) /\ SelectLocalJump.clear f (edge_label no).
Proof.
  intros [Ready _ _ Path _ _ _ _ Program] Empty. rewrite SelectLocalJump.prepared. split; [exact Empty|].
  split; eapply SelectLocalJump.target_of; [exact Program|exact Ready|exact Path|now left|exact Program|exact Ready|exact Path|right; now left].
Qed.

(** A conditional jump either names the destination or falls through
    its label. Both paths enter the chosen block before the next cut. *)
Theorem branch_run_by (Honest : SelectRuntime.honest w rt) : preserving_by w md os a ge borrowed route (result:=result) fam_branch.
Proof.
  intros x c l pc u Ok Site Cut Machine Inv. pose proof Site as (X & _ & Listed & _).
  unfold fam_branch in Ok. destruct (action x) as [| | |n eb|] eqn:Act; try discriminate.
  destruct (eb_jump eb) as [p| |] eqn:Jump; try discriminate. destruct p; try discriminate.
  match type of Jump with context [PJump ?j] => destruct j as [|src t f| | | |] end; try discriminate.
  rewrite !andb_true_iff in Ok. destruct Ok as [[[Input Yes] No] Plain].
  destruct (jump_start_by route x c l pc u n eb (JBranch src t f) Act Jump I Site Inv)
    as (s0 & st & locals & cs & xs & m & fuel & b & gs & -> & -> & Neg & Locals & CurrentFrame & Empty & E & Aligned & Here).
  pose proof (here _ _ _ _ _ _ _ _ CurrentFrame) as State. pose proof (bounds_at _ _ _ _ _ _ _ _ CurrentFrame) as Bounds.
  pose proof (local_locations ge lo [] (fn x) st locals cs (eb_label eb) xs [] (JBranch src t f) m fuel Empty) as Local.
  rewrite app_nil_r in Local. pose proof (local_run _ _ _ _ _ Local) as Skip.
  pose proof Inv as [Ready _ _ (z & init & first & Zneg & Start & Path)].
  destruct (integer_at x s0 st locals cs (eb_label eb) [] (JBranch src t f) m fuel u true src X Input
    (fun v k off InT Home => free_slot _ _ _ _ _ _ _ _ X CurrentFrame eq_refl InT (or_introl (eq_sym Home)))
    ltac:(intros v ->; now left) State (Typed c _ Ready ltac:(exists z,init,first; split; [exact Zneg|];
      split; [exact Start|eapply append_core; eassumption]))) as [value Word].
  destruct (test_prefix md c s0 a ge lo (context x) (fn x) st locals cs (eb_label eb) xs t f m fuel u src value
    Local Word Bounds State) as (Steps & Nonempty & Trace).
  set (prefix := test_lines (context x) src) in *.
  assert (Code : emitted x = prefix ++ rselected_branch (context x) Ne t f (eb_label eb) (following (lowered x) n)).
  { unfold emitted. rewrite Act,Jump. destruct src; reflexivity. }
  destruct (SelectFused.branch_window os md x n eb b gs prefix Ne "ne" t f Built Unique X Listed Act E Aligned Plain Code
    Nonempty eq_refl) as (Open & Inside & Fall).
  destruct (checked_arm_by Honest x eb t "t" _ _ _ _ _ _ _ _ X Listed Yes Inv CurrentFrame Inside (Fall t)) as (jt & T & TrueArm).
  destruct (checked_arm_by Honest x eb f "f" _ _ _ _ _ _ _ _ X Listed No Inv CurrentFrame Inside (Fall f)) as (jf & F & FalseArm).
  rewrite Code in Here. destruct (SelectRoutes.placed_split _ _ _ _ Here) as [Test Branch].
  assert (LocalTest : stays_on route prefix).
  { unfold prefix,test_lines. destruct src; try destruct (nm_find _ _);
      try (apply SelectLetRoute.append_stays; [apply SelectLetRoute.load_stays|]);
      intros line [<-|[]] v; apply ordinary_here; discriminate. }
  eapply SelectPair.finish_trace_by; [exact LocalTest|exact Nonempty|exact Trace|exact Test|exact Open|].
  intros v (Flag & Bytes & Active & Effect) Advance.
  eexists. split; [exact (local_run _ _ _ _ _ Steps)|].
  eapply SelectRoutes.route_by with (cc:=Ne) (suffix:="ne"); [exact (Advance Machine)|exact Unique|reflexivity|exact Branch|exact T|exact F| |];
    cbn [condition_holds SelectCompare.test_for]; rewrite Flag;
    destruct (wrap S32 value =? 0); try discriminate; intro.
  - destruct (branch_locals_by _ _ _ _ _ _ _ _ _ _ _ _ _ _ Inv ltac:(rewrite Empty; reflexivity)) as (NoneLeft & Clear & _).
    exact (TrueArm st locals cs m fuel v Neg Locals Steps Bytes ltac:(discriminate) eq_refl NoneLeft Clear Active Effect).
  - destruct (branch_locals_by _ _ _ _ _ _ _ _ _ _ _ _ _ _ Inv ltac:(rewrite Empty; reflexivity)) as (NoneLeft & _ & Clear).
    exact (FalseArm st locals cs m fuel v Neg Locals Steps Bytes ltac:(discriminate) eq_refl NoneLeft Clear Active Effect).
Qed.

Lemma fused_form x : fam_fused x = true -> exists n eb cc half q y t f,
  action x = Terminator n eb /\ eb_jump eb = EJumpCmp cc (SelectCompare.int_class half) q y t f /\
  fused_ok x n eb cc half q y t f = true.
Proof.
  unfold fam_fused. destruct (action x) as [| | |n eb|]; try discriminate.
  destruct (eb_jump eb) as [|cc k src y t f|] eqn:Jump; try discriminate.
  destruct k; try discriminate; intro Ok; [exists n,eb,cc,true|exists n,eb,cc,false].
  all: do 4 eexists; split; [reflexivity|]; split; [exact Jump|exact Ok].
Qed.

(** The comparison reads both operands before the edge can overwrite
    either register. The chosen arm receives the ghost result together
    with the unchanged physical homes. *)
Theorem fused_run_by (Honest : SelectRuntime.honest w rt) : preserving_by w md os a ge borrowed route (result:=result) fam_fused.
Proof.
  intros x c l pc u Ok Site Cut Machine Inv. pose proof Site as (X & Fn & Listed & _).
  destruct (fused_form _ Ok) as (n & eb & cc & half & q & y & t & f & Act & Jump & Check).
  unfold fused_ok in Check. destruct (EmitOps.cond_code cc) as [suffix|] eqn:Cond; [|discriminate].
  rewrite !andb_true_iff in Check. destruct Check as [[[[[Hidden A] B] Yes] No] Calls].
  destruct (SelectFused.fused_site _ _ _ _ _ _ _ _ _ _ _ _ _ _ Act Jump Site Hidden)
    as (b & gs & d & xs & -> & E & Aligned & Here & Point & Prepared & Ghost & Member).
  pose proof Inv as [Ready _ _ Reach _ _ Phase _]. inversion Phase as [inner fr st cs fuel pc' u' Frame Load Seed _ _|l' pc' u' Control [s0 CurrentFrame]|l' pc' u' r z Resume _ _|]; subst.
  4: { discriminate Point. }
  - unfold call_frame in Frame. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks (call_function inner)); [discriminate|].
    injection Frame as <-. cbn [lc_frame placed lf_at fr_at] in Point. destruct (variadic_func (call_function inner)); discriminate.
  - destruct l as [[func st locals doom pt] cs m fuel]. destruct Control as (Doom & Objects & Neg & _).
    cbn [lc_frame lc_callers lf_fn lf_at lf_locals lf_doomed] in Fn,Doom,Objects,Point. subst func doom pt.
    set (cur := at_inst (fn x) st locals cs (eb_label eb) xs (JBranch (Tmp d) t f) m fuel) in *.
    pose proof (here _ _ _ _ _ _ _ _ CurrentFrame) as State.
    destruct (item_facts _ _ X) as (At & _ & Plan & Context & _).
    assert (Pm : lo_place lo (fn x) = placement_of x).
    { change (function_placement sy (fn x) = placement_of x). unfold function_placement,sy. now rewrite Plan,Context. }
    set (k := SelectCompare.int_class half) in *.
    set (i := Let d W (Cmp cc k) [q;y]).
    destruct (SelectFused.skip_prefix ge lo (fn x) st locals (lc_callers cur) (eb_label eb) xs (JBranch (Tmp d) t f)
      m fuel d W _ _ (or_introl eq_refl) Prepared) as (locs & Empty & Skip).
    set (atcmp := at_inst (fn x) st locals cs (eb_label eb) (i::locs) (JBranch (Tmp d) t f) m fuel).
    assert (Reads : located_operands lo atcmp).
    { apply (Typed c _ Ready). destruct Reach as (z & init & first & N & Start & Path).
      exists z,init,first. split; [exact N|]. split; [exact Start|]. eapply append_core; [exact Path|exact (local_run _ _ _ _ _ Skip)]. }
    assert (Input : forall arg, In arg [q;y] -> integer_source x k arg = true ->
      exists z, input_word half (context x) s0 u (view (lo_place lo (fn x)) st) arg z).
    { intros arg Use Arg. exact (integer_at x s0 st locals cs (eb_label eb) (i::locs) (JBranch (Tmp d) t f) m fuel u half arg X Arg
        (fun v kind off InT Home => free_slot _ _ _ _ _ _ _ _ X CurrentFrame eq_refl InT (or_introl (eq_sym Home)))
        ltac:(intros v Eq; apply Amd64EmitFusion.value_names; now rewrite <- Eq) State Reads). }
    destruct (Input q (or_introl eq_refl) A) as [vx Left].
    destruct (Input y (or_intror (or_introl eq_refl)) B) as [vy Right].
    set (prefix := rcompare_flags (context x) k q y).
    pose proof (SelectPair.compare_nonempty (context x) half q y) as Nonempty.
    assert (Code : emitted x = prefix ++ rselected_branch (context x) cc t f (eb_label eb) (following (lowered x) n))
      by (unfold emitted; now rewrite Act,Jump).
    pose proof (SelectFused.branch_window os md x n eb b gs prefix cc suffix t f Built Unique X Listed Act E Aligned Calls Code
      Nonempty Cond) as Window. destruct Window as (Open & Inside & Fall).
    destruct (checked_arm_by Honest x eb t "t" _ _ _ _ _ _ _ _ X Listed Yes Inv CurrentFrame Inside (Fall t)) as (jt & T & TrueArm).
    destruct (checked_arm_by Honest x eb f "f" _ _ _ _ _ _ _ _ X Listed No Inv CurrentFrame Inside (Fall f)) as (jf & F & FalseArm).
    destruct State as (pl & rc & P & C & Body).
    change (Abi.lower_function (Abi.module_symbols md) (fn x) = Some pl) in P. rewrite Plan in P. injection P as <-.
    change (allocated_context (Abi.module_symbols md) (fn x) (lowered x) = Some rc) in C. rewrite Context in C. injection C as <-.
    rewrite Code in Here. rewrite <- Pm in Member,Ghost.
    assert (Names : NoDup (map fst (pm_temps (lo_place lo (fn x))))) by
      (rewrite Pm; exact (valid_function_temps _ _ Valid (nth_error_In _ _ At))).
    pose proof (bounds_at _ _ _ _ _ _ _ _ CurrentFrame) as Bounds.
    pose proof (proj1 (body_frame _ _ _ _ _ Body)) as BP.
    destruct (SelectPair.branch_input _ c _ (lc_mem cur) _ _ _ _ _ Bounds BP Left) as (lhs & P1 & Safe1 & V1).
    destruct (SelectPair.branch_input _ c _ (lc_mem cur) _ _ _ _ _ Bounds BP Right) as (r & P2 & Safe2 & V2).
    pose proof (SelectFlags.flags_trace a c lo cur (context x) half cc suffix q y lhs r u Cond P1 P2 Safe1 Safe2) as Trace.
    rewrite V1,V2 in Trace.
    eapply (SelectPair.compare_run_by md c a route ge _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ half cc suffix q y u _ _ _ jt jf cur prefix
      (SelectLetRoute.compare_stays route _ _ _ _) Machine Skip Unique Empty Cond (input_value _ _ _ ge _ _ _ half Left) (input_value _ _ _ ge _ _ _ half Right)
      Nonempty Trace Names Member Ghost Body Here Open T F).
    + intros take last v target Steps New Keep Bytes Map.
      destruct (branch_locals_by _ _ _ _ _ _ _ _ _ _ _ _ _ _ Inv ltac:(rewrite Prepared; reflexivity)) as (NoneLeft & YesClear & NoClear).
      destruct take; [apply (TrueArm last locals cs m fuel v Neg Objects Steps Bytes ltac:(discriminate) eq_refl NoneLeft YesClear)|
        apply (FalseArm last locals cs m fuel v Neg Objects Steps Bytes ltac:(discriminate) eq_refl NoneLeft NoClear)].
      all: try (exists (lowered x),(context x); exact (conj Plan (conj Context New))).
      all: split; [reflexivity|]; split; [reflexivity|]; split; [exact Keep|]; split; [exact Map|split; [reflexivity|intros p Away; congruence]].
  - now elim (fresh_cut _ X).
Qed.

(** The processor can test a pointer or an arithmetic result without saving
    either intermediate result. We show that the IR can record both
    results without overwriting a value that the chosen branch needs. *)
Theorem pair_run_by (Honest : SelectRuntime.honest w rt) : preserving_by w md os a ge borrowed route (result:=result) (SelectPair.fam_pair checked_edge).
Proof.
  intros x c l pc u Ok Site Cut Machine Inv. pose proof Site as (X & Fn & Listed & _).
  destruct (SelectPair.pair_form _ _ Ok) as (n & eb & q & k & o & args & cc & half & y & t & f & Act & Jump & Check).
  unfold SelectPair.accepts_pair in Check. destruct (EmitOps.cond_code cc) as [suffix|] eqn:Cond; [|discriminate].
  rewrite !andb_true_iff in Check. destruct Check as [[[[Hidden Pair] Yes] No] Calls].
  destruct (SelectFused.hidden_site os md x l pc n eb t f (placement_of x)
    (fun d => [Let q k o args; Let d W (Cmp cc (SelectCompare.int_class half)) [Tmp q;y]]) Act
    (fun b gs A => SelectPair.pair_suffix _ _ _ _ _ _ _ _ _ _ _ _ _ A Jump) Site Hidden)
    as (b & gs & d & xs & -> & E & Aligned & Here & Point & Prepared & Ghost & Member).
  pose proof Inv as [Ready _ _ Reach _ _ Phase _]. inversion Phase as [inner fr st cs fuel pc' u' Frame Load Seed _ _|l' pc' u' Control [s0 CurrentFrame]|l' pc' u' r z Resume _ _|]; subst.
  4: { discriminate Point. }
  - unfold call_frame in Frame. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks (call_function inner)); [discriminate|].
    injection Frame as <-. cbn [lc_frame placed lf_at fr_at] in Point. destruct (variadic_func (call_function inner)); discriminate.
  - destruct l as [[func st locals doom pt] cs m fuel]. destruct Control as (Doom & Objects & Neg & _).
    cbn [lc_frame lf_fn lf_at lf_locals lf_doomed] in Fn,Doom,Objects,Point. subst func doom pt.
    destruct (item_facts _ _ X) as (At & _ & Plan & Context & _).
    assert (Pm : lo_place lo (fn x) = placement_of x).
    { change (function_placement sy (fn x) = placement_of x). unfold function_placement,sy. now rewrite Plan,Context. }
    destruct (SelectPair.pair_window os md x n eb b gs q k o args cc half y t f suffix
      Built Unique X Listed Act E Aligned Calls Jump Cond) as (Code & Open & Inside & Fall).
    destruct (checked_arm_by Honest x eb t "t" _ _ _ _ _ _ _ _ X Listed Yes Inv CurrentFrame Inside (Fall t)) as (jt & T & TrueArm).
    destruct (checked_arm_by Honest x eb f "f" _ _ _ _ _ _ _ _ X Listed No Inv CurrentFrame Inside (Fall f)) as (jf & F & FalseArm).
    destruct (here _ _ _ _ _ _ _ _ CurrentFrame) as (pl & rc & P & C & Body).
    change (Abi.lower_function (Abi.module_symbols md) (fn x) = Some pl) in P. rewrite Plan in P. injection P as <-.
    change (allocated_context (Abi.module_symbols md) (fn x) (lowered x) = Some rc) in C. rewrite Context in C. injection C as <-.
    rewrite Code in Here. fold (placement_of x) in Pair. rewrite <- Pm in Member,Ghost,Pair.
    assert (Names : NoDup (map fst (pm_temps (lo_place lo (fn x))))) by
      (rewrite Pm; exact (valid_function_temps _ _ Valid (nth_error_In _ _ At))).
    assert (Reads : forall next, lreachable ge lo (at_inst (fn x) st locals cs (eb_label eb) xs (JBranch (Tmp d) t f) m fuel) next ->
      located_operands lo next).
    { intros next Steps. apply (Typed c _ Ready). destruct Reach as (z & init & first & N & Start & Path).
      exists z,init,first. split; [exact N|]. split; [exact Start|]. eapply append_core; [exact Path|exact Steps]. }
    assert (Free : SelectLet.free_slots (lo_place lo (fn x)) (context x) s0 u).
    { rewrite Pm. intros v kind off InT Home.
      exact (free_slot _ _ _ _ _ _ _ _ X CurrentFrame eq_refl InT (or_introl (eq_sym Home))). }
    assert (Test : stays_on route (rcompare_with_reg (context x) half (reg_name "a" half) y)).
    { unfold rcompare_with_reg. destruct (direct_src_operand _ _ _);
        [|apply SelectLetRoute.append_stays; [apply SelectLetRoute.load_stays|]];
        intros line [<-|[]] v; apply ordinary_here; discriminate. }
    eapply (SelectPair.checked_route_by md c a route ge _ _ _ (context x) s0 (fn x) st locals cs (eb_label eb) xs d t f m fuel
      half cc suffix q y u _ jt jf k o args (SelectLetRoute.int_stays route _ _ _ _ _ _ _) Test Machine Pair Unique Prepared Cond Names Member Ghost Body
      (bounds_at _ _ _ _ _ _ _ _ CurrentFrame) Free Reads Here Open T F).
    + intros take last v target Steps New Keep Bytes Map.
      destruct (branch_locals_by _ _ _ _ _ _ _ _ _ _ _ _ _ _ Inv ltac:(rewrite Prepared; reflexivity)) as (NoneLeft & YesClear & NoClear).
      destruct take; [apply (TrueArm last locals cs m fuel v Neg Objects Steps Bytes ltac:(discriminate) eq_refl NoneLeft YesClear)|
        apply (FalseArm last locals cs m fuel v Neg Objects Steps Bytes ltac:(discriminate) eq_refl NoneLeft NoClear)].
      all: try (exists (lowered x),(context x); exact (conj Plan (conj Context New))).
      all: split; [reflexivity|]; split; [reflexivity|]; split; [exact Keep|]; split; [exact Map|split; [reflexivity|intros p Away; congruence]].
  - now elim (fresh_cut _ X).
Qed.
End Arms.

Definition checked_arm := checked_arm_by (result:=SelectFileExit.file_result OutsideStep w ge) (FileRun a hs).
Definition branch_locals := branch_locals_by (FileRun a hs).
Definition branch_run := branch_run_by (result:=SelectFileExit.file_result OutsideStep w ge) (FileRun a hs).
Definition fused_run := fused_run_by (result:=SelectFileExit.file_result OutsideStep w ge) (FileRun a hs).
Definition pair_run := pair_run_by (result:=SelectFileExit.file_result OutsideStep w ge) (FileRun a hs).
End Direct.

Theorem phi_run_by {result : FileCall.exit_contract} (route : routing a) (Origins : SelectRuntime.origin_links w rt) : plain_module md -> no_dropped_reads md -> program_environment md ge ->
  preserving_by w md os a ge borrowed route (result:=result) fam_phi.
Proof.
  intros Plain Reads Env x c l pc u Ok Site Cut Machine Inv. pose proof Site as (X & _ & Listed & _).
  unfold fam_phi in Ok. destruct (action x) as [| | |n eb|] eqn:Act; try discriminate.
  destruct (eb_jump eb) as [p| |] eqn:Jump; try discriminate. destruct p; try discriminate.
  match type of Jump with context [PJump ?j] => destruct j as [[dst|]| | | | |] end; try discriminate.
  destruct (find_block _ _) as [target|] eqn:Found; [|discriminate].
  apply andb_true_iff in Ok as [Ok Lines]. apply andb_true_iff in Ok as [Complete Check].
  destruct (plain_facts x Lines) as (Nonempty & No & _).
  destruct (jump_start_by route x c l pc u n eb (JGoto (To dst)) Act Jump I Site Inv)
    as (s0 & st & locals & cs & xs & m & fuel & b & gs & -> & -> & Neg & Locals & CurrentFrame & Empty & E & Aligned & Here).
  pose proof (here _ _ _ _ _ _ _ _ CurrentFrame) as State. pose proof (bounds_at _ _ _ _ _ _ _ _ CurrentFrame) as Bounds.
  destruct (SelectPhi.target_site os md Unique x dst target X Listed Found)
    as (j & locs & rest & Label & [Boundary StartItem] & Insts & Skip & Next).
  destruct Inv as [Ready Outside Origin Original Replay Map _ Roots Program LocalState ReserveSpace].
  pose proof Original as (z & init & first & Zneg & Start & Path).
  set (curr := at_inst (fn x) st locals cs (eb_label eb) xs (JGoto (To dst)) m fuel).
  set (entry := enter_at (fn x) st locals cs (eb_label eb) (To dst) m fuel).
  assert (Local : local_path ge lo [] curr entry) by now apply goto_local.
  pose proof (local_run _ _ _ _ _ Local) as Goto.
  assert (At : reached md ge c entry).
  { exists z,init,first. split; [exact Zneg|]. split; [exact Start|]. eapply append_core; eassumption. }
  refine (SelectPhi.edge_run_by os md Unique a ge route Built x n eb b gs dst _ j c curr u _
    X Listed Act Jump E Aligned Here No Nonempty Check Label _).
  intros v Same Sim. unfold SelectGoto.checked_moves in Check. apply andb_true_iff in Check as [Check _].
  apply andb_true_iff in Check as [Independent _].
  destruct (SelectPhi.phi_enter w md ge c s0 x st locals cs (eb_label eb) dst m fuel target u v Valid Plain Reads Env
    Ready X Neg Found Complete Independent At State Same Sim) as [Enter New].
  set (last := SelectPhi.after_moves st u (SelectPhi.moves_for (placement_of x) (context x) (eb_label eb) (b_phis target))).
  set (out := at_inst (fn x) last locals cs dst rest (b_jump target) m (fuel-1)).
  assert (Path' : local_path ge lo [] curr out).
  { eapply rt_trans; [exact Local|]. eapply rt_trans; [exact Enter|]. rewrite Insts. now apply local_locations. }
  pose proof (local_run _ _ _ _ _ Path') as Steps.
  assert (Eff : private_effect s0 curr u out v).
  { split; [reflexivity|]. split; [reflexivity|]. split.
    + change (inherits st last). intros h cap Cell _. exists h. unfold last,SelectPhi.after_moves in Cell.
      destruct h; try assumption. destruct (RegsProof.find_pmove_dst _ _) as [mv|]; [destruct (pmv_half mv); discriminate|assumption].
    + destruct Same as (Bytes & M & _). split; [exact M|]. split; [reflexivity|]. intros addr Away. now rewrite Bytes. }
  exists out. split; [exact Steps|]. rewrite Boundary. apply local_leaf. split; [reflexivity|]. split; [now apply Next|]. constructor; try assumption.
  - exists z,init,first. split; [exact Zneg|]. split; [exact Start|]. eapply append_core; eassumption.
  - exact (replay_local _ _ _ _ _ _ _ Program Ready Replay Path').
  - unfold backed. rewrite (proj1 (proj2 Same)). exact Map.
  - apply running; [|exists s0; eapply keep_frame; [exact Ready|exact CurrentFrame|exact New|exact Eff]|exact StartItem].
    split; [reflexivity|]. split; [exact Locals|]. split; [change (fuel-1 < 0); lia|intros; discriminate].
  - eapply private_roots; [exact Ready|exact CurrentFrame|exact New|exact Roots|exact Eff|reflexivity|discriminate|discriminate|
      exact Origins|exact Program|exact Original|exact LocalState|apply unchanged_words; exact (proj1 Same)| |].
    { intros. apply fixed_row; [exact (proj1 Same)|assumption]. }
    intros K ro Meta Old. eapply local_demands with (u:=u); [exact Valid|exact Plain|exact Reads|exact Env|
      exact Ready|exact Original|exact Path'|apply fixed_slots; exact (proj1 Same)|
      exact State|exact New|exact Meta|reflexivity|exact Old].
  - eapply SelectLocalJump.by_moves; [exact CurrentFrame|exact LocalState|discriminate|discriminate|reflexivity|reflexivity|reflexivity|reflexivity| |intros d _ _; unfold contents; now rewrite (proj1 Same)|exact New].
    intro Once. pose proof (SelectLocalJump.target_of _ _ _ _ _ _ _ _ _ _ _ _ _ (To dst) Program Ready Original (or_introl eq_refl) Once target Found) as NoneLeft.
    rewrite Insts,(skip_declarations _ _ Skip) in NoneLeft.
    change (SelectLocalPrefix.declarations rest = SelectLocalPrefix.declarations xs).
    now rewrite NoneLeft,(SelectLocalJump.prepared xs),Empty.
Qed.

Definition phi_run := phi_run_by (result:=SelectFileExit.file_result OutsideStep w ge) (FileRun a hs).

(** ## Advancing without a machine instruction

    A copy or a pointer conversion can rename a word in place.
    Each removes one instruction from the current block. An erased
    jump ends the chain because the processor crosses a label there. *)
Definition remaining l := match lf_at (lc_frame l) with
  | Exec _ xs _ => List.length xs | _ => O end.

(** Converting a pointer to an integer can leave both words in place.
    The program reads the address under a new name and ignores the
    separate capability word. *)
Lemma ptoi_step f st locals cs b rest j m fuel d src :
  let pm := lo_place lo f in
  In (d,L) (pm_temps pm) -> (forall t, In (d,t) (pm_temps pm) -> t = L) ->
  pm_home pm d = pm_home pm src ->
  (exists v, lookup src (view pm st) = Some v /\ read_temp pm st src P = Some v) ->
  lstep ge lo (at_inst f st locals cs b (Let d L Ptoi [Tmp src] :: rest) j m fuel)
              (at_inst f st locals cs b rest j m fuel).
Proof.
  intros pm Member Kind Home (v & Value & Read).
  cbn [read_temp] in Read. destruct (st (pm_home pm src)) as [word| |] eqn:Cell; try discriminate.
  destruct word as [addr| |]; try discriminate. destruct (st (pm_lower pm src)); try discriminate.
  injection Read as <-.
  eapply lstep_local with (s0:=st) (s1:=st) (s2:=st)
    (c':=mkConfig (Semantics.mkFrame f (put d (WInt addr) (view pm st)) locals None (Exec b rest j)) (callers_of lo cs) m fuel);
    try apply loses_same; try reflexivity.
  - apply step_next. unfold pm in Value. cbn -[value_x view lo_place]. cbn [value_x]. now rewrite Value.
  - change (writes pm [d] (view pm st) (put d (WInt addr) (view pm st)) st st).
    split; [|intros; reflexivity]. intros n t InT Write. rewrite lookup_put_name in *.
    destruct (name_eqb n d) eqn:Eq.
    + apply name_eqb_true in Eq. subst n. rewrite (Kind t InT). cbn [read_temp]. now rewrite Home,Cell.
    + apply name_eqb_false in Eq. destruct Write as [[->|[]]|Changed]; congruence.
Qed.

Inductive silent_case x : inst -> Prop :=
| silent_scalar d (width : option bool) src o args :
    let cls := match width with Some true => W | _ => L end in
    (match width with Some half => same_input half o args = Some src | None => o = Ptoi /\ args = [Tmp src] end) ->
    silent_word x d cls src (match width with Some _ => cls | None => P end) = true ->
    silent_case x (Let d cls o args)
| silent_pointer d o args arg lw :
    SelectSilentFlight.source_arg o args = Some arg ->
    SelectAdjust.adjust_ok x d SelectOffset.Unchanged arg arg lw = true ->
    SelectSilentFlight.shared (context x) d arg lw -> silent_case x (Flight d o args lw).

Lemma silent_spec x : fam_silent x = true -> exists n eb k idx i,
  action x = Instruction n eb k (EPlain idx (PInst (FPlain i))) /\ emitted x = [] /\ silent_case x i.
Proof.
  unfold fam_silent. repeat match goal with |- context [match ?t with _ => _ end] =>
    destruct t eqn:?; try discriminate end; intro Test; do 5 eexists; split; try reflexivity.
  4: { apply SelectSilentFlight.accepts_spec in Test as [Lines [Ok Share]]. split; [exact Lines|].
       eapply silent_pointer; eassumption. }
  all: split; [unfold silent_word in Test; apply andb_true_iff in Test as [_ Empty]; now destruct (emitted x)|].
  - eapply silent_scalar with (width:=Some true); [eassumption|exact Test].
  - eapply silent_scalar with (width:=Some false); [eassumption|exact Test].
  - eapply silent_scalar with (width:=None); [auto|exact Test].
Qed.

(** A scalar leaves the root demands unchanged. A pointer can introduce
    a new demand even though neither of its two words moves. The path
    names the result whose lower slot the next instruction can use. *)
Lemma silent_path x c s0 st locals cs b locs rest m fuel u i :
  let here := at_inst (fn x) st locals cs (b_label b) (i :: locs ++ rest) (b_jump b) m fuel in
  let last := at_inst (fn x) st locals cs (b_label b) rest (b_jump b) m fuel in
  In x (items md) -> silent_case x i -> prepared_insts locs = [] ->
  active_frame w md os a c s0 here u -> located_operands lo here ->
  exists results, local_path ge lo results here last /\ slot_flow lo s0 here u st u results.
Proof.
  intros here last X Case Skip CurrentFrame Reads.
  pose proof (SelectInv.here _ _ _ _ _ _ _ _ CurrentFrame) as State.
  destruct (item_facts _ _ X) as (_ & _ & Plan & Ctx & _).
  assert (Pm : lo_place lo (fn x) = placement_of x).
  { change (function_placement (Abi.module_symbols md) (fn x) = placement_of x). unfold function_placement. now rewrite Plan,Ctx. }
  destruct Case as [d width src o args cls SameOp Test|d o args arg lw Same Ok Share].
  - set (i := Let d cls o args) in *.
    unfold silent_word in Test. rewrite !andb_true_iff in Test. destruct Test as [[[D S] Share] Empty].
    exists []. split; [|now apply fixed_slots].
    destruct (temp_at _ _ _ X D) as [DI DK]. destruct (temp_at _ _ _ X S) as [SI _].
    unfold shared_register in Share. destruct (pm_home _ d) as [r| |] eqn:Dst; try discriminate.
    destruct (pm_home _ src) as [s| |] eqn:From; try discriminate.
    assert (Same : r = s) by (destruct r,s; discriminate || reflexivity). subst s.
    { eapply rt_trans; [|exact (local_locations ge lo [] _ st locals cs _ locs rest _ m fuel Skip)].
      eapply scalar_local with (d:=d) (k:=cls); [|reflexivity|reflexivity|reflexivity|rewrite <- Pm in DK; exact DK|destruct width as [[]|]; discriminate].
      destruct width as [half|].
      2: { destruct SameOp as [-> ->]. rewrite <- Pm in DI,DK,SI,Dst,From.
           destruct (Reads src P (or_introl eq_refl) SI) as (v & Value & Read & _).
           eapply ptoi_step; [exact DI|exact DK|congruence|exists v; now split]. }
      pose proof (proj1 (same_spec half o args src d SameOp)) as Used.
      assert (Input : word_input x cls (Tmp src) = true) by (unfold word_input,register_input; now rewrite From,S).
      destruct (input_at x s0 st locals cs (b_label b) (i :: locs ++ rest) (b_jump b) m fuel u half (Tmp src) X Input
        ltac:(intros t off Eq _ Home; injection Eq as Eq; subst t; congruence)
        ltac:(intros t Eq; injection Eq as Eq; subst t; exact Used) State Reads) as [raw [Lookup _]].
      set (z := wrap (width half) raw).
      specialize (Lookup ge).
      rewrite <- Pm in DI,DK,SI,Dst,From. destruct (Reads src cls Used SI) as (v & Value & Read & Canon).
      change (lookup src (view (lo_place lo (fn x)) st) = Some v) in Value.
      assert (Eq : v = WInt z).
      { unfold value_x in Lookup. rewrite Value in Lookup. change (word_at_class cls v = Some (WInt z)) in Lookup. congruence. }
      subst v.
      eapply identity_step with (half:=half) (x:=z); [exact SameOp|exact Lookup|apply wrap_wrap|exact DI|exact DK|].
      change (read_temp (lo_place lo (fn x)) st src cls = Some (WInt z)) in Read.
      unfold cls in *. unfold lo,layout_of in Dst,From. destruct half; cbn [SelectCompare.int_class read_temp] in Read |- *; now rewrite Dst, <- From. }
  - set (i := Flight d o args lw) in *.
    assert (D : has_temp x d P = true).
    { pose proof Ok as Check. unfold SelectAdjust.adjust_ok in Check. cbn zeta in Check.
      repeat match type of Check with context [match ?t with _ => _ end] => destruct t eqn:?; try discriminate end.
      rewrite !andb_true_iff in Check. destruct Check as [[[[[[[[_ D] _] _] _] _] _] _] _]. exact D. }
    destruct (temp_at _ _ _ X D) as [_ DK].
    assert (Body : body (placement_of x) (context x) s0 st u).
    { destruct State as (pl & rc & P0 & C0 & H).
      change (Abi.lower_function (Abi.module_symbols md) (fn x) = Some pl) in P0. rewrite Plan in P0. injection P0 as <-.
      change (allocated_context (Abi.module_symbols md) (fn x) (lowered x) = Some rc) in C0. rewrite Ctx in C0. injection C0 as <-.
      now rewrite <- Pm. }
    assert (Free : SelectFlightInputs.frame_slots (placement_of x) (context x) s0 u).
    { intros name h off T Occ. exact (SelectInv.slots _ _ _ _ _ _ _ _ CurrentFrame _ _ name h off Plan Ctx T Occ). }
    assert (Operands : SelectFlightInputs.operand_reads (placement_of x) st i) by (rewrite <- Pm; exact Reads).
    exists [d]. exact (SelectSilentFlight.rename md ge x c s0 u st locals cs (b_label b) locs rest (b_jump b) m fuel d o args arg lw Same
      Pm Skip DK Ok Share (bounds_at _ _ _ _ _ _ _ _ CurrentFrame) Body Free Operands).
Qed.


(** ## Restarting at the same address

    When two temporaries share a register, the compiler can omit a
    copy. We advance the IR past the copy without moving the program
    counter or changing which calls the runtime must answer. *)
Section Restart.
Context (sites : function_call -> Prop).
Let current := inv_with w md os a ge borrowed sites [].

(** The IR writes a temporary without touching memory. A linked caller
    can therefore keep its allocation history at the same machine address. *)
Lemma silent_preserving (Origins : SelectRuntime.origin_links w rt) x c l pc u : site os md x l pc -> current c l pc u -> fam_silent x = true ->
  exists y next, lreachable ge lo l next /\ site os md y next pc /\ current c next pc u /\
    lc_mem next = lc_mem l /\ (remaining next < remaining l)%nat.
Proof.
  intros (X & Fn & List & Match) Inv Ok.
  destruct (silent_spec x Ok) as (n & eb & k & idx & i & Act & Lines & Case).
  assert (No : resumes os md x = []) by (unfold resumes; now rewrite Lines).
  unfold matches in Match. rewrite Act in Match. pose proof Inv as [Ready Outside Origin Path Replay Back Phase Roots Program _ ReserveSpace].
  destruct Phase as [inner fr st cs fuel pc u Fr _ _ _ _|l pc u Control [s0 CurrentFrame] _|l pc u r z Resume _ _|].
  4: { contradiction. }
  - unfold call_frame in Fr. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks _); [discriminate|].
    injection Fr as <-. cbn [lc_frame placed lf_at fr_at] in Match. now destruct (variadic_func _).
  - destruct l as [[f st locals doom pt] cs m fuel]. pose proof Control as (Doom & Locals & Neg & _).
    cbn [lc_frame lc_callers lf_doomed lf_locals lf_fn lf_at] in Fn,Match,Doom,Locals.
    subst f doom. destruct pt as [|name [pred|]|]; try contradiction.
    pose proof (SelectInv.here _ _ _ _ _ _ _ _ CurrentFrame) as State.
    destruct Match as [[-> At]|[Bad _]]; [|rewrite No in Bad; contradiction].
    destruct At as (b & pre & g & post & B & E & Aligned & Prefix & Pick & Point & Form).
    assert (Src : source g = [i]) by (destruct Case as [d [[]|] src o args cls Same Test|]; exact Form).
    rewrite Src in Point. injection Point as -> -> ->.
    assert (Al : aligned (lowered x) b eb ((pre ++ [g]) ++ post)) by (rewrite <- app_assoc; exact Aligned).
    destruct (suffix_site os md x X List n b eb (pre ++ [g]) post B E Al) as (_ & locs & rest & Parts & Skip & Next).
    rewrite <- app_assoc in Parts. cbn [app] in Parts. rewrite Parts in *.
    rewrite flat_map_app,Prefix in Next. cbn [flat_map] in Next. rewrite Pick,app_nil_r,flat_map_app in Next.
    unfold emitted in Lines. rewrite Act in Lines. cbn [flat_map] in Next. rewrite Lines,!app_nil_r in Next.
    set (here := at_inst (fn x) st locals cs (b_label b) (i :: locs ++ rest) (b_jump b) m fuel).
    set (last := at_inst (fn x) st locals cs (b_label b) rest (b_jump b) m fuel).
    destruct (silent_path x c s0 st locals cs b locs rest m fuel u i X Case Skip CurrentFrame
      (Typed _ here Ready Path)) as (results & Local & Flow).
    assert (Site : exists y, site os md y last (start os x)) by (unfold start; rewrite Act; now apply Next).
    pose proof (local_run _ _ _ _ _ Local) as Steps.
    destruct Site as [y Site]. exists y,last. split; [exact Steps|]. split; [exact Site|]. split.
    + constructor; try assumption.
      * destruct Path as (z0 & init & first & Zneg & Start & Reach). exists z0,init,first.
        split; [exact Zneg|]. split; [exact Start|eapply append_core; eassumption].
      * exact (replay_local _ _ _ _ _ _ _ Program Ready Replay Local).
      * apply running; [repeat split; auto; discriminate|exists s0; destruct CurrentFrame; constructor; assumption|now exists x].
      * eapply private_roots; [exact Ready|exact CurrentFrame|exact State|exact Roots| |reflexivity|discriminate|discriminate|
          exact Origins|exact Program|exact Path|destruct Inv; assumption|apply unchanged_words; reflexivity| |].
        -- split; [reflexivity|]. split; [reflexivity|]. split; [intros h cap At' _; now exists h|].
           split; [reflexivity|split; [reflexivity|intros p Away; reflexivity]].
        -- intros. now apply fixed_row.
        -- intros K ro Meta Old. destruct Program as (_ & Plain & Keep & Env).
           exact (SelectFlow.local_demands w md ge c s0 here u last u K ro results Valid Plain Keep Env Ready Path
             Local Flow State State Meta eq_refl Old).
      * destruct Inv as [_ _ _ _ _ _ _ _ _ LocalState].
        eapply SelectLocalJump.by_moves; [exact CurrentFrame|exact LocalState|discriminate|discriminate|reflexivity|reflexivity|reflexivity|reflexivity| |intros off _ _; reflexivity|exact State].
        intro Once. destruct Case; change (SelectLocalPrefix.declarations rest = SelectLocalPrefix.declarations (locs ++ rest));
        symmetry; now apply skip_declarations.
    + split; [reflexivity|]. cbn [remaining last at_inst lf_at lc_frame List.length]. rewrite length_app. lia.
  - destruct (lf_at (lc_frame l)) as [|name [pred|]|]; try contradiction.
    destruct Match as [[-> _]|[Bad _]]; [now elim (fresh_cut _ X)|rewrite No in Bad; contradiction].
Qed.

Lemma silent_step_by (Origins : SelectRuntime.origin_links w rt) x c l pc u : site os md x l pc -> current c l pc u -> fam_silent x = true ->
  exists y next, lreachable ge lo l next /\ site os md y next pc /\ current c next pc u /\
    (remaining next < remaining l)%nat.
Proof.
  intros At Inv Ok. destruct (silent_preserving Origins x c l pc u At Inv Ok) as (y & next & Path & Site & After & _ & Less).
  exists y,next. exact (conj Path (conj Site (conj After Less))).
Qed.

(** A pointer call reaches the public label with its packet on the
    stack. The private entry invariant describes the state after the
    shim loads the words that a direct call would pass in registers. *)
Definition bridge c l pc u :=
  exists i f pl rc,
    let x := Item i f pl rc SelectDriver.Entry in let y := Item i f pl rc PrivateEntry in
    let load := fun r d v => set_reg S64 r (read_at S64 (bytes u) (stack u+d)) v in
    let v := load RSI 8 u in let t := if (1 <? stack_words f)%Z then load RAX 16 v else v in
    site os md x l pc /\ lc_callers l <> [] /\ variadic_func f = false /\ setjmp_func f = false /\
    has_private_entry (entry_plan f pl) = true /\ (0 < stack_words f)%Z /\
    Forall (fun p => In (fst p) [W;L;P;Double]) (fn_params f) /\
    (forall d, d = 8%Z \/ (d = 16%Z /\ (1 < stack_words f)%Z) ->
      (limit (call_machine c) - stack_slack <= stack u+d /\ stack u+d+8 <= stack (call_machine c))%Z /\
      accessible S64 (stack u+d) u = true) /\
    site os md y l (start os y) /\ inv_with w md os a ge borrowed sites [] c l (start os y) t.

Definition settled_by c l pc u :=
  (current c l pc u /\ exists x, site os md x l pc /\ fam_silent x = false) \/
  (exists d, inv_with w md os a ge borrowed sites [d] c l pc u) \/ bridge c l pc u.

Lemma run_silent_by (Origins : SelectRuntime.origin_links w rt) c l pc u : rep os md current c l pc u ->
  exists next, lreachable ge lo l next /\ rep os md settled_by c next pc u.
Proof.
  intros [[x Site] Inv].
  destruct (normalize_until os md ge lo pc (fun t => current c t pc u) remaining (fun y => fam_silent y = false)
    ltac:(intro y; destruct (Bool.bool_dec (fam_silent y) false); auto)
    ltac:(intros y t At State H; apply (silent_step_by Origins y c t pc u At State); apply not_false_is_true; exact H)
    x l Site Inv) as (y & next & Steps & At & State & Done).
  exists next. split; [exact Steps|]. split; [now exists y|]. left. split; [exact State|now exists y].
Qed.
End Restart.

(** In a single file every schedule gives the same obligations to
    the runtime, as [file_services] shows. *)
Definition silent_step := silent_step_by (fun c => SelectRuntime.sites_for w md c a).
Definition settled := settled_by (fun c => SelectRuntime.sites_for w md c a).
Definition run_silent := run_silent_by (fun c => SelectRuntime.sites_for w md c a).

(** A polling jump can return with a smaller heap. We use the frame
    links at the jump to find each caller's live pointers and the
    same links at the target to return them to the caller. *)
Theorem polling_by {result : FileCall.exit_contract} (route : routing a) : plain_module md -> no_dropped_reads md -> program_environment md ge -> SelectRuntime.honest w rt ->
  preserving_by w md os a ge borrowed route (result:=result) SelectPollStep.accepts.
Proof.
  intros Plain Reads Env Honest x c l pc u Ok Site Cut Machine Inv. pose proof Site as (X & _ & Listed & _).
  pose proof Ok as Check. unfold SelectPollStep.accepts in Check.
  destruct (action x) as [| | |n eb|] eqn:Act; try discriminate.
  destruct (eb_jump eb) as [p| |] eqn:Jump; try discriminate. destruct p; try discriminate.
  match type of Jump with context [PJump ?j] => destruct j as [[|dst]| | | | |] end; try discriminate.
  apply andb_true_iff in Check as [Check Calls].
  destruct (jump_start_by route x c l pc u n eb (JGoto (Poll dst)) Act Jump I Site Inv)
    as (s & st & locals & cs & xs & m & fuel & b & gs & -> & -> & Neg & Locals & State & Empty & E & Aligned & Here).
  destruct Inv as [Ready Outside Origin Path Replay Map _ Roots Program LocalState ReserveSpace].
  refine (SelectPollRun.poll_run_by w md os a ge route x c s u (start os x) (eb_label eb) "j" dst st locals cs
    (Exec (eb_label eb) xs (JGoto (Poll dst))) m fuel ReserveSpace Program Honest Built Unique X Listed Check _
    (fun which => origin_address x which X) Neg Locals ltac:(discriminate)
    (SelectPollPath.jump_path _ _ _ _ _ _ _ _ _ _ _ Empty) Ready Outside Origin Path Replay Machine Map State Roots LocalState
    (SelectLocalStart.no_declarations _ Empty) (SelectLocalJump.target_of _ _ _ _ _ _ _ _ _ _ _ _ _ (Poll dst) Program Ready Path (or_introl eq_refl))).
  intros j d. exact (SelectPollWindow.poll_window_by os md a ge route Unique Built x n eb b gs dst j d c _ X Listed Act Jump E Aligned Here Calls).
Qed.

Definition polling := polling_by (result:=SelectFileExit.file_result OutsideStep w ge) (FileRun a hs).

(** The same item covers the call and the exception test. The call
    saves the caller and enters the callee. By the time the test
    runs, the return has already restored the caller's IR frame. *)
Lemma destination_spec x d : destination_ok x d = true ->
  result_home (placement_of x) (context x) d /\ SelectResult.result_regs (context x) d.
Proof.
  intro Dest.
  assert (Home : result_home (placement_of x) (context x) d).
  { destruct d as [[n|]|n]; [|exact I|]; unfold destination_ok in Dest;
      destruct (nm_find _ _) as [r|] eqn:Reg; try discriminate.
    - apply andb_true_iff in Dest as [Home Class]. exists r. split; [exact Reg|]. split; [now apply same_home_eq|now apply SelectPhi.member_class].
    - rewrite !andb_true_iff,negb_true_iff in Dest. destruct Dest as [[[Home Class] Wide] Low].
      destruct (lower_at _ _ Low) as (e & Slot & Lower). exists r,e. split; [exact Reg|]. split; [exact Wide|].
      split; [exact Slot|]. split; [now apply same_home_eq|]. split; [exact Lower|now apply SelectPhi.member_class]. }
  assert (Reg : SelectResult.result_regs (context x) d).
  { destruct d as [[n|]|n]; [destruct Home as (r & R & _); now exists r|exact I|].
    destruct Home as (r & e & R & _ & S & _). now exists r,e. }
  now split.
Qed.

Lemma packet_at_call x c s st locals cs b lead call rest m fuel u args (use_mixed : bool) :
  let l := at_inst (fn x) st locals cs (b_label b) (lead ++ call::rest) (b_jump b) m fuel in
  let next := at_inst (fn x) st locals cs (b_label b) (call::rest) (b_jump b) m fuel in
  let roots := fun lw cap => forall K ro, SelectRetained.active_demands w md c l u K ro ->
      SelectRuntime.home_lower w K m ro u lw cap in
  In x (items md) -> SelectRuntime.ready w md c -> active_frame w md os a c s l u ->
  reached md ge c next -> forallb (if use_mixed then mixed_argument x else argument_ok x) args = true ->
  incl (Validate.value_temps (map Validate.arg_value args)) (Validate.inst_uses call) ->
  (forall K ro, SelectRetained.active_demands w md c l u K ro -> SelectRetained.active_demands w md c next u K ro) ->
  exists xs zs, (if use_mixed then SelectMixed.mixed else SelectPacket.packed)
    (context x) s u (view (lo_place lo (fn x)) st) roots args xs zs.
Proof.
  intros l next roots X Ready State AtCall Input Uses Keep. unfold l in State. unfold next in AtCall.
  set (rc := context x).
  assert (Packet : forall more, incl more args -> forallb (if use_mixed then mixed_argument x else argument_ok x) more = true ->
    exists xs zs, (if use_mixed then SelectMixed.mixed else SelectPacket.packed) rc s u (view (lo_place lo (fn x)) st) roots more xs zs).
  { induction more as [|[k src] tail IH]; intros Sub Check; [destruct use_mixed; do 2 eexists; constructor|].
    cbn [forallb] in Check. apply andb_true_iff in Check as [OkArg OkTail].
    destruct (IH ltac:(intros arg' InArg; apply Sub; now right) OkTail) as (ys & words & RestArgs).
    assert (Used : forall n, src = Tmp n -> In n (Validate.inst_uses call)).
    { intros n ->. apply Uses.
      apply in_flat_map. exists (Tmp n). split; [apply in_map_iff; exists (Arg k (Tmp n)); split; [reflexivity|apply Sub; now left]|now left]. }
    destruct (class_eqb k P) eqn:IsPtr.
    { apply Interval.class_eqb_true in IsPtr. subst k.
      assert (Ptr : pointer_source x src = true) by (destruct use_mixed; exact OkArg).
      destruct (pair_at x s st locals cs (b_label b) (call::rest) (b_jump b) m fuel u src X Ptr
        (here _ _ _ _ _ _ _ _ State) (Typed _ _ Ready AtCall) Used)
        as (addr & lw & cap & Pair & Value & Wide & Root).
      assert (Live : roots lw cap) by (intros K ro Active; apply Root; now apply Keep).
      destruct use_mixed; do 2 eexists; [eapply SelectMixed.pointer|eapply SelectPacket.pointer]; eassumption. }
    assert (Width : exists half, class_half k = Some half /\ integer_source x k src = true).
    { destruct use_mixed,k; try discriminate. all: eexists; split; [reflexivity|].
      all: try exact OkArg; apply orb_true_iff; now left. }
    destruct Width as (half & Width & Checked).
    assert (Read : exists z, input_word half rc s u (view (lo_place lo (fn x)) st) src z).
    { destruct (class_eqb k W) eqn:Short.
      - apply Interval.class_eqb_true in Short. subst k. injection Width as <-.
        exact (integer_at x s st locals cs (b_label b) (call::rest) (b_jump b) m fuel u true src X Checked
          (fun n k off InT Where => free_slot _ _ _ _ _ _ _ _ X State eq_refl InT (or_introl (eq_sym Where)))
          Used (here _ _ _ _ _ _ _ _ State) (Typed _ _ Ready AtCall)).
      - unfold integer_source in Checked. rewrite Short,andb_false_l,orb_false_r in Checked.
        exact (scalar_at x s st locals cs (b_label b) (call::rest) (b_jump b) m fuel u half k src Width X Checked
          (fun n off _ InT Where => free_slot _ _ _ _ _ _ _ _ X State eq_refl InT (or_introl (eq_sym Where)))
          Used (here _ _ _ _ _ _ _ _ State) (Typed _ _ Ready AtCall)). }
    destruct Read as [z Word].
    destruct use_mixed.
    - do 2 eexists. eapply SelectMixed.scalar; [exact Width|exact Word|exact RestArgs].
    - assert (Kind : k = if half then W else L) by (destruct k; try discriminate; injection Width as <-; reflexivity).
      rewrite Kind. do 2 eexists. eapply SelectPacket.integer; [exact Word|exact RestArgs]. }
  exact (Packet args (incl_refl _) Input).
Qed.

Lemma call_destination_spec x d : call_destination x d = true -> call_home (placement_of x) (context x) d.
Proof.
  intro Dest. unfold call_destination in Dest. apply orb_true_iff in Dest as [Dest|Dest].
  - left. exact (proj1 (destination_spec _ _ Dest)).
  - right. destruct d as [[n|]|n]; [|discriminate|].
    + apply andb_true_iff in Dest as [Spill Class]. unfold spilled in Spill.
      destruct (pm_home _ _) as [|e|] eqn:Home; try discriminate.
      destruct (spill_at _ _ _ Home) as [No At]. exists e. split; [exact No|]. split; [exact At|].
      split; [reflexivity|now apply SelectPhi.member_class].
    + destruct (pm_home _ _) as [|e|] eqn:Home; try discriminate.
      destruct (pm_lower _ _) as [|low|] eqn:Low; try discriminate.
      rewrite !andb_true_iff,!negb_true_iff,Z.eqb_neq in Dest. destruct Dest as [[Apart Wide] Class].
      destruct (spill_at _ _ _ Home) as [No At].
      destruct (lower_at x n ltac:(unfold root_slot; now rewrite Low)) as (o & Slot & Eq).
      rewrite Low in Eq. injection Eq as <-. exists e,low. repeat split; try assumption. now apply SelectPhi.member_class.
Qed.

Lemma import_destination_spec x d : import_destination x d = true -> home_of (placement_of x) (context x) d.
Proof.
  destruct d as [d|p n| ]; [apply call_destination_spec| |discriminate]. cbn [import_destination home_of].
  rewrite !andb_true_iff,negb_true_iff. intros [[Class Wide] Dest].
  split; [now apply SelectPhi.member_class|]. split; [exact Wide|].
  destruct (nm_find _ _); [now apply same_home_eq|]. unfold spilled in Dest.
  destruct (pm_home _ _) as [|e|] eqn:Home; try discriminate.
  exists e. split; [exact (proj2 (spill_at _ _ _ Home))|reflexivity].
Qed.

Lemma wide_destination_spec x n : wide_destination x n = true -> wide_home (placement_of x) (context x) n.
Proof.
  unfold wide_destination. rewrite andb_true_iff,negb_true_iff. intros [Wide Home].
  split; [exact Wide|now apply call_destination_spec].
Qed.

Lemma local_destination_spec x d : local_destination x d = true -> local_home (placement_of x) (context x) d.
Proof.
  destruct d as [n|p n|i j]; [apply (import_destination_spec x (General n))|apply (import_destination_spec x (Lane p n))|].
  cbn [local_destination local_home]. rewrite !andb_true_iff,negb_true_iff. intros [[A B] Apart].
  split; [now apply wide_destination_spec|]. split; [now apply wide_destination_spec|].
  intros Eq. rewrite Eq,SelectForwardTrace.same_home_refl in Apart. discriminate.
Qed.

Lemma fixed_paid g pl ctx : Abi.lower_function sy g = Some pl -> allocated_context sy g pl = Some ctx ->
  fixed_target g ctx = true -> forall p r, Abi.lower_function sy g = Some p -> allocated_context sy g p = Some r ->
  SelectRuntime.local_target g r = true.
Proof.
  intros Lower Alloc Check p r P R. rewrite Lower in P. injection P as <-. rewrite Alloc in R. injection R as <-.
  apply orb_true_iff in Check as [Empty|Both]; [|now apply andb_true_iff in Both as [Paid _]].
  unfold no_local_objects in Empty. unfold SelectRuntime.local_target. now destruct (local_objects g).
Qed.

Lemma push_balance c lf cs m child pd : balance w borrowed c lf cs m ->
  (borrowed = false -> local_objects (lf_fn lf) = [] /\ lf_locals lf = []) ->
  balance w borrowed c child ((lf,pd)::cs) m.
Proof.
  unfold balance. destruct borrowed.
  - intros Spare _. now apply SelectReserved.extend.
  - intros [Older Before] NoneHere. destruct (NoneHere eq_refl) as [Objects Empty].
    split; [constructor; [now split|exact Older]|]. rewrite Empty in Before.
    exact (SelectBank.resume w c m _ (SelectBank.refund w c [] m m Before eq_refl)).
Qed.

Section Calls.
Context (scope : func -> bool).
Hypothesis Checks : SelectScope.all_on family md scope = true.

(** The variadic route lets the caller record an argument copy.
    The other routes keep their original return contract. *)
Theorem thunk_to (mode : routing a) table extended builtin variadic answer after :
  SelectCall.local_exit answer ->
  (extended = true -> SelectLibrary.long_generic w) -> SelectRuntime.honest w rt -> forall x c l pc u,
  SelectNamedBody.records w (lc_mem l) c (rep os md (inv_by w md os a ge borrowed mode)) after ->
  (forall t j v, region_post (lc_mem l) (rep os md (inv_by w md os a ge borrowed mode)) c t j v -> after c t j v) ->
  scope (fn x) = true -> SelectScope.outgoing md scope (fn x) ->
  (variadic = false -> (exists schedule, mode = FileRun a schedule) /\ SelectLibrary.open_links_on scope extended OutsideStep w table rt _ a md ge c) ->
  (variadic = true -> forall ord eb off op idx d name sig args g,
    action x = Instruction ord eb off op -> decode_named (unmark op) = Some (idx,d,TEntry name (SigNumber sig),args) ->
    SelectImport.variadic_site md name g -> SelectImport.variadic_link w md a name g /\
    stays_on mode (SelectMixedCaller.invoke (context x) (Abi.fast_args args) (SelectOutsideForm.target name sig)) /\
    (forall v, stays mode (ins0 "call" [plt (getter_symbol (name_text name))]) v) /\
    (forall v dst, line_at a (SelectRuntime.word_at v (effective_address (mkAddress RSI 8) v)) = Some dst -> stays mode SelectAdapterCall.generic_line v) /\
    (forall v dst, line_at a (SelectRuntime.word_at v (get_reg S64 RSI v)) = Some dst -> stays mode SelectFastCall.indirect_line v)) ->
  (builtin = false -> variadic = false -> borrowed = true -> OutsideStep = Flavours.flagged /\ SelectLibrarySite.initial ge c /\ OpenLocated.open_reached OutsideStep md ge c l) ->
  thunk_with (if builtin then false else borrowed) (if builtin || variadic then false else extended) builtin variadic md x = true -> site os md x l pc -> cuts os md pc = true -> reaches mode c pc u ->
  inv_by w md os a ge borrowed mode c l pc u -> run_by mode FileCall.owned
    (if variadic then answer else SelectFileExit.file_result OutsideStep w ge) ge lo
    (cuts os md) (if variadic then after else rep os md (inv_by w md os a ge borrowed mode)) c false l pc u.
Proof.
  intros Exit Long Honest x c l pc u RecordAt Same InScope Calls OrdinaryLink NamedLink Borrow Ok (X & Fn & List & Match) Cut Machine Inv.
  unfold thunk_with in Ok. destruct (action x) as [| |ord eb off op| |] eqn:Act; try discriminate.
  destruct (decode_named (unmark op)) as [[[[idx d] [|name tag]] args]|] eqn:Dec; try discriminate.
  pose proof Dec as Decoded. apply named_spec in Dec. destruct (unmark_spec op (context x) (eb_label eb)) as [Lines Count].
  rewrite Dec in Lines,Count.
  destruct (nth_error _ _) as [b|] eqn:B; [|discriminate]. apply andb_true_iff in Ok as [PermitLocals Ok].
  rewrite !andb_true_iff,Z.eqb_eq in Ok. destruct Ok as [[[[[[[Kind Linked] Depth] Dest] Input] Source] Room] Check].
  set (rc := context x) in *. set (res := binding_of rc d) in *.
  set (target := SelectLibrarySpan.symbol_for name tag) in *.
  set (invoke := SelectCall.direct_lines rc false (Abi.fast_args args) target).
  assert (Code : emitted x = invoke ++ rfast_result rc Plan.Registers (channels_of d)).
  { unfold emitted. rewrite Act. unfold rc in Lines. rewrite Lines. unfold named_op.
    cbn [reinst_lines rpinst_lines flat_map raction_lines app]. now rewrite app_nil_r. }
  assert (Permission : local_objects (fn x) <> [] -> borrowed = true /\ builtin = false /\
      (SelectLocalPrefix.declarations (SelectDirect.call_suffix b eb off) <> [] -> variadic = false /\ SelectLibraryRoom.nesting md = true)).
  { intro Has. destruct (local_objects (fn x)); [contradiction|].
    rewrite !andb_true_iff,negb_true_iff in PermitLocals. destruct PermitLocals as [[A Builtin] Test]. subst builtin.
    split; [exact A|]. split; [reflexivity|]. intro Pending. unfold done_call in Test.
    destruct (SelectLocalPrefix.declarations _); [contradiction|]. cbn in Test. now rewrite andb_true_iff,negb_true_iff in Test. }
  unfold matches in Match. rewrite Act in Match.
  pose proof Inv as [Ready Outside Origin Path Replay Back Phase Roots Program LiveState Bank].
  destruct Phase as [inner fr st cs fuel pc u Fr _ _ _ _|l pc u Control [s State] Start|l pc u caller dest Resume [Frame (pop & Size & Window & Pending)] NotEnter|].
  4: { contradiction. }
  { unfold call_frame in Fr. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks (call_function inner)); [discriminate|].
    injection Fr as <-. cbn [lc_frame placed lf_at fr_at] in Match. now destruct (variadic_func _). }
  2: { destruct variadic.
       - eapply settle_by; [|exact (finish_pending_preserving w md os a ge borrowed mode c l pc u caller dest pop (SelectRuntime.linked_origins _ _ Honest) Inv Frame Size Window Pending)].
         intros t j v _ State. exists t. split; [apply rt_refl|now apply Same].
       - exact (finish_pending_by w md os a ge borrowed mode c l pc u caller dest pop (SelectRuntime.linked_origins _ _ Honest) Inv Frame Size Window Pending). }
  destruct l as [[f st locals doom pt] cs m fuel]. destruct Control as (Doom & Local & Neg & _).
  cbn [lc_frame lf_fn lf_locals lf_doomed lf_at] in Fn,Match,Doom,Local. subst f doom.
  destruct pt as [|label [pred|]|]; try contradiction. destruct Match as [[-> At]|[Bad _]]; [|now elim (scalar_start os md x pc invoke d Built X Start Code)].
  pose proof (instruction_position os _ _ _ _ _ _ Act At) as Pos.
  destruct At as (block & pre & group & post & Block & E & Align & Prefix & Pick & Point & _).
  rewrite B in Block. injection Block as <-.
  destruct (call_source _ _ _ _ _ _ _ _ Align Prefix Pick Count) as (lead & i & trail & Src & Skip & Trail & Tail).
  destruct (source_spec _ _ _ _ Source) as (rest & Orig & Head). rewrite Orig in Tail. injection Tail as Step Rest.
  pose proof Head as Real. rewrite Rest in Head. apply no_prefix in Head; [subst trail|exact Trail]. cbn [app] in Rest. subst i.
  rewrite Src,<- app_assoc in Point. cbn [app] in Point. rewrite <- Rest in Point. injection Point as -> -> ->.
  destruct Program as (_ & Plain & Reads & Env).
  destruct (item_facts _ _ X) as (Member & _ & Plan & Ctx & _). apply nth_error_In in Member.
  set (call := Call res (Global name) args) in *.
  pose proof (local_locations ge lo [] (fn x) st locals cs (b_label b) lead (call::rest) (b_jump b) m fuel Skip) as Loc.
  destruct (carry_path _ _ _ _ _ _ _ Valid Plain Reads Env Ready Path Loc) as [AtCall _].
  destruct (packet_at_call x c s st locals cs b lead call rest m fuel u args true X Ready State AtCall Input (incl_refl _)
    ltac:(intros K ro Active; exact (proj2 (proj2 (SelectPollPath.follow _ _ _ _ _ _ K m ro u Valid Plain Reads Env Ready Path Loc Active)))))
    as (xs & zs & Given).
  assert (InBlock : In b (fn_blocks (fn x))) by now apply nth_error_In in B.
  assert (SourceAt : b_insts b = (flat_map source pre ++ lead) ++ call::rest).
  { rewrite (proj1 (proj2 (proj2 Align))),flat_map_app. cbn [flat_map]. rewrite Src,<- !app_assoc. cbn [app]. now rewrite Rest. }
  assert (InCall : In call (b_insts b)) by (rewrite SourceAt; apply in_or_app; right; now left).
  unfold invoke in Code. clear invoke. rewrite SelectMixedCaller.invoke_lines,<- app_assoc in Code.
  set (invoke := SelectMixedCaller.invoke rc (Abi.fast_args args) target) in *.
  destruct (exit_link _ _ _ (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) Linked) as (_ & q & Slot & _).
  pose proof (position_lines _ _ _ _ _ List _ _ _ Pos) as Placed.
  rewrite Rest in Real.
  assert (Effects : variadic = false -> SelectLibraryLocals.library_step borrowed OutsideStep md ge
    (at_inst (fn x) st locals cs (b_label b) (call::rest) (b_jump b) m fuel)
    (ExternalMachine.mkCallSite (b_label b) res name args rest (b_jump b)) xs).
  { intro Fixed. split.
    { intros i0 SavedRow. destruct borrowed; [reflexivity|]. exact (False_rect _ (SelectProjection.no_saved _ (proj1 Bank) i0 SavedRow)). }
    split.
    { intro Has. destruct (Permission Has) as (Allow & Builtin & Test). rewrite Builtin in Kind. apply negb_true_iff in Kind.
      split; [exact Allow|]. split; [change (name <> free_name); intros ->; discriminate|]. rewrite Orig in Test. intro Pending. exact (proj2 (Test Pending)). }
    intros Allow External. assert (Ordinary : builtin = false).
    { destruct builtin; [|reflexivity].
      destruct d as [[[dst|]|dst]|p dst| ],args as [|[cls src] tail]; try discriminate.
      destruct cls,tail; try discriminate. apply andb_true_iff in Kind as [Name _].
      apply term_eqb_eq in Name. subst name. destruct External as (_ & _ & _ & _ & Free). discriminate. }
    destruct (Borrow Ordinary Fixed Allow) as (Effect & Init & Actual). split.
    - rewrite Effect in Actual. refine (SelectLibrarySite.call_sources w md ge c _ (ExternalMachine.mkCallSite (b_label b) res name args rest (b_jump b)) xs (conj Valid (conj Plain (conj Reads Env))) Ready Init
        (extend_run _ _ _ _ _ _ Actual (OpenLocated.lift_run _ _ _ _ _ (local_run _ _ _ _ _ Loc))) (or_introl External)
        (SelectMixed.mixed_values _ _ _ _ _ _ _ _ _ Given)).
    - rewrite Effect. intros o t Answer. exact (proj1 Answer). }
  assert (Older : SelectSuspended.call_suffix (mkLFrame (fn x) st locals None (Exec (b_label b) rest (b_jump b)))).
  { exists b,(flat_map source pre ++ lead),call,rest. split; [exact InBlock|]. split; [exact SourceAt|now split]. }
  assert (Pm : lo_place lo (fn x) = placement_of x).
  { change (function_placement sy (fn x) = placement_of x). unfold function_placement,sy. now rewrite Plan,Ctx. }
  pose proof (import_destination_spec _ _ Dest) as Home. rewrite <- Pm in Home.
  match goal with |- ?Goal => assert (Library : variadic = false -> forall entry binding,
    label_pc (output_lines os) target = Some entry ->
    (entry_at os md entry || variadic_thunk md (ins0 "call" [sym target])) = false ->
    label_pc (output_lines os) (getter_symbol (name_text name)) = None ->
    SelectRuntime.outside_name md name -> SelectRuntime.fast_object w name = None ->
    SelectLibrarySpan.check_for os md name tag args rc d = true -> SelectLibrarySpan.capable tag res args = true ->
    table name = Some binding -> fn_ret (SelectImport.callee binding) = Abi.result_ret res ->
    Abi.call_symbol_signature res args = Some tag -> Goal) end.
  { intros -> entry binding Target NoEntry NoGetter External Object Span Eligible Row Ret Symbol.
    destruct (OrdinaryLink eq_refl) as [[schedule ->] Link].
    destruct (scalar_resume os md x rc false target _ d q (Abi.fast_args args) _ (mixed_free rc (Abi.fast_args args) _) Slot Target Code) as [Len Returns].
    rewrite NoEntry in Returns. fold (SelectMixedCaller.invoke rc (Abi.fast_args args) target) invoke in Len.
    rewrite Code in Placed. destruct (SelectRoutes.placed_split _ _ _ _ Placed) as [Here Moves].
    pose proof (straight _ _ X Code Returns) as Quiet. rewrite length_app in Quiet.
    destruct (call_successor os md x ord eb b pre group post off op X List Act B E Align Prefix Pick Real) as [Done Next].
    rewrite <- Rest in Next. unfold finish in Done,Next. rewrite Code,length_app,Nat.add_assoc in Done,Next.
    destruct (proj1 (proj1 Link) name binding Row) as (_ & Find & Global & _ & Free & _ & _ & _ & Header).
    rewrite Object in Header. destruct Header as (obj & addr & Pin & Words & Entry).
    refine (SelectLibraryRun.library_segment w md os a ge schedule table c (SelectFileExit.local_result OutsideStep w ge)
      s u (start os x) (fn x) st locals (b_label b) lead rest (b_jump b) cs m fuel (lowered x) rc d name tag args xs zs
      binding obj addr Honest (proj2 (proj1 (proj2 Link))) Unique Machine Inv State Neg Skip Member Older Plan Ctx
      Linked Depth Local (Effects eq_refl) Home Given (ex_intro _ b (conj InBlock InCall)) Row External Find Global Free Ret Symbol Object
      Pin Words Entry NoGetter Eligible Span Len Here _ _ _ _).
    - intros; apply Quiet; lia.
    - rewrite Len. split; [exact Moves|]. intros j J. apply Quiet. unfold SelectImportPacket.import_pop in J.
      unfold SelectCall.continuation in Len. lia.
    - now rewrite Len.
    - rewrite Len. intros; apply Next; reflexivity. }
  destruct tag as [sig|r k].
  2: { destruct variadic; [destruct extended,builtin; discriminate|]. destruct (OrdinaryLink eq_refl) as [_ Link]. destruct extended,builtin; try discriminate. rewrite Built in Check.
       destruct (SelectLibrarySpan.long_spec _ _ _ _ _ _ _ _ Check) as (Symbol & Sig & Eligible & Span & Getter & entry & Target & NoEntry).
       destruct (SelectStubGetter.external_spec _ _ _ _ Getter) as (_ & NoGetter & Direct & Alias & Get & Data).
       apply negb_true_iff in Kind. assert (External : SelectRuntime.outside_name md name).
       { split; [exists (fn x),b,res,args; auto|]. auto 6. }
       destruct (proj2 (proj1 Link) name _ _ res args External Member InBlock InCall) as (binding & actual & Row & Signature & Ret & Route).
       fold res in Sig. rewrite Sig in Signature. injection Signature as <-.
       destruct (SelectRuntime.fast_object w name) as [[sg addr]|] eqn:Object.
       - exact (False_rect _ (Long eq_refl name sg addr Object (eq_sym (proj1 Route)))).
       - exact (Library eq_refl entry binding Target NoEntry NoGetter External eq_refl Span Eligible Row Ret Symbol). }
  change target with (SelectOutsideForm.target name sig) in *. clear target.
  set (target := SelectOutsideForm.target name sig) in *.
  destruct variadic.
  { set (saved := mkLFrame (fn x) st locals None (Exec (b_label b) rest (b_jump b))).
    assert (SavedLocal : saved_locals md c saved cs).
    { split.
      - apply SelectRest.complete. destruct (local_objects (fn x)) eqn:Decl.
        + exact (SelectCallRoots.empty_done saved Decl (Local eq_refl) Older).
        + split; [change (local_objects (fn x) = [] -> locals = []); now rewrite Decl|]. change (SelectLocalPrefix.declarations rest = []).
          destruct (Permission ltac:(discriminate)) as (_ & _ & Test). rewrite Orig in Test.
          change (SelectLocalPrefix.declarations rest <> [] -> true = false /\ SelectLibraryRoom.nesting md = true) in Test.
          destruct (SelectLocalPrefix.declarations rest); [reflexivity|]. discriminate (proj1 (Test ltac:(discriminate))).
      - intro Has. destruct (LiveState Has) as (Kind0 & Outer & _). now split. }
    assert (Objects : borrowed = false -> local_objects (fn x) = []).
    { intro No. destruct (local_objects (fn x)); [reflexivity|]. pose proof (proj1 (Permission ltac:(discriminate))). congruence. }
    destruct d as [d|p dst| ]; [|discriminate|discriminate].
    destruct (SelectNamedTarget.accepted _ _ _ _ _ _ _ Built Check) as
      (g & pl & ctx & need & ws & out & Find & Var & Fixed & Limit & Width & Sig & Get & Sep & Classes & Params & Ret & Result & Lower & Alloc & KindOf & Obj & Enough & Budget & Thunk & Spans).
    destruct (SelectNamedSpan.spans_spec os md a name sig args rc d g need ws out Obj Result Spans) as (entry & send & Target & _).
    destruct (scalar_resume os md x rc false target _ (General d) q (Abi.fast_args args) _ (mixed_free rc (Abi.fast_args args) _) Slot Target Code) as [Len Returns].
    fold target in Thunk. rewrite Thunk,orb_true_r in Returns.
    fold (SelectMixedCaller.invoke rc (Abi.fast_args args) target) invoke in Len. rewrite Len in Returns.
    destruct (call_window os md x ord eb b pre group post off op (General d) invoke [] st locals cs (reservation (Abi.fast_args args))
      Built X List Act B E Align Prefix Pick Real ltac:(now rewrite app_nil_r) (or_introl eq_refl)
      ltac:(rewrite Returns; now left) ltac:(rewrite Returns; intros j' [<-|[]]; now left) Placed)
      as (Here & Inside & Suffix & Window & Site).
    rewrite <- Rest in Window,Site. rewrite <- Len in Inside,Suffix,Window,Site.
    assert (Direct : SelectImport.variadic_site md name g).
    { split; [exact Find|]. split; [exact Var|]. exists (fn x),b,res,args. auto. }
    destruct (NamedLink eq_refl ord eb off op idx (General d) name sig args g eq_refl Decoded Direct) as (Links & Invoke & Getter & Generic & Private).
    pose proof Links as (addr & word & adapter & _ & _ & _ & Cell & Contents).
    destruct (SelectNamedTarget.target os md a w name g pl ctx need ws out Built Unique Find Get
      (ex_intro _ word (conj Cell Contents)) Lower Alloc KindOf)
      as (i & body & Y & Listed & Body & Permit & Read & InCode).
    pose proof (SelectScope.direct _ _ _ _ _ _ _ _ Calls InBlock InCall Find) as Chosen.
    destruct (entry_forms i g pl ctx Entry (SelectScope.checked_on _ _ _ _ Checks Y Chosen) (or_introl eq_refl)) as [Ordinary|CheckBody].
    { destruct (entry_spec _ _ _ Ordinary) as (_ & _ & _ & _ & _ & _ & _ & _ & NonVar & _). congruence. }
    destruct (SelectBodyEntry.body_spec _ _ _ CheckBody) as
      (first & bs & im & rs & Blocks & _ & [_ Paid] & _ & Image & _ & _ & _ & _ & _ & _ & _ & _ & _ & Installed & _).
    assert (Nested : local_objects g <> [] -> SelectRuntime.nested md).
    { intro Has. exists (fn x),b,g,res,args. split; [exact Member|]. split; [exact InBlock|].
      split; [exact (nth_error_In _ _ (proj1 (item_facts _ _ Y)))|]. split; [exact Has|]. left. now exists name. }
    destruct (SelectNamedTarget.separate_spec _ Sep) as [Fresh Distinct].
    assert (Found : find_fn ge name = Some (Semantics.Defined g)) by (unfold find_fn; now rewrite (proj1 Env),Find).
    exact (SelectNamedRun.named_to w md os a mode ge c (start os x) u (fn x) st locals (b_label b) lead rest (b_jump b) cs m fuel d name sig args (SelectLibrary.buffer_args args) g xs first bs
      rc s zs (lowered x) im need ws out body (Item i g pl ctx Entry) after RecordAt Exit Honest
      (ex_intro _ os (conj Built (conj eq_refl Unique))) Built Unique Links Direct Get Machine Inv State Neg Skip Member Older Plan Ctx Linked Depth
      SavedLocal Objects Home Given (SelectLibraryRun.buffered _ _ _ _ _ _ _ _ Classes Given) (SelectLibraryRun.same_lines args)
      Limit Sig Enough Budget Spans Len Here Inside Suffix Window (fun m fuel => ex_intro _ x (Site m fuel))
      Found Params Fixed Width Blocks Nested Paid Ret (Fresh _) Distinct Y eq_refl eq_refl Listed Image Lower Alloc Installed Obj Result Body Permit Read InCode Invoke Getter Generic (fun v => Private v _)). }
  destruct (OrdinaryLink eq_refl) as [[schedule ->] Link].
  destruct (Abi.call_signature _ _) as [actual|] eqn:Sig; [|discriminate]. rewrite Built,!andb_true_iff,Z.eqb_eq in Check.
  destruct Check as [[[Safe Eq] Thunk] Generic]. subst actual.
  destruct (SelectOutsideForm.thunk_spec _ _ _ _ _ Thunk) as (Getter & entry & exit & Target & NoEntry & Out & Setup & Fast & End).
  destruct (SelectStubGetter.external_spec _ _ _ _ Getter) as (_ & NoGetter & Direct & Alias & Get & Data).
  assert (Route : (SelectImportRun.dispatch md table name args d res /\ exists addr, SelectRuntime.fast_object w name = Some (sig,addr)) \/
    (SelectRuntime.outside_name md name /\ SelectRuntime.fast_object w name = None /\
     SelectLibrarySpan.check os md name sig args rc d = true /\ SelectLibrary.generic_capable res args = true /\
     exists binding, table name = Some binding /\ fn_ret (SelectImport.callee binding) = Abi.result_ret res)).
  { destruct builtin.
    - left. destruct d as [[[dst|]|dst]|p dst| ],args as [|[cls src] tail]; try discriminate.
      destruct cls,tail; try discriminate. apply andb_true_iff in Kind as [Name Arg]. apply term_eqb_eq in Name. subst name.
      assert (Required : SelectFree.required md).
      { split; [exact Direct|]. split; [exact Alias|]. split; [exact Get|]. split; [exact Data|].
        exists (fn x),b,src. auto. }
      split; [right; split; [reflexivity|]; split; [reflexivity|]; split; [now exists src|exact Required]|].
      destruct (proj1 (proj2 (proj2 (proj2 Link))) Required) as (_ & _ & _ & _ & _ & (addr & Object & _) & _).
      change (Some 1065 = Some sig) in Sig. injection Sig as <-. now exists addr.
    - apply negb_true_iff in Kind. assert (External : SelectRuntime.outside_name md name).
      { split; [exists (fn x),b,res,args; auto|]. auto 6. }
      destruct (proj2 (proj1 Link) name _ _ res args External Member InBlock InCall) as (binding & actual & Row & Signature & Ret & Route).
      rewrite Sig in Signature. injection Signature as <-.
      destruct (SelectRuntime.fast_object w name) as [[tag addr]|] eqn:Object.
      + destruct Route as (<- & Params & _). left. split; [left; now exists binding|now exists addr].
      + right. split; [exact External|]. split; [reflexivity|]. split; [exact Generic|]. split; [|now exists binding].
        rewrite InScope in Route. destruct extended; [|exact (proj2 Route)]. destruct (proj2 Route) as [Ok|Bad]; [exact Ok|].
        unfold SelectLibrary.long_capable,Abi.call_symbol_signature in Bad. rewrite Sig in Bad.
        cbn in Safe. apply negb_true_iff in Safe. cbn iota in Bad. now rewrite Safe in Bad. }
  destruct (scalar_resume os md x rc false target _ d q (Abi.fast_args args) _ (mixed_free rc (Abi.fast_args args) _) Slot Target Code) as [Len Returns].
  fold target in NoEntry. rewrite NoEntry in Returns. fold (SelectMixedCaller.invoke rc (Abi.fast_args args) target) invoke in Len.
  rewrite Code in Placed. destruct (SelectRoutes.placed_split _ _ _ _ Placed) as [Here Moves].
  pose proof (straight _ _ X Code Returns) as Quiet. rewrite length_app in Quiet.
  destruct (call_successor os md x ord eb b pre group post off op X List Act B E Align Prefix Pick Real) as [Done Next].
  rewrite <- Rest in Next. unfold finish in Done,Next. rewrite Code,length_app,Nat.add_assoc in Done,Next.
  destruct Route as [[Route [addr Object]]|(External & Object & Span & Eligible & binding & Row & Ret)].
  2: { refine (Library eq_refl entry binding Target NoEntry NoGetter External Object Span Eligible Row Ret _).
       unfold SelectLibrary.generic_capable in Eligible. unfold Abi.call_symbol_signature in Eligible |- *.
       rewrite Sig in Eligible |- *. cbn iota in Eligible |- *. destruct (sig =? Abi.never_signature); [|reflexivity].
       destruct (Abi.word_codes _ _); discriminate. }
  refine (SelectImportRun.import_segment w md os a ge schedule table c (SelectFileExit.local_result OutsideStep w ge) s u (start os x) (fn x) st locals (b_label b) lead rest (b_jump b) cs m fuel
    (lowered x) rc d name sig args xs zs addr entry exit Honest Link Machine Inv State Neg Skip Member Older Plan Ctx Linked Depth Local (Effects eq_refl) Home Room Given
    Route Sig Object NoGetter Target Setup Fast Out End Len Here _ _ _ _).
  - intros; apply Quiet; lia.
  - rewrite Len. split; [exact Moves|]. intros j J. apply Quiet. unfold SelectImportPacket.import_pop in J.
    unfold SelectCall.continuation in Len. lia.
  - now rewrite Len.
  - rewrite Len. intros; apply Next; reflexivity.
Qed.

Theorem thunk_run_by (mode : routing a) table extended builtin variadic : (extended = true -> SelectLibrary.long_generic w) -> SelectRuntime.honest w rt -> forall x c l pc u,
  scope (fn x) = true -> SelectScope.outgoing md scope (fn x) ->
  (variadic = false -> (exists schedule, mode = FileRun a schedule) /\ SelectLibrary.open_links_on scope extended OutsideStep w table rt _ a md ge c) ->
  (variadic = true -> forall ord eb off op idx d name sig args g,
    action x = Instruction ord eb off op -> decode_named (unmark op) = Some (idx,d,TEntry name (SigNumber sig),args) ->
    SelectImport.variadic_site md name g -> SelectImport.variadic_link w md a name g /\
    stays_on mode (SelectMixedCaller.invoke (context x) (Abi.fast_args args) (SelectOutsideForm.target name sig)) /\
    (forall v, stays mode (ins0 "call" [plt (getter_symbol (name_text name))]) v) /\
    (forall v dst, line_at a (SelectRuntime.word_at v (effective_address (mkAddress RSI 8) v)) = Some dst -> stays mode SelectAdapterCall.generic_line v) /\
    (forall v dst, line_at a (SelectRuntime.word_at v (get_reg S64 RSI v)) = Some dst -> stays mode SelectFastCall.indirect_line v)) ->
  (builtin = false -> variadic = false -> borrowed = true -> OutsideStep = Flavours.flagged /\ SelectLibrarySite.initial ge c /\ OpenLocated.open_reached OutsideStep md ge c l) ->
  thunk_with (if builtin then false else borrowed) (if builtin || variadic then false else extended) builtin variadic md x = true -> site os md x l pc -> cuts os md pc = true -> reaches mode c pc u ->
  inv_by w md os a ge borrowed mode c l pc u -> run_by mode FileCall.owned (SelectFileExit.file_result OutsideStep w ge) ge lo
    (cuts os md) (rep os md (inv_by w md os a ge borrowed mode)) c false l pc u.
Proof.
  intros Long Honest x c l pc u. destruct variadic;
    exact (thunk_to mode table extended builtin _ (SelectFileExit.file_result OutsideStep w ge)
      (rep os md (inv_by w md os a ge borrowed mode)) (SelectFileExit.local_result OutsideStep w ge)
      Long Honest x c l pc u (fun _ _ _ _ _ _ _ _ State => State) (fun _ _ _ H => proj2 H)).
Qed.

Theorem thunk_run table extended builtin variadic : (extended = true -> SelectLibrary.long_generic w) -> SelectRuntime.honest w rt -> forall x c l pc u,
  scope (fn x) = true -> SelectScope.outgoing md scope (fn x) ->
  SelectLibrary.open_links_on scope extended OutsideStep w table rt _ a md ge c ->
  (builtin = false -> variadic = false -> borrowed = true -> OutsideStep = Flavours.flagged /\ SelectLibrarySite.initial ge c /\ OpenLocated.open_reached OutsideStep md ge c l) ->
  thunk_with (if builtin then false else borrowed) (if builtin || variadic then false else extended) builtin variadic md x = true -> site os md x l pc -> cuts os md pc = true -> amd64_reaches a c pc u ->
  inv w md os a ge borrowed c l pc u -> segment FileCall.owned (SelectFileExit.file_result OutsideStep w ge) a hs ge lo
    (cuts os md) (rep os md (inv w md os a ge borrowed)) c false l pc u.
Proof.
  intros Long Honest x c l pc u Active Calls Link.
  refine (thunk_run_by (FileRun a hs) table extended builtin variadic Long Honest x c l pc u Active Calls
    (fun _ => conj (ex_intro _ hs eq_refl) Link) _).
  intros _ ord eb off op idx d name sig args g _ _ Site. split.
  - exact (proj1 (proj2 (proj2 (proj2 (proj2 Link)))) name g Site).
  - split; [apply file_stays|]. repeat split; intros; reflexivity.
Qed.


(** The scalar decoder names only results that fit in registers.
    This also holds for a pointer and for a pair of long integers. *)
Lemma scalar_protocol rc d : Abi.return_protocol (type_of rc d) = Some Plan.Registers.
Proof.
  destruct d as [[[n|]|p]|[] n|x y]; try reflexivity.
  cbn [type_of SelectResult.result_type SelectCall.destination_type]. destruct (temp_is_w rc n); reflexivity.
Qed.

(** A local call pushes a frame without allocating any objects. The
    callee starts with the caller's regions and the same exit contract. *)
Theorem call_preserving_at {result : FileCall.exit_contract} (LocalExit : SelectCall.local_exit result)
    (route : routing a) : SelectRuntime.honest w rt -> forall x c l pc u,
  SelectScope.outgoing md scope (fn x) ->
  (forall y, In y (items md) -> scope (fn y) = true ->
    (action y = Entry \/ action y = PrivateEntry) -> pl_return (lowered y) = Plan.Registers -> family md y = true) ->
  fam_call_for borrowed md x = true -> site os md x l pc ->
  cuts os md pc = true -> reaches route c pc u -> inv_by w md os a ge borrowed route c l pc u ->
  stays_on route (emitted x) ->
  run_by route (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts os md)
    (region_post (lc_mem l) (rep os md (inv_by w md os a ge borrowed route))) c false l pc u.
Proof.
  intros Honest x c l pc u Calls Entries Ok (X & Fn & List & Match) Cut Machine Inv Stay.
  unfold fam_call_for in Ok. destruct (action x) as [| |ord eb off op| |] eqn:Act; try discriminate.
  destruct (decode_scalar op) as [[[[[idx d] name] sig] args]|] eqn:Dec; [|discriminate].
  apply decode_spec in Dec. subst op. set (op := scalar_op idx d name sig args) in *.
  destruct (nth_error _ _) as [b|] eqn:B; [|discriminate].
  rewrite !andb_true_iff,Z.eqb_eq in Ok. destruct Ok as [[[[[[[Eligible Linked] Depth] Dest] Input] Support] Source] Callee].
  apply SelectDirectPacket.supports_ok in Support.
  pose proof (local_destination_spec _ _ Dest) as Home.
  set (rc := context x) in *.
  set (private := private_callee rc name) in *.
  set (target := if private then private_label (name_text name) else impl_symbol sig (name_text name)) in *.
  set (invoke := SelectCall.direct_lines rc private (Abi.fast_args args) target).
  assert (Code : emitted x = invoke ++ rfast_result rc Plan.Registers (channels_of d)).
  { unfold emitted. rewrite Act. unfold invoke,target,private,SelectCall.direct_lines,op,scalar_op,named_op.
    cbn [reinst_lines rpinst_lines flat_map raction_lines app]. fold rc. destruct (private_callee rc name); now rewrite ?app_nil_r. }
  unfold matches in Match. rewrite Act in Match.
  pose proof Inv as [Ready Outside Origin Path Replay Back Phase Roots Program LiveState ReserveSpace].
  destruct Phase as [inner fr st cs fuel pc u Fr _ _ _ _|l pc u Control [s State] Start|l pc u caller dest Resume [Frame (pop & Room & Window & Pending)] _|].
  4: { contradiction. }
  { unfold call_frame in Fr. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks (call_function inner)); [discriminate|].
    injection Fr as <-. cbn [lc_frame placed lf_at fr_at] in Match. now destruct (variadic_func _). }
  2: { exact (finish_pending_preserving w md os a ge borrowed route c l pc u caller dest pop (SelectRuntime.linked_origins _ _ Honest) Inv Frame Room Window Pending). }
  destruct l as [[f st locals doom pt] cs m fuel]. destruct Control as (Doom & Local & Neg & _).
  cbn [lc_frame lf_fn lf_locals lf_doomed lf_at] in Fn,Match,Doom,Local. subst f doom.
  destruct pt as [|label [pred|]|]; try contradiction. destruct Match as [[-> At]|[Bad _]]; [|now elim (scalar_start os md x pc invoke d Built X Start Code)].
  pose proof (instruction_position os _ _ _ _ _ _ Act At) as Pos.
  destruct At as (block & pre & group & post & Block & E & Align & Prefix & Pick & Point & _).
  rewrite B in Block. injection Block as <-.
  destruct (call_source _ _ _ _ _ _ _ _ Align Prefix Pick eq_refl) as (lead & i & trail & Src & Skip & Trail & Tail).
  destruct (ScalarSaved.direct_source_spec _ _ _ _ _ Source) as (rest & Orig & Head).
  rewrite Orig in Tail. injection Tail as Step Rest. subst i.
  rewrite Src,<- app_assoc in Point. cbn [app] in Point. rewrite <- Rest in Point. injection Point as -> -> ->.
  destruct Program as (_ & Plain & Reads & Env).
  destruct (item_facts _ _ X) as (Member & _ & Plan & Ctx & _). apply nth_error_In in Member.
  set (call := Call (binding_of rc d) (Global name) args) in *.
  pose proof (local_locations ge lo [] (fn x) st locals cs (b_label b) lead (call::rest) (b_jump b) m fuel Skip) as Loc.
  destruct (carry_path _ _ _ _ _ _ _ Valid Plain Reads Env Ready Path Loc) as [AtCall _].
  destruct (packet_at_call x c s st locals cs b lead call rest m fuel u args true X Ready State AtCall Input (incl_refl _)
    ltac:(intros K ro Active; exact (proj2 (proj2 (SelectPollPath.follow _ _ _ _ _ _ K m ro u Valid Plain Reads Env Ready Path Loc Active)))))
    as (xs & zs & Given).
  destruct (SelectMixed.mixed_size _ _ _ _ _ _ _ _ Given) as [Count Length].
  unfold invoke in Code. clear invoke. rewrite SelectDirectSend.send_lines,<- app_assoc in Code by exact Support.
  set (invoke := SelectDirectSend.direct_send rc private (Abi.fast_args args) target) in *.
  set (pop := reservation (Abi.fast_args args)) in *.
  destruct (target_spec _ _ _ _ _ _ Callee) as (g & pl & ctx & Find & Simple & NonVar & Empty & Lower & Alloc & Params & Ret & Label & PacketTest).
  destruct (body_target os md ge _ _ _ _ (proj1 Env) Built Unique Find Simple Lower Alloc)
    as (Found & j & Y & Listed & Target & EntryAt & Boundary).
  set (body := Item j g pl ctx (if has_private_entry (entry_plan g pl) then PrivateEntry else SelectDriver.Entry)) in *.
  rewrite Label in Target.
  destruct (exit_link _ _ _ (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) Linked) as (_ & q & Slot & _).
  destruct (scalar_resume os md x rc private target _ d q (Abi.fast_args args) (SelectDirectSend.direct_setup rc private (Abi.fast_args args))
    (ltac:(unfold SelectDirectSend.direct_setup; destruct (SelectDirectPacket.extra_moves private (Abi.fast_args args)); [apply setup_free|apply mixed_free])) Slot Target Code) as [Len Returns].
  fold (SelectDirectSend.direct_send rc private (Abi.fast_args args) target) invoke in Len.
  rewrite EntryAt in Returns.
  rewrite Len in Returns. pose proof (position_lines _ _ _ _ _ List _ _ _ Pos) as Placed.
  destruct (ScalarSaved.direct_call md os x ord eb b pre group post off op d invoke st locals cs pop call rest trail
    Built X List Act B E Align Prefix Pick eq_refl Orig Head Rest Trail Code Returns Placed)
    as (Here & Inside & Suffix & Window & Site).
  fold invoke in Len. rewrite <- Len in Inside,Suffix,Window,Site.
  assert (Older : SelectSuspended.call_suffix (mkLFrame (fn x) st locals None (Exec (b_label b) rest (b_jump b)))).
  { exists b,(flat_map source pre ++ lead),call,rest. split; [now apply nth_error_In in B|]. split; [|now split].
    rewrite (proj1 (proj2 (proj2 Align))),flat_map_app. cbn [flat_map]. rewrite Src,<- !app_assoc. cbn [app]. now rewrite Rest. }
  assert (Pm : lo_place lo (fn x) = placement_of x).
  { change (function_placement sy (fn x) = placement_of x). unfold function_placement,sy. now rewrite Plan,Ctx. }
  rewrite <- Pm in Home.
  assert (InCall : In call (b_insts b)).
  { rewrite (proj1 (proj2 (proj2 Align))),flat_map_app. cbn [flat_map]. rewrite Src,<- !app_assoc.
    cbn [app]. apply in_or_app. right. apply in_or_app. right. now left. }
  pose proof (SelectScope.direct _ _ _ _ _ _ _ _ Calls (nth_error_In _ _ B) InCall Find) as Chosen.
  destruct (Amd64EmitAllocation.lowered_blocks _ _ _ Lower) as (_ & _ & Return & _).
  rewrite Ret,scalar_protocol in Return. injection Return as Return.
  assert (EntryKind : action body = Entry \/ action body = PrivateEntry).
  { unfold body. cbn [action]. destruct (has_private_entry _); auto. }
  pose proof (checked_entry _ _ _ _ _ (Entries body Y Chosen EntryKind (eq_sym Return)) EntryKind NonVar) as Ok.
  destruct (entry_spec _ _ _ Ok) as (first & bs & im & Blocks & _ & _ & Protocol & _ & Fixed & _ & _ & _ & _ & Image & Saves & TargetOrigin & TargetSlots & Inputs).
  assert (Floor : limit (call_machine c) <= stack u).
  { rewrite <- (proj2 (bounds_at _ _ _ _ _ _ _ _ State)).
    destruct (here _ _ _ _ _ _ _ _ State) as (p & r & P & R & StateBody).
    pose proof (area _ _ _ _ _ _ _ _ State _ _ P R) as Area.
    rewrite (proj1 (proj2 (body_frame _ _ _ _ _ StateBody))). exact (exit_limit _ _ _ Area). }
  destruct (SelectMixedWire.wire_layout (Abi.fast_args args)) as (_ & _ & _ & Nonneg & Slots). fold pop in Nonneg,Slots.
  assert (TargetFacts : ((List.length zs <= 4)%nat \/ private = direct_mode md g) /\
    0 <= pop <= stack_slack - 16 /\ depth ctx + 8 <= stack u - pop - 8 /\
    exists image, direct_image g pl ctx = Some image /\ direct_check md g pl ctx image = true).
  { destruct (packet_target_spec _ _ _ _ _ _ PacketTest) as [[Short Shim]|(Mode & Bound & Direct)].
    - assert (Zero : pop = 0) by now apply SelectDirectPacket.short_packet.
      split; [left; lia|]. split; [unfold stack_slack; lia|]. split.
      + pose proof (proj2 (proj2 (SelectRuntime.ready_at _ _ _ Ready)) g (from_plan pl (rc_cx ctx))
          (Steps.find_direct_in _ _ _ Find) ltac:(unfold function_interface,selected_emitter; now rewrite Lower,Protocol,Alloc)) as Space.
        change (depth ctx + 8 + 16 <= limit (call_machine c)) in Space. lia.
      + assert (NoStack : forall i, ~ In (LocStack i) (inputs g)).
        { unfold inputs,typed_locations. rewrite (SelectMixed.mixed_classes _ _ _ _ _ _ _ _ _ Given Params).
          intros i Bad. specialize (Slots i Bad). lia. }
        destruct (register_direct rt md (mkFunctionCall target g xs m u) (bindings g xs) pl ctx im Fixed NoStack Lower Alloc Shim Image Saves TargetOrigin TargetSlots Inputs)
          as (p & r & image & P & R & I & Check & _). cbn [call_function] in P,R,I,Check.
        rewrite Lower in P. injection P as <-. rewrite Alloc in R. injection R as <-. now exists image.
    - fold pop in Bound. split; [right; unfold direct_mode; now rewrite Lower|]. split; [lia|].
      split; [exact (packet_room _ _ _ _ _ (SelectRuntime.ready_file _ _ _ Ready) Floor Bound)|exact Direct]. }
  destruct TargetFacts as (Mode & Room & Space & image & Direct & Check).
  assert (Reserve : forall p r, Abi.lower_function sy g = Some p -> allocated_context sy g p = Some r ->
    depth r + 8 <= stack u - pop - 8).
  { intros p r L A. unfold sy in L,A. rewrite Lower in L. injection L as <-. rewrite Alloc in A. now injection A as <-. }
  assert (Size : List.length xs = List.length (fn_params g)).
  { apply (f_equal (@List.length class)) in Params. rewrite !length_map in Params. lia. }
  set (inner := fun v => mkFunctionCall target g xs m v).
  set (init := fun v => seed rt (inner v) image (allocated_placement g pl ctx) (direct_args md g) (bindings g xs)).
  assert (Load : forall v, SelectCall.packet_at g xs (direct_args md g) v ->
    loaded (lo_place lo g) (bindings g xs) (init v)).
  { intros v Args. set (env := World v m (fun _ => false) (fun _ => CNone)).
    pose proof (Args env eq_refl) as Pair.
    change (loaded (function_placement sy g) (bindings g xs) (init v)).
    unfold function_placement,sy. rewrite Lower,Alloc. unfold direct_check in Check. rewrite !andb_true_iff in Check.
    exact (seed_loaded rt (inner v) image _ _ _ env (CallBounds (depth ctx + 24) (RSI :: RAX :: incoming_registers pl))
      eq_refl _ Pair (proj2 (proj2 (proj2 Check)))). }
  set (saved := mkLFrame (fn x) st locals None (Exec (b_label b) rest (b_jump b))).
  assert (Finished : SelectLocalState.done_at saved).
  { apply orb_true_iff in Eligible as [NoneHere|Done].
    - unfold no_local_objects in NoneHere. destruct (local_objects (fn x)) eqn:No; [|discriminate].
      exact (SelectCallRoots.empty_done saved No (Local eq_refl) Older).
    - apply andb_true_iff in Done as [_ Done]. split; [exact Local|].
      unfold done_call in Done. rewrite Orig in Done.
      change (match SelectLocalPrefix.declarations rest with [] => true | _ => false end = true) in Done.
      change (SelectLocalPrefix.declarations rest = []). now destruct (SelectLocalPrefix.declarations rest). }
  assert (SavedLocal : saved_locals md c saved cs).
  { split; [now apply SelectRest.complete|].
    intro Has. destruct (LiveState Has) as (Kind & Outer & _). now split. }
  assert (Alive : local_objects (fn x) <> [] ->
    SelectLocalState.live w md c (at_inst (fn x) st locals cs (b_label b) (lead ++ call::rest) (b_jump b) m fuel) u /\
    SelectLocalState.done_at (mkLFrame (fn x) st locals None (Exec (b_label b) (lead ++ call::rest) (b_jump b)))).
  { intro Has. split; [exact LiveState|]. split; [exact Local|].
    change (SelectLocalPrefix.declarations (lead ++ call::rest) = []). rewrite (skip_declarations _ _ Skip).
    exact (proj2 Finished). }
  refine (invoke_segment w md os a ge Valid Honest Plain Reads Env LocalExit route c s u (start os x) (fn x) st locals (b_label b) lead rest
    (b_jump b) cs m fuel (lowered x) rc d name sig args xs zs g first bs init (start os body) (region_post m (rep os md (inv_by w md os a ge borrowed route)))
    _ Ready Path Back Roots State Neg Skip Member Older Plan Ctx Linked Depth SavedLocal Alive Home Given Support Mode Room Found Ret Params Blocks Fixed
    (fixed_paid g pl ctx Lower Alloc Empty) Reserve Load Target Boundary Suffix Window (fun mem t => ex_intro _ x (Site mem t)) Len Here Inside _).
  - intros line InLine. apply Stay. rewrite Code. apply in_or_app. now left.
  - intros v next Reach Back' Roots' Incoming Args. split; [reflexivity|]. split.
    + exists body. split; [exact Y|]. split; [reflexivity|]. split; [exact Listed|].
      unfold matches,body. destruct (has_private_entry _); split; [reflexivity|now exists first,bs|reflexivity|now exists first,bs].
    + constructor; try assumption.
      * destruct Path as (ticks & start & initial & Negative & First & Path). exists ticks,start,initial.
        split; [exact Negative|]. split; [exact First|eapply append_core; eassumption].
      * pose proof (conj Valid (conj Plain (conj Reads Env))) as Program.
        refine (replay_one _ _ _ _ _ next Program Ready (replay_local _ _ _ _ _ _ _ Program Ready Replay Loc) _ eq_refl).
        eapply SelectCall.suspend with (g:=g) (xs:=xs)
          (fr:=Semantics.mkFrame g (bindings g xs) (map (fun xs => (fst xs,None)) (local_objects g)) None
            (Enter (b_label first) None)); [|exact Found|exact (SelectCall.packet_frame_at _ _ _ _ Size Blocks Fixed)|exact (Load v Args)].
        exact (SelectMixed.mixed_values _ _ _ _ _ _ _ _ ge Given).
      * set (fr := Semantics.mkFrame g (bindings g xs) (SelectLocalStart.pending g) None (Enter (b_label first) None)).
        unfold next,entry_state. refine (arriving w md os a c (inner v) fr (init v) _ _ _ _ _ (Load v Args) _ Incoming _).
        -- exact (SelectCall.packet_frame_at _ _ _ _ Size Blocks Fixed).
        -- exists pl,ctx,image. split; [exact Lower|]. split; [exact Alloc|]. split; [exact Direct|now split].
        -- exists body. split; [exact Y|]. split; [reflexivity|]. unfold body. destruct (has_private_entry _) eqn:Private.
           ++ unfold before_setup,same_base. repeat split; reflexivity.
           ++ split; [reflexivity|]. cbn [fn lowered]. congruence.
      * exact (conj Valid (conj Plain (conj Reads Env))).
      * intro Has.
        assert (Nested : SelectRuntime.nested md).
        { exists (fn x),b,g,(binding_of rc d),args. split; [exact Member|]. split; [exact (nth_error_In _ _ B)|].
          split; [exact (Steps.find_direct_in _ _ _ Find)|]. split; [exact Has|]. left. now exists name. }
        split; [|split; [now right|discriminate]].
        intros _. exact (fixed_nested md g pl ctx Lower Alloc Empty Has Nested).
      * refine (push_balance c (mkLFrame (fn x) st locals None (Exec (b_label b) rest (b_jump b))) cs m _ _ ReserveSpace _).
        intro Off. rewrite Off in Eligible. rewrite andb_false_l,orb_false_r in Eligible.
        unfold no_local_objects in Eligible. destruct (local_objects (fn x)) eqn:NoneHere; [split; [exact NoneHere|exact (Local eq_refl)]|discriminate].
Qed.

(** The ordinary file driver checks all outgoing calls together. Its
    scope therefore includes the target of this particular call. *)
Corollary call_preserving {result : FileCall.exit_contract} (LocalExit : SelectCall.local_exit result)
    (route : routing a) : SelectRuntime.honest w rt -> forall x c l pc u,
  SelectScope.outgoing md scope (fn x) -> fam_call_for borrowed md x = true -> site os md x l pc ->
  cuts os md pc = true -> reaches route c pc u -> inv_by w md os a ge borrowed route c l pc u ->
  stays_on route (emitted x) ->
  run_by route (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts os md)
    (region_post (lc_mem l) (rep os md (inv_by w md os a ge borrowed route))) c false l pc u.
Proof.
  intros Honest x c l pc u Calls. apply (call_preserving_at LocalExit route Honest x c l pc u Calls).
  intros y Y Chosen _ _. exact (SelectScope.checked_on _ _ _ _ Checks Y Chosen).
Qed.

Corollary call_run_by (route : routing a) : SelectRuntime.honest w rt -> forall x c l pc u,
  SelectScope.outgoing md scope (fn x) -> fam_call_for borrowed md x = true -> site os md x l pc ->
  cuts os md pc = true -> reaches route c pc u -> inv_by w md os a ge borrowed route c l pc u ->
  stays_on route (emitted x) ->
  run_by route (OutsideStep:=OutsideStep) FileCall.owned (SelectFileExit.file_result OutsideStep w ge)
    ge lo (cuts os md) (rep os md (inv_by w md os a ge borrowed route)) c false l pc u.
Proof.
  intros Honest x c l pc u Calls Ok Site Cut Machine Inv Stay. apply (forget_regions route).
  exact (call_preserving (SelectFileExit.local_result OutsideStep w ge) route Honest x c l pc u Calls Ok Site Cut Machine Inv Stay).
Qed.

Lemma raw_entries f b r v args : SelectScope.outgoing md scope f -> In b (fn_blocks f) ->
  In (RawCall r v args) (b_insts b) -> forall i g pl ctx,
  In (Item i g pl ctx Entry) (items md) -> variadic_func g = false -> entry_ok g pl ctx = true.
Proof.
  intros Calls B Call i g pl ctx Y.
  pose proof (SelectScope.indirect _ _ _ _ _ _ _ _ Calls B Call Y) as Chosen.
  exact (checked_entry _ _ _ _ _ (SelectScope.checked_on _ _ _ _ Checks Y Chosen) (or_introl eq_refl)).
Qed.

Theorem fast_at_run_by (route : routing a) (HereFast : forall v dst, line_at a (SelectRuntime.word_at v (get_reg S64 RSI v)) = Some dst -> stays route SelectImport.fast_line v) x c l pc u choose :
  environment_of md rt ge -> SelectRuntime.honest w rt ->
  SelectScope.outgoing md scope (fn x) ->
  (forall p sig n, choose p sig = Some n -> SelectFastSource.copied_function (fn x) p = Some n \/
    exists base entry, lookup p (view (lo_place lo (fn x)) (lf_store (lc_frame l))) = Some (WPtr (mkPtr base (Fn n))) /\
      function_pointer ge n = Some (mkPtr base (Fn n)) /\ SelectRuntime.function_lower w n = Some base /\
      SelectRuntime.fast_object w n = Some (sig,entry)) ->
  fast_at md x choose = true -> site os md x l pc -> cuts os md pc = true -> reaches route c pc u -> inv_by w md os a ge borrowed route c l pc u ->
  run_by route (OutsideStep:=OutsideStep) FileCall.owned (SelectFileExit.file_result OutsideStep w ge) ge lo (cuts os md) (rep os md (inv_by w md os a ge borrowed route)) c false l pc u.
Proof.
  intros Environment' Honest Calls Choose Ok (X & Fn & List & Match) Cut Machine Inv.
  unfold fast_at in Ok. destruct (action x) as [| |ord eb off op| |] eqn:Act; try discriminate.
  destruct (SelectFastForm.decode op) as [[[[[[[[[idx d] p] sig] args] size] cells] need] results]|] eqn:Dec; [|discriminate].
  apply SelectFastForm.decode_spec in Dec as [Form HasFast]. subst op. set (op := SelectFastForm.fast_op idx d p sig args size cells need results) in *.
  destruct (nth_error _ _) as [b|] eqn:B; [|discriminate]. destruct (local_objects _) eqn:Objects; [|discriminate].
  destruct (choose p sig) as [n|] eqn:Copy; [|discriminate]. specialize (Choose p sig n Copy).
  destruct (slot _ _) as [aux|] eqn:Slot; [|discriminate].
  rewrite !andb_true_iff,Z.eqb_eq in Ok. destruct Ok as [[[[[[[[Linked Depth] Dest] Input] Pointer] Aux] Source] Callee] Single].
  pose proof (call_destination_spec _ _ Dest) as Home.
  set (rc := context x) in *.
  destruct (SelectFastWindow.emitted_fast _ _ _ _ _ _ _ _ _ _ _ _ _ Act HasFast) as [middle Code].
  set (invoke := SelectFastWindow.invoke rc (eb_label eb) idx p sig args) in *.
  set (result := rfast_result rc Plan.Registers (SelectResult.result_slots d)) in *.
  set (done := local_label (rc_cx rc) (eb_label eb) (decimal idx) "done") in *.
  set (extra := ins0 "jmp" [sym done] :: middle ++ [label done]) in *.
  change (emitted x = invoke ++ result ++ extra) in Code.
  unfold matches in Match. rewrite Act in Match.
  pose proof Inv as [Ready Outside Origin Path Replay Back Phase Roots Program _ ReserveSpace].
  destruct Phase as [inner fr st cs fuel pc u Fr _ _ _ _|l pc u Control [s State] Start|l pc u caller dest Resume [Frame (pop & Room & Window & Pending)] _|].
  4: { contradiction. }
  { unfold call_frame in Fr. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks (call_function inner)); [discriminate|].
    injection Fr as <-. cbn [lc_frame placed lf_at fr_at] in Match. now destruct (variadic_func _). }
  2: { exact (finish_pending_by w md os a ge borrowed route c l pc u caller dest pop (SelectRuntime.linked_origins _ _ Honest) Inv Frame Room Window Pending). }
  destruct l as [[f st locals doom pt] cs m fuel]. destruct Control as (Doom & Local & Neg & _).
  cbn [lc_frame lf_fn lf_locals lf_doomed lf_at] in Fn,Match,Doom,Local. subst f doom. specialize (Local Objects). subst locals.
  destruct pt as [|label0 [pred|]|]; try contradiction. destruct Match as [[-> At]|[Bad _]].
  2: { exfalso. refine (SelectFastWindow.trailing_label os md x pc (invoke ++ result ++ ins0 "jmp" [sym done] :: middle) done Built X Start _ Bad).
       rewrite Code,<- !app_assoc. reflexivity. }
  pose proof (instruction_position os _ _ _ _ _ _ Act At) as Pos.
  destruct At as (block & pre & group & post & Block & E & Align & Prefix & Pick & Point & _).
  rewrite B in Block. injection Block as <-.
  destruct (SelectFastForm.source_spec _ _ _ _ _ Source) as (q & rest & Tail & Ghost & MemberQ & Real).
  clear Real. destruct (DispatchLocations.source_at _ _ _ _ _ _ _ _ _ _ _ _ _ Align Prefix Pick eq_refl Tail)
    as (lead & Skip & Src & _). rewrite Src in Point. injection Point as -> -> ->.
  pose proof Program as (_ & Plain & Reads & Env).
  destruct (item_facts _ _ X) as (Member & _ & Plan & Ctx & _). apply nth_error_In in Member.
  destruct (SelectFastForm.callee_spec same_classes os md ge _ _ _ _ (proj1 Env) Built Unique Callee)
    as (g & pl & ctx & i & Fast & Name & Found & Simple & NonVar & Empty & Lower & Alloc & Params & Ret & Y & Listed & Target & Boundary).
  apply same_classes_eq in Params.
  set (body := Item i g pl ctx SelectDriver.Entry) in *.
  set (target := impl_symbol sig (name_text n)) in *.
  set (call := RawCall (SelectResult.result_binding rc d) (Tmp q) args) in *.
  set (check := Let q F CheckFunction [Tmp p]) in *.
  pose proof (local_locations ge lo [] (fn x) st [] cs (b_label b) lead (check::call::rest) (b_jump b) m fuel Skip) as Loc.
  destruct (carry_path _ _ _ _ _ _ _ Valid Plain Reads Env Ready Path Loc) as [AtCheck _].
  pose proof (replay_local _ _ _ _ _ _ _ Program Ready Replay Loc) as CheckReplay.
  pose proof Roots as (K & ro & arrays & Heap & _ & [Active _] & _).
  assert (Resolved : exists base entry, lookup p (view (lo_place lo (fn x)) st) = Some (WPtr (mkPtr base (Fn n))) /\
    function_pointer ge n = Some (mkPtr base (Fn n)) /\ SelectRuntime.function_lower w n = Some base /\
    SelectRuntime.fast_object w n = Some (sig,entry)).
  { destruct Choose as [Copied|Dynamic]; [|exact Dynamic].
    pose proof (SelectFastForm.copied_local _ _ _ _ _ _ _ Member Copied Callee) as Local.
    destruct (SelectFunctionGet.function_address md rt ge w c n u m Environment' Honest Ready Local
      (SelectRetained.history_at _ _ _ _ _ _ _ _ Heap)) as (base & def & Pin & _ & _ & GlobalOk & _).
    destruct (SelectRuntime.initial_fast _ _ _ Ready _ _ _ (Fast Local)) as [entry Row].
    exists base,entry. split; [|split; [exact (visible_function _ _ _ GlobalOk eq_refl)|auto]].
    exact (SelectFastSource.checked_copy _ _ _ _ _ _ _ _ _ _ _ _ Valid Plain Reads Env Ready AtCheck CheckReplay eq_refl eq_refl Copied GlobalOk). }
  destruct Resolved as (base & entry & Value & GlobalOk & Pin & Row).
  destruct (SelectRuntime.linked_functions _ _ Honest _ _ Pin) as [Link Header].
  specialize (Header u m (SelectRetained.history_at _ _ _ _ _ _ _ _ Heap)).
  assert (Checked : function_check_res ge (mkPtr base (Fn n)) = Some ok).
  { unfold function_check_res. cbn [ptr_cap]. rewrite GlobalOk. cbn [ptr_addr]. now rewrite Z.eqb_refl. }
  destruct (pair_at x s st [] cs (b_label b) (check::call::rest) (b_jump b) m fuel u (Tmp p) X Pointer
    (here _ _ _ _ _ _ _ _ State) (Typed _ _ Ready AtCheck) ltac:(intros z [= <-]; now left))
    as (addr & lw & cap & Pair & Read & Wide & Root).
  specialize (Read ge). fold lo in Read. unfold value_x in Read. rewrite Value in Read. injection Read as Addr Cap. subst cap.
  assert (Small : wrap S64 addr = addr).
  { destruct Pair as [A _]. destruct (nm_find _ _) in A.
    - rewrite A. apply wrap_wrap.
    - destruct A as (e & _ & _ & ->). apply wrap_small,read_at_range. }
  rewrite Small in Addr. subst addr.
  destruct (SelectPollPath.follow _ _ _ _ _ _ K m ro u Valid Plain Reads Env Ready Path Loc Active) as (_ & _ & Current).
  specialize (Root K ro Current).
  assert (Same : lw = base).
  { destruct Root as [[[Native _]|(z & obj & _ & _ & _ & Bad & _)]|[(t & [= <-] & R & _)|[(opaque & Bad & _)|(kind & id & Bad & _)]]]; try discriminate.
    - inversion Native as [|key reg F]. unfold object_cap in *. destruct (ro key); congruence.
    - unfold object_cap in Bad. destruct (ro z); discriminate.
    - congruence. }
  subst lw.
  assert (Pm : lo_place lo (fn x) = placement_of x).
  { change (function_placement sy (fn x) = placement_of x). unfold function_placement,sy. now rewrite Plan,Ctx. }
  rewrite <- Pm in Home,MemberQ,Ghost,Aux.
  assert (Temps : pm_temps (lo_place lo (fn x)) = function_temps (fn x)) by now rewrite Pm.
  destruct (SelectFastStep.function_binding ge lo (fn x) st [] cs (b_label b) (call::rest) (b_jump b) m fuel q p n base MemberQ
    ltac:(rewrite Temps in MemberQ; intros k InK; exact (LocatedCuts.unique_class _ _ _ _ (valid_function_temps _ _ Valid Member) InK MemberQ))
    Temps Ghost Value Checked) as (last & Bind & Only & Q).
  pose proof (rt_trans _ _ _ _ _ Loc Bind) as Steps.
  destruct (carry_path _ _ _ _ _ _ _ Valid Plain Reads Env Ready Path Steps) as [AtCall _].
  pose proof (replay_local _ _ _ _ _ _ _ Program Ready Replay Steps) as CallReplay.
  pose proof (position_lines _ _ _ _ _ List _ _ _ Pos) as Placed.
  destruct (SelectFastWindow.resume_points os md x invoke result extra Code Single) as [Return Returns].
  pose proof Placed as Full. rewrite Code in Full.
  pose proof (SelectFastWindow.jump_label _ _ invoke result done middle Unique Full) as Jump.
  destruct (DispatchWindow.caller os md x ord eb b pre group post off op (General d) invoke extra last [] cs 0 q p args rest
    Built X List Act B E Align Prefix Pick eq_refl Tail (or_intror (ex_intro _ d eq_refl))
    Code (or_intror (ex_intro _ done (ex_intro _ _ (conj eq_refl Jump)))) Return Returns Placed)
    as (Here & Inside & Suffix & Window & Site).
  assert (Raw : b_insts b = (flat_map source pre ++ lead ++ [check]) ++ call :: rest).
  { rewrite (proj1 (proj2 (proj2 Align))),flat_map_app. cbn [flat_map]. now rewrite <- !app_assoc,Src. }
  assert (Older : SelectSuspended.call_suffix (mkLFrame (fn x) last [] None (Exec (b_label b) rest (b_jump b)))).
  { exists b,(flat_map source pre ++ lead ++ [check]),call,rest. split; [now apply nth_error_In in B|]. split; [exact Raw|now split]. }
  unfold invoke,SelectFastWindow.invoke in Here,Inside,Suffix,Window,Site.
  rewrite length_app,Nat.add_assoc in Inside,Suffix,Window,Site.
  destruct (SelectRoutes.placed_split _ _ _ _ Here) as [Guard Invoke].
  set (lines := rfast_call rc Plan.Registers (Abi.fast_args args) None) in *.
  set (guard := SelectFastWindow.prefix rc (eb_label eb) idx p sig) in *.
  assert (Nonempty : (0 < List.length lines)%nat).
  { unfold lines,rfast_call. destruct (typed_locations _ _) as [[ls ns] nx].
    unfold EmitInst.entry_call. rewrite !length_app. cbn [List.length]. lia. }
  destruct (here _ _ _ _ _ _ _ _ State) as (pl' & rc' & P' & R' & Body).
  change (Abi.lower_function sy (fn x) = Some pl') in P'. unfold sy in P'. rewrite Plan in P'. injection P' as <-.
  change (allocated_context sy (fn x) (lowered x) = Some rc') in R'. unfold sy in R'. rewrite Ctx in R'. injection R' as <-.
  refine (SelectFastPrefix.fast_prefix (SelectFileExit.local_result OutsideStep w ge) w md os a ge route c s _ _ u (lowered x) rc aux p n base sig sig entry O (start os x) (eb_label eb) idx
    (rep os md (inv_by w md os a ge borrowed route)) Valid Plain Reads Env Honest Ready Path State Back Roots Steps eq_refl eq_refl eq_refl eq_refl
    ltac:(intros; discriminate) ltac:(intros; discriminate) Only Plan Ctx Body Aux Slot ltac:(intro H; now elim (H Objects))
    ltac:(symmetry; apply skip_declarations; exact Skip) Pair Header Link Pin (or_introl Row) ltac:(congruence) Guard
    ltac:(fold guard; intros; apply Inside; lia) Machine _).
  rewrite Z.eqb_refl. intros v _ At Back' Live _ Word.
  pose proof Live as (K' & ro' & arrays' & Heap' & _).
  pose proof (SelectRetained.history_at _ _ _ _ _ _ _ _ Heap') as Hist.
  destruct (SelectFastTarget.fast_target os a w ge n base sig entry i g pl ctx v m Honest Hist Pin GlobalOk Found Name Row Listed Target)
    as (_ & _ & Addr').
  destruct (SelectRuntime.linked_fast _ _ Honest _ _ _ Row) as (base' & generic & Pin' & _ & _ & Read').
  rewrite Pin in Pin'. injection Pin' as <-. destruct (Read' _ _ Hist) as [Map _].
  unfold packet_ok in Input. apply andb_true_iff in Input as [Fits Input]. apply Nat.leb_le in Fits.
  destruct (packet_at_call x c s last [] cs b [] call rest m fuel v args false X Ready At AtCall Input
    ltac:(intros z InZ; now right) ltac:(intros; assumption)) as (xs & zs & Given).
  destruct (SelectPacket.packed_size _ _ _ _ _ _ _ _ Given) as [Count Length]. rewrite Length in Fits.
  destruct (SelectAuxSlot.aux_slot_ok _ _ _ _ _ Aux (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx)) as [Safe _].
  assert (InCall : In call (b_insts b)) by (rewrite Raw; apply in_or_app; right; now left).
  pose proof (raw_entries _ _ _ _ _ Calls (nth_error_In _ _ B) InCall _ _ _ _ Y NonVar) as Good.
  destruct (entry_spec _ _ _ Good) as (first & bs & im & Blocks & _ & _ & Protocol & _ & Fixed & _ & _ & _ & _ & Image & Saves & TargetOrigin & TargetSlots & Inputs).
  pose proof (nth_error_In _ _ (proj1 (item_facts _ _ Y))) as InFile.
  assert (Reserve : forall plan r, Abi.lower_function sy g = Some plan -> allocated_context sy g plan = Some r ->
    depth r + 24 <= limit (call_machine c)).
  { intros plan r L A. unfold sy in L,A. rewrite Lower in L. injection L as <-. rewrite Alloc in A. injection A as <-.
    pose proof (proj2 (proj2 (SelectRuntime.ready_at _ _ _ Ready)) g (from_plan pl (rc_cx ctx))
      InFile ltac:(unfold function_interface,selected_emitter; now rewrite Lower,Protocol,Alloc)) as Space.
    change (depth ctx + 8 + 16 <= limit (call_machine c)) in Space. lia. }
  assert (NoStack : forall i, ~ In (LocStack i) (inputs g)).
  { rewrite (SelectPacket.packet_inputs _ _ _ _ _ _ _ _ _ Given Fits Params).
    intros off' Bad. apply in_map_iff in Bad as (r & Bad & _). discriminate. }
  assert (Size : List.length xs = List.length (fn_params g)).
  { apply (f_equal (@List.length class)) in Params. rewrite !length_map in Params. lia. }
  set (inner := fun machine' => mkFunctionCall target g xs m machine').
  set (init := fun machine' => initial_store rt sy (inner machine') (bindings g xs)).
  assert (Load : forall machine', SelectCall.packet g xs machine' ->
    loaded (lo_place lo g) (bindings g xs) (init machine')).
  { intros machine' Args. set (env := World machine' m (fun _ => false) (fun _ => CNone)).
    pose proof (Args env eq_refl) as Fields.
    change (loaded (function_placement sy g) (bindings g xs) (init machine')).
    unfold init,initial_store,function_placement,sy. cbn [inner call_function]. rewrite Lower,Alloc,Image.
    exact (seed_loaded rt (inner machine') im _ _ _ env (bounds (from_plan pl (rc_cx ctx))) eq_refl _ Fields Inputs). }
  assert (Shim : shim_regs g Original (shim g pl ctx) = Some Original).
  { destruct (has_private_entry (entry_plan g pl)) eqn:H.
    - now rewrite (register_shim _ _ _ _ Fixed NoStack Lower H).
    - unfold shim. now rewrite H. }
  assert (SavedLocal : saved_locals md c (mkLFrame (fn x) last [] None (Exec (b_label b) rest (b_jump b))) cs).
  { split; [apply SelectRest.complete,SelectCallRoots.empty_done; [exact Objects|reflexivity|exact Older]|].
    intro H. now elim (H Objects). }
  refine (SelectFastInvoke.fast_invoke w md os a ge (SelectFileExit.local_result OutsideStep w ge) route c s v (start os x + List.length guard)%nat
    (fn x) last [] (b_label b) rest (b_jump b) cs m fuel (lowered x) rc d q n base aux args xs zs g first bs init
    (start os body) target (rep os md (inv_by w md os a ge borrowed route)) Valid Honest Plain Reads Env Ready AtCall Back' Live At Neg Member Older Plan Ctx
    Linked Depth SavedLocal ltac:(intros H; exfalso; apply H; exact Objects)
    Home Given Fits Q Checked Slot (slot_range _ _ _ _ Safe) Word Small Link Map Addr' Found Ret Params Blocks Fixed
    (fixed_paid g pl ctx Lower Alloc Empty) Reserve Load Target Boundary Suffix Window (fun mem t => ex_intro _ x (Site mem t)) Invoke ltac:(intros j J; fold guard lines in J; apply Inside; lia) (fun v => HereFast v _) _).
  intros t next Step Back'' Roots' Incoming Args. split.
  - exists body. split; [exact Y|]. split; [reflexivity|]. split; [exact Listed|]. split; [reflexivity|now exists first,bs].
  - constructor; try assumption.
    + destruct AtCall as (ticks & start & initial & Negative & First & Path'). exists ticks,start,initial.
      split; [exact Negative|]. split; [exact First|eapply append_core; [exact Path'|now apply rt_step]].
    + exact (replay_one _ _ _ _ _ next Program Ready CallReplay Step eq_refl).
    + set (fr := Semantics.mkFrame g (bindings g xs) (SelectLocalStart.pending g) None (Enter (b_label first) None)).
      unfold next,entry_state. refine (arriving w md os a c (inner t) fr (init t) _ _ _ _ _ (Load t Args) _ Incoming _).
      * exact (SelectCall.packet_frame_at _ _ _ _ Size Blocks Fixed).
      * exact (register_direct rt md (inner t) (bindings g xs) pl ctx im Fixed NoStack Lower Alloc Shim Image Saves TargetOrigin TargetSlots Inputs).
      * exists body. split; [exact Y|]. split; [reflexivity|]. split; [reflexivity|]. intros H. right.
        split; [discriminate|exact (register_shim _ _ _ _ Fixed NoStack Lower H)].
    + intro Has. assert (Nested : SelectRuntime.nested md).
      { exists (fn x),b,g,(SelectResult.result_binding rc d),args. split; [exact Member|]. split; [exact (nth_error_In _ _ B)|].
        split; [exact InFile|]. split; [exact Has|]. right. right. now exists (Tmp q). }
      split; [intros _; exact (fixed_nested md g pl ctx Lower Alloc Empty Has Nested)|].
      split; [now right|discriminate].
    + exact (push_balance c (mkLFrame (fn x) last [] None (Exec (b_label b) rest (b_jump b))) cs m _ _ ReserveSpace (fun _ => conj Objects eq_refl)).
Qed.

Theorem fast_run_by (route : routing a) (HereFast : forall v dst, line_at a (SelectRuntime.word_at v (get_reg S64 RSI v)) = Some dst -> stays route SelectImport.fast_line v) : environment_of md rt ge -> SelectRuntime.honest w rt -> forall x c l pc u,
  SelectScope.outgoing md scope (fn x) -> fam_fast md x = true -> site os md x l pc ->
  cuts os md pc = true -> reaches route c pc u -> inv_by w md os a ge borrowed route c l pc u -> run_by route (OutsideStep:=OutsideStep) FileCall.owned (SelectFileExit.file_result OutsideStep w ge) ge lo (cuts os md) (rep os md (inv_by w md os a ge borrowed route)) c false l pc u.
Proof.
  intros Environment' Honest x c l pc u Calls Ok. unfold fam_fast in Ok.
  refine (fast_at_run_by route HereFast _ _ _ _ _ _ Environment' Honest Calls _ Ok).
  intros p sig n Copy. now left.
Qed.

(** A caller may not know which function it will call until it reads
    a pointer from memory or receives one as an argument. We follow
    the checks that the machine makes on that pointer. *)
Theorem dynamic_run x c l pc u
  (NotOpaque : forall ord eb off op idx d p sig args size cells need results addr cap K m ro lw,
    action x = Instruction ord eb off op ->
    SelectDynamicForm.decode op = Some (idx,d,p,sig,args,size,cells,need,results) ->
    SelectImport.needs_dynamic md = true ->
    lookup p (view (lo_place lo (fn x)) (lf_store (lc_frame l))) = Some (WPtr (mkPtr addr cap)) ->
    SelectRuntime.home_lower w K m ro u lw cap -> forall b, cap <> OpaqueFn b) :
  environment_of md rt ge -> SelectRuntime.honest w rt ->
  SelectScope.outgoing md scope (fn x) ->
  SelectImport.dynamic_links_on scope w md a ge -> SelectImport.accounts_on OutsideStep w md a ge scope ->
  (borrowed = true -> OutsideStep = Flavours.flagged /\ SelectLibrarySite.initial ge c /\ OpenLocated.open_reached OutsideStep md ge c l) ->
  fam_dynamic_for borrowed md x = true -> site os md x l pc -> cuts os md pc = true -> amd64_reaches a c pc u -> rel c l pc u ->
  segment FileCall.owned (SelectFileExit.file_result OutsideStep w ge) a hs ge lo (cuts os md)
    (rep os md (fun c l pc u => rel c l pc u \/ bridge (fun c => SelectRuntime.sites_for w md c a) c l pc u)) c false l pc u \/
  exists d, segment FileCall.owned (SelectFileExit.file_result OutsideStep w ge) a hs ge lo (cuts os md)
    (rep os md (inv_at w md os a ge borrowed [d])) c false l pc u.
Proof.
  intros Environment' Honest Calls Scoped Account BorrowedSite Ok Site0 Cut Machine Inv. pose proof Site0 as (X & Fn & List & Match).
  set (finish_call := fun skip : list name => match skip with
    | [] => fun c l pc u => rel c l pc u \/ bridge (fun c => SelectRuntime.sites_for w md c a) c l pc u
    | _ => inv_at w md os a ge borrowed skip end).
  assert (Lift : forall skip l pc u,
    segment FileCall.owned (SelectFileExit.file_result OutsideStep w ge) a hs ge lo (cuts os md)
      (rep os md (inv_at w md os a ge borrowed skip)) c false l pc u ->
    segment FileCall.owned (SelectFileExit.file_result OutsideStep w ge) a hs ge lo (cuts os md)
      (rep os md (finish_call skip)) c false l pc u).
  { intros [|d ds] cfg j t Run; [|exact Run].
    eapply (settle_by (FileRun a hs) FileCall.owned (SelectFileExit.file_result OutsideStep w ge) ge lo (cuts os md) c
      (rep os md rel) (rep os md (finish_call []))); [|exact Run].
    intros last k v _ [At State']. exists last. split; [apply rt_refl|]. split; [exact At|now left]. }
  unfold fam_dynamic_for,SelectDynamicForm.admits in Ok. destruct (action x) as [| |ord eb off op| |] eqn:Act; try discriminate.
  destruct (SelectDynamicForm.decode op) as [[[[[[[[[idx d] p] sig] args] size] cells] need] results]|] eqn:Dec; [|discriminate].
  pose proof (SelectDynamicForm.decode_spec _ _ _ _ _ _ _ _ _ _ Dec) as (Form & HasFast & Channel). subst op.
  set (op := SelectDynamicForm.dispatch idx d p sig args size cells need results) in *.
  destruct (nth_error _ _) as [b|] eqn:B; [|discriminate]. apply andb_true_iff in Ok as [Eligible Ok].
  assert (PlainOnly : borrowed = false -> local_objects (fn x) = []).
  { intro Off. rewrite Off in Eligible. unfold no_local_objects in Eligible. now destruct (local_objects (fn x)). }
  destruct (slot _ _) as [aux|] eqn:Slot; [|discriminate].
  destruct (Abi.call_signature _ _) as [actual|] eqn:Signature; [|discriminate].
  rewrite !andb_true_iff,!Z.eqb_eq,Z.leb_le,Z.ltb_lt in Ok.
  destruct Ok as [[[[[[[[[[[[[[Linked Depth] Dest] Input] Pointer] Aux] Source] Eq] Low] High] Dispatch] Emitted] Free] Single] Paths].
  subst actual. destruct (SelectMemoryALU.same_lines _ _) as [Slow|]; [|discriminate].
  assert (Home : dynamic_home (placement_of x) (context x) d).
  { pose proof (import_destination_spec _ _ Dest) as H. destruct d as [|[|] dst|]; contradiction || exact H. }
  set (rc := context x) in *.
  destruct (SelectFastWindow.emitted_fast _ _ _ _ _ _ _ _ _ _ _ _ _ Act HasFast) as [middle Code].
  unfold SelectFastWindow.invoke in Code. rewrite SelectIndirectSetup.split_send in Code.
  set (outgoing := reservation (Abi.fast_args args)) in *.
  set (invoke := SelectFastWindow.prefix rc (eb_label eb) idx p sig ++ SelectIndirectSetup.fast_send rc (Abi.fast_args args)) in *.
  set (result := release outgoing ++ rfast_result rc Plan.Registers (channels_of d)) in *.
  set (done := local_label (rc_cx rc) (eb_label eb) (decimal idx) "done") in *.
  set (extra := ins0 "jmp" [sym done] :: middle ++ [label done]) in *.
  assert (Split : emitted x = invoke ++ result ++ extra).
  { unfold invoke,result,extra. rewrite Code. now rewrite <- !app_assoc. }
  clear Code. rename Split into Code.
  unfold matches in Match. rewrite Act in Match.
  pose proof Inv as [Ready Outside Origin Path Replay Back Phase Roots Program LiveState Spare].
  destruct Phase as [inner fr st cs fuel pc u Fr _ _ _ _|l pc u Control [s State] Start|l pc u caller dest Resume [Frame (pop & Room & Window & Pending)] _|].
  4: { contradiction. }
  { unfold call_frame in Fr. destruct (_ <? List.length (fn_params (call_function inner)))%nat; [discriminate|].
    destruct (fn_blocks (call_function inner)); [discriminate|].
    injection Fr as <-. cbn [lc_frame placed lf_at fr_at] in Match. now destruct (variadic_func _). }
  2: { left. apply (Lift []). exact (finish_pending w md os a ge borrowed hs c l pc u caller dest pop (SelectRuntime.linked_origins _ _ Honest) Inv Frame Room Window Pending). }
  destruct l as [[f st locals doom pt] cs m fuel]. destruct Control as (Doom & Local & Neg & _).
  cbn [lc_frame lf_fn lf_locals lf_doomed lf_at] in Fn,Match,Doom,Local. subst f doom. rename Local into NoLocals.
  destruct pt as [|label0 [pred|]|]; try contradiction. destruct Match as [[-> At]|[Bad _]].
  2: { exfalso. refine (SelectFastWindow.trailing_label os md x pc (invoke ++ result ++ ins0 "jmp" [sym done] :: middle) done Built X Start _ Bad).
       rewrite Code,<- !app_assoc. reflexivity. }
  pose proof (instruction_position os _ _ _ _ _ _ Act At) as Pos.
  destruct At as (block & pre & group & post & Block & E & Align & Prefix & Pick & Point & _).
  rewrite B in Block. injection Block as <-.
  destruct (SelectFastForm.source_spec _ _ _ _ _ Source) as (q & rest & Tail & Ghost & MemberQ & Real).
  destruct (SelectFastWindow.fast_source _ _ _ _ _ _ _ _ _ _ _ _ _ Align Prefix Pick eq_refl Real Tail) as (lead & Src & Skip & Rest).
  rewrite Src,<- app_assoc in Point. cbn [app] in Point. rewrite <- Rest in Point. injection Point as -> -> ->.
  pose proof Program as (_ & Plain & Reads & Env).
  destruct (item_facts _ _ X) as (Member & _ & Plan & Ctx & _). apply nth_error_In in Member.
  set (call := RawCall (binding_of rc d) (Tmp q) args) in *.
  set (check := Let q F CheckFunction [Tmp p]) in *.
  pose proof (local_locations ge lo [] (fn x) st locals cs (b_label b) lead (check::call::rest) (b_jump b) m fuel Skip) as Loc.
  destruct (carry_path _ _ _ _ _ _ _ Valid Plain Reads Env Ready Path Loc) as [AtCheck _].
  pose proof (replay_local _ _ _ _ _ _ _ Program Ready Replay Loc) as CheckReplay.
  pose proof Roots as (K & ro & arrays & Heap & _ & [Active _] & _).
  destruct (pair_at x s st locals cs (b_label b) (check::call::rest) (b_jump b) m fuel u (Tmp p) X Pointer
    (here _ _ _ _ _ _ _ _ State) (Typed _ _ Ready AtCheck) ltac:(intros z [= <-]; now left))
    as (addr & lw & cap & Pair & Read & Wide & Root).
  assert (Small : wrap S64 addr = addr).
  { destruct Pair as [A _]. destruct (nm_find _ _) in A.
    - rewrite A. apply wrap_wrap.
    - destruct A as (e & _ & _ & ->). apply wrap_small,read_at_range. }
  destruct (SelectPollPath.follow _ _ _ _ _ _ K m ro u Valid Plain Reads Env Ready Path Loc Active) as (_ & _ & Current).
  specialize (Root K ro Current).
  pose proof (position_lines _ _ _ _ _ List _ _ _ Pos) as Placed.
  destruct (SelectFastWindow.resume_points os md x invoke result extra Code Single) as [Return Returns].
  pose proof Placed as Full. rewrite Code in Full.
  pose proof (SelectFastWindow.jump_label _ _ invoke result done middle Unique Full) as Jump.
  destruct (here _ _ _ _ _ _ _ _ State) as (pl' & rc' & P' & R' & Body).
  change (Abi.lower_function sy (fn x) = Some pl') in P'. unfold sy in P'. rewrite Plan in P'. injection P' as <-.
  change (allocated_context sy (fn x) (lowered x) = Some rc') in R'. unfold sy in R'. rewrite Ctx in R'. injection R' as <-.
  specialize (Read ge). rewrite Small in Read. fold lo in Read.
  assert (Value : lookup p (view (lo_place lo (fn x)) st) = Some (WPtr (mkPtr addr cap))).
  { unfold value_x in Read. destruct (lookup _ _); exact Read. }
  assert (Both : In check (b_insts b) /\ In call (b_insts b)).
  { rewrite (proj1 (proj2 (proj2 Align))),flat_map_app. cbn [flat_map]. rewrite Src,<- !app_assoc.
    split; apply in_or_app; right; apply in_or_app; right; cbn [app]; [now left|right; now left]. }
  pose proof (nth_error_In _ _ B) as InBlock.
  assert (Whole : forall f, In (IFunc f) md -> scope f = true).
  { intros f Here.
    exact (proj1 (forallb_forall (SelectScope.includes scope) md) (Calls _ _ InBlock (proj2 Both)) _ Here). }
  assert (Links : SelectImport.dynamic_links w md a ge).
  { eapply SelectImport.restrict_dynamic; [|exact Scoped]. intros f Here _. now apply Whole. }
  apply (SelectImport.restrict_accounts _ _ _ _ _ scope (fun _ => true) (fun f Here _ => Whole f Here)) in Account.
  assert (Resolution :
    ((forall z, cap <> OpaqueFn z) /\ function_check_res ge (mkPtr addr cap) = Some (RTrap NotAFunction) /\
      (forall n, cap = Fn n -> function_pointer ge n = Some (mkPtr lw (Fn n)))) \/
    exists n tag entry, cap = Fn n /\ addr = lw /\ SelectRuntime.function_lower w n = Some lw /\
      function_pointer ge n = Some (mkPtr lw (Fn n)) /\
      (SelectRuntime.fast_object w n = Some (tag,entry) \/ (tag = 0 /\ SelectRuntime.fast_object w n = None /\
        exists generic, SelectImport.generic_header w lw generic)) /\
      (SelectImport.needs_dynamic md = true \/ (tag = sig /\ SelectRuntime.fast_object w n = Some (tag,entry))) /\
      ((exists g bytes ws res, find_direct n md = Some (Semantics.Defined g) /\
        (Abi.public_object g = Some (FastAndGeneric tag bytes ws res) \/
          (tag = 0 /\ 0 < sig /\ Abi.public_object g = Some (GenericOnly bytes ws res))) /\
        SelectDynamicForm.path_facts md sig args (type_of rc d) n g) \/
       exists binding adapter, SelectImport.indirect_row w md a ge n lw binding tag adapter /\
         SelectImport.promise OutsideStep w md a ge n lw binding tag adapter)).
  { destruct (SelectFastSource.copied_function (fn x) p) as [n|] eqn:Copy.
    - rewrite !andb_true_iff in Paths. destruct Paths as [[_ Callee] PathOK].
      pose proof (SelectFastForm.copied_local _ _ _ _ _ _ _ Member Copy Callee) as Local.
      destruct (SelectFastForm.callee_spec same_classes os md ge _ _ _ _ (proj1 Env) Built Unique Callee)
        as (g & pl & ctx & i & Fast & _).
      specialize (Fast Local). destruct (SelectRuntime.initial_fast _ _ _ Ready _ _ _ Fast) as [entry Row].
      destruct Fast as (_ & Find & bytes & ws & res & Obj). rewrite Find in PathOK.
      destruct (SelectFunctionGet.function_address md rt ge w c n u m Environment' Honest Ready Local
        (SelectRetained.history_at _ _ _ _ _ _ _ _ Heap)) as (base & def & Pin & _ & _ & GlobalOk & _).
      pose proof (SelectFastSource.checked_copy _ _ _ _ _ _ _ _ _ _ _ _ Valid Plain Reads Env Ready AtCheck CheckReplay
        eq_refl eq_refl Copy GlobalOk) as Copied.
      change (lookup p (view (lo_place lo (fn x)) st) = Some (WPtr (mkPtr base (Fn n)))) in Copied.
      rewrite Value in Copied. injection Copied as -> ->.
      rewrite (SelectRejected.pinned_function _ _ _ _ _ _ _ Root) in Pin. injection Pin as <-.
      right. exists n,sig,entry. split; [reflexivity|]. split; [reflexivity|].
      split; [now apply (SelectRejected.pinned_function _ _ _ _ _ _ _ Root)|]. split; [exact (visible_function _ _ _ GlobalOk eq_refl)|].
      split; [now left|]. split; [right; now split|]. left. exists g,bytes,ws,res.
      split; [exact Find|]. split; [now left|]. now apply SelectDynamicForm.path_spec.
    - pose proof (SelectImport.dynamic_site _ _ _ _ _ Member InBlock (proj1 Both) Copy) as Dynamic.
      pose proof (NotOpaque ord eb off op idx d p sig args size cells need results addr cap K m ro lw eq_refl Dec Dynamic Value Root) as Exclude.
      destruct (SelectDynamicTarget.classify w md a ge K m ro u lw cap addr _ _ _ Dynamic Links Account Paths Root)
        as [[Opaque _]|[Bad|(n & tag & entry & Cap & Addr & Pin & GlobalOk & Row & Target)]];
        [now destruct (Exclude lw Opaque)|left; now split|].
      right. exists n,tag,entry. split; [exact Cap|]. split; [exact Addr|]. split; [exact Pin|].
      split; [exact GlobalOk|]. split; [exact Row|]. split; [now left|].
      destruct Target as [(g & bytes & ws & res & Find & Obj)|Import]; [|now right].
      left. exists g,bytes,ws,res. split; [exact Find|]. split; [exact Obj|]. now apply SelectDynamicForm.local_spec. }
  destruct Resolution as [(Exclude & Bad & Globals)|(n & tag & entry & -> & -> & Pin & GlobalOk & Row & ModeOfCall & Target)].
  { left. pose proof (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) as Area.
    pose proof (body_frame _ _ _ _ _ Body) as Frame.
    destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & _).
    destruct (SelectStack.chain_bounds _ _ _ _ _ _ Chain) as (Top & Limit & _).
    destruct (SelectLocal.call_space _ _ _ _ _ _ _ _ Ready Back Chain Frame Area Linked
      (entry_aligned _ _ _ _ _ _ _ _ State) Depth) as (Range & Floor & _).
    rewrite Rest in Real.
    destruct (call_window os md x ord eb b pre group post off op d invoke extra st locals cs outgoing Built X List Act B E Align Prefix Pick Real
      Code (or_intror (ex_intro _ done (ex_intro _ _ (conj eq_refl Jump)))) Return Returns Placed) as (Here & Inside & _).
    unfold invoke,SelectFastWindow.prefix,SelectFastSetup.guard_lines in Here,Inside.
    rewrite <- !app_assoc,app_assoc in Here. rewrite !length_app in Inside.
    destruct (SelectPollPath.follow _ _ _ _ _ _ K m ro u Valid Plain Reads Env Ready Path Loc Active) as [Reach _].
    refine (SelectDynamicReject.reject_run (SelectFileExit.local_result OutsideStep w ge) w md os x a ge hs c s _
      (at_inst (fn x) st locals cs (b_label b) (check::call::rest) (b_jump b) m fuel) u p addr lw cap K ro arrays _ _ Exclude Built Unique X Dispatch Honest Ready
      State Area (proj1 Frame) ltac:(lia) Pair _ Root ltac:(intros _; exists p,addr; split; [reflexivity|exact Value]) Globals Bad Reach
      (SelectRejected.failed_check _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Value Bad) (proj1 (SelectRoutes.placed_split _ _ _ _ Here)) _).
    - destruct Heap. constructor; assumption.
    - intros j J. rewrite length_app in J. fold rc in J. apply Inside. lia. }
  rename lw into base.
  pose proof (raw_entries _ _ _ _ _ Calls InBlock (proj2 Both)) as Entries.
  destruct (SelectRuntime.linked_functions _ _ Honest _ _ Pin) as [Link Header].
  specialize (Header u m (SelectRetained.history_at _ _ _ _ _ _ _ _ Heap)).
  assert (Checked : function_check_res ge (mkPtr base (Fn n)) = Some ok).
  { unfold function_check_res. cbn [ptr_cap]. rewrite GlobalOk. cbn [ptr_addr]. now rewrite Z.eqb_refl. }
  assert (Pm : lo_place lo (fn x) = placement_of x).
  { change (function_placement sy (fn x) = placement_of x). unfold function_placement,sy. now rewrite Plan,Ctx. }
  rewrite <- Pm in Home,MemberQ,Ghost,Aux.
  assert (Temps : pm_temps (lo_place lo (fn x)) = function_temps (fn x)) by now rewrite Pm.
  destruct (SelectFastStep.function_binding ge lo (fn x) st locals cs (b_label b) (call::rest) (b_jump b) m fuel q p n base MemberQ
    ltac:(rewrite Temps in MemberQ; intros k InK; exact (LocatedCuts.unique_class _ _ _ _ (valid_function_temps _ _ Valid Member) InK MemberQ))
    Temps Ghost Value Checked) as (last & Bind & Only & Q).
  pose proof (rt_trans _ _ _ _ _ Loc Bind) as Steps.
  destruct (carry_path _ _ _ _ _ _ _ Valid Plain Reads Env Ready Path Steps) as [AtCall _].
  pose proof (replay_local _ _ _ _ _ _ _ Program Ready Replay Steps) as CallReplay.
  rewrite Rest in Real.
  destruct (call_window os md x ord eb b pre group post off op d invoke extra last locals cs outgoing Built X List Act B E Align Prefix Pick Real
    Code (or_intror (ex_intro _ done (ex_intro _ _ (conj eq_refl Jump)))) Return Returns Placed)
    as (Here & Inside & Suffix & Window & Site).
  rewrite <- Rest in Window,Site.
  assert (Older : SelectSuspended.call_suffix (mkLFrame (fn x) last locals None (Exec (b_label b) rest (b_jump b)))).
  { exists b,(flat_map source pre ++ lead ++ [check]),call,rest. split; [now apply nth_error_In in B|]. split; [|now split].
    rewrite (proj1 (proj2 (proj2 Align))),flat_map_app. cbn [flat_map]. rewrite Src,<- !app_assoc. cbn [app]. now rewrite Rest. }
  unfold invoke in Here,Inside,Suffix,Window,Site.
  rewrite length_app,Nat.add_assoc in Inside,Suffix,Window,Site.
  destruct (SelectRoutes.placed_split _ _ _ _ Here) as [Guard Invoke].
  set (lines := SelectIndirectSetup.fast_send rc (Abi.fast_args args)) in *.
  set (guard := SelectFastWindow.prefix rc (eb_label eb) idx p sig) in *.
  assert (Nonempty : (0 < List.length lines)%nat).
  { unfold lines,SelectIndirectSetup.fast_send.
    unfold EmitInst.entry_call. rewrite !length_app. cbn [List.length]. lia. }
  destruct (SelectDynamicWindow.slow_window os md x invoke result (eb_label eb) idx args d Built Unique X Slow Free Placed)
    as (Generic & Setup & TailAt & Bound & End & Open).
  set (dst := (start os x + List.length invoke + List.length result + 2)%nat) in *.
  set (ret := S (dst + List.length (SelectGenericSetup.setup rc args))) in *.
  set (tail := SelectDynamicForm.return_lines rc (eb_label eb) idx d) in *.
  fold rc ret tail in End,Bound,Setup,TailAt. rewrite End in Open.
  assert (Exit : SelectAdapterFrame.channel_exit md os (mkLFrame (fn x) last locals None (Exec (b_label b) rest (b_jump b))) cs
    (ret + List.length tail)%nat).
  { rewrite <- End. destruct (call_successor os md x ord eb b pre group post off op X List Act B E Align Prefix Pick Real) as [Next More].
    left. split; [exact Next|]. intros store mem ticks. apply More; [reflexivity|]. cbn. now rewrite Rest. }
  set (skip := match find_fn ge n with Some _ => [] | None => SelectIndirectRun.pending_names (sig =? tag) d end).
  enough (Run : segment FileCall.owned (SelectFileExit.file_result OutsideStep w ge) a hs ge lo (cuts os md)
    (rep os md (finish_call skip)) c false
    (at_inst (fn x) st locals cs (b_label b) (lead ++ check::call::rest) (b_jump b) m fuel) (start os x) u).
  { unfold skip in Run. destruct (find_fn ge n); [now left|].
    destruct (sig =? tag); [destruct d as [[d|d]|p' n'|]|]; try now left. right; eexists; exact Run. }
  refine (SelectFastPrefix.fast_prefix (SelectFileExit.local_result OutsideStep w ge) w md os a ge (FileRun a hs) c s _ _ u (lowered x) rc aux p n base sig tag entry dst (start os x) (eb_label eb) idx
    _ Valid Plain Reads Env Honest Ready Path State Back Roots Steps eq_refl eq_refl eq_refl eq_refl
    ltac:(intros; discriminate) ltac:(intros; discriminate) Only Plan Ctx Body Aux Slot LiveState
    ltac:(symmetry; apply skip_declarations; exact Skip) Pair Header Link Pin Row _ Guard
    ltac:(fold guard; intros; apply Inside; lia) Machine _).
  { intros _. split; [now split|]. split; [exact Generic|]. apply Open. unfold ret. lia. }
  intros v Reached At Back' Live Cells Word.
  set (saved := mkLFrame (fn x) last locals None (Exec (b_label b) rest (b_jump b))).
  assert (SavedLocal : saved_locals md c saved cs).
  { exact (SelectIndirectLocal.save_dispatch w md c c s (fn x) last locals b cs m fuel v (lowered x) rc (binding_of rc d) q args rest
      Member InBlock (proj2 Both) NoLocals Cells
      (proj1 (SelectLifetime.reached_names _ _ _ _ _ Valid Plain Reads Env Ready AtCall))
      (SelectReserved.older_names _ _ _ _ _ Valid Plain Reads Env Ready AtCall) (paid _ _ _ _ _ _ _ _ At) Plan Ctx). }
  unfold dynamic_packet in Input. rewrite !andb_true_iff,Nat.leb_le,Z.leb_le in Input.
  destruct Input as [[Len Input] SpaceOut]. fold outgoing in SpaceOut.
  assert (Fits : 0 <= outgoing <= stack_slack - 16).
  { split; [exact (proj1 (proj2 (proj2 (proj2 (SelectMixedWire.wire_layout _)))))|lia]. }
  assert (KindsIn : SelectIndirectWords.supported args /\ forallb (mixed_argument x) args = true).
  { unfold SelectIndirectWords.supported. rewrite Forall_forall,forallb_forall. rewrite forallb_forall in Input.
    split; intros [k z] Hit; specialize (Input _ Hit); destruct k; try discriminate; simpl; auto. }
  destruct KindsIn as [Supported Mixed].
  destruct (packet_at_call x c s last locals cs b [] call rest m fuel v args true X Ready At AtCall Mixed
    ltac:(intros z InZ; now right) ltac:(intros; assumption)) as (xs & zs & Given).
  pose proof (SelectIndirectRun.saved_packet _ _ _ _ _ _ _ _ Supported Given) as Buffered.
  pose proof (SelectMixed.mixed_values _ _ _ _ _ _ _ _ ge Given) as ValuesIn.
  destruct (SelectAuxSlot.aux_slot_ok _ _ _ _ _ Aux (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx)) as [Safe _].
  destruct Target as [(g & bytes & ws & res & Find & Obj & Facts)|(binding & adapter & ImportRow & Promise)].
  2: { set (site := ExternalMachine.mkCallSite (b_label b) (binding_of rc d) n args rest (b_jump b)).
       set (here := at_inst (fn x) last locals cs (b_label b) (call::rest) (b_jump b) m fuel).
       assert (CheckedSite : SelectImport.indirect_site ge (config_of lo here) site).
       { destruct ImportRow as (_ & Find & _). split; [reflexivity|]. exists q,base. split; [reflexivity|].
         split; [|exact (conj GlobalOk (conj Checked Find))].
         change (value_x ge (view (lo_place lo (fn x)) last) F (Tmp q) = Some (WPtr (mkPtr base (Fn n)))).
         unfold value_x. now rewrite Q. }
       unfold skip. rewrite (proj1 (proj2 ImportRow)). apply Lift.
       refine (SelectIndirectRun.send_import (SelectFileExit.local_result OutsideStep w ge) w md os a ge hs c here site binding tag adapter base sig _ b q s v (lowered x) rc d xs zs
         (special_label (rc_cx rc) "exc") (local_label (rc_cx rc) (eb_label eb) (decimal idx) "retok") done aux
         Reached Spare _ Program Ready Honest AtCall CallReplay Outside Origin At Back' Live _ PlainOnly Cells Member InBlock (proj2 Both) Older Plan Ctx
         Linked Depth Home eq_refl CheckedSite Pin ImportRow Promise Signature Given Supported Len Fits Slot (slot_range _ _ _ _ Safe)
         Word Small Unique _).
       - intros On Ordinary. destruct (BorrowedSite On) as (Effect & Init & Run). rewrite Effect in Run. split.
         + exact (SelectLibrarySite.call_sources w md ge c here site xs Program Ready Init
             (extend_run _ _ _ _ _ _ Run (OpenLocated.lift_run _ _ _ _ _ (local_run _ _ _ _ _ Steps)))
             (or_intror (proj1 (SelectImport.ordinary_site _ _ _) (conj CheckedSite Ordinary))) ValuesIn).
         + rewrite Effect. intros o m0 H. exact (proj1 H).
       - split; [reflexivity|]. split; [exact NoLocals|]. split; [exact Neg|intros; discriminate].
       - rewrite Z.eqb_sym. cbn [site ExternalMachine.site_args]. fold guard lines. destruct (tag =? sig).
         + split; [exact Invoke|]. split; [intros; apply Inside; lia|].
           split; [|split; [exact Suffix|]].
           * destruct Window as [PlacedResult _]. apply nth_error_Some.
             unfold release in PlacedResult. destruct (outgoing >? 0),d as [[z|z]|p' z|];
               specialize (PlacedResult 0%nat _ eq_refl); rewrite Nat.add_0_r in PlacedResult; congruence.
           * intros st' m'. split; [|exists x; exact (Site m' fuel)].
             destruct Window as (W & I & D). split; [exact W|]. split; [exact I|exact D].
         + split; [exact Len|]. split; [exact Setup|]. split; [exact Bound|]. split; [exact TailAt|].
           split; [intros i I; apply Open; split; [unfold ret in *; lia|exact (proj2 I)]|exact Exit]. }
  assert (Found : find_fn ge n = Some (Semantics.Defined g)) by (unfold find_fn; now rewrite (proj1 Env),Find).
  unfold skip. rewrite Found.
  destruct Facts as [(sz & params & out & Obj' & _ & Strong & Ok & Mode)|
    (t & sz & params & out & pl & Obj' & Lower & Spec)].
  { destruct Obj as [Other|(Zero & Positive & _)]; [congruence|].
    destruct ModeOfCall as [Dynamic|[Same _]]; [|lia]. rewrite (proj2 (Z.eqb_neq tag sig) ltac:(lia)) in Reached |- *.
    destruct Mode as [(Few & FitsSize & Room)|(pl & ctx & im & Lower & Alloc & Empty & Var & Enough & Sep & Types & Ret & Room & Image)].
    2: { pose proof (proj2 (proj2 (proj2 (proj2 (Links Dynamic)))) _ _ _ _ _ _ _ _ _ Find Pin Strong Var Member eq_refl InBlock
           (proj2 Both) Signature (proj1 (Z.eqb_neq _ _) HasFast) Enough) as BodyLink.
         pose proof (proj2 (Amd64WordFile.lowered_public _ _ _ Lower)) as Kind.
         replace (pl_object (entry_plan g pl)) with (pl_object pl) in Kind by
           (unfold entry_plan,share_param_lowers; destruct (shared_flights g); reflexivity).
         rewrite Obj' in Kind. injection Kind as Kind.
         destruct (SelectNamedTarget.target os md a w n g pl ctx sz params out Built Unique Find Ok BodyLink Lower Alloc ltac:(congruence))
           as (i & body & Y & Listed & Cell & Permit & ReadBody & InCode).
         pose proof (SelectScope.indirect _ _ _ _ _ _ _ _ Calls InBlock (proj2 Both) Y) as Chosen.
         destruct (entry_forms i g pl ctx Entry (SelectScope.checked_on _ _ _ _ Checks Y Chosen) (or_introl eq_refl)) as [Ordinary|CheckBody].
         { destruct (entry_spec _ _ _ Ordinary) as (_ & _ & _ & _ & _ & _ & _ & _ & NonVar & _). congruence. }
         destruct (SelectBodyEntry.body_spec _ _ _ CheckBody) as
           (first & bs & im' & rs & Blocks & _ & [_ PaidTarget] & _ & Image' & _ & _ & _ & _ & _ & _ & _ & _ & _ & Installed & _).
         assert (Nested : local_objects g <> [] -> SelectRuntime.nested md).
         { intro Has. exists (fn x),b,g,(binding_of rc d),args. split; [exact Member|]. split; [exact InBlock|].
           split; [exact (Steps.find_direct_in _ _ _ Find)|]. split; [exact Has|]. right. right. exists (Tmp q). exact (proj2 Both). }
         apply (Lift []). refine (SelectPromotedRun.invoke (SelectFileExit.local_result OutsideStep w ge) w md os a ge (FileRun a hs) c s v dst
           (fn x) last locals (b_label b) rest (b_jump b) cs m fuel (lowered x) rc d q n base aux args xs zs g first bs sz params out
           (eb_label eb) idx (Item i g pl ctx Entry) im' body Built Unique Spare PaidTarget
           Program Honest Ready Outside Origin Reached AtCall CallReplay Back' Live
           At Neg Member Older Plan Ctx Linked Depth PlainOnly SavedLocal Cells Home Q GlobalOk Buffered ValuesIn Slot (slot_range _ _ _ _ Safe) Word Small Pin Links Dynamic
           Strong Ok Find Obj' Blocks Types Ret Nested Var Sep Enough Room Y eq_refl eq_refl Listed Image' Lower Alloc Installed Cell Permit ReadBody
           InCode Setup Bound TailAt _ Exit (fun _ _ _ => eq_refl) (fun _ _ => eq_refl)).
         intros i' I. apply Open. split; [unfold ret in *; lia|exact (proj2 I)]. }
    refine (SelectGenericLocal.only_short (SelectFileExit.local_result OutsideStep w ge) w md os a ge hs c s v dst (fn x) last locals (b_label b) rest (b_jump b) cs m fuel (lowered x)
      rc (binding_of rc d) q n base aux args xs zs _ g sz params out (rep os md (finish_call []))
      Built Unique Honest Env Ready Reached Back' Live At Plan Ctx Linked Depth Q Checked Buffered ValuesIn Slot (slot_range _ _ _ _ Safe) Word Small
      Pin Links Dynamic Strong Ok Find Obj' Len Few FitsSize Room Setup Bound _).
    intros i I. apply Open. unfold ret. lia. }
  destruct Obj as [Obj|(_ & _ & Other)]; [|congruence].
  destruct Row as [Row|(_ & Missing & _)].
  2: { destruct ModeOfCall as [Dynamic|[_ Present]]; [|congruence].
       destruct (proj1 (proj2 (Links Dynamic)) _ _ _ _ _ _ _ Find Pin Obj) as [addr Present]. congruence. }
  rewrite Obj in Obj'. injection Obj' as <- _ _ _.
  set (pop := stack_bytes (stack_words g)).
  assert (Common : exists ctx, allocated_context (Abi.module_symbols md) g pl = Some ctx /\ fixed_target g ctx = true /\
    SelectFunctionGet.function_ok md n = true /\
    SelectDynamicForm.generic_inputs g = true /\
    (match fn_ret g with RVoid | RClass (W | L | P | Double) => true | _ => false end) = true /\
    ((List.length (fn_params g) <= List.length args)%nat -> SelectDynamicForm.private_inputs md g pl ctx = true) /\
    (if tag =? sig then fn_name g = n /\ List.length (fn_params g) = List.length args /\
      SelectResult.compatible_result (fn_ret g) (type_of rc d) /\
      pop = outgoing /\ (outgoing = 0 \/ outgoing + 16 + Z.max 0 (depth ctx) <= stack_slack) /\
      exists ys, indirect_call_conv g (binding_of rc d) args xs = Some (Converted ys None) /\
        Semantics.same_words (map fst (fn_params g)) (map SelectPacket.arg_class args) = true /\
        SelectGenericRead.adapted (fun lw cap => forall K ro,
          SelectRetained.active_demands w md c (at_inst (fn x) last locals cs (b_label b) (call::rest) (b_jump b) m fuel) v K ro ->
          SelectRuntime.home_lower w K m ro v lw cap) (fn_params g) ys zs
     else ((List.length args < List.length (fn_params g))%nat /\ 8 * Z.of_nat (List.length (fn_params g)) < 2147483648) \/
          ((List.length (fn_params g) <= 32)%nat /\ pop + 32 + Z.max 0 (depth ctx) <= stack_slack))).
  { destruct (tag =? sig).
    2: { destruct Spec as (ctx & Alloc & Empty & Ok & Kinds & Result & Fit & _).
         exists ctx. split; [exact Alloc|]. split; [exact Empty|]. split; [exact Ok|]. split; [exact Kinds|].
         split; [exact Result|]. destruct Fit as [Short|(Size & Room & Check)].
         - split; [intros; lia|now left].
         - split; [intros; exact Check|right; now split]. }
    destruct Spec as [Test Fit].
    destruct (SelectFastForm.callee_spec same_words os md ge _ _ _ _ (proj1 Env) Built Unique Test)
      as (g' & pl' & ctx & i & _ & Name & Find' & _ & _ & Empty & Lower' & Alloc & Params & Ret & _).
    rewrite Found in Find'. injection Find' as <-. rewrite Lower in Lower'. injection Lower' as <-.
    exists ctx. split; [exact Alloc|]. split; [exact Empty|]. split; [exact (proj1 (proj1 (andb_true_iff _ _) Test))|].
    assert (Enough : List.length (fn_params g) = List.length args).
    { pose proof (Forall2_length (SelectIndirectWords.kinds _ _ Params)) as Size. now rewrite !length_map in Size. }
    assert (Allowed : In (fn_ret g) [RVoid; RClass W; RClass L; RClass P; RClass Syntax.Single; RClass Double]).
    { destruct Ret as [->|[[-> _]|[-> _]]]; try (cbn; tauto).
      destruct d as [[[z|]|z]|[|] z|]; try contradiction; cbn [type_of lane_class SelectResult.result_type SelectCall.destination_type]; try destruct (temp_is_w rc z); cbn; tauto. }
    assert (Compatible : SelectImport.compatible_result (fn_ret g) (Abi.result_ret (binding_of rc d))).
    { replace (Abi.result_ret (binding_of rc d)) with (type_of rc d).
      - exact Ret.
      - destruct d as [[[z|]|z]|p' z|]; reflexivity. }
    destruct (SelectIndirectWords.fast_values _ _ _ _ _ _ _ _ g (binding_of rc d) Given Supported Allowed Compatible Params)
      as (ys & Conv & Sent).
    assert (Same : pop = outgoing) by exact (proj1 (SelectIndirectWords.matching_layout _ _ Params)).
    split.
    - unfold SelectDynamicForm.generic_inputs. clear -Sent. generalize dependent (fn_params g). intros ps D. induction D; cbn; auto.
      destruct H as [<-|[<-|[<-|[]]]]; exact IHD.
    - split.
      + destruct Ret as [->|[[-> _]|[-> _]]]; try reflexivity.
        destruct d as [[[z|]|z]|[|] z|]; try contradiction; cbn [type_of lane_class SelectResult.result_type SelectCall.destination_type]; try destruct (temp_is_w rc z); reflexivity.
      + assert (More : SelectDynamicForm.private_inputs md g pl ctx = true /\
          (outgoing = 0 \/ outgoing + 16 + Z.max 0 (depth ctx) <= stack_slack)).
        { destruct Fit as [Short|(ctx' & A & Room & Check)].
          - pose proof (SelectDirectPacket.short_packet _ Short) as Zero. fold outgoing in Zero.
            split; [|now left]. unfold SelectDynamicForm.private_inputs.
            assert (Few : stack_words g <= 0).
            { unfold pop,stack_bytes,sixteen in Same. destruct (Z_le_gt_dec (stack_words g) 0); [assumption|].
              assert (1 <= (stack_words g+1)/2) by (apply Z.div_le_lower_bound; lia). lia. }
            now rewrite (proj2 (Z.ltb_ge _ _) Few).
          - rewrite Alloc in A. injection A as <-. split; [exact Check|now right]. }
        split; [intros; exact (proj1 More)|]. refine (conj Name (conj Enough (conj Ret (conj Same (conj (proj2 More) _))))).
        exists ys. now repeat split. }
  destruct Common as (ctx & Alloc & Paid & Ok & Kinds & Result & CheckInputs & Fit).
  destruct (SelectDynamicEntry.body_target os md _ _ _ _ _ _ _ _ Built Unique Find Ok Obj Lower Alloc Kinds Result)
    as (Types & Ret & NoStack & i & Y & Listed & TargetLabel & Boundary).
  set (body := Item i g pl ctx SelectDriver.Entry) in *.
  set (target := impl_symbol tag (name_text n)) in *.
  assert (InCode : (start os body < List.length (output_lines os))%nat).
  { destruct Listed as [suffix File]. unfold head,allocated_head in File. rewrite File.
    cbn [body start index fn lowered context action]. rewrite !length_app. unfold rentry_lines. cbn [app List.length]. lia. }
  assert (NonVar : variadic_func g = false).
  { unfold Abi.public_object in Obj. destruct (Abi.adapter_return _); [|discriminate].
    destruct (variadic_func g); [discriminate|reflexivity]. }
  destruct (entry_spec _ _ _ (Entries _ _ _ _ Y NonVar)) as (first & bs & im & Blocks & _ & _ & Protocol & _ & Fixed & _ & _ & _ & _ & Image & Saves & TargetOrigin & TargetSlots & Inputs).
  set (image := match direct_image g pl ctx with Some actual => actual | None => im end).
  assert (CheckedImage : (List.length (fn_params g) <= List.length args)%nat ->
    direct_image g pl ctx = Some image /\ direct_check md g pl ctx image = true).
  { intros Enough. pose proof (CheckInputs Enough) as Check.
    unfold SelectDynamicForm.private_inputs in Check.
    destruct ((0 <? SelectHomes.stack_words g) && has_private_entry (entry_plan g pl)) eqn:Loads.
    - unfold image. destruct (direct_image _ _ _); [now split|discriminate].
    - assert (Same : direct_args md g = args_of g /\ shim_regs g Original (shim g pl ctx) = Some Original).
      { destruct (has_private_entry (entry_plan g pl)) eqn:H.
        + rewrite andb_true_r,Z.ltb_ge in Loads. specialize (NoStack Loads). split; [now apply register_args|].
          now rewrite (register_shim _ _ _ _ Fixed NoStack Lower H).
        + split; [|unfold shim; now rewrite H]. unfold direct_args,direct_mode,args_of. rewrite Lower,H.
          f_equal. rewrite <- (map_id (inputs g)) at 2. apply map_ext. intros []; reflexivity. }
      unfold final_image in Image. rewrite (proj2 Same) in Image. change (direct_image g pl ctx = Some im) in Image.
      unfold image. rewrite Image. split; [reflexivity|]. exact (unchanged_inputs md g pl ctx im (proj1 Same) Saves TargetOrigin TargetSlots Inputs). }
  set (inner := fun ys machine' => mkFunctionCall target g ys m machine').
  set (init := fun ys t => seed rt (inner ys t) image (allocated_placement g pl ctx) (direct_args md g) (bindings g ys)).
  assert (Load : (List.length (fn_params g) <= List.length args)%nat -> forall ys machine',
    SelectCall.packet_at g ys (direct_args md g) machine' -> loaded (lo_place lo g) (bindings g ys) (init ys machine')).
  { intros Enough ys machine' Args. set (env := World machine' m (fun _ => false) (fun _ => CNone)).
    pose proof (Args env eq_refl) as Fields.
    change (loaded (function_placement sy g) (bindings g ys) (init ys machine')).
    unfold function_placement,sy. rewrite Lower,Alloc. destruct (CheckedImage Enough) as [_ Check].
    unfold direct_check in Check. rewrite !andb_true_iff in Check.
    exact (seed_loaded rt (inner ys machine') image _ _ _ env (CallBounds (depth ctx + 24) (RSI :: RAX :: incoming_registers pl))
      eq_refl _ Fields (proj2 (proj2 (proj2 Check)))). }
  enough (Arrive : (List.length (fn_params g) <= List.length args)%nat -> forall ys pre' addr' pd,
    let t := push_address (SelectGenericStack.preload md g pre') addr' in
    let callers := (mkLFrame (fn x) last locals None (Exec (b_label b) rest (b_jump b)),pd)::cs in
    let next := entry_state g (init ys t) first callers m fuel in
    List.length ys = List.length (fn_params g) ->
    lstep ge lo (at_inst (fn x) last locals cs (b_label b) (call::rest) (b_jump b) m fuel) next ->
    backed c t -> SelectRetained.resident w md c next t -> incoming_frame w md os a c (inner ys t) callers fuel ->
    SelectCall.packet_at g ys (direct_args md g) t -> 8 <= stack (SelectGenericStack.preload md g pre') ->
    limit (call_machine c) - stack_slack <= stack t -> (0 < stack_words g -> stack t + 24 <= stack (call_machine c)) ->
    rep os md (finish_call []) c next (start os body) (push_address pre' addr')).
  { destruct (tag =? sig) eqn:TagMatch.
    - destruct Fit as (Name & Enough & ReturnType & Same & Room & ys & Conv & Match & Sent).
      refine (SelectIndirectLocal.invoke w md os a ge (SelectFileExit.local_result OutsideStep w ge) hs c s v
        (start os x + List.length guard)%nat (fn x) last locals (b_label b) rest (b_jump b) cs m fuel (lowered x) rc d q n base aux args xs ys zs
        g first bs (init ys) (start os body) target (rep os md (finish_call [])) Valid Honest Plain Reads Env Ready AtCall Back' Live At Neg
        Member Older Plan Ctx Linked Depth SavedLocal Cells Home Given Fits Q Checked Slot (slot_range _ _ _ _ Safe) Word Small Link _ Found ReturnType
        Conv Match Sent Blocks Fixed (fixed_paid g pl ctx Lower Alloc Paid) _ (Load ltac:(lia) ys) TargetLabel Boundary Suffix Window (fun mem t => ex_intro _ x (Site mem t)) Invoke
        ltac:(intros j J; fold guard lines in J; apply Inside; lia) _).
      + intros machine' Hist. destruct (SelectRuntime.linked_fast _ _ Honest _ _ _ Row) as (base' & generic & Pin' & _ & _ & Read').
        rewrite Pin in Pin'. injection Pin' as <-. split; [exact (proj1 (Read' _ _ Hist))|].
        exact (proj2 (proj2 (SelectFastTarget.fast_target os a w ge n base tag entry i g pl ctx machine' m Honest Hist Pin GlobalOk Found Name Row Listed TargetLabel))).
      + intros plan r L A. unfold sy in L,A. rewrite Lower in L. injection L as <-. rewrite Alloc in A. injection A as <-.
        fold outgoing. destruct Room as [Zero|Space].
        * destruct (item_facts _ _ Y) as (Index & Simple & _). cbn [body index fn] in Index,Simple. apply nth_error_In in Index.
          pose proof (proj2 (proj2 (SelectRuntime.ready_at _ _ _ Ready)) g (from_plan pl (rc_cx ctx))
            Index ltac:(unfold function_interface,selected_emitter; now rewrite Lower,Protocol,Alloc)) as Space.
          change (depth ctx + 8 + 16 <= limit (call_machine c)) in Space. lia.
        * destruct (SelectRuntime.ready_at _ _ _ Ready) as [[_ (spec & world & _ & _ & _ & Init & (_ & _ & _ & L & _) & _)] _].
          change (0 <= limit (initial world) - stack_slack) in L. rewrite <- Init in L. lia.
      + intros pre' addr' t next Step Back'' Roots' Incoming Args PushLow PacketLow PacketTop.
        refine (Arrive ltac:(lia) ys pre' addr' _ _ Step Back'' Roots' Incoming Args PushLow PacketLow _).
        * clear -Sent. induction Sent; cbn; congruence.
        * intros Positive. assert (1 <= (stack_words g+1)/2) by (apply Z.div_le_lower_bound; lia).
          fold t. fold outgoing in PacketTop. unfold pop,stack_bytes,sixteen in Same. lia.
    - destruct ModeOfCall as [Dynamic|[Same _]]; [|now rewrite Same,Z.eqb_refl in TagMatch].
      assert (Reserve : (List.length (fn_params g) <= List.length args)%nat ->
        forall plan r, Abi.lower_function sy g = Some plan -> allocated_context sy g plan = Some r ->
        pop + 32 + Z.max 0 (depth r) <= stack_slack).
      { intros Enough plan r L A. unfold sy in L,A. rewrite Lower in L. injection L as <-. rewrite Alloc in A. injection A as <-.
        destruct Fit as [Short|[_ Room]]; [lia|exact Room]. }
      refine (SelectGenericLocal.local_call (SelectFileExit.local_result OutsideStep w ge) w md os a ge hs c s v dst (fn x) last locals (b_label b) rest (b_jump b) cs m fuel (lowered x)
    rc d q n base aux args xs zs g first bs init (start os body) tag entry bytes ws res (eb_label eb) idx (rep os md (finish_call []))
    Built Unique Valid Honest Plain Reads Env Ready Reached AtCall Back' Live At Neg Member Older Plan Ctx Linked Depth SavedLocal Cells Home
    Q Checked Buffered ValuesIn Slot (slot_range _ _ _ _ Safe) Word Small Pin Links Dynamic Row Ok Find Obj (fixed_paid g pl ctx Lower Alloc Paid) Blocks Types Ret Len _ Reserve Load
    TargetLabel InCode Boundary Setup Bound TailAt Open Exit _).
      + destruct Fit as [Short|[CountG Room]]; [now left|right; split; [exact CountG|lia]].
      + intros Enough ys pre' addr' t next Size Step Back'' Roots' Incoming Args PushLow PacketLow PacketTop.
        exact (Arrive Enough ys pre' addr' _ Size Step Back'' Roots' Incoming Args PushLow PacketLow (fun _ => PacketTop)). }
  intros Enough ys pre' addr' pd t callers next Size Step Back'' Roots' Incoming Args PushLow PacketLow PacketTop.
  assert (Public : site os md body next (start os body)).
  { split; [exact Y|]. split; [reflexivity|]. split; [exact Listed|]. split; [reflexivity|now exists first,bs]. }
  split; [now exists body|].
  assert (EnterAt : forall act z, let y := Item i g pl ctx act in In y (items md) ->
    before_setup rt (inner ys t) Original z ->
    (act = PrivateEntry \/ (act = Entry /\ z = t /\ (has_private_entry (entry_plan g pl) = true -> stack_words g <= 0))) ->
    rel c next (start os y) z).
  { intros act z y MemberY Agree Kind. constructor; try assumption.
    - destruct AtCall as (ticks & start & initial & Negative & First & Path'). exists ticks,start,initial.
      split; [exact Negative|]. split; [exact First|eapply append_core; [exact Path'|now apply rt_step]].
    - exact (replay_one _ _ _ _ _ next Program Ready CallReplay Step eq_refl).
    - intros p' L. rewrite (proj1 (proj2 (proj1 Agree))). now apply Back''.
    - set (fr := Semantics.mkFrame g (bindings g ys) (SelectLocalStart.pending g) None (Enter (b_label first) None)).
      unfold next,entry_state. refine (arriving w md os a c (inner ys t) fr (init ys t) _ _ _ _ _ (Load Enough ys t Args) _ Incoming _).
      * exact (SelectCall.packet_frame_at _ _ _ _ Size Blocks Fixed).
      * destruct (CheckedImage Enough) as [Direct Check]. exists pl,ctx,image. split; [exact Lower|]. split; [exact Alloc|]. split; [exact Direct|now split].
      * exists y. split; [exact MemberY|]. split; [reflexivity|]. unfold y. destruct Kind as [->|[-> [-> Tiny]]]; [exact Agree|].
        split; [reflexivity|]. intros H. right. split; [discriminate|exact (register_shim _ _ _ _ Fixed (NoStack (Tiny H)) Lower H)].
    - pose proof Agree as [(B0 & M0 & _ & BP & _) _]. eapply register_roots; [exact Ready|exact Roots'| |exact B0|exact M0|exact BP].
      intros _ _; right. intros K' ro' _. apply (proj2 (SelectGenericStack.setup_roots rt (inner ys t) z w md K' _ ro' _ Agree)).
    - intro Has. assert (Nested : SelectRuntime.nested md).
      { exists (fn x),b,g,(binding_of rc d),args. split; [exact Member|]. split; [exact InBlock|].
        split; [exact (Steps.find_direct_in _ _ _ Find)|]. split; [exact Has|]. right. right. exists (Tmp q). exact (proj2 Both). }
      split; [intros _; exact (fixed_nested md g pl ctx Lower Alloc Paid Has Nested)|].
      split; [now right|discriminate].
    - exact (push_balance c saved cs m _ _ Spare (fun Off => conj (PlainOnly Off) (NoLocals (PlainOnly Off)))). }
  destruct ((0 <? stack_words g) && direct_mode md g) eqn:Loads.
  2: { left. assert (Eq : push_address pre' addr' = t) by (unfold t,SelectGenericStack.preload; now rewrite Loads).
       rewrite Eq. apply (EnterAt Entry t Y); [repeat split; reflexivity|]. right. split; [reflexivity|]. split; [reflexivity|].
       intro H. unfold direct_mode in Loads. now rewrite Lower,H,andb_true_r,Z.ltb_ge in Loads. }
  right. apply andb_true_iff in Loads as [Positive Mode]. apply Z.ltb_lt in Positive. specialize (PacketTop Positive).
  assert (Private : has_private_entry (entry_plan g pl) = true) by (unfold direct_mode in Mode; now rewrite Lower in Mode).
  destruct (item_facts _ _ Y) as (Index & Simple & _). cbn [body index fn] in Index,Simple.
  set (y := Item i g pl ctx PrivateEntry).
  assert (MemberY : In y (items md)).
  { apply item_origin. exists i,g,pl,ctx. repeat split; try assumption. right. apply in_or_app. left. rewrite Private. now left. }
  pose proof (SelectGenericStack.preload_fields md g pre') as (B0 & M0 & Other).
  assert (SP : stack (SelectGenericStack.preload md g pre') = stack pre') by (apply Other; discriminate).
  rewrite SP in PushLow. exists i,g,pl,ctx. split; [exact Public|]. split; [discriminate|]. split; [exact Fixed|].
  split; [exact Simple|]. split; [exact Private|]. split; [exact Positive|]. split.
  { exact Types. }
  split.
  - intros off' Offset. assert (Equal : stack (push_address pre' addr') = stack t).
    { unfold t. rewrite !SelectStack.pushed_stack; lia. }
    assert (Map : backed c (push_address pre' addr')).
    { intros p' L. change (mapped pre' p' = mapped (call_machine c) p'). rewrite <- M0. exact (Back'' p' L). }
    split; [lia|]. eapply SelectTrace.stack_word; [exact Ready|exact Map|lia|lia].
  - split; [split; [exact MemberY|]; split; [reflexivity|]; split; [exact Listed|]; split; [reflexivity|now exists first,bs]|].
    apply (EnterAt PrivateEntry _ MemberY); [exact (SelectGenericStack.shim_setup rt md g pre' addr' target ys m PushLow Positive Mode)|now left].
Qed.

End Calls.

(** ## Choosing the instruction proof

    The checker identifies which instructions the compiler can emit.
    Each family needs a proof that follows the same rules for calls
    as the program that will run the code. *)

(** These calls need facts about the file's links or the scope of
    their destinations beyond the ordinary direct call rule. *)
Definition linked_tests := [thunk_with borrowed enabled false false md;
  fam_free md; thunk_with borrowed false false true md; fam_fast md; SelectGetterForm.fam_get md].

(** Each row tells us how to run one family of instructions. If we
    teach the checker to accept another family without adding a row,
    Rocq can no longer compile [ordinary_item]. *)
Definition ordinary_tests : list (plan_item -> bool) :=
  [fam_entry; fam_body; fam_flight; SelectAdjust.fam_adjust; fam_copy;
   SelectAddress.fam_address; fam_jump; fam_branch; fam_phi; SelectConstPhi.fam_goto_phi;
   SelectCompare.fam_compare; SelectPredicate.fam_predicate; SelectExtend.fam_extend;
   SelectWiden.fam_widen; SelectArith.fam_add; SelectALU.fam_alu; SelectCount.fam_shift;
   SelectMemoryALU.fam_spill; SelectThree.fam_three; SelectStaged.fam_staged;
   SelectShortcut.fam_shortcut; SelectDivide.fam_divide; SelectChoice.family; SelectFloat.fam_float;
   SelectBinaryFloat.fam_binary_float; SelectSign.fam_sign; SelectParity.fam_parity;
   SelectTruncate.fam_truncate; SelectSpan.fam_span; SelectUnsigned.fam_unsigned;
   SelectRestore.fam_restore; SelectFence.fam_fence; SelectUnreachable.fam_unreachable;
   fam_fused; SelectPair.fam_pair checked_edge; SelectLoadForm.fam_load;
   SelectPointerForm.fam_pointer_load; SelectStoreForm.fam_store; SelectCasForm.fam_cas;
   SelectNullLoad.fam_null_load; SelectTouch.fam_touch; SelectLocalInit.fam_local; SelectLocalForm.fam_local_access;
   SelectClearForm.fam_clear; SelectClearForm.fam_variable; SelectClearForm.fam_atomic_store;
   SelectForwardForm.fam_forward; SelectPollStep.accepts; fam_call_for borrowed md] ++ linked_tests ++
  [SelectAllocForm.fam_alloc; SelectCursorForm.fam_snapshot;
   SelectCursorForm.fam_consume; fam_data].

Lemma ordinary_item x : family md x = true -> fam_silent x = false ->
  (fam_return x || fam_dynamic_for borrowed md x) = false ->
  exists test, In test ordinary_tests /\ test x = true.
Proof.
  intros H Silent Channel. apply orb_false_iff in Channel as [Return Dynamic].
  unfold family,family_with in H. rewrite Silent,Return,Dynamic,!orb_false_r in H.
  apply existsb_exists with (f:=fun test => test x).
  cbn [ordinary_tests linked_tests app existsb]. rewrite orb_false_r, !orb_assoc. exact H.
Qed.

Section Dispatch.
Context (mode : routing a) (allowed : function_call -> Prop).
Let current := inv_by w md os a ge borrowed mode.
Let execute := run_by mode (OutsideStep:=OutsideStep) FileCall.owned
  (SelectFileExit.file_result OutsideStep w ge) ge lo (cuts os md).

(** Each row must follow the caller's routing rules. The proof can
    use the caller's link facts and the IR path to this cut. *)
Definition row (test : plan_item -> bool) := forall x c l pc u,
  allowed c -> OpenLocated.open_reached OutsideStep md ge c l ->
  test x = true -> site os md x l pc -> cuts os md pc = true ->
  reaches mode c pc u -> current c l pc u -> execute (rep os md current) c false l pc u.

Lemma site_selected s c l x pc : SelectScope.confined OutsideStep md ge allowed s ->
  allowed c -> OpenLocated.open_reached OutsideStep md ge c l -> site os md x l pc -> s (fn x) = true.
Proof. intros Bound Allow Path [_ [<- _]]. exact (proj1 (Bound c l Allow Path)). Qed.

Lemma unreached_row s test : SelectScope.confined OutsideStep md ge allowed s ->
  (forall x, In x (items md) -> s (fn x) = true -> test x = false) -> row test.
Proof.
  intros Bound Absent x c l pc u Allow Path Pass Site.
  rewrite (Absent x (proj1 Site) (site_selected _ _ _ _ _ Bound Allow Path Site)) in Pass. discriminate.
Qed.

Lemma unrestricted : SelectScope.confined OutsideStep md ge allowed (fun _ => true).
Proof. intros c l _ _. split; [reflexivity|]. apply Forall_forall. reflexivity. Qed.

(** A module that never uses an instruction needs no proof of how
    the processor runs it. Every cut names an item in the module. *)
Lemma absent_row test : (forall x, In x (items md) -> test x = false) -> row test.
Proof.
  intro Absent. eapply unreached_row; [exact unrestricted|]. intros x Member _. exact (Absent x Member).
Qed.

(** For a concrete module, Rocq can try the test on every item. *)
Lemma absent_row_check test : existsb test (items md) = false -> row test.
Proof.
  intro Absent. apply absent_row. intros x Member. destruct (test x) eqn:Pass; [|reflexivity].
  assert (Found : existsb test (items md) = true) by (apply existsb_exists; now exists x).
  congruence.
Qed.

(** A selected function may share its file with a function that
    needs other rows. Only the selected items contribute tests. *)
Definition present_for (s : func -> bool) := filter (fun test =>
  existsb (fun x => s (fn x) && test x) (items md)) ordinary_tests.

Lemma complete_for s : SelectScope.confined OutsideStep md ge allowed s ->
  Forall row (present_for s) -> Forall row ordinary_tests.
Proof.
  rewrite !Forall_forall. intros Bound Present test Member.
  destruct (existsb (fun x => s (fn x) && test x) (items md)) eqn:Occurs.
  - apply Present. apply filter_In. now split.
  - eapply unreached_row; [exact Bound|]. intros x Here Active.
    destruct (test x) eqn:Pass; [|reflexivity]. exfalso. apply Bool.not_true_iff_false in Occurs.
    apply Occurs. apply existsb_exists. exists x. now rewrite Active,Pass.
Qed.

(** A caller that receives a pointer must save its second half before
    the next instruction can use it. We record the destination here. *)
Definition channel_row := forall x c l pc u,
  allowed c -> OpenLocated.open_reached OutsideStep md ge c l ->
  (fam_return x || fam_dynamic_for borrowed md x) = true -> site os md x l pc -> cuts os md pc = true ->
  reaches mode c pc u -> current c l pc u ->
  execute (rep os md (fun c l pc u => current c l pc u \/ bridge (services mode w md) c l pc u)) c false l pc u \/
  exists d, execute (rep os md (inv_at_by w md os a ge borrowed mode [d])) c false l pc u.

(** Every function can return. A client need only handle a return
    or an indirect call in a function that its entry can reach. *)
Definition channel_on (s : func -> bool) := forall x c l pc u,
  allowed c -> OpenLocated.open_reached OutsideStep md ge c l -> s (fn x) = true ->
  (fam_return x || fam_dynamic_for borrowed md x) = true -> site os md x l pc -> cuts os md pc = true ->
  reaches mode c pc u -> current c l pc u ->
  execute (rep os md (fun c l pc u => current c l pc u \/ bridge (services mode w md) c l pc u)) c false l pc u \/
  exists d, execute (rep os md (inv_at_by w md os a ge borrowed mode [d])) c false l pc u.

Lemma complete_channel s : SelectScope.confined OutsideStep md ge allowed s -> channel_on s -> channel_row.
Proof.
  intros Bound Channel x c l pc u Allow Path Test Site.
  exact (Channel x c l pc u Allow Path (site_selected _ _ _ _ _ Bound Allow Path Site) Test Site).
Qed.

Lemma checked_site_for s c l x pc : SelectScope.all_on family md s = true ->
  SelectScope.confined OutsideStep md ge allowed s -> allowed c ->
  OpenLocated.open_reached OutsideStep md ge c l -> site os md x l pc -> family md x = true.
Proof.
  intros Checks Bound Allow Path Site.
  exact (SelectScope.checked_on _ _ _ _ Checks (proj1 Site) (site_selected _ _ _ _ _ Bound Allow Path Site)).
Qed.

(** The public entry loads stack arguments into registers without changing
    the region table. The linked caller needs this fact to carry its
    allocation history to the private entry. *)
Lemma bridge_run {result : FileCall.exit_contract} c l pc u : bridge (services mode w md) c l pc u ->
  run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts os md)
    (region_post (lc_mem l) (rep os md current)) c false l pc u.
Proof.
  intros (i & f & pl & rc & (X & _ & List & Match) & _ & Fixed & _ & Private & Positive & Params & Slots & Y & State).
  set (x := Item i f pl rc Entry) in *. set (y := Item i f pl rc PrivateEntry) in *.
  destruct (lf_at (lc_frame l)) as [|name [pred|]|]; try contradiction. destruct Match as [-> _].
  destruct (item_facts _ _ X) as (_ & _ & Lower & _). cbn [x fn lowered] in Lower.
  pose proof (SelectBridge.shim_lines _ _ _ rc Fixed Lower Private Positive Params) as Lines.
  assert (Code : emitted x = shim f pl rc) by (cbn [x emitted action fn lowered context]; now rewrite Private).
  assert (Next : (start os x + List.length (shim f pl rc))%nat = start os y).
  { cbn [x y start index fn lowered context action]. rewrite !length_app. lia. }
  assert (Here : placed_at (output_lines os) (start os x) (shim f pl rc)).
  { cbn [x index fn lowered context] in List. destruct List as [tail File]. unfold head in File. change (allocated_head f pl rc) with
      (symbol_lines (entry_plan f pl) (rc_cx rc) ++ shim f pl rc ++ rentry_lines rc (entry_plan f pl)) in File.
    rewrite File, <- !app_assoc,app_assoc. apply placed_in_piece. }
  assert (No : resumes os md x = []) by (unfold resumes; rewrite Code,Lines; destruct (1 <? stack_words f)%Z; reflexivity).
  eapply SelectBridge.execute with (last:=start os y) (n:=stack_words f) (name:=private_label (cx_name (rc_cx rc))).
  - exact Slots.
  - now rewrite <- Lines.
  - now rewrite <- Lines.
  - rewrite <- Next. exact (straight _ _ X Code No).
  - exact (cut_member os md y _ (proj1 Y) (or_introl eq_refl)).
  - split; [reflexivity|]. split; [now exists y|exact State].
Qed.

(** Both drivers start at the same entry instruction. They differ in
    what they record about the memory as execution proceeds. *)
Lemma seed_entry s c pc : SelectScope.all_on family md s = true -> program_ok md ge ->
  SelectRuntime.ready w md c -> s (call_function c) = true -> returns_outside a c /\ services mode w md c ->
  label_pc (output_lines os) (call_label c) = Some pc ->
  exists fr st x, call_frame (call_function c) (call_arguments c) = Some fr /\
    loaded (lo_place lo (call_function c)) (fr_env fr) st /\ cuts os md pc = true /\
    site os md x (mkLConfig (placed fr st) [] (call_memory c) (-1)) pc /\ fam_silent x = false /\
    current c (mkLConfig (placed fr st) [] (call_memory c) (-1)) pc (call_machine c).
Proof.
  intros Checks Program Ready Selected Outside At.
  destruct (initial_item_on s c pc Checks Selected (SelectRuntime.ready_at _ _ _ Ready) At)
    as (i & pl & rc & world & Machine & _ & X & List & Ok & Start).
  destruct (entry_spec _ _ _ Ok) as (b & bs & im & Blocks & _ & Locals & _ & _ & Var & _ & _ & _ & _ & Image & _ & _ & _ & Params).
  pose proof (call_start _ _ _ _ _ (SelectRuntime.ready_at _ _ _ Ready) eq_refl Blocks Var) as Frame.
  set (fr := Semantics.mkFrame (call_function c) (bindings (call_function c) (call_arguments c)) (SelectLocalStart.pending (call_function c)) None (Enter (b_label b) None)).
  set (st := initial_store rt sy c (fr_env fr)).
  assert (Load : loaded (lo_place lo (call_function c)) (fr_env fr) st).
  { destruct (item_facts _ _ X) as (_ & _ & P & R & _). cbn [fn lowered context] in P,R.
    change (loaded (function_placement (Abi.module_symbols md) (call_function c)) (fr_env fr) st).
    unfold st,initial_store,sy,function_placement. rewrite P,R,Image.
    destruct (SelectRuntime.initial_packet _ _ _ Ready) as (K & ro & Packet).
    exact (seed_loaded rt c im _ _ _ _ (bounds (from_plan pl (rc_cx rc))) (eq_sym Machine) _
      (SelectRetained.public_pair _ _ _ _ _ (eq_sym Machine) Packet) Params). }
  exists fr,st,(Item i (call_function c) pl rc Entry). split; [exact Frame|]. split; [exact Load|].
  assert (Site : site os md (Item i (call_function c) pl rc Entry) (mkLConfig (placed fr st) [] (call_memory c) (-1)) pc).
  { split; [exact X|]. split; [reflexivity|]. split; [exact List|]. split; [exact Start|]. now exists b,bs. }
  destruct (seed_at_by w md os a ge borrowed mode c pc fr st (Item i (call_function c) pl rc Entry)
    Program Ready Outside At Frame Load eq_refl eq_refl Start Site)
    as (Cut & Point & State). exact (conj Cut (conj Site (conj eq_refl State))).
Qed.

(** Two instructions can start at the same address if the first
    emits no code. We advance the IR until we find the instruction
    that the processor will execute. *)
Theorem simulation_on_for s (admit : Syntax.module -> function_call -> Prop) (target : FileCall.exit_contract) :
  SelectScope.all_on family md s = true -> SelectScope.confined OutsideStep md ge allowed s ->
  (forall c why v o m, SelectFileExit.file_result OutsideStep w ge c why v o m -> target c why v o m) ->
  plain_module md -> no_dropped_reads md -> environment_of md rt ge -> SelectRuntime.honest w rt ->
  (forall c, admit md c -> SelectRuntime.ready w md c /\ allowed c /\ s (call_function c) = true) ->
  channel_row -> Forall row ordinary_tests ->
  family_by (OutsideStep:=OutsideStep) family admit FileCall.owned target md os a mode
    (services mode w md) ge (tracking OutsideStep md ge allowed (settled_by (services mode w md))).
Proof.
  intros Checks Bound Project Plain Keep Env Honest Policy Channels Rows.
  pose proof (SelectRuntime.linked_origins _ _ Honest) as Origins.
  constructor.
  - intros c pc Allowed Outside At. destruct (Policy c Allowed) as (Ready & Link & Selected).
    destruct (seed_entry s c pc Checks (conj Valid (conj Plain (conj Keep (environment_base _ _ _ Env)))) Ready Selected Outside At)
      as (fr & st & x & Frame & Load & Cut & Site & Active & State).
    exists fr,st,(-1). split; [exact Frame|]. split; [lia|]. split; [exact Load|]. split; [exact Cut|].
    split; [now exists x|]. split.
    + left. split; [exact State|]. now exists x.
    + split; [exact Link|]. exists (-1),(mkConfig fr [] (call_memory c) (-1)),(mkLConfig (placed fr st) [] (call_memory c) (-1)).
      split; [lia|]. split; [exists fr,st; auto|apply rt_refl].
  - intros _x c l pc u _ _ Cut Machine [Current [Link Actual]].
    eapply track_by; [exact Project| |exact Link|exact Actual].
    destruct Current as [[Inv [x [Site Active]]]|[[d Pending]|Bridge]].
    3: { eapply settle_by with (before:=rep os md current); [intros last j v _; apply (run_silent_by (services mode w md) Origins)|].
         apply (forget_regions mode). now apply bridge_run. }
    2: { eapply settle_by with (before:=rep os md current); [intros last j v _; apply (run_silent_by (services mode w md) Origins)|].
         apply (forget_regions mode). exact (finish_pointer_by w md os a ge borrowed mode c l pc u d Origins Pending). }
    destruct (fam_return x || fam_dynamic_for borrowed md x) eqn:Channel.
    { destruct (Channels x c l pc u Link Actual Channel Site Cut Machine Inv) as [Normal|[d Pair]].
      - eapply settle_by; [|exact Normal]. intros last j v _ [At [State|B]].
        + apply (run_silent_by (services mode w md) Origins). now split.
        + exists last. split; [apply rt_refl|]. split; [exact At|]. right. now right.
      - eapply settle_by; [|exact Pair]. intros last j v _ [At State]. exists last. split; [apply rt_refl|].
        split; [exact At|]. right. left. now exists d. }
    eapply settle_by with (before:=rep os md current); [intros last j v _; apply (run_silent_by (services mode w md) Origins)|].
    destruct (ordinary_item x (checked_site_for _ _ _ _ _ Checks Bound Link Actual Site) Active Channel) as (test & Member & Ok).
    exact (proj1 (Forall_forall _ _) Rows test Member x c l pc u Link Actual Ok Site Cut Machine Inv).
Qed.

Theorem simulation_by (All : all_in_family family md = true) (admit : Syntax.module -> function_call -> Prop) (target : FileCall.exit_contract) :
  (forall c why v o m, SelectFileExit.file_result OutsideStep w ge c why v o m -> target c why v o m) ->
  plain_module md -> no_dropped_reads md -> environment_of md rt ge -> SelectRuntime.honest w rt ->
  (forall c, admit md c -> SelectRuntime.ready w md c /\ allowed c) ->
  channel_row -> Forall row ordinary_tests ->
  family_by (OutsideStep:=OutsideStep) family admit FileCall.owned target md os a mode
    (services mode w md) ge (tracking OutsideStep md ge allowed (settled_by (services mode w md))).
Proof.
  intros Project Plain Keep Env Honest Policy.
  refine (simulation_on_for (fun _ => true) admit target _ unrestricted Project Plain Keep Env Honest _).
  - now rewrite SelectScope.all_functions.
  - intros c Admit. destruct (Policy c Admit). auto.
Qed.
End Dispatch.

(** A caller can change how it checks call destinations without
    repeating the proofs for the other instructions in the file. *)
Lemma file_rows allowed : plain_module md -> no_dropped_reads md -> environment_of md rt ge ->
  SelectRuntime.honest w rt -> row (FileRun a hs) allowed (fam_call_for borrowed md) ->
  Forall (row (FileRun a hs) allowed) linked_tests -> Forall (row (FileRun a hs) allowed) ordinary_tests.
Proof.
  intros Plain Keep Env Honest Direct Links.
  pose proof (SelectRuntime.linked_origins _ _ Honest) as Origins.
  unfold ordinary_tests. rewrite !Forall_app. split; [|split; [exact Links|]].
  all: repeat apply Forall_cons; [..|apply Forall_nil].
  all: try exact Direct.
    all: intros x c l pc u Allowed Actual H Site Cut Machine Inv.
    + apply (forget_regions (FileRun a hs)). exact (entry_run Honest x c l pc u H Site Cut Machine Inv).
    + apply (forget_regions (FileRun a hs)). exact (body_run Honest x c l pc u H Site Cut Machine Inv).
    + apply (forget_regions (FileRun a hs)). exact (flight_run Origins x c l pc u H Site Cut Machine Inv).
    + apply (forget_regions (FileRun a hs)). exact (SelectAdjust.run_adjust w md os a ge hs Valid Built Typed Origins x c l pc u H Site Cut Machine Inv).
    + apply (forget_regions (FileRun a hs)). exact (copy_run Origins x c l pc u H Site Cut Machine Inv).
    + apply (forget_regions (FileRun a hs)). exact (SelectAddress.run_address w md os a ge hs Valid Plain Keep Built Typed Origins x c l pc u H Site Cut Machine Inv).
    + apply (forget_regions (FileRun a hs)). exact (jump_run Plain Keep (environment_base _ _ _ Env) Origins x c l pc u H Site Cut Machine Inv).
    + apply (forget_regions (FileRun a hs)). exact (branch_run Plain Keep (environment_base _ _ _ Env) Honest x c l pc u H Site Cut Machine Inv).
    + apply (forget_regions (FileRun a hs)). exact (phi_run Origins Plain Keep (environment_base _ _ _ Env) x c l pc u H Site Cut Machine Inv).
    + apply (forget_regions (FileRun a hs)). exact (SelectConstPhi.run_goto_phi w md os a ge hs jump_start goto_local Valid Plain Keep
        (environment_base _ _ _ Env) Unique Built Origins x c l pc u H Site Cut Machine Inv).
    + apply (forget_regions (FileRun a hs)). exact (SelectCompare.run_compare w md os a ge hs Valid Plain Keep Built Typed Origins x c l pc u H Site Cut Machine Inv).
    + apply (forget_regions (FileRun a hs)). exact (SelectPredicate.run_predicate w md os a ge hs Valid Plain Keep Built Typed Origins x c l pc u H Site Cut Machine Inv).
    + apply (forget_regions (FileRun a hs)). exact (SelectExtend.run_extend w md os a ge hs Valid Plain Keep Built Typed Origins x c l pc u H Site Cut Machine Inv).
    + apply (forget_regions (FileRun a hs)). exact (SelectWiden.run_widen w md os a ge hs Valid Plain Keep Built Typed Origins x c l pc u H Site Cut Machine Inv).
    + apply (forget_regions (FileRun a hs)). exact (SelectArith.run_add w md os a ge hs Valid Plain Keep Built Typed Origins x c l pc u H Site Cut Machine Inv).
    + apply (forget_regions (FileRun a hs)). exact (SelectALU.run_alu w md os a ge hs Valid Plain Keep Built Typed Origins x c l pc u H Site Cut Machine Inv).
    + apply (forget_regions (FileRun a hs)). exact (SelectCount.run_shift w md os a ge hs Valid Plain Keep Built Typed Origins x c l pc u H Site Cut Machine Inv).
    + apply (forget_regions (FileRun a hs)). exact (SelectMemoryALU.run_spill w md os a ge hs Valid Plain Keep Built Typed Origins x c l pc u H Site Cut Machine Inv).
    + apply (forget_regions (FileRun a hs)). exact (SelectThree.run_three w md os a ge hs Valid Plain Keep Built Typed Origins x c l pc u H Site Cut Machine Inv).
    + apply (forget_regions (FileRun a hs)). exact (SelectStaged.run_staged w md os a ge hs Valid Plain Keep Built Typed Origins x c l pc u H Site Cut Machine Inv).
    + apply (forget_regions (FileRun a hs)). exact (SelectShortcut.run_shortcut w md os a ge hs Valid Plain Keep Built Typed Origins x c l pc u H Site Cut Machine Inv).
    + apply (forget_regions (FileRun a hs)). exact (SelectDivide.run_divide w md os a ge hs Valid Plain Keep Built Typed Origins x c l pc u H Site Cut Machine Inv).
    + apply (forget_regions (FileRun a hs)). exact (SelectChoice.run_by w md os a ge (FileRun a hs) Valid Plain Keep Built Typed Origins x c l pc u H Site Cut Machine Inv).
    + apply (forget_regions (FileRun a hs)). exact (SelectFloat.run_float w md os a ge hs Valid Plain Keep Built Typed Origins x c l pc u H Site Cut Machine Inv).
    + apply (forget_regions (FileRun a hs)). exact (SelectBinaryFloat.run_binary_float w md os a ge hs Valid Plain Keep Built Typed Origins x c l pc u H Site Cut Machine Inv).
    + apply (forget_regions (FileRun a hs)). exact (SelectSign.run_sign w md os a ge hs Valid Plain Keep Built Typed Origins x c l pc u H Site Cut Machine Inv).
    + apply (forget_regions (FileRun a hs)). exact (SelectParity.run_parity w md os a ge hs Valid Plain Keep Built Typed Origins x c l pc u H Site Cut Machine Inv).
    + apply (forget_regions (FileRun a hs)). exact (SelectTruncate.run_truncate w md os a ge hs Valid Plain Keep Built Typed Origins x c l pc u H Site Cut Machine Inv).
    + apply (forget_regions (FileRun a hs)). exact (SelectSpan.run_span w md os a ge hs Honest Valid Plain Keep Built Unique Typed x c l pc u H Site Cut Machine Inv).
    + apply (forget_regions (FileRun a hs)). exact (SelectUnsigned.run_unsigned w md os a ge hs Valid Plain Keep Built Unique Typed Origins x c l pc u H Site Cut Machine Inv).
    + apply (forget_regions (FileRun a hs)). exact (SelectRestore.run_restore w md os a ge hs Valid Plain Keep Built Unique Typed Origins x c l pc u H Site Cut Machine Inv).
    + apply (forget_regions (FileRun a hs)). exact (SelectFence.run_fence w md os a ge hs Built Origins x c l pc u H Site Cut Machine Inv).
    + apply (forget_regions (FileRun a hs)). exact (SelectUnreachable.run_unreachable w md os a ge (FileRun a hs) Built Unique x c l pc u H Site Cut Machine Inv).
    + apply (forget_regions (FileRun a hs)). exact (fused_run Plain Keep (environment_base _ _ _ Env) Honest x c l pc u H Site Cut Machine Inv).
    + apply (forget_regions (FileRun a hs)). exact (pair_run Plain Keep (environment_base _ _ _ Env) Honest x c l pc u H Site Cut Machine Inv).
    + apply (forget_regions (FileRun a hs)). exact (SelectLoad.load_run w md os a ge hs (SelectFileExit.failure OutsideStep w ge) Honest Valid Built Unique Typed x c l pc u H Site Cut Machine Inv).
    + apply (forget_regions (FileRun a hs)). exact (SelectPointerLoad.pointer_load_run w md os a ge hs (SelectFileExit.failure OutsideStep w ge) Honest Valid Built Unique Typed
        (fun y Y => origin_address y "c" Y (or_introl eq_refl)) x c l pc u H Site Cut Machine Inv).
    + apply (forget_regions (FileRun a hs)). exact (SelectStore.store_run w md os a ge hs (SelectFileExit.failure OutsideStep w ge) Honest Valid Built Unique Typed x c l pc u H Site Cut Machine Inv).
    + apply (forget_regions (FileRun a hs)). exact (SelectCas.cas_run w md os a ge hs (SelectFileExit.failure OutsideStep w ge) Honest Valid Built Unique Typed x c l pc u H Site Cut Machine Inv).
    + apply (forget_regions (FileRun a hs)). exact (SelectNullLoad.run_null_load_by (SelectFileExit.failure OutsideStep w ge) w md os a ge (FileRun a hs) Built Unique Typed x c l pc u H Site Cut Machine Inv).
    + apply (forget_regions (FileRun a hs)). exact (SelectTouch.run_touch (SelectFileExit.failure OutsideStep w ge) w md os a ge hs Honest Built Unique Typed x c l pc u H Site Cut Machine Inv).
    + exact (SelectLocalRun.run_local w md os a ge hs Built Origins x c l pc u H Site Cut Machine Inv).
    + apply (forget_regions (FileRun a hs)). exact (SelectLocalAccessRun.run_local_access w md os a ge hs Built Unique Typed Origins x c l pc u H Site Cut Machine Inv).
    + apply (forget_regions (FileRun a hs)). exact (SelectClear.clear_run w md os a ge hs (SelectFileExit.failure OutsideStep w ge) Honest Valid Built Unique Typed x c l pc u H Site Cut Machine Inv).
    + apply (forget_regions (FileRun a hs)). exact (SelectClear.variable_run w md os a ge hs (SelectFileExit.failure OutsideStep w ge) Honest Valid Built Unique Typed x c l pc u H Site Cut Machine Inv).
    + apply (forget_regions (FileRun a hs)). exact (SelectClear.atomic_store_run w md os a ge hs (SelectFileExit.failure OutsideStep w ge) Honest Valid Built Unique Typed x c l pc u H Site Cut Machine Inv).
    + apply (forget_regions (FileRun a hs)). exact (SelectForward.forward_run w md os a ge hs Valid Built Unique Typed Origins x c l pc u H Site Cut Machine Inv).
    + apply (forget_regions (FileRun a hs)). exact (polling Plain Keep (environment_base _ _ _ Env) Honest x c l pc u H Site Cut Machine Inv).
    + exact (SelectAllocRun.alloc_run w md os a ge (FileRun a hs) Honest Valid Built Unique x c l pc u H Site Cut Machine Inv).
    + apply (forget_regions (FileRun a hs)). exact (SelectSnapshot.snapshot_run w md os a ge hs Honest Built x c l pc u H Site Cut Machine Inv).
    + apply (forget_regions (FileRun a hs)). exact (SelectConsume.consume_run w md os a ge (FileRun a hs) Honest Built Unique x c l pc u H Site Cut Machine Inv).
    + exact (data_run_by (FileRun a hs) Honest x c l pc u Actual H Site Machine Inv).
Qed.

(** In a single file each row uses the file's schedule. The import
    contract supplies the facts about calls to outside functions. *)
Theorem simulation_for table s (admit : Syntax.module -> function_call -> Prop) (target : FileCall.exit_contract) :
  (forall x, In x (items md) -> s (fn x) = true -> fam_dynamic_for borrowed md x = true ->
    SelectImport.needs_dynamic md = true -> forall b, ~ SelectRuntime.outside_function w b) ->
  (enabled = true -> SelectLibrary.long_generic w) ->
  (borrowed = true -> forall x, In x (items md) -> s (fn x) = true ->
    thunk_with borrowed enabled false false md x || fam_dynamic_for borrowed md x = true ->
    OutsideStep = Flavours.flagged /\ forall c, admit md c -> SelectLibrarySite.initial ge c) ->
  SelectScope.closed_calls md s = true -> SelectScope.all_on family md s = true ->
  SelectScope.confined OutsideStep md ge (admit md) s ->
  (forall c why v o m, SelectFileExit.file_result OutsideStep w ge c why v o m -> target c why v o m) -> plain_module md -> no_dropped_reads md -> environment_of md rt ge -> SelectRuntime.honest w rt ->
  (forall c, admit md c -> SelectRuntime.ready w md c /\ s (call_function c) = true /\ SelectLibrary.open_links_on s enabled OutsideStep w table rt _ a md ge c) ->
  family_sound (OutsideStep:=OutsideStep) family admit FileCall.owned target
    (fun _ _ addr program c => SelectRuntime.sites_for w program c addr) md os a hs ge (tracking OutsideStep md ge (admit md) settled).
Proof.
  intros Registry Long Borrow Closed Checks Bound Project Plain Keep Env Honest Policy.
  pose proof (SelectRuntime.linked_origins _ _ Honest) as Origins.
  assert (Active : forall x c l pc, admit md c -> OpenLocated.open_reached OutsideStep md ge c l ->
    site os md x l pc -> s (fn x) = true).
  { intros x c l pc Allowed Actual Site.
    rewrite <- (proj1 (proj2 Site)). exact (proj1 (Bound c l Allowed Actual)). }
  assert (Calls : forall x c l pc, admit md c -> OpenLocated.open_reached OutsideStep md ge c l ->
    site os md x l pc -> SelectScope.outgoing md s (fn x)).
  { intros x c l pc Allowed Actual Site. apply (SelectScope.outgoing_at _ _ _ Closed (proj1 Site)).
    exact (Active _ _ _ _ Allowed Actual Site). }
  apply file_family.
  refine (simulation_on_for (FileRun a hs) (admit md) s admit target Checks Bound Project Plain Keep Env Honest _ _ _).
  - intros c Allowed. destruct (Policy c Allowed) as (Ready & Entry & _). auto.
  - intros x c l pc u Allowed Actual Channel Site Cut Machine Inv.
    apply orb_true_iff in Channel as [Return|Dynamic].
    2: { destruct (Policy c Allowed) as (_ & _ & _ & _ & [Local Account] & _).
         pose proof (fun B => Borrow B x (proj1 Site) (Active _ _ _ _ Allowed Actual Site) (proj2 (orb_true_iff _ _) (or_intror Dynamic))) as Here.
         refine (dynamic_run s Checks x c l pc u _ Env Honest (Calls _ _ _ _ Allowed Actual Site) Local Account (fun B => conj (proj1 (Here B)) (conj (proj2 (Here B) c Allowed) Actual)) Dynamic Site Cut Machine Inv).
         intros ord eb off op idx d p sig args size cells need results addr cap K m ro lw _ _ Needed _ Root z Eq. subst cap.
         destruct Root as [[[Native _]|(b & obj & _ & _ & _ & Bad & _)]|[(n & Bad & _)|[(b & _ & _ & Row & _)|(k & i & Bad & _)]]]; try discriminate.
         - inversion Native as [|id]; subst; destruct (ro id); discriminate.
         - destruct (ro b); discriminate.
         - exact (Registry x (proj1 Site) (Active _ _ _ _ Allowed Actual Site) Dynamic Needed b Row). }
    destruct (return_run Origins Valid Plain Keep (environment_base _ _ _ Env) x c l pc u Return Site Cut Machine Inv Actual)
      as [Normal|Pair]; [left|now right].
    eapply settle_by with (before:=rep os md rel); [|exact Normal].
    intros last j v _ [At State]. exists last. split; [apply rt_refl|]. split; [exact At|now left].
  - apply (file_rows _ Plain Keep Env Honest).
    2: repeat apply Forall_cons; [..|apply Forall_nil].
    all: intros x c l pc u Allowed Actual H Site Cut Machine Inv.
    + exact (call_run_by s Checks (FileRun a hs) Honest x c l pc u (Calls _ _ _ _ Allowed Actual Site) H Site Cut Machine Inv (file_stays a hs _)).
    + pose proof (fun B => Borrow B x (proj1 Site) (Active _ _ _ _ Allowed Actual Site) (proj2 (orb_true_iff _ _) (or_introl H))) as Here.
      exact (thunk_run s Checks table enabled false false Long Honest x c l pc u (Active _ _ _ _ Allowed Actual Site) (Calls _ _ _ _ Allowed Actual Site)
        (proj2 (proj2 (Policy c Allowed))) (fun _ _ B => conj (proj1 (Here B)) (conj (proj2 (Here B) c Allowed) Actual)) H Site Cut Machine Inv).
    + exact (thunk_run s Checks table enabled true false Long Honest x c l pc u (Active _ _ _ _ Allowed Actual Site) (Calls _ _ _ _ Allowed Actual Site)
        (proj2 (proj2 (Policy c Allowed))) ltac:(discriminate) H Site Cut Machine Inv).
    + exact (thunk_run s Checks table enabled false true Long Honest x c l pc u (Active _ _ _ _ Allowed Actual Site) (Calls _ _ _ _ Allowed Actual Site)
        (proj2 (proj2 (Policy c Allowed))) ltac:(discriminate) H Site Cut Machine Inv).
    + exact (fast_run_by s Checks (FileRun a hs) (fun _ _ _ => eq_refl) Env Honest x c l pc u (Calls _ _ _ _ Allowed Actual Site) H Site Cut Machine Inv).
    + destruct (Policy c Allowed) as (_ & _ & [Rows Direct] & _ & _ & _ & _ & Weak).
      apply (forget_regions (FileRun a hs)).
      refine (SelectGetterRun.getter_run w md os a ge hs Honest Valid Built Unique Env Weak _
        (fun y Y => origin_address y "c" Y (or_introl eq_refl)) x c l pc u H Site Cut Machine Inv).
      intros n [Value|Outside].
      { intros _ b. exact (proj2 (proj2 Weak) n b Value). }
      destruct (proj1 Outside) as (f & block & d & args & F & B & I).
      destruct (Direct n f block d args Outside F B I) as (b & sig & Row & _).
      exact (proj1 (proj2 (proj2 (proj2 (Rows n b Row))))).
Qed.
End Simulation.

Definition family := family_for false.

(** When a function returns a block of data, the caller reads the byte
    count from a register and the data from the thread's call buffers.
    The proof does not yet cover functions that return fixed tuples in a buffer. *)
Lemma no_buffer_on md s f pl : SelectScope.all_on family md s = true -> In (IFunc f) md -> s f = true ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> pl_return pl = Plan.Registers.
Proof.
  intros Checks Member Active Plan. apply In_nth_error in Member as [i Index].
  destruct (SelectScope.selected_piece _ _ _ _ _ Checks Index Active) as (xs & All & _).
  cbn [items_of] in All. destruct (setjmp_func f) eqn:Plain; [discriminate|].
  rewrite Plan in All. destruct (allocated_context _ _ _) as [rc|] eqn:Ctx; [|discriminate].
  assert (X : In (Item i f pl rc Entry) (items md)).
  { apply item_origin. exists i,f,pl,rc. repeat split; try assumption. now left. }
  destruct (entry_forms md false false _ _ _ _ _ (SelectScope.checked_on _ _ _ _ Checks X Active) (or_introl eq_refl)) as [Fixed|Body].
  - destruct (entry_spec _ _ _ Fixed) as (b & bs & im & _ & _ & _ & Reg & _). exact Reg.
  - destruct (SelectBodyEntry.body_spec _ _ _ Body) as (_ & _ & _ & _ & _ & _ & _ & Reg & _). exact Reg.
Qed.


Lemma no_buffer md f pl : covered family md -> In (IFunc f) md ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> pl_return pl = Plan.Registers.
Proof.
  intros (_ & _ & All) Member. apply (no_buffer_on md (fun _ => true) f pl); auto.
  now rewrite SelectScope.all_functions.
Qed.

(** The entry conditions give the IR its initial argument bounds.
    Typing along the original run then constrains only live operands,
    leaving dead names free to share a register with the result. *)
Definition sites w rt code (a : addresses rt code) md c := SelectRuntime.sites_for w md c a.

(** A legacy link describes every callable function by name. A file that
    dispatches through unknown pointers needs a registry without unnamed
    functions. Static calls do not inspect that registry. *)
Definition dispatch_closed w md := SelectImport.needs_dynamic md = true ->
  forall b, ~ SelectRuntime.outside_function w b.

Section Application.
Context (OutsideStep : OpenIR.effect).

Lemma sound_for w table md (admit : Syntax.module -> function_call -> Prop) (target : FileCall.exit_contract)
    (links : forall rt code, addresses rt code -> Syntax.module -> genv -> Prop) :
  dispatch_closed w md ->
  (forall rt code (a : addresses rt code) ge, links rt code a md ge ->
    (forall c, admit md c -> SelectRuntime.ready w md c /\ SelectLibrary.open_links OutsideStep w table rt code a md ge c) /\
    forall c why v o m, SelectFileExit.file_result OutsideStep w ge c why v o m -> target c why v o m) ->
  SelectDriver.sound (OutsideStep:=OutsideStep) family (SelectRuntime.honest w) admit
    FileCall.owned target links (sites w) md.
Proof.
  intros Registry Policy os rt a hs ge Valid Covered Built Unique Env Honest Link.
  apply SelectScope.whole in Covered as (Plain & Reads & Closed & All).
  destruct (Policy _ _ a ge Link) as [Imports Project].
  exists (tracking OutsideStep md ge (admit md) (settled w md os a ge false)).
  refine (simulation_for w md os a ge hs false false Built Unique _ Valid table _ admit target (fun _ _ _ _ => Registry) ltac:(discriminate) ltac:(discriminate) Closed All
    (unrestricted md ge (admit md)) Project Plain Reads Env Honest _).
  2: { intros c Allowed. destruct (Imports c Allowed). auto. }
  intros c l Ready (fuel & init & first & Neg & Start & Reach).
  destruct Env as [Env _].
  exact (SelectTyped.open_operands md ge _ _ _ _ _ _ Valid Plain Reads (proj1 Env)
    (proj1 (proj1 (SelectRuntime.ready_at _ _ _ Ready))) Start
    (SelectTyped.typed_call w md Valid ge c fuel init first Env Ready Neg Start) l Reach).
Qed.

Theorem sound w table md : dispatch_closed w md -> SelectDriver.sound family (SelectRuntime.honest w) (SelectRuntime.ready w)
  FileCall.owned (FileCall.result (SelectRuntime.function_lower w)) (SelectLibrary.links OutsideStep w table) (sites w) md.
Proof.
  intro Registry. apply (sound_for w table); [exact Registry|]. intros rt code a ge Link. split; [intros c Ready; split; [exact Ready|now apply SelectLibrary.open_closed]|].
  intros c why v o m [Result _]. exact Result.
Qed.

(** A caller chooses the environment before it runs the file. We keep
    that environment fixed so the returned execution uses the same
    imports as the caller. *)
Definition at_entry_call w origin md c := SelectRuntime.ready w md c /\ c = origin.
Definition linked_at w table ge origin rt code (a : addresses rt code) md env :=
  env = ge /\ SelectLibrary.open_links OutsideStep w table rt code a md env origin.

Theorem file_outcomes w table ge origin md code : dispatch_closed w md -> validated md -> covered family md -> compiles_to_amd64 md code ->
  preserves_outcomes OutsideStep (SelectRuntime.honest w) (at_entry_call w origin) (SelectFileExit.file_result OutsideStep w ge)
    (linked_at w table ge origin) (sites w) md code.
Proof.
  intros Registry V C. refine (partial_correctness OutsideStep (fun p => dispatch_closed w p /\ covered family p) (SelectRuntime.honest w) (at_entry_call w origin)
    FileCall.owned (SelectFileExit.file_result OutsideStep w ge) (linked_at w table ge origin) (sites w)
    (fun _ H => conj (proj1 (proj2 H)) (proj1 (proj2 (proj2 H))))
    (fun p asm rt a hs env Valid H => driver _ _ _ _ _ _ _ p (sound_for w table p _ _ _ (proj1 H) _) asm rt a hs env Valid (proj2 H)) md code V (conj Registry C)).
  intros runtime assembly addresses environment [-> Link]. split; [intros c [Ready ->]; now split|auto].
Qed.

Theorem safe w table md code : dispatch_closed w md -> validated md -> covered family md -> compiles_to_amd64 md code ->
  memory_safe OutsideStep (SelectRuntime.honest w) (SelectRuntime.ready w) FileCall.owned (SelectLibrary.links OutsideStep w table) (sites w) md code.
Proof.
  intros Registry V C. exact (GIMSO OutsideStep (fun p => dispatch_closed w p /\ covered family p) (SelectRuntime.honest w) (SelectRuntime.ready w)
    FileCall.owned (FileCall.result (SelectRuntime.function_lower w)) (SelectLibrary.links OutsideStep w table) (sites w)
    (fun _ H => conj (proj1 (proj2 H)) (proj1 (proj2 (proj2 H))))
    (fun p asm rt a hs env Valid H => driver _ _ _ _ _ _ _ p (sound w table p (proj1 H)) asm rt a hs env Valid (proj2 H)) md code V (conj Registry C)).
Qed.

(** When the IR returns a function pointer, the processor must return
    the lower that the caller's table assigns to that same function. *)
Theorem outcomes w table md code : dispatch_closed w md -> validated md -> covered family md -> compiles_to_amd64 md code ->
  preserves_outcomes OutsideStep (SelectRuntime.honest w) (SelectRuntime.ready w) (FileCall.result (SelectRuntime.function_lower w))
    (SelectLibrary.links OutsideStep w table) (sites w) md code.
Proof.
  intros Registry V C. exact (partial_correctness OutsideStep (fun p => dispatch_closed w p /\ covered family p) (SelectRuntime.honest w) (SelectRuntime.ready w)
    FileCall.owned (FileCall.result (SelectRuntime.function_lower w)) (SelectLibrary.links OutsideStep w table) (sites w)
    (fun _ H => conj (proj1 (proj2 H)) (proj1 (proj2 (proj2 H))))
    (fun p asm rt a hs env Valid H => driver _ _ _ _ _ _ _ p (sound w table p (proj1 H)) asm rt a hs env Valid (proj2 H)) md code V (conj Registry C)).
Qed.

(** The set of functions may depend on the entry. The caller supplies
    the set, and the checker verifies both the calls and the items. *)
Definition covered_at_for enabled md f := exists s : func -> bool, s f = true /\ SelectScope.covered_on (family_for enabled) md s.
Definition covered_at := covered_at_for false.

Lemma entry_allocates md f : covered_at md f -> plain_module md /\ no_dropped_reads md.
Proof. intros (s & _ & Plain & Reads & _). now split. Qed.

Lemma selection_with (s : func -> bool) borrowed enabled w table (Long : enabled = true -> SelectLibrary.long_generic w)
    (ready : Syntax.module -> function_call -> Prop) md code rt (a : line_addresses rt code) hs ge f :
  (forall x, In x (items md) -> s (fn x) = true -> fam_dynamic_for borrowed md x = true -> dispatch_closed w md) ->
  (forall c, ready md c -> SelectRuntime.ready w md c) ->
  (borrowed = true -> forall x, In x (items md) -> s (fn x) = true ->
    thunk_with borrowed enabled false false md x || fam_dynamic_for borrowed md x = true ->
    OutsideStep = Flavours.flagged /\ forall c, ready md c -> SelectLibrarySite.initial ge c) ->
  validated md -> In (IFunc f) md -> s f = true /\ SelectScope.covered_on (family_with borrowed enabled) md s -> compiles_to_amd64 md code ->
  environment_of md rt ge -> SelectRuntime.honest w rt -> SelectLibrary.links_on_for s enabled OutsideStep w table rt code a md ge ->
  inhabited (SelectFile.selected (OutsideStep:=OutsideStep) (fun c => from_entry ready f md c /\
    returns_outside a c /\ sites w rt code a md c) FileCall.owned (FileCall.result (SelectRuntime.function_lower w))
    a hs ge (layout_of md)).
Proof.
  intros Registry BaseReady Borrow Valid Member (Active & Plain & Reads & Closed & Checks) (os & Built & -> & Unique) Env Honest Link.
  set (admit := from_entry ready f).
  assert (Bound : SelectScope.confined OutsideStep md ge (admit md) s).
  { apply SelectScope.reached_inside; [exact (proj1 (environment_base _ _ _ Env))|exact Closed|].
    intros c [_ ->]. now split. }
  refine (drive (family_with borrowed enabled) admit FileCall.owned (FileCall.result (SelectRuntime.function_lower w)) (sites w)
    md os rt a hs ge (tracking OutsideStep md ge (admit md) (settled w md os a ge borrowed)) _ _).
  - refine (simulation_for w md os a ge hs borrowed enabled Built Unique _ Valid table s admit _ Registry Long _ Closed Checks Bound _ Plain Reads Env Honest _).
    + intros c l Ready (fuel & init & first & Neg & Start & Reach). destruct Env as [Base _].
      exact (SelectTyped.open_operands md ge _ _ _ _ _ _ Valid Plain Reads (proj1 Base)
        (proj1 (proj1 (SelectRuntime.ready_at _ _ _ Ready))) Start
        (SelectTyped.typed_call w md Valid ge c fuel init first Base Ready Neg Start) l Reach).
    + intros B x X On Test. destruct (Borrow B x X On Test) as [E Init]. split; [exact E|]. intros c [Ready _]. now apply Init.
    + intros c why v o m [Result _]. exact Result.
    + intros c [Ready Eq]. split; [now apply BaseReady|]. split; [now rewrite Eq|now apply SelectLibrary.open_closed_on].
  - intros x c l pc u Site [_ [Allowed Path]]. exact (checked_site_for _ _ _ borrowed enabled _ _ _ _ _ _ Checks Bound Allowed Path Site).
Qed.

Lemma selection_entry_on (s : func -> bool) enabled w table (Long : enabled = true -> SelectLibrary.long_generic w) md code rt (a : line_addresses rt code) hs ge f :
  dispatch_closed w md ->
  validated md -> In (IFunc f) md -> s f = true /\ SelectScope.covered_on (family_for enabled) md s -> compiles_to_amd64 md code ->
  environment_of md rt ge -> SelectRuntime.honest w rt -> SelectLibrary.links_on_for s enabled OutsideStep w table rt code a md ge ->
  inhabited (SelectFile.selected (OutsideStep:=OutsideStep) (fun c => from_entry (SelectRuntime.ready w) f md c /\
    returns_outside a c /\ sites w rt code a md c) FileCall.owned (FileCall.result (SelectRuntime.function_lower w))
    a hs ge (layout_of md)).
Proof.
  intro Registry. exact (selection_with s false enabled w table Long (SelectRuntime.ready w) md code rt a hs ge f (fun _ _ _ _ => Registry)
    (fun _ H => H) ltac:(discriminate)).
Qed.

(** The same set of functions governs instruction selection and the
    transfers through generic entries. A call through an unknown
    pointer brings every local definition into that set. *)
Theorem safe_scoped_entry w table md code f (s : func -> bool) :
  dispatch_closed w md ->
  validated md -> In (IFunc f) md -> s f = true -> SelectScope.covered_on family md s ->
  compiles_to_amd64 md code -> memory_safe OutsideStep (SelectRuntime.honest w)
    (from_entry (SelectRuntime.ready w) f) FileCall.owned (SelectLibrary.links_on s OutsideStep w table) (sites w) md code.
Proof.
  intros Registry Valid Member Active Checks.
  refine (GIMSO_entry OutsideStep (fun program g => dispatch_closed w program /\ s g = true /\ SelectScope.covered_on family program s)
    (SelectRuntime.honest w) (SelectRuntime.ready w) FileCall.owned (FileCall.result (SelectRuntime.function_lower w))
    (SelectLibrary.links_on s OutsideStep w table) (sites w) _
    (fun p asm rt a hs env g V M H => selection_entry_on s false w table ltac:(discriminate) p asm rt a hs env g (proj1 H) V M (proj2 H)) md code f Valid Member (conj Registry (conj Active Checks))).
  intros program g (_ & _ & Plain & Reads & _). now split.
Qed.

(** A long call uses the generic entry even when the provider also
    offers a fast entry. We check the transfer in the caller's scope
    and exclude the reserved signature across the whole link. *)
Theorem safe_scoped_long_entry w table md code f (s : func -> bool) : dispatch_closed w md -> SelectLibrary.long_generic w ->
  validated md -> In (IFunc f) md -> s f = true -> SelectScope.covered_on (family_for true) md s ->
  compiles_to_amd64 md code -> memory_safe OutsideStep (SelectRuntime.honest w)
    (from_entry (SelectRuntime.ready w) f) FileCall.owned (SelectLibrary.links_on_for s true OutsideStep w table) (sites w) md code.
Proof.
  intros Registry Long Valid Member Active Checks.
  refine (GIMSO_entry OutsideStep (fun program g => dispatch_closed w program /\ s g = true /\ SelectScope.covered_on (family_for true) program s)
    (SelectRuntime.honest w) (SelectRuntime.ready w) FileCall.owned (FileCall.result (SelectRuntime.function_lower w))
    (SelectLibrary.links_on_for s true OutsideStep w table) (sites w) _
    (fun p asm rt a hs env g V M H => selection_entry_on s true w table (fun _ => Long) p asm rt a hs env g (proj1 H) V M (proj2 H)) md code f Valid Member (conj Registry (conj Active Checks))).
  intros program g (_ & _ & Plain & Reads & _). now split.
Qed.

Lemma selection_entry_for enabled w table (Long : enabled = true -> SelectLibrary.long_generic w) md code rt (a : line_addresses rt code) hs ge f :
  dispatch_closed w md ->
  validated md -> In (IFunc f) md -> covered_at_for enabled md f -> compiles_to_amd64 md code ->
  environment_of md rt ge -> SelectRuntime.honest w rt -> SelectLibrary.links_for enabled OutsideStep w table rt code a md ge ->
  inhabited (SelectFile.selected (OutsideStep:=OutsideStep) (fun c => from_entry (SelectRuntime.ready w) f md c /\
    returns_outside a c /\ sites w rt code a md c) FileCall.owned (FileCall.result (SelectRuntime.function_lower w))
    a hs ge (layout_of md)).
Proof.
  intros Registry Valid Member [s Active] Built Env Honest Link.
  exact (selection_entry_on s enabled w table Long md code rt a hs ge f Registry Valid Member Active Built Env Honest
    (SelectLibrary.restrict_links s enabled _ _ _ _ _ _ _ _ Link)).
Qed.

Lemma selection_entry w table md code rt (a : line_addresses rt code) hs ge f :
  dispatch_closed w md ->
  validated md -> In (IFunc f) md -> covered_at md f -> compiles_to_amd64 md code ->
  environment_of md rt ge -> SelectRuntime.honest w rt -> SelectLibrary.links OutsideStep w table rt code a md ge ->
  inhabited (SelectFile.selected (OutsideStep:=OutsideStep) (fun c => from_entry (SelectRuntime.ready w) f md c /\
    returns_outside a c /\ sites w rt code a md c) FileCall.owned (FileCall.result (SelectRuntime.function_lower w))
    a hs ge (layout_of md)).
Proof. exact (selection_entry_for false w table ltac:(discriminate) md code rt a hs ge f). Qed.

(** The ordinary [safe_entry] excludes long calls. [safe_long_entry]
    is an instance of [GIMSO_entry] that covers them. Its checker
    follows the thunk straight into the generic entry.

    The link must satisfy [long_generic]: no fast entry may use the
    signature word reserved for long calls. The table describes every
    direct import in the file, so we check the whole link. Even an
    entry that never reaches a long call can use this proof. *)
Theorem safe_long_entry w table md code f : dispatch_closed w md -> SelectLibrary.long_generic w ->
  validated md -> In (IFunc f) md -> covered_at_for true md f -> compiles_to_amd64 md code ->
  memory_safe OutsideStep (SelectRuntime.honest w) (from_entry (SelectRuntime.ready w) f)
    FileCall.owned (SelectLibrary.links_for true OutsideStep w table) (sites w) md code.
Proof.
  intros Registry Long V M [s [Active Checks]] Built rt a ge c pc v Honest Env Link.
  exact (safe_scoped_long_entry w table md code f s Registry Long V M Active Checks Built rt a ge c pc v Honest Env
    (SelectLibrary.restrict_links s true _ _ _ _ _ _ _ _ Link)).
Qed.

Theorem safe_entry w table md code f : dispatch_closed w md -> validated md -> In (IFunc f) md -> covered_at md f ->
  compiles_to_amd64 md code -> memory_safe OutsideStep (SelectRuntime.honest w)
    (from_entry (SelectRuntime.ready w) f) FileCall.owned (SelectLibrary.links OutsideStep w table) (sites w) md code.
Proof.
  intros Registry Valid Member (s & Active & Checks) Built rt a ge c pc v Honest Env Link.
  exact (safe_scoped_entry w table md code f s Registry Valid Member Active Checks Built rt a ge c pc v Honest Env
    (SelectLibrary.links_imply_links_on s _ _ _ _ _ _ _ _ Link)).
Qed.

Theorem outcomes_entry w table md code f : dispatch_closed w md -> validated md -> In (IFunc f) md -> covered_at md f ->
  compiles_to_amd64 md code -> preserves_outcomes OutsideStep (SelectRuntime.honest w)
    (from_entry (SelectRuntime.ready w) f) (FileCall.result (SelectRuntime.function_lower w))
    (SelectLibrary.links OutsideStep w table) (sites w) md code.
Proof.
  intros Registry V M C. exact (partial_correctness_entry OutsideStep (fun p g => dispatch_closed w p /\ covered_at p g) (SelectRuntime.honest w) (SelectRuntime.ready w) FileCall.owned
    (FileCall.result (SelectRuntime.function_lower w)) (SelectLibrary.links OutsideStep w table) (sites w)
    (fun p g H => entry_allocates p g (proj2 H)) (fun p asm rt a hs env g Valid Member H => selection_entry w table p asm rt a hs env g (proj1 H) Valid Member (proj2 H)) md code f V M (conj Registry C)).
Qed.
End Application.

(** A caller may keep local objects while a named library function runs.
    We use the same environment to check the initial pointers and to
    interpret each outside call. The ordinary entry theorems do not
    require these checks. *)
Section LibraryEntry.
Context (ge : genv) (w : SelectRuntime.world) (table : SelectImport.imports).

Lemma selection_library (s : func -> bool) md code rt (a : line_addresses rt code) hs env f :
  dispatch_closed w md ->
  validated md -> In (IFunc f) md -> s f = true /\ SelectScope.covered_on (family_with true false) md s ->
  compiles_to_amd64 md code -> environment_of md rt env -> SelectRuntime.honest w rt ->
  SelectLibrarySite.links ge s w table rt code a md env ->
  inhabited (SelectFile.selected (OutsideStep:=Flavours.flagged) (fun c => from_entry (SelectLibrarySite.caller_ready ge w) f md c /\
    returns_outside a c /\ sites w rt code a md c) FileCall.owned (FileCall.result (SelectRuntime.function_lower w))
    a hs env (layout_of md)).
Proof.
  intros Registry Valid Member Checks Built Env Honest [-> Link].
  exact (selection_with Flavours.flagged s true false w table ltac:(discriminate) (SelectLibrarySite.caller_ready ge w)
    md code rt a hs ge f (fun _ _ _ _ => Registry) (fun _ H => proj1 H) (fun _ _ _ _ _ => conj eq_refl (fun _ H => proj2 H)) Valid Member Checks Built Env Honest Link).
Qed.

Theorem safe_library_entry md code f (s : func -> bool) :
  dispatch_closed w md ->
  validated md -> In (IFunc f) md -> s f = true -> SelectScope.covered_on (family_with true false) md s ->
  compiles_to_amd64 md code -> memory_safe Flavours.flagged (SelectRuntime.honest w)
    (from_entry (SelectLibrarySite.caller_ready ge w) f) FileCall.owned (SelectLibrarySite.links ge s w table) (sites w) md code.
Proof.
  intros Registry Valid Member Active Checks.
  refine (GIMSO_entry Flavours.flagged (fun program g => dispatch_closed w program /\ s g = true /\ SelectScope.covered_on (family_with true false) program s)
    (SelectRuntime.honest w) (SelectLibrarySite.caller_ready ge w) FileCall.owned (FileCall.result (SelectRuntime.function_lower w))
    (SelectLibrarySite.links ge s w table) (sites w) _ (fun p asm rt a hs env g V M H => selection_library s p asm rt a hs env g (proj1 H) V M (proj2 H)) md code f Valid Member (conj Registry (conj Active Checks))).
  intros program g (_ & _ & Plain & Reads & _). now split.
Qed.

Theorem outcomes_library_entry md code f (s : func -> bool) :
  dispatch_closed w md ->
  validated md -> In (IFunc f) md -> s f = true -> SelectScope.covered_on (family_with true false) md s ->
  compiles_to_amd64 md code -> preserves_outcomes Flavours.flagged (SelectRuntime.honest w)
    (from_entry (SelectLibrarySite.caller_ready ge w) f) (FileCall.result (SelectRuntime.function_lower w))
    (SelectLibrarySite.links ge s w table) (sites w) md code.
Proof.
  intros Registry Valid Member Active Checks.
  refine (partial_correctness_entry Flavours.flagged (fun program g => dispatch_closed w program /\ s g = true /\ SelectScope.covered_on (family_with true false) program s)
    (SelectRuntime.honest w) (SelectLibrarySite.caller_ready ge w) FileCall.owned (FileCall.result (SelectRuntime.function_lower w))
    (SelectLibrarySite.links ge s w table) (sites w) _ (fun p asm rt a hs env g V M H => selection_library s p asm rt a hs env g (proj1 H) V M (proj2 H)) md code f Valid Member (conj Registry (conj Active Checks))).
  intros program g (_ & _ & Plain & Reads & _). now split.
Qed.
End LibraryEntry.
(** A caller can keep a local while another function runs. If the
    callee can call outside the file, an outside function could hold
    a [[capability]] naming a future local. The opt-in theorem uses
    [Flavours.flagged], [SelectLibrary.links_on] and [caller_ready],
    which adds [SelectLibrarySite.initial] to [SelectRuntime.ready].

    The plain theorem needs no such assumption. It checks a set of
    functions that contains the entry and its callees. It rules out
    library calls and calls through unknown pointers in that set.
    The old drivers still reject calls that suspend a caller with
    locals. An outside call does not push a compiled frame. *)
Definition plain_caller_family md x := family_with true false md x &&
  negb (thunk_with true false false false md x || fam_dynamic_for true md x).

Lemma selection_plain_caller w table (s : func -> bool) md code rt (a : line_addresses rt code) hs ge f :
  validated md -> In (IFunc f) md -> s f = true /\ SelectScope.covered_on plain_caller_family md s ->
  compiles_to_amd64 md code -> environment_of md rt ge -> SelectRuntime.honest w rt ->
  SelectLibrary.links_on s OpenIR.E_safe w table rt code a md ge ->
  inhabited (SelectFile.selected (OutsideStep:=OpenIR.E_safe) (fun c => from_entry (SelectRuntime.ready w) f md c /\
    returns_outside a c /\ sites w rt code a md c) FileCall.owned (FileCall.result (SelectRuntime.function_lower w))
    a hs ge (layout_of md)).
Proof.
  intros Valid Member (On & Plain & Reads & Closed & Checks).
  refine (selection_with OpenIR.E_safe s true false w table ltac:(discriminate) (SelectRuntime.ready w)
    md code rt a hs ge f _ (fun _ H => H) _ Valid Member (conj On (conj Plain (conj Reads (conj Closed _))))).
  - intros x X Active Dynamic. pose proof (SelectScope.checked_on _ _ _ _ Checks X Active) as H.
    apply andb_true_iff in H as [_ H]. rewrite Dynamic,orb_true_r in H. discriminate.
  - intros _ x X Active Test. pose proof (SelectScope.checked_on _ _ _ _ Checks X Active) as H.
    apply andb_true_iff in H as [_ H]. rewrite Test in H. discriminate.
  - unfold SelectScope.all_on in *. rewrite forallb_forall in Checks |- *.
    intros ok InScope. apply numbered_in in InScope as (i & it & Index & Test).
    destruct (SelectScope.includes s it) eqn:Included; [|contradiction]. destruct Test as [<-|[]].
    specialize (Checks (match items_of (Abi.module_symbols md) i it with
      | Some xs => forallb (plain_caller_family md) xs | None => false end)
      ltac:(apply numbered_in; exists i,it; split; [exact Index|rewrite Included; now left])).
    cbn [Nat.add]. destruct (items_of _ _ _); [|exact Checks]. rewrite forallb_forall in Checks |- *.
    intros x X. specialize (Checks x X). now apply andb_true_iff in Checks as [Checks _].
Qed.

Theorem safe_plain_caller_entry w table md code f (s : func -> bool) :
  validated md -> In (IFunc f) md -> s f = true ->
  SelectScope.covered_on plain_caller_family md s -> compiles_to_amd64 md code ->
  memory_safe OpenIR.E_safe (SelectRuntime.honest w)
    (from_entry (SelectRuntime.ready w) f) FileCall.owned
    (SelectLibrary.links_on s OpenIR.E_safe w table) (sites w) md code.
Proof.
  intros Valid Member Active Checks.
  refine (GIMSO_entry OpenIR.E_safe (fun program g => s g = true /\ SelectScope.covered_on plain_caller_family program s)
    (SelectRuntime.honest w) (SelectRuntime.ready w) FileCall.owned (FileCall.result (SelectRuntime.function_lower w))
    (SelectLibrary.links_on s OpenIR.E_safe w table) (sites w) _ (selection_plain_caller w table s) md code f Valid Member (conj Active Checks)).
  intros program g (_ & Plain & Reads & _). now split.
Qed.

Theorem outcomes_plain_caller_entry w table md code f (s : func -> bool) :
  validated md -> In (IFunc f) md -> s f = true ->
  SelectScope.covered_on plain_caller_family md s -> compiles_to_amd64 md code ->
  preserves_outcomes OpenIR.E_safe (SelectRuntime.honest w)
    (from_entry (SelectRuntime.ready w) f) (FileCall.result (SelectRuntime.function_lower w))
    (SelectLibrary.links_on s OpenIR.E_safe w table) (sites w) md code.
Proof.
  intros Valid Member Active Checks.
  refine (partial_correctness_entry OpenIR.E_safe (fun program g => s g = true /\ SelectScope.covered_on plain_caller_family program s)
    (SelectRuntime.honest w) (SelectRuntime.ready w) FileCall.owned (FileCall.result (SelectRuntime.function_lower w))
    (SelectLibrary.links_on s OpenIR.E_safe w table) (sites w) _ (selection_plain_caller w table s) md code f Valid Member (conj Active Checks)).
  intros program g (_ & Plain & Reads & _). now split.
Qed.

(** We exclude outside calls that need an import table, dynamic and
    variadic calls that need the linker to identify local function
    objects, copies of weak definitions or aliases, and calls to the
    C library's free that need its runtime contract.
    If the runtime accepts the calls under every link, we can specialize
    that promise to the address map of this execution. *)
Definition closed_safe w := memory_safe OpenIR.E_safe (SelectRuntime.honest w) (SelectRuntime.ready_all w) FileCall.owned
  (fun _ _ _ _ _ => True) (fun _ _ _ _ _ => True).
Definition closed_outcomes w := preserves_outcomes OpenIR.E_safe (SelectRuntime.honest w) (SelectRuntime.ready_all w)
  (FileCall.result (SelectRuntime.function_lower w)) (fun _ _ _ _ _ => True) (fun _ _ _ _ _ => True).

Corollary safe_all w md code : (forall n, ~ SelectRuntime.outside_name md n) /\ SelectImport.needs_dynamic md = false /\ ~ SelectFree.required md /\
  (forall n g, ~ SelectImport.variadic_site md n g) /\ SelectLibrary.ordinary_copies md = true /\ SelectLibrary.data_only w md ->
  validated md -> covered family md -> compiles_to_amd64 md code -> closed_safe w md code.
Proof.
  intros Closed V C B rt a ge c pc u Honest Env _ (Member & [Ready All] & Outside) _.
  exact (safe OpenIR.E_safe w _ md code ltac:(intro D; rewrite (proj1 (proj2 Closed)) in D; discriminate) V C B rt a ge c pc u Honest Env (SelectLibrary.no_imports OpenIR.E_safe _ _ _ _ _ _ Closed)
    (conj Member (conj Ready Outside)) (All rt code a)).
Qed.

Corollary outcomes_all w md code : (forall n, ~ SelectRuntime.outside_name md n) /\ SelectImport.needs_dynamic md = false /\ ~ SelectFree.required md /\
  (forall n g, ~ SelectImport.variadic_site md n g) /\ SelectLibrary.ordinary_copies md = true /\ SelectLibrary.data_only w md ->
  validated md -> covered family md -> compiles_to_amd64 md code -> closed_outcomes w md code.
Proof.
  intros Closed V C B rt a ge c why u Honest Env _ (Member & [Ready All] & Outside) _.
  exact (outcomes OpenIR.E_safe w _ md code ltac:(intro D; rewrite (proj1 (proj2 Closed)) in D; discriminate) V C B rt a ge c why u Honest Env (SelectLibrary.no_imports OpenIR.E_safe _ _ _ _ _ _ Closed)
    (conj Member (conj Ready Outside)) (All rt code a)).
Qed.

Example gate_covered : covered family SelectGate.md.
Proof.
  destruct (SelectGate.covered_allocates _ eq_refl) as [Plain Reads].
  split; [exact Plain|]. split; [exact Reads|]. vm_compute. reflexivity.
Qed.

Example spin_entry : existsb fam_entry (items SelectSegmentsExample.program) = true.
Proof. vm_compute. reflexivity. Qed.

Example loop_covered : all_in_family family SelectSegmentsExample.program = true.
Proof. vm_compute. reflexivity. Qed.

Example getter_covered : validated SelectDriverExample.Getter.program /\ covered family SelectDriverExample.Getter.program.
Proof.
  split; [vm_compute; reflexivity|]. split.
  - intros g [Bad|[E|[]]]; [discriminate|]. injection E as <-. reflexivity.
  - split; [|vm_compute; reflexivity].
    intros g p r bs b i [Bad|[E|[]]]; [discriminate|]. injection E as <-. intros _ _ _ [<-|[]] [<-|[]]. exact I.
Qed.

Import IRNotation.
(** The second function touches a field through a folded [[flight]].
    The checker does not cover that access. The first function
    returns a constant and never calls the second one. *)
Example one_entry : let f := ir_fn{ "export" "seven"() -> (RClass L) {
  @"entry": => ret #7
} } in let md := [IFunc f; IFunc ir_fn{ "export" "probe"(P %"p") -> (RClass L) {
  @"entry": (Flight (TAtom "field") Add [FAddress (Tmp (TAtom "p")); FValue (Const 8)] (LowerOf (Tmp (TAtom "p"))));
    %"q" : A = (Check 0 8 Read 1) %"field";
    (Touch (TAtom "q")) => ret #7
} }] in validated md /\ (exists code, compiles_to_amd64 md code) /\ covered_at md f /\ ~ covered family md.
Proof.
  intros f md. split; [vm_compute; reflexivity|]. split.
  - set (os := match force_pieces (module_code_allocated md) with Some xs => xs | None => [] end).
    exists (output_lines os),os. vm_compute. easy.
  - split.
    + exists (fun g => name_eqb (fn_name g) (fn_name f)). split; [reflexivity|]. split.
      * intros g [E|[E|[]]]; injection E as <-; reflexivity.
      * split; [|vm_compute; auto]. intros g p r bs b i [E|[E|[]]]; injection E as <-; intros _ _ _ [<-|[]].
        -- intros [].
        -- intros [<-|[<-|[<-|[]]]]; exact I.
    + intros (_ & _ & All). vm_compute in All. discriminate.
Qed.

Example private_stack_entry : let file := [IFunc ir_fn{ "local" "third"(P %"a", P %"b", P %"c") -> (RClass P) {
  @"entry": => ret %"c"
} }] in map (fun x => (fam_entry x, List.length (emitted x))) (firstn 1 (items file)) = [(true, 3%nat)].
Proof. vm_compute. reflexivity. Qed.

Example private_identity : all_in_family family [IFunc ir_fn{ "local" "echo"(L %"x") -> (RClass L) {
  @"entry": => ret %"x"
} }] = true.
Proof. vm_compute. reflexivity. Qed.

Example stacked_pointer_entry : let file := [IFunc ir_fn{ "export" "third_pointer"(P %"a", P %"b", P %"c") -> (RClass P) {
  @"entry": => ret %"c"
} }] in validated file /\ covered family file.
Proof.
  split; [vm_compute; reflexivity|]. split.
  - intros g [E|[]]. injection E as <-. reflexivity.
  - split; [|vm_compute; reflexivity].
    intros g p r bs b i [E|[]]. injection E as <-. intros _ _ _ [<-|[]] [].
Qed.

Example narrow_identity : all_in_family family [IFunc ir_fn{ "export" "echo"(W %"x") -> (RClass W) {
  @"entry": => ret %"x"
} }] = true.
Proof. vm_compute. reflexivity. Qed.

Example void_covered : all_in_family family [IFunc ir_fn{ "export" "done"() -> RVoid {
  @"start": => ret void
} }] = true.
Proof. vm_compute. reflexivity. Qed.

Example register_return : existsb fam_return (items [IFunc ExampleCopy.cp]) = true.
Proof. vm_compute. reflexivity. Qed.

Example silent_address : let file := [IFunc ir_fn{ "export" "address"(P %"p") -> (RClass L) {
  @"start": %"x" : L = Ptoi %"p" => ret %"x"
} }] in existsb fam_silent (items file) = true.
Proof. vm_compute. reflexivity. Qed.

Example private_address : let file := [IFunc ir_fn{ "local" "address"(P %"p") -> (RClass L) {
  @"start": %"x" : L = Ptoi %"p" => ret %"x"
} }] in validated file /\ covered family file.
Proof.
  split; [vm_compute; reflexivity|]. split.
  - intros g [E|[]]. injection E as <-. reflexivity.
  - split; [|vm_compute; reflexivity].
    intros g p r bs b i [E|[]]. injection E as <-. intros _ _ _ [<-|[]] [<-|[]]. exact I.
Qed.

Example silent_chain : let file := [IFunc ir_fn{ "export" "chain"() -> (RClass W) {
  @"start": %"x" : W = Copy #42; %"y" : W = Copy %"x"; %"z" : W = Copy %"y" => ret %"z"
} }] in List.length (filter fam_silent (items file)) = 2%nat /\ all_in_family family file = true.
Proof. vm_compute. now split. Qed.

Example silent_arithmetic : let file := [IFunc ir_fn{ "export" "identities"(W %"x") -> (RClass W) {
  @"start": %"a" : W = Add #0, %"x"; %"b" : W = Sub %"a", #0;
            %"c" : W = Sar %"b", #32; %"d" : W = Shl %"c", #64;
            %"e" : W = Shr %"d", #0; %"f" : W = Add %"e", #1 => ret %"f"
} }] in Validate.valid file = Some true /\
  match force_pieces (module_code_allocated file) with Some _ => True | None => False end /\
  List.length (filter fam_silent (items file)) = 5%nat.
Proof. vm_compute. repeat split. Qed.

Example copy_covered : all_in_family family [IFunc ir_fn{ "export" "copy"() -> (RClass W) {
  @"start": %"d" : W = Copy #42 => ret %"d"
} }] = true.
Proof. vm_compute. reflexivity. Qed.

Example narrowing_copy : let file := [IFunc ir_fn{ "local" "low"(L %"x") -> (RClass W) {
  @"start": %"d" : W = Copy %"x" => ret %"d"
} }] in existsb fam_copy (items file) = true /\ all_in_family family file = true.
Proof. vm_compute. now split. Qed.

Example jump_covered : all_in_family family [IFunc ir_fn{ "export" "again"() -> RVoid {
  @"loop": => goto "loop"
} }] = true.
Proof. vm_compute. reflexivity. Qed.

(** The outer function calls a public entry, and the middle function
    calls a private one. Both callers need their own return address
    and result register when the inner function returns. *)
Definition chain_calls := [
  IFunc ir_fn{ "export" "outer"(W %"x") -> (RClass W) {
    @"entry": call %"y" : W = $"middle"(W %"x") => ret %"y"
  } };
  IFunc ir_fn{ "export" "middle"(W %"x") -> (RClass W) {
    @"entry": call %"y" : W = $"inner"(W %"x") => ret %"y"
  } };
  IFunc ir_fn{ "local" "inner"(W %"x") -> (RClass W) {
    @"entry": => ret %"x"
  } }].

(** The caller loads a pointer from memory. The callee keeps it
    across another call and checks its read against the loaded capability. *)
Example loaded_argument :
  let md := [IFunc ir_fn{ "export" "outer"(P %"box") -> (RClass L) {
    @"entry": %"q" : A = (Check 0 8 Read 8) %"box";
      %"p" : P = (RawLoadPointer 0 [AuxRead;LowerResolve;AddressRead]) %"q";
      call %"y" : L = $"inner"(P %"p") => ret %"y"
  } }; IFunc ir_fn{ "local" "inner"(P %"arg") -> (RClass L) {
    @"entry": call void $"leaf"(); %"q" : A = (Check 0 8 Read 8) %"arg";
      %"x" : L = (RawLoad LdL 0) %"q" => ret %"x"
  } }; IFunc ir_fn{ "local" "leaf"() -> RVoid {
    @"entry": => ret void
  } }] in validated md /\ List.length (filter (fam_call md) (items md)) = 2%nat /\ covered family md.
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split.
  - intros g [E|[E|[E|[]]]]; injection E as <-; reflexivity.
  - split; [|vm_compute; reflexivity].
    intros g p r bs b i [E|[E|[E|[]]]]; injection E as <-; intros _ _ _ [<-|[]];
      [intros [<-|[<-|[<-|[]]]]|intros [<-|[<-|[<-|[]]]]|intros []]; exact I.
Qed.

(** The callee loads a pointer from a box. The caller must install
    the returned lower before it polls, then use the pointer for a read. *)
Example loaded_result :
  let md := [IFunc ir_fn{ "export" "outer"(P %"box") -> (RClass L) {
    @"entry": call %"p" : P = $"inner"(P %"box") => goto poll "next";
    @"next": %"q" : A = (Check 0 8 Read 8) %"p";
      %"x" : L = (RawLoad LdL 0) %"q" => ret %"x"
  } }; IFunc ir_fn{ "local" "inner"(P %"arg") -> (RClass P) {
    @"entry": => goto poll "load";
    @"load": %"q" : A = (Check 0 8 Read 8) %"arg";
      %"p" : P = (RawLoadPointer 0 [AuxRead;LowerResolve;AddressRead]) %"q" => ret %"p"
  } }] in validated md /\ existsb (fam_call md) (items md) = true /\ covered family md.
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split.
  - intros g [E|[E|[]]]; injection E as <-; reflexivity.
  - split; [|vm_compute; reflexivity].
    intros g p r bs b i [E|[E|[]]]; injection E as <-; intros _ _ _ [<-|[<-|[]]];
      [intros [<-|[]]|intros [<-|[<-|[]]]|intros []|intros [<-|[<-|[]]]]; exact I.
Qed.

Example full_registers :
  let md := [IFunc ir_fn{ "export" "outer"(P %"x", P %"y") -> (RClass L) {
    @"entry": call %"r" : L = $"middle"(P %"y", P %"x") => ret %"r"
  } }; IFunc ir_fn{ "local" "middle"(P %"a", P %"b") -> (RClass L) {
    @"entry": call %"z" : L = $"inner"(W #17, P %"b", L #39) => ret %"z"
  } }; IFunc ir_fn{ "local" "inner"(W %"k", P %"p", L %"n") -> (RClass L) {
    @"entry": => ret %"n"
  } }] in validated md /\ List.length (filter (fam_call md) (items md)) = 2%nat /\ forallb (family md) (items md) = true.
Proof. vm_compute. now repeat split. Qed.

Example no_result :
  let md := [IFunc ir_fn{ "export" "outer"() -> RVoid {
    @"entry": call void $"inner"() => ret void
  } }; IFunc ir_fn{ "local" "inner"() -> RVoid {
    @"entry": => ret void
  } }] in validated md /\ existsb (fam_call md) (items md) = true /\ forallb (family md) (items md) = true.
Proof. vm_compute. now repeat split. Qed.

Example no_arguments :
  let md := [IFunc ir_fn{ "export" "read"() -> (RClass L) {
    @"entry": call %"y" : L = $"constant"() => ret %"y"
  } }; IFunc ir_fn{ "local" "constant"() -> (RClass L) {
    @"entry": => ret #17
  } }] in validated md /\ existsb (fam_call md) (items md) = true /\ forallb (family md) (items md) = true.
Proof. vm_compute. now repeat split. Qed.

Example chain_covered : List.length (filter (fam_call chain_calls) (items chain_calls)) = 2%nat /\
  covered family chain_calls.
Proof.
  split; [vm_compute; reflexivity|]. split.
  - intros g [E|[E|[E|[]]]]; injection E as <-; reflexivity.
  - split; [|vm_compute; reflexivity].
    intros g p r bs b i [E|[E|[E|[]]]]; injection E as <-; intros _ _ _ [<-|[]];
      [intros [<-|[]]; exact I|intros [<-|[]]; exact I|intros []].
Qed.

Definition chain_output := Eval vm_compute in
  match force_pieces (module_code_allocated chain_calls) with Some os => os | None => [] end.

Ltac closed_values :=
  intros n ((f & b & d & Member & Block & Inst) & Target & _);
  repeat (destruct Member as [Member|Member]; [first [discriminate Member | injection Member as <-]|]); try contradiction;
  repeat (destruct Block as [<-|Block]; [|]); try contradiction;
  repeat (destruct Inst as [Eq|Inst]; [try discriminate Eq; injection Eq as _ <-; discriminate Target|]); contradiction.

Ltac closed_calls :=
  split; [|split; [reflexivity|split; [|split; [|split; [reflexivity|closed_values]]]]];
  first [intros n ((f & b & d & args & Member & Block & Inst) & Missing & _)
        |intros (_ & _ & _ & _ & f & b & src & Member & Block & Inst & _)
        |intros n g (Find & Var & f & b & d & args & Member & Block & Inst)];
  match goal with Member : In (IFunc ?f) _, Block : In ?b (fn_blocks ?f), Inst : In _ (b_insts ?b) |- _ =>
    repeat (destruct Member as [Member|Member]; [injection Member as <-|]); try contradiction;
    repeat (destruct Block as [<-|Block]; [|]); try contradiction;
    repeat (destruct Inst as [Eq|Inst]; [try discriminate; injection Eq as _ <- _;
      first [discriminate | match goal with H : find_direct _ _ = Some (Semantics.Defined _) |- _ => vm_compute in H; injection H as <-; discriminate end]|]); contradiction
  end.

Example chain_correct w : closed_safe w chain_calls (output_lines chain_output) /\
  closed_outcomes w chain_calls (output_lines chain_output).
Proof.
  assert (Valid : validated chain_calls) by (vm_compute; reflexivity).
  assert (Built : compiles_to_amd64 chain_calls (output_lines chain_output)).
  { exists chain_output. vm_compute. now repeat split. }
  split; [apply safe_all|apply outcomes_all]; try assumption; [closed_calls|exact (proj2 chain_covered)|closed_calls|exact (proj2 chain_covered)].
Qed.

(** Clearing a pointer writes zero to the address and clears its
    shadow word. The collector can run before the writes. *)
Definition clear_pointer := [IFunc ir_fn{ "export" "clear"(P %"p") -> RVoid {
  @"entry": %"q" : A = (Check 0 8 Write 8) %"p";
    (RawStorePointer 0 (Const 0) (Tmp (TAtom "q")) Validate.store_effects) => ret void
} }].

Example clear_covered : existsb SelectClearForm.fam_clear (items clear_pointer) = true /\ covered family clear_pointer.
Proof.
  split; [vm_compute; reflexivity|]. split.
  - intros g [E|[]]. injection E as <-. reflexivity.
  - split; [|vm_compute; reflexivity].
    intros g p r bs b i [E|[]]. injection E as <-. intros _ _ _ [<-|[]] [<-|[<-|[]]]; exact I.
Qed.

Definition clear_output := Eval vm_compute in
  match force_pieces (module_code_allocated clear_pointer) with Some os => os | None => [] end.

Example clear_correct w : closed_safe w clear_pointer (output_lines clear_output) /\
  closed_outcomes w clear_pointer (output_lines clear_output).
Proof.
  assert (Valid : validated clear_pointer) by (vm_compute; reflexivity).
  assert (Built : compiles_to_amd64 clear_pointer (output_lines clear_output)).
  { exists clear_output. vm_compute. now repeat split. }
  split; [apply safe_all|apply outcomes_all]; try assumption; [closed_calls|exact (proj2 clear_covered)|closed_calls|exact (proj2 clear_covered)].
Qed.

(** Every iteration needs the pointer that the caller supplied.
    The loop gives that pointer a new name, but it keeps the address
    and the lower bound in the same places. *)
Definition hold := [IFunc ir_fn{ "export" "hold"(P %"x") -> RVoid {
  @"entry": => goto "loop";
  @"loop" [%"y" : P = phi("entry" => %"x", "loop" => %"y")]: => goto poll "loop"
} }].

Example hold_covered : existsb SelectPollStep.accepts (items hold) = true /\ covered family hold.
Proof.
  split; [vm_compute; reflexivity|]. split.
  - intros g [E|[]]. injection E as <-. reflexivity.
  - split; [|vm_compute; reflexivity].
    intros g p r bs b i [E|[]]. injection E as <-. intros _ _ _ [<-|[<-|[]]] [].
Qed.

Definition hold_output := Eval vm_compute in
  match force_pieces (module_code_allocated hold) with Some os => os | None => [] end.

Example hold_safe w : closed_safe w hold (output_lines hold_output).
Proof.
  apply safe_all; [closed_calls| | |].
  - vm_compute. reflexivity.
  - exact (proj2 hold_covered).
  - exists hold_output. vm_compute. now repeat split.
Qed.

(** Neither constant fits in a signed 32-bit immediate. The processor
    must load both operands before the branch can test the flags. *)
Example wide_branch : let file := [IFunc ir_fn{ "export" "wide"() -> RVoid {
  @"start": %"bit" : W = (Cmp Eq L) #4294967296, #4294967297 => br %"bit" ? "yes" : "no";
  @"yes": => ret void;
  @"no": => ret void
} }] in validated file /\ existsb fam_fused (items file) = true /\ all_in_family family file = true.
Proof. vm_compute. now repeat split. Qed.

(** The first branch writes a constant pointer on either arm. The
    loop writes a different address before it checks the thread flags.
    All three assignments must clear the pointer's [[lower]] slot. *)
Example literal_arms : let file := [IFunc ir_fn{ "export" "choose"(W %"x") -> (RClass P) {
  @"start": => br %"x" ? "yes" : poll "loop";
  @"yes" [%"a" : P = phi("start" => #4294967297)]: => ret %"a";
  @"loop" [%"b" : P = phi("start" => #1, "loop" => #2)]: => goto poll "loop"
} }] in validated file /\ existsb fam_branch (items file) = true /\ existsb SelectPollStep.accepts (items file) = true.
Proof. vm_compute. now repeat split. Qed.

(** The first branch copies a pointer and a constant into the loop.
    Each iteration swaps the two pointers before the processor
    checks whether the collector needs to run. *)
Example pointer_arms : let file := [IFunc ir_fn{ "export" "swap"(W %"flag", P %"a") -> RVoid {
  @"start": => br %"flag" ? "loop" : "exit";
  @"exit": => ret void;
  @"loop" [%"x" : P = phi("start" => %"a", "loop" => %"y");
           %"y" : P = phi("start" => #7, "loop" => %"x")]: => goto poll "loop"
} }] in validated file /\ existsb fam_branch (items file) = true /\ existsb SelectPollStep.accepts (items file) = true.
Proof. vm_compute. now repeat split. Qed.

(** Both arms can call the collector. The false arm starts at a local
    label after the true arm's jump, and each arm has its own label
    for the path that skips the call. *)
Example two_polls : let file := [IFunc ir_fn{ "export" "both"(W %"x") -> RVoid {
  @"start": %"bit" : W = (Cmp Eq W) %"x", #5 => br %"bit" ? poll "yes" : poll "no";
  @"yes": => ret void;
  @"no": => ret void
} }] in validated file /\ existsb fam_fused (items file) = true /\ all_in_family family file = true.
Proof. vm_compute. now repeat split. Qed.

(** The incoming parameter already occupies the result register.
    Neither the jump nor the binding emits an instruction. *)
Example coalesced_jump : let file := [IFunc ir_fn{ "export" "pass"(W %"x") -> (RClass W) {
  @"start": => goto "join";
  @"join" [%"y" : W = phi("start" => %"x")]: => ret %"y"
} }] in existsb (fun x => match action x, emitted x with
    | Terminator _ _, [] => fam_jump x | _,_ => false end) (items file) = true /\ all_in_family family file = true.
Proof. vm_compute. now split. Qed.

Example branch_covered : all_in_family family [IFunc ir_fn{ "export" "choose"() -> (RClass W) {
  @"start": %"x" : W = Copy #7 => br %"x" ? "yes" : poll "no";
  @"yes" [%"a" : W = phi("start" => #1)]: => ret %"a";
  @"no": => ret #0
} }] = true.
Proof. vm_compute. reflexivity. Qed.

(** Both predecessors write the join's results. One jumps over its
    sibling and the other falls through the join's label. *)
Definition diamond := [IFunc ir_fn{ "export" "diamond"(W %"flag") -> (RClass W) {
  @"start": => br %"flag" ? "yes" : "no";
  @"yes": => goto "join";
  @"no": => goto "join";
  @"join" [%"x" : W = phi("yes" => #7, "no" => #11);
           %"y" : W = phi("yes" => #13, "no" => #17)]: => br %"x" ? "left" : "right";
  @"left": => ret %"x";
  @"right": => ret %"y"
} }].

Example diamond_covered : List.length (filter fam_phi (items diamond)) = 2%nat /\ covered family diamond.
Proof.
  split; [vm_compute; reflexivity|]. split.
  - intros g [E|[]]. injection E as <-. reflexivity.
  - split; [|vm_compute; reflexivity].
    intros g p r bs b i [E|[]]. injection E as <-. intros _ _ _ B.
    destruct B as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]; intros [].
Qed.

Definition diamond_output := Eval vm_compute in
  match force_pieces (module_code_allocated diamond) with Some os => os | None => [] end.

Example diamond_safe w : closed_safe w diamond (output_lines diamond_output).
Proof.
  apply safe_all; [closed_calls| | |].
  - vm_compute. reflexivity.
  - exact (proj2 diamond_covered).
  - exists diamond_output. vm_compute. now repeat split.
Qed.

(** Both arms of this signed comparison assign a different constant.
    The conditional jump must resolve a label inside the terminator
    before the chosen move can run. *)
Definition fork := [IFunc ir_fn{ "export" "fork"(L %"x") -> (RClass W) {
  @"start": %"bit" : W = (Cmp Slt L) %"x", #3 => br %"bit" ? "yes" : "no";
  @"yes" [%"a" : W = phi("start" => #7)]: => ret %"a";
  @"no" [%"b" : W = phi("start" => #11)]: => ret %"b"
} }].

Example fork_covered : validated fork /\ List.length (filter fam_fused (items fork)) = 1%nat /\ covered family fork.
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split.
  - intros g [E|[]]. injection E as <-. reflexivity.
  - split; [|vm_compute; reflexivity].
    intros g p r bs b i [E|[]]. injection E as <-. intros _ _ _ B.
    destruct B as [<-|[<-|[<-|[]]]]; [intros [<-|[]]; exact I|intros []|intros []].
Qed.

Definition fork_output := Eval vm_compute in
  match force_pieces (module_code_allocated fork) with Some os => os | None => [] end.

Example fork_safe w : closed_safe w fork (output_lines fork_output).
Proof.
  apply safe_all; [closed_calls|exact (proj1 fork_covered)|exact (proj2 (proj2 fork_covered))|].
  exists fork_output. vm_compute. now repeat split.
Qed.

Example paired_covered md : md = SelectPair.pointer_branch \/ md = SelectPair.mask_branch ->
  existsb (SelectPair.fam_pair checked_edge) (items md) = true /\ covered family md.
Proof.
  intros [->| ->]; split; [vm_compute; reflexivity| |vm_compute; reflexivity|].
  all: split; [intros g [E|[]]; injection E as <-; reflexivity|].
  all: split; [|vm_compute; reflexivity].
  all: intros g p r bs b i [E|[]]; injection E as <-; intros _ _ _ B;
    destruct B as [<-|[<-|[<-|[]]]]; [intros [<-|[<-|[]]]; exact I|intros []|intros []].
Qed.

(** The first block emits no jump. Crossing the next label must
    advance the located machine to the return in the second block. *)
Definition empty_entry := [IFunc ir_fn{ "export" "fall"() -> RVoid {
  @"entry": => goto "next";
  @"next": => ret void
} }].

Example empty_entry_covered : covered family empty_entry.
Proof.
  split.
  - intros g [E|[]]. injection E as <-. reflexivity.
  - split; [|vm_compute; reflexivity].
    intros g p r bs b i [E|[]]. injection E as <-. intros _ _ _ [B|[B|[]]]; subst b; intros [].
Qed.

Definition empty_output := Eval vm_compute in
  match force_pieces (module_code_allocated empty_entry) with Some os => os | None => [] end.

Example empty_entry_safe w : closed_safe w empty_entry (output_lines empty_output).
Proof.
  apply safe_all; [closed_calls| | |].
  - vm_compute. reflexivity.
  - exact empty_entry_covered.
  - exists empty_output. vm_compute. now repeat split.
Qed.

Example offset_accepted : existsb fam_flight (items [IFunc ir_fn{ "export" "offset"(P %"p") -> (RClass P) {
  @"start": %"q" = %"p" +p #8 => ret %"q"
} }]) = true.
Proof. vm_compute. reflexivity. Qed.
