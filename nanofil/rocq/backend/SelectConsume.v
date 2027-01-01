(** The caller passes the list address, its [[lower]], the argument
    size and its alignment. After the helper returns, the caller reads
    the argument and saves it in the destination's allocated homes. *)

From Stdlib Require Import List String ZArith Bool Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics Dominance.
From Backend Require Import SelectRouting Text Asm Plan Layout Regs Fuse Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64File Amd64AllocatedHome Located LocatedAllocation
  SelectRep SelectFile Gimso EmitInst SelectRetained SelectFragment Emit Amd64Compiled Amd64Labels
  Amd64StaticUsesLines Amd64EmitListing SelectLayout SelectDriver Amd64AuditCompiler Amd64AuditEffect
  Amd64Survives SelectMoves SelectLoadForm SelectRoutes SelectWindows SelectLoad SelectLet SelectCompare
  SelectInv LocatedNeed SelectTyped SelectTerms SelectAllocForm SelectLiveness SelectStack SelectPollRoots
  SelectSpill SelectFlightInputs SelectALU SelectExternal SelectCursorForm SelectCursorSite SelectCursorHeap
  SelectCursorMoves SelectRootedReload SelectCursorCall SelectCursorPointer SelectCursorScalar SelectCursorPayload.
From Backend Require SelectRuntime SelectPollPath SelectPair SelectMapLocal SelectSnapshot SelectCursorRead.
From Backend Require SelectLiteralCursor SelectHelper.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section CallerMode.
Context {allow_locals : bool}.

Lemma consume_shape x : temp_consume x = true -> exists ord eb pos idx k q n d,
  action x = Instruction ord eb pos (EPlain idx (PAbi [AOrigin; AConsumeVa k (Tmp q) n d])) /\
  source_ok x q = true /\ SelectPollFrame.check (allocated_placement (fn x) (lowered x) (context x)) (context x) = true /\
  forallb (uninterrupted runtime_name) (emitted x) = true /\
  ((k = P /\ n = 8 /\ result_ok x d = true) \/ ((k = W \/ k = L \/ k = Double) /\ n = (if class_eqb k W then 4 else 8) /\
    temp x d k = true /\ kept x d = true /\ temp_is_w (context x) d = class_eqb k W /\ has_location (context x) d = true)).
Proof.
  unfold temp_consume. repeat match goal with |- (match ?v with _ => _ end) = _ -> _ => destruct v eqn:? end; try discriminate.
  rewrite !andb_true_iff. intros [[[A B] Dest] C]. do 8 eexists. split; [reflexivity|].
  split; [exact A|]. split; [exact B|]. split; [exact C|].
  match type of Dest with (match ?k with _ => _ end) = _ => destruct k end; try discriminate;
    rewrite !andb_true_iff,Z.eqb_eq,?Bool.eqb_true_iff in Dest; tauto.
Qed.

Theorem consume_run {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} w md os {rt} (a : addresses rt (output_lines os)) ge (mode : routing a) :
  SelectRuntime.honest w rt -> force_pieces (module_code_allocated md) = Some os ->
  unique_labels (output_lines os) = true -> preserving_by w md os a ge allow_locals mode (result:=result) fam_consume.
Proof.
  intros Honest Built Labels x c l pc u Ok Site Cut Machine Inv.
  apply orb_true_iff in Ok as [Ok|Literal].
  2: { destruct Inv as [Ready Outside _ _ _ _ Phase (K & ro & arr & Heap & _) _].
       assert (Compiled : compiles_to_amd64 md (output_lines os)) by (exists os; auto).
       refine (SelectLiteralCursor.run w md os a ge mode _ _ c c c x l pc u Honest Built Literal Site Machine
         (fun _ => Phase) (fun _ B => B) (SelectRetained.fixed_preservation _ _ _ Ready) _ _ _).
       - now exists K,ro,arr.
       - exact (SelectPair.run_trace_from_by a mode ge _ _ _ c l pc u).
       - exact (fun p v => SelectHelper.helper_line_by w md a mode ge _ _ _ c l p v helper Ready Honest Compiled Outside). }
  destruct (consume_shape _ Ok) as (ord & eb & pos & idx & k & q & n & d & Act & Source & Check & No & Dest).
  pose proof (proj1 Site) as X. destruct (item_facts _ _ X) as (At & _ & Plan & Ctx & _). apply nth_error_In in At.
  unfold source_ok,cursor_home in Source. rewrite !andb_true_iff in Source. destruct Source as [Empty [[Kept Kind] Loc]].
  unfold SelectInvoke.no_local_objects in Empty. destruct (local_objects _) eqn:Objects; [|discriminate].
  refine (window_at w md os a ge mode x c l pc u _ _ _ _ _ (Let d k VaArg [Tmp q]) Built Act eq_refl No Site Inv _).
  intros s st locals cs b lead trail rest j m fuel Eq Lead Trail Control Frame Here Open Exit. subst l.
  destruct Inv as [Ready Outside Origin Path Replay Map Phase Roots (Valid & Plain & Reads & Env)].
  destruct Roots as (K & ro & arr & Heap & Exclude & (Live & Retained & Homes) & Parents & Scanned & Free).
  set (lo := layout_of md). set (f := fn x). set (pm := lo_place lo f). set (rc := context x).
  set (seq := Let d k VaArg [Tmp q] :: trail ++ rest) in *.
  set (l := cursor f st locals cs b (lead ++ seq) j m fuel) in *.
  set (cur := cursor f st locals cs b seq j m fuel).
  pose proof (local_locations ge lo [] f st locals cs b lead seq j m fuel Lead) as Strip.
  destruct (SelectPollPath.follow _ _ _ _ _ _ K m ro u Valid Plain Reads Env Ready Path Strip Live) as (_ & Reach & Current).
  destruct (locate _ _) as [src|] eqn:Src; [|discriminate]. destruct (slot _ _) as [e|] eqn:Slot; [|discriminate].
  pose proof (temp_member _ _ _ Kind) as Member.
  destruct (reached_live _ _ _ _ _ Valid Plain Reads Env Ready Reach) as (state & Link & _ & History).
  assert (Need : needed f (Exec b seq j) q) by (apply operand; destruct k; now left).
  destruct (needed_pointer _ _ _ _ _ _ _ Valid Plain Env Ready Link History Member Need) as ([addr cap] & Read).
  change (read_temp pm st q P = Some (WPtr (mkPtr addr cap))) in Read.
  assert (Word : lookup q (view pm st) = Some (WPtr (mkPtr addr cap))) by (rewrite (pointer_view _ _ _ _ Valid At Member); exact Read).
  assert (Pm : pm = allocated_placement f (lowered x) rc).
  { unfold pm,lo,layout_of,f,rc. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
  assert (Body : body pm rc s st u).
  { destruct (here _ _ _ _ _ _ _ _ Frame) as (p & r & P0 & C0 & Body).
    change (Abi.lower_function (Abi.module_symbols md) (fn x) = Some p) in P0. rewrite Plan in P0. injection P0 as <-.
    change (allocated_context (Abi.module_symbols md) (fn x) (lowered x) = Some r) in C0. rewrite Ctx in C0. injection C0 as <-. exact Body. }
  rewrite Pm in Body,Read.
  destruct (pair a c lo l x s st u q addr cap e src (bounds_at _ _ _ _ _ _ _ _ Frame) Body
    (fun n k h => slots _ _ _ _ _ _ _ _ Frame _ _ n k h Plan Ctx) Kept Kind Src Slot Read) as (Low & Range & A & B).
  fold rc f in Low. rewrite <- Pm in Read,Low,Body.
  pose proof (Current q (mkPtr addr cap) Member Need ltac:(simpl; tauto) Read e Low) as Root.
  rewrite (proj1 (body_frame _ _ _ _ _ Body)) in Root.
  set (lw := contents s u e). change (SelectRuntime.home_lower w K m ro u lw cap) in Root.
  assert (Size : va_cell k = Some (n,8) /\ 0 <= n < two32 /\ Z.max 8 n = 8).
  { destruct Dest as [(-> & -> & _)|([->|[->| ->]] & -> & _)]; vm_compute; easy. }
  destruct Size as (Size & Fit & Al). assert (Class : k = W \/ (k = L \/ k = Double) \/ k = P) by tauto.
  set (prefix := rload rc (Tmp q) L "a" ++ rlower_load rc (Tmp q) "rcx" ++ setup n).
  set (tail := rva_arg_load rc (eb_label eb) (decimal idx) k d).
  assert (Code : emitted x = prefix ++ ins0 "call" [plt helper] :: tail).
  { unfold emitted,prefix,tail,rc. rewrite Act. cbn [reinst_lines rpinst_lines flat_map raction_lines]. unfold rflight_load.
    rewrite app_nil_r,<- !app_assoc. reflexivity. }
  rewrite Code in Here,Open,Exit. rewrite length_app in Open,Exit. cbn [List.length] in Open,Exit.
  destruct (placed_split _ _ _ _ Here) as [First Tail]. destruct (placed_cons _ _ _ _ Tail) as [Call Lines].
  assert (Lower : wrap S64 lw = lw) by (apply wrap_small,read_at_range).
  pose proof (trace_prefix a c lo l _ _ _ _ _ A (trace_prefix a c lo l _ _ _ _ _ B (pass a c lo l u addr lw n Range Lower Fit))) as Moves.
  refine (SelectPair.run_trace_from_by a mode ge lo (cuts os md) _ c l pc u prefix _ _ Moves First ltac:(intros; apply Open; lia) _).
  { intros line InLine machine0. unfold prefix in InLine. rewrite !in_app_iff in InLine.
    destruct InLine as [Load|[LowerLine|Setup]].
    - unfold rload in Load. destruct (nm_find q (rc_reg rc)); [|unfold with_slot in Load; destruct (slot (rc_cx rc) (KTmp q))];
        destruct Load as [<-|[]]; apply ordinary_here; discriminate.
    - unfold rlower_load,lower_load,slot_load,with_slot in LowerLine. destruct (slot (rc_cx rc) (KLower (KTmp q)));
        destruct LowerLine as [<-|[]]; apply ordinary_here; discriminate.
    - destruct Setup as [<-|[<-|[<-|[<-|[]]]]]; apply ordinary_here; discriminate. }
  intros z <- Next. set (v := arguments u addr lw n). set (g := thread_view (call_machine c) v).
  assert (After : active md s l g).
  { exists (lowered x),rc. split; [exact Plan|]. split; [exact Ctx|].
    destruct Body as [H (BP & SP & TP & Callee & Saved)]. constructor.
    - intros y r h T AtH. specialize (H y r h T AtH). destruct h as [[]| |]; exact H.
    - unfold frame. repeat split; try assumption. intros [] D Miss; exact (Callee _ D Miss). }
  assert (New : active_frame w md os a c s l g) by (eapply keep_frame_local; [exact Ready|exact Frame|exact After|reflexivity|reflexivity|reflexivity|intros y Away; reflexivity]).
  pose proof (retained_change _ _ _ _ _ v _ _ _ Ready Heap eq_refl ltac:(intros; now split)) as Actual.
  assert (Input : SelectRuntime.cursor_input w K m ro arr v (mkPtr addr cap) k).
  { split; [exact (history_at _ _ _ _ _ _ _ _ Actual)|].
    split; [exact (proj1 (proj2 (proj2 (proj2 (shadows_at _ _ _ _ _ _ _ _ Actual)))))|]. split; [exact (retained_heap _ _ _ _ _ _ _ _ Actual)|].
    assert (Len : wrap S64 n = n) by (apply wrap_small; change (0 <= n < 2^64); unfold two32 in Fit; lia).
    split; [change (addr = wrap S64 (wrap S64 addr)); now rewrite !Range|]. split.
    - change (SelectFootprint.lower_on K m ro v (wrap S64 (wrap S64 lw)) cap). rewrite !Lower.
      refine (proj1 (home_evidence w K m ro v lw cap _)). eapply home_change; [exact Root|reflexivity|auto|auto|auto|intros; now split].
    - change (va_cell k = Some (wrap S64 (wrap S64 n),Z.max 8 (wrap S64 (wrap S64 n)))). now rewrite !Len,Al. }
  assert (Compiled : compiles_to_amd64 md (output_lines os)) by (exists os; auto).
  refine (cursor_call_by a c ge mode _ _ v w md K ro arr s f st locals cs b lead (trail ++ rest) j m fuel _ _ d k q _ n
    Valid Compiled Honest Ready Outside At Plan Ctx _ New Map _ _ _ _ Lead Word Class Size Input (Next Machine) Call _).
  - change (SelectPollFrame.check pm rc = true). rewrite Pm. exact Check.
  - exact (retained_change _ _ _ _ _ g _ _ _ Ready Heap eq_refl ltac:(intros; now split)).
  - exact (same_demands _ _ _ _ _ u g _ eq_refl eq_refl eq_refl Live).
  - destruct (suspended_at _ _ _ _ _ _ _ _ Frame) as (ls & Chain & Saved).
    eapply waiting_intro; [exact (chain_bytes _ _ _ _ _ _ g Chain eq_refl)|exact After|].
    eapply waiting_change; [exact Chain|exact (waiting_at _ _ _ _ _ _ _ _ _ Chain (here _ _ _ _ _ _ _ _ Frame) Saved Parents)|
      reflexivity|apply same_rows|intros; now split|intros; reflexivity].
  - exact (SelectMapLocal.same_words _ _ _ _ u g eq_refl eq_refl Scanned).
  - intros t base value next after Cap KeptBase AX DX Get Regions Back Active World Demands Wait Scan Lock.
    pose proof (SelectCursorRead.payload m (mkPtr addr cap) K ro arr u base (retained_heap _ _ _ _ _ _ _ _ Heap) KeptBase Cap
      _ q b (trail ++ rest) j d k n value next Word Class Size Get) as Allowed.
    assert (Unlock : SelectRuntime.lock_state w (bytes t) (tls (call_machine c)) = SelectRuntime.released) by (rewrite Lock; exact Free).
    destruct Dest as [(-> & -> & Dest)|([Kw|[Kl|Kd]] & N & Temp & Keep & Wide & Place)].
    { assert (Len : List.length tail = 13%nat).
      { change (11 + List.length (rflight_store (context x) d) = 13)%nat. now rewrite (SelectSnapshot.pair_length _ _ Dest). }
      rewrite Len in Open,Exit. rewrite Open by lia.
      refine (pointer_tail w md os a ge mode x c s st locals cs b lead trail rest j m next fuel d q _ _ t K ro arr base value
        (local_label (rc_cx rc) (eb_label eb) (decimal idx) "va_none") (local_label (rc_cx rc) (eb_label eb) (decimal idx) "va_have")
        Valid Plain Reads Env Honest Ready Path X Dest Objects Lead Trail Word Allowed Cap KeptBase AX DX Get Regions Back Active World Demands Wait Scan Unlock Labels Lines
        ltac:(intros; apply Open; lia) _).
      intros out r last Local. replace (S (pc + List.length prefix) + 13)%nat with (pc + (List.length prefix + S 13))%nat by lia.
      intros Final Backed. exact (Exit out r next Local Final Backed (fun Has => False_rect _ (Has Objects))). }
    all: subst k; subst n; assert (Len : List.length tail = 2%nat) by
      (unfold tail,rva_arg_load,rstore_key,slot_store,with_slot; unfold has_location in Place; fold rc in Place;
        destruct (nm_find d (rc_reg rc)); [reflexivity|destruct (slot (rc_cx rc) (KTmp d)); [reflexivity|discriminate]]).
    all: rewrite Len in Open,Exit; rewrite Open by lia;
      refine (scalar_tail w md os a ge mode x c s st locals cs b lead trail rest j m next fuel d q _ _ _ t K ro arr base value
        Valid Plain Reads Env Honest Ready Path Control X ltac:(auto) Temp Keep Wide Place Objects Lead Trail Word Allowed Cap KeptBase AX Get Regions Back Active World Demands Wait Scan Unlock Lines
        ltac:(apply Open; lia) _).
    all: intros out r last Local; replace (S (S (S (pc + List.length prefix)))) with (pc + (List.length prefix + S 2))%nat by lia;
      intros Final Backed; exact (Exit out r next Local Final Backed (fun Has => False_rect _ (Has Objects))).
Qed.
End CallerMode.
