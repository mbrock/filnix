(** Taking the address of a variadic argument copies the hidden
    pointer's [[lower]]. Only the address changes. The two final moves
    put the result in its allocated homes before the next instruction. *)

From Stdlib Require Import List String ZArith Bool Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics Dominance.
From Backend Require Import SelectRouting SelectLetRoute SelectAccessSetup Asm Plan Layout Regs Fuse Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64File Amd64AllocatedHome Located LocatedAllocation
  SelectRep SelectFile Gimso EmitInst SelectRetained SelectFragment Emit Amd64Compiled
  Amd64StaticUsesLines Amd64EmitListing SelectLayout SelectDriver Amd64AuditCompiler Amd64AuditEffect
  Amd64Survives SelectMoves SelectLoadForm SelectRoutes SelectWindows SelectLoad SelectLet SelectCompare
  SelectInv LocatedNeed SelectTyped SelectTerms SelectAllocForm SelectLiveness SelectPointerFrame
  SelectSpill SelectFlightInputs SelectALU SelectExternal SelectCursorForm SelectCursorSite SelectCursorResult
  SelectCursorMoves SelectCursorStep SelectRootedReload SelectPointerDemand.
From Backend Require SelectRuntime SelectPollPath SelectPair SelectForwardKeep LocatedLive.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section CallerMode.
Context {allow_locals : bool}.

Lemma snapshot_shape x : fam_snapshot x = true -> exists ord eb pos idx off d,
  action x = Instruction ord eb pos (EPlain idx (PAbi [ASnapshotCursor off d])) /\
  cursor_home x va_snapshot = true /\ result_ok x d = true /\ forallb (uninterrupted runtime_name) (emitted x) = true.
Proof.
  unfold fam_snapshot. repeat match goal with |- (match ?v with _ => _ end) = _ -> _ => destruct v eqn:? end;
    try discriminate. rewrite !andb_true_iff. intros [[A B] C]. do 6 eexists. auto.
Qed.

Lemma pair_length x d : result_ok x d = true -> List.length (rflight_store (context x) d) = 2%nat.
Proof.
  unfold result_ok,rflight_store,rstore_key,slot_store,with_slot. cbn zeta.
  destruct (slot _ _) as [e|]; [|discriminate]. rewrite andb_true_iff. intros [_ A]. unfold address_ok in A.
  destruct (nm_find _ _); [reflexivity|]. destruct (slot _ _); [reflexivity|discriminate].
Qed.

Section File.
Context {OutsideStep : OpenIR.effect}.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv).
Let lo := layout_of md.

Theorem snapshot_run_by (route : routing a) {result : FileCall.exit_contract} : SelectRuntime.honest w rt -> force_pieces (module_code_allocated md) = Some os ->
  run_family_by w md os a ge allow_locals route (result:=result) fam_snapshot.
Proof.
  intros Honest Built x c l pc u Ok Site Cut _ Inv.
  destruct (snapshot_shape _ Ok) as (ord & eb & pos & idx & off & d & Act & Source & Dest & No).
  pose proof (proj1 Site) as X. destruct (item_facts _ _ X) as (At & _ & Plan & Ctx & _). apply nth_error_In in At.
  unfold cursor_home in Source. rewrite !andb_true_iff in Source. destruct Source as [[Kept Kind] Loc].
  refine (window_at w md os a ge route x c l pc u _ _ _ _ _ (Let d P VaArgs [Const off]) Built Act eq_refl No Site Inv _).
  intros s st locals cs b lead trail rest j m fuel Eq Lead Trail Control Frame Here Open Exit. subst l.
  destruct Inv as [Ready Outside Origin Path Replay Map Phase Roots (Valid & Plain & Reads & Env) Locals].
  destruct Roots as (K & ro & arr & Heap & Exclude & (Live & Retained & Homes) & Parents & Scanned & Free).
  set (seq := Let d P VaArgs [Const off] :: trail ++ rest) in *.
  set (l := cursor (fn x) st locals cs b (lead ++ seq) j m fuel) in *.
  set (cur := cursor (fn x) st locals cs b seq j m fuel).
  pose proof (local_locations ge lo [] (fn x) st locals cs b lead seq j m fuel Lead) as Strip.
  destruct (SelectPollPath.follow _ _ _ _ _ _ K m ro u Valid Plain Reads Env Ready Path Strip Live) as (_ & Reach & Current).
  destruct (locate _ _) as [src|] eqn:Src; [|discriminate]. destruct (slot _ _) as [e|] eqn:Slot; [|discriminate].
  pose proof (temp_member _ _ _ Kind) as Member.
  destruct (snapshot_value w md ge c cur b d off (trail ++ rest) j Valid Plain Reads Env Ready Reach eq_refl Member)
    as ([addr cap] & Word & Read).
  set (pm := lo_place lo (fn x)). set (rc := context x).
  assert (Pm : pm = allocated_placement (fn x) (lowered x) rc).
  { unfold pm,lo,layout_of. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
  assert (Body : body pm rc s st u).
  { destruct (here _ _ _ _ _ _ _ _ Frame) as (p & r & P0 & C0 & Body).
    unfold l in P0,C0. cbn [cursor lc_frame lf_fn] in P0,C0. rewrite Plan in P0. injection P0 as <-.
    rewrite Ctx in C0. injection C0 as <-. exact Body. }
  change (read_temp pm st va_snapshot P = Some (WPtr (mkPtr addr cap))) in Read. rewrite Pm in Body,Read.
  destruct (pair a c lo l x s st u va_snapshot addr cap e src (bounds_at _ _ _ _ _ _ _ _ Frame) Body
    (fun n k h => slots _ _ _ _ _ _ _ _ Frame _ _ n k h Plan Ctx) Kept Kind Src Slot Read) as (Low & Range & A & B).
  fold rc in Low. rewrite <- Pm in Read,Low.
  pose proof (Current va_snapshot (mkPtr addr cap) Member (snapshot _ _ _ _ _ _) ltac:(simpl; tauto) Read e Low) as Root.
  rewrite (proj1 (body_frame _ _ _ _ _ Body)) in Root.
  set (lw := contents s u e). change (SelectRuntime.home_lower w K m ro u lw cap) in Root.
  set (prefix := rload rc (Tmp va_snapshot) L "a" ++ rlower_load rc (Tmp va_snapshot) "rcx" ++
    rload rc (Const off) L "d" ++ [ins "add" "q" [reg "rdx";reg "rax"]]).
  assert (Code : emitted x = prefix ++ rflight_store rc d).
  { unfold emitted,prefix,rc. rewrite Act. cbn [reinst_lines rpinst_lines flat_map raction_lines]. unfold rflight_load.
    rewrite app_nil_r,<- !app_assoc. reflexivity. }
  rewrite Code in Here,Open,Exit. pose proof (pair_length _ _ Dest) as Len. fold rc in Len. rewrite length_app,Len in Open,Exit.
  destruct (placed_split _ _ _ _ Here) as [First Tail].
  pose proof (trace_prefix a c lo l _ _ _ _ _ A (trace_prefix a c lo l _ _ _ _ _ B (shift a c lo l rc u addr lw off Range))) as Moves.
  refine (SelectPair.run_trace_by a route ge lo (cuts os md) _ c l pc u prefix _ _ Moves First ltac:(intros; apply Open; lia) _).
  { unfold prefix. apply append_stays; [apply load_stays|]. apply append_stays; [apply lower_stays|].
    apply append_stays; [apply load_stays|]. apply ins_stays; [discriminate|intros ? []]. }
  intros t [h ->]. set (t := shifted u addr lw off h).
  assert (Same : unchanged u t RAX).
  { split; [reflexivity|]. split; [reflexivity|]. intros r [->|[->|[z ->]]] _; try reflexivity. destruct z; reflexivity. }
  assert (Value : get_reg S64 RAX t = (addr+off) mod 2^64).
  { change (wrap S64 (wrap S64 (wrap S64 (addr+off))) = wrap S64 (addr+off)). now rewrite !wrap_wrap. }
  assert (Lower : get_reg S64 RCX t = lw).
  { change (wrap S64 (wrap S64 lw) = lw). rewrite wrap_wrap. apply wrap_small,read_at_range. }
  refine (write_pair w md os a ge route x c s st [Const off] st locals cs b lead trail rest j m m fuel VaArgs d _ u t cap
    Valid X Dest Frame Same Lead Trail eq_refl _ Tail ltac:(apply Open; lia) _).
  - intros out Write. rewrite Value in Write. exact (address md ge _ _ _ _ _ _ _ _ _ _ _ _ _ Word Write).
  - intros out v dest last LD More State M Local Update Words. rewrite Lower in Update.
    destruct (carry_path _ _ _ _ _ _ _ Valid Plain Reads Env Ready Path More) as (_ & _ & Carry).
    destruct (reached_live _ _ _ _ _ Valid Plain Reads Env Ready Path) as (state & Link & _ & History).
    destruct (pair_frame w md os a c s (fn x) st st out locals cs b (lead ++ seq) rest j m fuel u v K K ro arr dest lw cap _ _
      Valid At (SelectRuntime.linked_origins _ _ Honest) Scanned Ready Frame Plan Ctx Live Parents Free State M Local
      (fun _ H => H) (fun _ _ _ _ H => H) Heap Root Update (or_intror (conj
        (SelectAuxCut.prior_headers _ _ _ _ _ _ _ _ _ u _ _ Frame Locals ltac:(discriminate) Plan Ctx ltac:(intros ? ? ? ?; reflexivity)) Words))) as [Frame' (H & Active & Susp)].
    + intros n h' Class Need SlotN Ne. assert (Other : ~ In n [d]).
      { intros [E|[]]. subst n. change (pm_lower pm d = HSlot dest) in LD. change (pm_lower pm d = HSlot h') in SlotN. congruence. }
      destruct (Carry n Need Class Other h' SlotN) as [Old _].
      split; [exact Old|exact (needed_pointer _ _ _ _ _ _ _ Valid Plain Env Ready Link History Class Old)].
    + replace (S (S (pc + List.length prefix))) with (pc + (List.length prefix + 2))%nat by lia.
      apply (Exit out v m More Frame'); [unfold backed; now rewrite M| |].
      { eapply SelectLocalKeep.private_live; [exact Locals|exact (here _ _ _ _ _ _ _ _ Frame)|exact (here _ _ _ _ _ _ _ _ Frame')|exact (area _ _ _ _ _ _ _ _ Frame)|discriminate|discriminate|reflexivity|reflexivity|reflexivity|].
        - split; [reflexivity|]. split; [|exact Words]. symmetry.
          change (SelectLocalPrefix.declarations (lead ++ seq) = SelectLocalPrefix.declarations rest).
          rewrite (skip_declarations _ _ Lead). exact (skip_declarations _ _ Trail). }
      exists K,ro,arr. split; [exact H|]. split.
      { split; [exact (proj1 Exclude)|].
        eapply SelectAuxCut.result_homes; [exact Frame|exact (here _ _ _ _ _ _ _ _ Frame')|exact Plan|exact Ctx|exact (proj2 Exclude)|
          reflexivity|reflexivity|reflexivity| |exact Words|].
        - intros ? ? ? ?. reflexivity.
        - intros lw' cap' Old. eapply home_change; [exact Old|reflexivity|auto|auto|].
          intros y Y. destruct (metadata_at _ _ _ _ _ _ _ _ Heap y Y), (metadata_at _ _ _ _ _ _ _ _ H y Y). split; congruence. }
      split; [|exact Susp].
      split; [exact Active|]. eapply SelectForwardKeep.keep; [exact Valid|exact Plain|exact Reads|exact Env|exact Ready|exact Path|
        exact More|exact (fun _ H => H)|exact Live|exact Retained|exact Homes|].
      exact (held_update w md K m ro s u v (fn x) st out dest lw cap rc d last
        (body_frame _ _ _ _ _ Body) State eq_refl eq_refl LD Root Update).
Qed.

Theorem snapshot_run (hs : nat -> nat -> havoc) {result : FileCall.exit_contract} : SelectRuntime.honest w rt -> force_pieces (module_code_allocated md) = Some os ->
  run_family w md os a ge allow_locals hs (result:=result) fam_snapshot.
Proof. exact (snapshot_run_by (FileRun a hs)). Qed.
End File.
End CallerMode.
