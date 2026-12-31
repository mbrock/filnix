(** After promotion the adapter reads the [[snapshot]] header, saves
    any overflow words and loads the argument registers. The execution
    agrees with the predicted entry for every choice of flags. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import SelectFootprint SelectRouting Asm Plan Layout EmitObject Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64Labels Amd64File Located Gimso SelectRep
  SelectTerms SelectRetained SelectFile SelectPacket SelectRoutes SelectVariadicStep SelectSnapshotAccess
  SelectSnapshotArgs SelectSnapshotLoad SelectSnapshotBank SelectSnapshotLayout SelectSnapshotStack
  SelectSnapshotHeader SelectSnapshotStage SelectSnapshotPredict SelectSnapshotJump SelectSnapshotReceive.
From Backend Require SelectPair SelectRuntime SelectTrace.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition load ws zs g := adapter_registers (map (adapter_word true) ws)
  (map loc (firstn (List.length (zs : list Z)) bank)) g.
Definition lines k ws zs ops vals g := header (g ++ ".aux") ++ reserve_stack (pop k) ++
  stores ops vals g ++ load ws zs g ++ jump (g ++ ".body").

Lemma fill_bare rs ws zs t : fill rs ws zs (bare t) = fill rs ws zs t.
Proof.
  destruct rs,ws,zs; try reflexivity. destruct w; destruct s; try reflexivity.
  cbn [fill via]. unfold read_aux. change (get_reg S64 R13 (bare t)) with (get_reg S64 R13 t).
  destruct (get_reg S64 R13 t =? 0); reflexivity.
Qed.

Theorem execute_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} w md {rt code}
    (a : addresses rt code) (mode : routing a) ge lo cut rep c l pc v K ro arrays m xs b g k ws zs ops vals n body target :
  let s := call_machine c in let t := staged k ops vals v b in let program := lines k ws zs ops vals g in
  let resume := (pc + List.length program)%nat in let run := run_by mode FileCall.owned result ge lo cut rep c in
  preservation w md c -> (forall t p, backed c t -> limit s - stack_slack <= p -> p <= stack s -> accessible S64 p t = true) ->
  retained_on w md c l v K ro arrays -> backed c v ->
  lc_mem l = promoted m xs b -> (xs <> [] -> fresh m (packet_request xs) b) -> (xs = [] -> b = 0) ->
  (xs <> [] -> K (Memory.new_id m b) /\ ro (Memory.new_id m b) = true) -> get_reg S64 RAX v = b -> get_reg S64 RDX v = b ->
  (k <= 64)%nat -> 504 <= stack v <= stack s -> limit s - stack_slack <= stack v - 504 ->
  (n <= List.length xs)%nat -> (n <= 32)%nat -> (List.length zs <= 4)%nat ->
  (forall u, mapped u = mapped v -> private_change s v u ->
    reads c lo l u b n /\ ((0 < n)%nat -> Amd64Aux.aux_address (Amd64Machine.bytes u) b = Amd64Aux.aux_address (Amd64Machine.bytes v) b) /\
    forall op z, fetch v b (lc_mem l) n op z -> fetch u b (lc_mem l) n op z) ->
  Forall2 (fetch v b (lc_mem l) n) ws zs -> Forall2 (fetch v b (lc_mem l) n) ops vals ->
  List.length vals = spills k ->
  linked_word rt (g ++ ".body") 0 = Some body -> body_read rt code body 8 Read ->
  accessible S64 body t = true -> line_at a (read_at S64 (bytes t) body) = Some target ->
  (forall u, line_at a (SelectRuntime.word_at u (get_reg S64 RSI u)) = Some target -> stays mode SelectFastCall.indirect_line u) ->
  (resume < List.length code)%nat ->
  unique_labels code = true -> placed_at code pc program -> (forall j, (pc < j < resume)%nat -> cut j = false) ->
  (forall z, bare z = fill bank ws zs t ->
    run (cut target) l target (push_address (prepared z body) (address_of a resume))) -> run false l pc v.
Proof.
  intros s t program resume run Ready Mapped Held Back Mem Fresh Empty Root A D Fit Range Floor Enough Count Len
    Stable Fetch Stack Slots Link Own Map Word LocalTarget Last Unique Here Open Done.
  assert (Small : wrap S64 b = b) by (rewrite <- A; apply wrap_small,get_reg_range).
  destruct (stage_by a w md c lo l v b k ops vals K ro arrays m xs Ready Held Back Mem Fresh Root A Fit Range Floor
    (Forall2_length Stack) Slots (full_words _ _ _ _ _ _ Stack Small))
    as (_ & SP & Pages & Outside & _ & Base & Aux & _). fold t in SP,Pages,Outside,Base,Aux.
  pose proof (pop_size k Fit) as Size.
  assert (Change : private_change s v t) by (intros p Away; now rewrite Pages,Outside by lia).
  destruct (Stable t Pages Change) as (Reads & _ & SameWord).
  assert (Bank : Forall2 (fetch t b (lc_mem l) n) ws zs) by (clear -Fetch SameWord; induction Fetch; constructor; auto).
  unfold resume,program,lines in Here,Open,Last,Done. rewrite !length_app, !Nat.add_assoc in Open,Last,Done.
  change (List.length (header (g ++ ".aux"))) with 8%nat in Open,Last,Done.
  change (List.length (jump (g ++ ".body"))) with 3%nat in Open,Last,Done.
  apply placed_split in Here as [Header Here]. apply placed_split in Here as [Reserve Here].
  apply placed_split in Here as [Stores Here]. apply placed_split in Here as [Load Jump].
  change (List.length (header (g ++ ".aux"))) with 8%nat in Reserve,Stores,Load,Jump.
  refine (read_header w md a mode ge lo cut rep c l pc v K ro arrays m xs b _ Held Mem Fresh Empty Root A D Unique Header
    ltac:(intros; apply Open; lia) _). intros u Image. rewrite Open by lia.
  destruct (fields _ _ A) as (Bytes & M & R12b & R13a & Reg).
  assert (Pos : stack u = stack v) by (change (stack (bare u) = stack v); rewrite Image; apply Reg; discriminate).
  assert (Mu : mapped u = mapped v) by (change (mapped (bare u) = mapped v); now rewrite Image).
  pose proof (allocate a c lo l k u Fit ltac:(lia)) as Trace.
  refine (SelectPair.run_trace_by a mode ge lo cut rep c l _ u _ _ _ Trace Reserve ltac:(intros; apply Open; lia) _).
  { unfold reserve_stack. destruct (pop k >? 0); intros line H state; cbn in H; [destruct H as [<-|[]]|contradiction]. apply ordinary_here. discriminate. }
  intros x (Exact & At & Bx & Mx & _ & Saved).
  assert (Bu : bytes u = bytes v) by (change (bytes (bare u) = bytes v); now rewrite Image).
  assert (Private : private_change s v x) by (intros p _; now rewrite Mx,Mu,Bx,Bu).
  assert (Ptr : get_reg S64 R12 x = b).
  { rewrite Saved by (cbn; intuition discriminate). change (get_reg S64 R12 (bare u) = b). now rewrite Image. }
  assert (Array : (0 < n)%nat -> get_reg S64 R13 x = Amd64Aux.aux_address (Amd64Machine.bytes v) b).
  { intro N. rewrite Saved by (cbn; intuition discriminate). change (get_reg S64 R13 (bare u) = Amd64Aux.aux_address (Amd64Machine.bytes v) b).
    rewrite Image. apply R13a. destruct (Fresh ltac:(intro E; rewrite E in Enough; cbn in Enough; lia)) as [[Low _] _]. lia. }
  refine (spill_by a c lo l mode ge cut rep b n g Count Unique v Mapped Back Stable ops vals Stack _ x 0
    (eq_trans Mx Mu) Private Ptr Array ltac:(lia) ltac:(lia) ltac:(fold s; lia) ltac:(fold s; lia) Stores
    ltac:(intros; apply Open; unfold stores; lia) _).
  intros y Final. assert (Y : bare y = t) by (unfold t,staged,stacked; rewrite <- Image; change (bare y = written ops vals 0 (reserved k u)); now rewrite <- Exact,written_bare).
  refine (registers a c lo l mode ge cut rep t b n g Reads Count Unique ws zs Bank bank _ y (incl_refl _) Len
    _ _ _ _ Load ltac:(intros; apply Open; unfold load in *; lia) _).
  - now rewrite <- Y.
  - now rewrite <- Y.
  - change (get_reg S64 R12 (bare y) = b). now rewrite Y.
  - intro N. change (get_reg S64 R13 (bare y) = Amd64Aux.aux_address (Amd64Machine.bytes t) b). rewrite Y. apply Aux. intros E. rewrite E in Enough. cbn in Enough. lia.
  - intros z (B & P & Regs) Result. rewrite <- (fill_bare bank ws zs y),Y in Result.
    assert (Same : bytes z = bytes t /\ mapped z = mapped t).
    { rewrite <- Y,B,P. destruct zs as [|x0 [|x' [|x'' [|x''' tail]]]]; now split. }
    assert (ZP : stack z = stack t) by (unfold stack; rewrite Regs,place_other by (cbn; intuition discriminate); now rewrite <- Y).
    refine (enter a mode ge lo cut rep c l _ z _ body target Link Own _ _ LocalTarget Last ltac:(fold s; lia)
      ltac:(fold s; lia) _ Jump ltac:(apply Open; lia) ltac:(apply Open; lia) _).
    + unfold accessible. now rewrite (proj2 Same).
    + now rewrite (proj1 Same).
    + apply (Mapped z); [unfold backed; now rewrite (proj2 Same),Pages|fold s; lia|fold s; lia].
    + now apply Done.
Qed.

Definition execute {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} w md {rt code}
    (a : addresses rt code) mode ge lo cut rep c l pc v K ro arrays m xs b g k ws zs ops vals n body target
    (ready : SelectRuntime.ready w md c) :=
  execute_by (OutsideStep:=OutsideStep) (result:=result) w md a mode ge lo cut rep c l pc v K ro arrays m xs b g k
    ws zs ops vals n body target (fixed_preservation w md c ready) (fun t p => SelectTrace.stack_word w md c t p ready).
