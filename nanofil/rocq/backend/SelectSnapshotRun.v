(** After promotion the adapter reads the [[snapshot]] header, saves
    any overflow words and loads the argument registers. The execution
    agrees with the predicted entry for every choice of flags. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout EmitObject Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64Labels Amd64File Located Gimso SelectRep
  SelectTerms SelectRetained SelectFile SelectPacket SelectRoutes SelectVariadicStep SelectSnapshotAccess
  SelectSnapshotArgs SelectSnapshotLoad SelectSnapshotBank SelectSnapshotLayout SelectSnapshotStack
  SelectSnapshotHeader SelectSnapshotStage SelectSnapshotPredict SelectSnapshotJump.
From Backend Require SelectPair SelectRuntime SelectTrace.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition reserve k := reserve_stack (pop k) ++ stores k.
Definition load ws zs g := adapter_registers (map (adapter_word true) ws)
  (map loc (firstn (List.length (zs : list Z)) bank)) g.
Definition lines k ws zs g := header (g ++ ".aux") ++ reserve k ++ load ws zs g ++ jump (g ++ ".body").

Lemma fill_bare rs ws zs t : fill rs ws zs (bare t) = fill rs ws zs t.
Proof.
  destruct rs,ws,zs; try reflexivity. destruct w; destruct s; try reflexivity.
  cbn [fill via]. unfold read_aux. change (get_reg S64 R13 (bare t)) with (get_reg S64 R13 t).
  destruct (get_reg S64 R13 t =? 0); reflexivity.
Qed.

Theorem execute {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} w md {rt code}
    (a : addresses rt code) hs ge lo cut rep c l pc v K ro arrays m xs b g k ws zs n body target :
  let s := call_machine c in let t := staged k v b in let program := lines k ws zs g in
  let resume := (pc + List.length program)%nat in let run := segment FileCall.owned result a hs ge lo cut rep c in
  SelectRuntime.ready w md c -> retained_on w md c l v K ro arrays -> backed c v ->
  lc_mem l = promoted m xs b -> (xs <> [] -> fresh m (packet_request xs) b) -> (xs = [] -> b = 0) ->
  (xs <> [] -> K b /\ ro b = true) -> get_reg S64 RAX v = b -> get_reg S64 RDX v = b ->
  (k <= 4)%nat -> 24 <= stack v <= stack s -> limit s - stack_slack <= stack v - 24 ->
  (n <= List.length xs)%nat -> (n <= 32)%nat -> (List.length zs <= 4)%nat ->
  reads c lo l t b n -> Forall2 (fetch t b (lc_mem l) n) ws zs ->
  linked_word rt (g ++ ".body") 0 = Some body -> body_read rt code body 8 Read ->
  accessible S64 body t = true -> read_at S64 (bytes t) body = address_of a target ->
  (target < List.length code)%nat -> (resume < List.length code)%nat ->
  unique_labels code = true -> placed_at code pc program -> (forall j, (pc < j < resume)%nat -> cut j = false) ->
  (forall z, bare z = fill bank ws zs t ->
    run (cut target) l target (push_address (prepared z body) (address_of a resume))) -> run false l pc v.
Proof.
  intros s t program resume run Ready Held Back Mem Fresh Empty Root A D Fit Range Floor Enough Count Len
    Reads Fetch Link Own Map Word Bound Last Unique Here Open Done.
  destruct (stage a w md c lo l v b k K ro arrays m xs Ready Held Back Mem Fresh Root A Fit Range Floor)
    as (_ & SP & Pages & _ & _ & Base & Aux & _). fold t in SP,Pages,Base,Aux.
  unfold resume,program,lines in Here,Open,Last,Done. rewrite !length_app, !Nat.add_assoc in Open,Last,Done.
  change (List.length (header (g ++ ".aux"))) with 8%nat in Open,Last,Done.
  change (List.length (jump (g ++ ".body"))) with 3%nat in Open,Last,Done.
  apply placed_split in Here as [Header Here]. apply placed_split in Here as [Reserve Here].
  apply placed_split in Here as [Load Jump]. change (List.length (header (g ++ ".aux"))) with 8%nat in Reserve,Load,Jump.
  refine (read_header w md a hs ge lo cut rep c l pc v K ro arrays m xs b _ Held Mem Fresh Empty Root A D Unique Header
    ltac:(intros; apply Open; lia) _). intros u Image. rewrite Open by lia.
  destruct (fields _ _ A) as (_ & M & _ & _ & Reg).
  assert (Pos : stack u = stack v) by (change (stack (bare u) = stack v); rewrite Image; apply Reg; discriminate).
  assert (Mu : mapped u = mapped v) by (change (mapped (bare u) = mapped v); now rewrite Image).
  pose proof (stack_pair a c lo l w md Ready k u Fit ltac:(unfold backed; now rewrite Mu) ltac:(fold s; lia) ltac:(fold s; lia)) as Trace.
  refine (SelectPair.run_trace a hs ge lo cut rep c l _ u (reserve k) _ Trace Reserve ltac:(intros; apply Open; lia) _).
  intros y (Exact & _). assert (Y : bare y = t) by (unfold t,staged; rewrite <- Image; exact Exact).
  refine (registers a c lo l hs ge cut rep t b n g Reads Count Unique ws zs Fetch bank _ y (incl_refl _) Len
    _ _ _ _ Load ltac:(intros; apply Open; unfold load in *; lia) _).
  - now rewrite <- Y.
  - now rewrite <- Y.
  - change (get_reg S64 R12 (bare y) = b). now rewrite Y.
  - intro N. change (get_reg S64 R13 (bare y) = arrays_of t b). rewrite Y. apply Aux. intros E. rewrite E in Enough. cbn in Enough. lia.
  - intros z (B & P & Regs) Result. rewrite <- (fill_bare bank ws zs y),Y in Result.
    assert (Same : bytes z = bytes t /\ mapped z = mapped t).
    { rewrite <- Y,B,P. destruct zs as [|x [|x' [|x'' [|x''' tail]]]]; now split. }
    assert (ZP : stack z = stack t) by (unfold stack; rewrite Regs,place_other by (cbn; intuition discriminate); now rewrite <- Y).
    assert (Size : 0 <= pop k <= 16) by (unfold pop; destruct (Nat.eqb _ _); lia).
    refine (enter a hs ge lo cut rep c l _ z _ body target Link Own _ _ Bound Last ltac:(fold s; lia)
      ltac:(fold s; lia) _ Jump ltac:(apply Open; lia) ltac:(apply Open; lia) _).
    + unfold accessible. now rewrite (proj2 Same).
    + now rewrite (proj1 Same).
    + apply (SelectTrace.stack_word w md c z _ Ready); [unfold backed; now rewrite (proj2 Same),Pages|fold s; lia|fold s; lia].
    + now apply Done.
Qed.
