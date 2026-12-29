(** The caller can discard a generic result or read one word. In the
    latter case the size check jumps over the failure reporter. Both
    paths reach the same label as a fast call. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Term Syntax Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64Labels Amd64LoopGuard Amd64StaticUsesLines Amd64File
  Located Gimso SelectRep SelectFile SelectStack SelectFragment SelectMoves SelectReturn SelectCall
  SelectSpill SelectRoutes SelectAdapterRead.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Section Tail.
Context {OutsideStep : OpenIR.effect}.
Context {rt code} (a : addresses rt code) (hs : nat -> nat -> havoc) (c : function_call)
  (ge : genv) (lo : layout) (cut : nat -> bool) (rep : function_call -> lconfig -> nat -> machine -> Prop)
  (functions : FileCall.table) (l : lconfig).
Let run := segment FileCall.owned (FileCall.result functions) a hs ge lo cut rep c.

Lemma finish_copy pc lines v t finish :
  placed_at code pc (lines ++ [label finish]) ->
  (forall j, pc <= j < pc + List.length (lines ++ [label finish]) -> cut j = false) ->
  trace a c lo l lines v (fun u => u = t) ->
  (exists next, lreachable ge lo l next /\ run (cut (pc + List.length (lines ++ [label finish]))) next
    (pc + List.length (lines ++ [label finish])) t) -> run (cut pc) l pc v.
Proof.
  intros Here Interior Trace (next & Path & End).
  destruct (placed_split _ _ _ _ Here) as [Copy Label].
  destruct (placed_cons _ _ _ _ Label) as [At _].
  rewrite length_app in End,Interior. cbn [List.length] in End,Interior.
  rewrite Nat.add_1_r,Nat.add_succ_r in End.
  assert (Done : run (cut (pc + List.length lines)) l (pc + List.length lines) t).
  { rewrite Interior by lia. exact (cross_label _ _ _ _ _ _ _ _ _ _ _ _ _ _ At Path End). }
  destruct lines as [|line lines].
  - cbn in Trace. subst t. now rewrite Nat.add_0_r in Done.
  - rewrite Interior by lia.
    refine (placed_continuation FileCall.owned (FileCall.result functions) a hs c ge lo cut rep
      (fun dst next u => dst = None /\ next = l /\ u = t) _ l _ _ _ _ _ (rt_refl _ _ _) Copy eq_refl _ _).
    + intros dst q u j _ (-> & -> & ->) Eq. cbn in Eq. now subst j.
    + intros. apply Interior. lia.
    + eapply trace_fragment; [discriminate|exact Trace|]. intros u ->. exists l. split; [apply rt_refl|auto].
Qed.

Lemma take_result pc rc parent v exc retok failure lines finish :
  let prefix := [ins "test" "b" [imm 1;reg "al"];ins0 "jnz" [sym exc]] ++ slot_load (rc_cx rc) KThread "rsi" ++
    ins "cmp" "q" [imm 8;reg "rdx"] :: ins0 "jae" [sym retok] :: failure ++ [label retok] in
  let tail := lines ++ [label finish] in let last := pc + List.length (prefix ++ tail) in
  unique_labels code = true -> placed_at code pc (prefix ++ tail) ->
  (forall j, pc <= j < last -> cut j = false) ->
  rc_framed rc = true -> exit_area rc parent v -> within c parent ->
  frame rc parent v -> tls parent = tls (call_machine c) ->
  get_reg S64 RAX v = 0%Z -> get_reg S64 RDX v = 8%Z ->
  (forall h h', exists t, trace a c lo l lines (checked c v h h') (fun u => u = t) /\
    exists next, lreachable ge lo l next /\ run (cut last) next last t) -> run (cut pc) l pc v.
Proof.
  intros prefix tail last Unique Here Interior Slot Good Bounds BP Thread Clear Size Done.
  destruct (placed_split _ _ _ _ Here) as [First Rest].
  assert (Label : label_pc code retok = Some (pc + List.length prefix)).
  { assert (E : exists pre, prefix = pre ++ [label retok]).
    { exists ([ins "test" "b" [imm 1;reg "al"];ins0 "jnz" [sym exc]] ++ slot_load (rc_cx rc) KThread "rsi" ++
        ins "cmp" "q" [imm 8;reg "rdx"] :: ins0 "jae" [sym retok] :: failure).
      unfold prefix. now rewrite <- !app_assoc. }
    destruct E as [pre E]. rewrite E in First |- *.
    destruct (placed_split _ _ _ _ First) as [_ Last].
    destruct (placed_cons _ _ _ _ Last) as [At _].
    rewrite length_app. cbn [List.length]. rewrite Nat.add_1_r,Nat.add_succ_r. now apply local_target. }
  unfold last in *. rewrite length_app,Nat.add_assoc in Interior,Done.
  rewrite Interior by (unfold prefix; cbn; lia).
  refine (placed_continuation FileCall.owned (FileCall.result functions) a hs c ge lo cut rep
    _ _ l _ _ _ _ _ (rt_refl _ _ _) First eq_refl _
    (result_size a c ge lo l rc parent v pc exc retok _ (failure ++ [label retok]) Slot Good Bounds BP Thread Clear Size Label)).
  - intros dst q u j _ (-> & -> & h & h' & ->) Eq. cbn in Eq. rewrite Label in Eq. injection Eq as <-.
    destruct (Done h h') as (t & Trace & End). eapply finish_copy; [exact Rest| |exact Trace|exact End].
    intros. apply Interior. unfold tail,prefix in *. cbn [app List.length]. lia.
  - intros. apply Interior. lia.
Qed.

Lemma discard_result pc v exc finish :
  let lines := [ins "test" "b" [imm 1;reg "al"];ins0 "jnz" [sym exc];label finish] in
  let last := pc + List.length lines in
  placed_at code pc lines -> (forall j, pc <= j < last -> cut j = false) ->
  get_reg S64 RAX v = 0%Z ->
  (forall h, exists next, lreachable ge lo l next /\ run (cut last) next last (tested h v)) -> run (cut pc) l pc v.
Proof.
  intros lines last Here Interior Clear Done. rewrite Interior by (unfold last,lines; cbn; lia).
  destruct (placed_split code pc [ins "test" "b" [imm 1;reg "al"];ins0 "jnz" [sym exc]] [label finish] Here)
    as [First Rest].
  refine (placed_continuation FileCall.owned (FileCall.result functions) a hs c ge lo cut rep
    (fun dst q u => dst = None /\ q = l /\ exists h, u = tested h v) _ l _ _ _ _ _ (rt_refl _ _ _) First eq_refl _ _).
  - intros dst q u j _ (-> & -> & h & ->) Eq. cbn in Eq. subst j.
    refine (finish_copy (pc+2) [] _ (tested h v) finish Rest _ eq_refl _).
    + intros. apply Interior. unfold last,lines. cbn in *. lia.
    + replace (pc + 2 + List.length ([] ++ [label finish])) with last by (unfold last,lines; cbn; lia). apply Done.
  - intros. apply Interior. unfold last,lines. cbn in *. lia.
  - apply result_test; [now apply clear_bit|]. intro h. split; [reflexivity|]. split; [reflexivity|now exists h].
Qed.
End Tail.
