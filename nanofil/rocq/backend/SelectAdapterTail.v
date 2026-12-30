(** The caller can discard a generic result or read one word. In the
    latter case the size check jumps over the failure reporter. Both
    paths reach the same label as a fast call. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Term Syntax Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64Labels Amd64LoopGuard Amd64StaticUsesLines Amd64File
  Located Gimso SelectRep SelectFile SelectStack SelectFragment SelectMoves SelectReturn SelectCall
  SelectSpill SelectRoutes SelectAdapterRead OpenIR OpenLocated SelectImportSegment.
From Backend Require Import SelectRouting SelectInv.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Section Tail.
Context {OutsideStep : OpenIR.effect}.
Context {rt code} (a : addresses rt code) (route : routing a) (c : function_call)
  (ge : genv) (lo : layout) (cut : nat -> bool) (rep : function_call -> lconfig -> nat -> machine -> Prop)
  (result : FileCall.exit_contract) (l : lconfig).
Let run := run_by route (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut rep c.

Lemma finish_copy pc lines v t finish :
  stays_on route lines -> lines <> [] ->
  placed_at code pc (lines ++ [label finish]) ->
  (forall j, pc <= j < pc + List.length (lines ++ [label finish]) -> cut j = false) ->
  trace a c lo l lines v (fun u => u = t) ->
  (exists next, open_lreachable OutsideStep ge lo l next /\ run (cut (pc + List.length (lines ++ [label finish]))) next
    (pc + List.length (lines ++ [label finish])) t) -> run (cut pc) l pc v.
Proof.
  intros Stay Nonempty Here Interior Trace (next & Path & End).
  destruct (placed_split _ _ _ _ Here) as [Copy Label].
  destruct (placed_cons _ _ _ _ Label) as [At _].
  rewrite length_app in End,Interior. cbn [List.length] in End,Interior.
  rewrite Nat.add_1_r,Nat.add_succ_r in End.
  assert (Only : Forall (fun line => match line with Ins _ _ _ => True | _ => False end) lines).
  { clear -Trace. revert v Trace. induction lines as [|[| |op suf args|] rest IH]; intros v Trace; try contradiction; constructor.
    - exact I.
    - destruct (proj2 Trace (fun _ => false) 0) as (u & _ & More). now apply (IH u). }
  pose proof (before_result_by (OutsideStep:=OutsideStep) a c ge lo cut rep result route lines pc l v
    (fun dst q u => dst = None /\ q = l /\ u = t) Stay Only Copy ltac:(intros; apply Interior; lia)
    (trace_fragment a c lo l ge pc lines v _ (fun dst q u => dst = None /\ q = l /\ u = t) Nonempty Trace
      ltac:(intros u ->; exists l; split; [apply rt_refl|repeat split]))) as Run.
  assert (Last : advance_by (OutsideStep:=OutsideStep) a c ge lo cut rep result route l (pc + List.length lines) t).
  { exists next. split; [exact Path|]. rewrite Interior by lia. eapply routed_skip; eassumption. }
  specialize (Run ltac:(intros dst q u j (-> & -> & ->) Eq; cbn in Eq; now subst j)).
  destruct lines; [contradiction|exact Run].
Qed.

Lemma take_result pc rc parent v exc retok failure lines finish :
  let prefix := [ins "test" "b" [imm 1;reg "al"];ins0 "jnz" [sym exc]] ++ slot_load (rc_cx rc) KThread "rsi" ++
    ins "cmp" "q" [imm 8;reg "rdx"] :: ins0 "jae" [sym retok] :: failure ++ [label retok] in
  let tail := lines ++ [label finish] in let last := pc + List.length (prefix ++ tail) in
  stays_on route lines -> lines <> [] -> unique_labels code = true -> placed_at code pc (prefix ++ tail) ->
  (forall j, pc <= j < last -> cut j = false) ->
  rc_framed rc = true -> exit_area rc parent v -> within c parent ->
  frame rc parent v -> tls parent = tls (call_machine c) ->
  get_reg S64 RAX v = 0%Z -> get_reg S64 RDX v = 8%Z ->
  (forall h h', exists t, trace a c lo l lines (checked c v h h') (fun u => u = t) /\
    exists next, open_lreachable OutsideStep ge lo l next /\ run (cut last) next last t) -> run (cut pc) l pc v.
Proof.
  intros prefix tail last Stay Nonempty Unique Here Interior Slot Good Bounds BP Thread Clear Size Done.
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
  set (check := [ins "test" "b" [imm 1;reg "al"];ins0 "jnz" [sym exc]] ++ slot_load (rc_cx rc) KThread "rsi" ++
    [ins "cmp" "q" [imm 8;reg "rdx"]; ins0 "jae" [sym retok]]).
  assert (Split : prefix = check ++ failure ++ [label retok]) by (unfold prefix,check; now rewrite <- !app_assoc).
  rewrite Split in First. destruct (placed_split _ _ _ _ First) as [Test _].
  refine (placed_local route c ge lo cut rep
    _ _ l _ _ _ _ _ _ (rt_refl _ _ _) Test eq_refl _
    (result_size a c ge lo l rc parent v pc exc retok _ [] Slot Good Bounds BP Thread Clear Size Label)).
  - intros dst q u j _ (-> & -> & h & h' & ->) Eq. cbn in Eq. rewrite Label in Eq. injection Eq as <-.
    destruct (Done h h') as (t & Trace & End). eapply finish_copy; [exact Stay|exact Nonempty|exact Rest| |exact Trace|exact End].
    intros. apply Interior. unfold tail,prefix in *. cbn [app List.length]. lia.
  - unfold check,slot_load,with_slot. destruct (slot _ _); intros i Member u;
      repeat (destruct Member as [<-|Member]; [apply ordinary_here; discriminate|]); contradiction.
  - intros. apply Interior. rewrite Split,length_app. lia.
Qed.

Lemma discard_result pc v exc finish :
  let lines := [ins "test" "b" [imm 1;reg "al"];ins0 "jnz" [sym exc];label finish] in
  let last := pc + List.length lines in
  placed_at code pc lines -> (forall j, pc <= j < last -> cut j = false) ->
  get_reg S64 RAX v = 0%Z ->
  (forall h, exists next, open_lreachable OutsideStep ge lo l next /\ run (cut last) next last (tested h v)) -> run (cut pc) l pc v.
Proof.
  intros lines last Here Interior Clear Done.
  destruct (placed_split code pc [ins "test" "b" [imm 1;reg "al"];ins0 "jnz" [sym exc]] [label finish] Here)
    as [First Rest].
  refine (before_result_by a c ge lo cut rep result route _ pc l v
    (fun dst q u => dst = None /\ q = l /\ exists h, u = tested h v) _ _ First _ _ _).
  - intros i [<-|[<-|[]]] u; apply ordinary_here; discriminate.
  - repeat constructor.
  - intros. apply Interior. unfold last,lines. cbn in *. lia.
  - apply result_test; [now apply clear_bit|]. intro h. split; [reflexivity|]. split; [reflexivity|now exists h].
  - intros dst q u j (-> & -> & h & ->) Eq. cbn in Eq. subst j.
    destruct (Done h) as (next & Path & End). exists next. split; [exact Path|].
    rewrite Interior by (unfold last,lines; cbn; lia). eapply routed_skip; [exact (proj1 (placed_cons _ _ _ _ Rest))|].
    now replace (S (pc + 2)) with last by (unfold last,lines; cbn; lia).
Qed.
End Tail.
