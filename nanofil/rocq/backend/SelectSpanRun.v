(** A [[span_test]] reads the pointer before it writes the answer.
    Its result can therefore reuse the address register. The located
    program advances when the last move installs that result. *)

From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout EmitInst Emit Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64AuditDecode
  Amd64AuditEffect Amd64File Amd64Labels Amd64AllocatedHome Located Gimso SelectRep SelectFile SelectFragment
  SelectRoutes SelectALU SelectSpanBounds SelectSpanGuard SelectSpanBranch SelectFootprint SelectRetained
  SelectScalar SelectAccessSetup SelectLet SelectMoves.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition span_code rc b idx low high p d :=
  let site := local_label (rc_cx rc) b idx in
  rload rc p L "a" ++ rlower_load rc p "rcx" ++
    span_paths (site "span0") (site "span1") low high ++ rstore_key rc "rax" (KTmp d).

Lemma span_lines rc b idx low high p d :
  rspan_test_lines rc b idx low high p d = span_code rc b idx low high p d.
Proof.
  unfold rspan_test_lines,span_code,rflight_load,span_paths,span_tests. now rewrite <- !app_assoc.
Qed.

Section Run.
Context {OutsideStep : OpenIR.effect}.
Context {rt code} (a : addresses rt code) (c : function_call) (ge : genv) (lo : layout) (l : lconfig)
  (route : routing a) (cut : nat -> bool) (rep : function_call -> lconfig -> nat -> machine -> Prop).
Context {result : FileCall.exit_contract}.
Let run := run_by route (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut rep c.

Lemma result_move rc d dst v bit : nm_find d (rc_reg rc) = Some dst ->
  get_reg S64 RAX v = bit -> wrap S32 bit = bit ->
  moves a c lo l v (rstore_key rc "rax" (KTmp d)) (set_reg S64 (home_register dst) bit v).
Proof.
  intros Reg V Small. unfold rstore_key. rewrite Reg.
  eapply decoded_move with (i:=IMov (width (temp_is_w rc d)) (SReg RAX) (home_register dst));
    [auto|destruct (temp_is_w rc d),dst; reflexivity|intros; discriminate|].
  intro h. cbn [Amd64Step.step source_value].
  assert (Fits : wrap (width (temp_is_w rc d)) bit = bit).
  { destruct (temp_is_w rc d); [exact Small|rewrite <- V; apply wrap_wrap]. }
  assert (Value : get_reg (width (temp_is_w rc d)) RAX v = wrap (width (temp_is_w rc d)) bit).
  { rewrite <- V. unfold get_reg. now rewrite wrap_narrower by (destruct (temp_is_w rc d); cbn; lia). }
  now rewrite Value,zero_upper,Fits.
Qed.

Lemma span_run w md K ro arrays rc b idx low high p d x lw cap pc u :
  let lines := span_code rc b idx low high p d in let last := (pc + List.length lines)%nat in
  let mid := set_reg S64 RAX x u in
  let bit := probe u lw x low high in
  moves a c lo l u (rload rc p L "a") mid ->
  moves a c lo l mid (rlower_load rc p "rcx") (set_reg S64 RCX lw mid) ->
  wrap S64 x = x -> wrap S64 lw = lw ->
  unique_labels code = true -> placed_at code pc lines -> (forall j, (pc < j < last)%nat -> cut j = false) ->
  retained_on w md c l u K ro arrays -> lower_on K (lc_mem l) ro u lw cap -> linked_lower rt ro lw cap ->
  SelectTerms.guard_operand lo l lw cap ->
  (forall v, delivered u RAX bit v -> wrap S32 bit = bit -> exists t next,
    moves a c lo l v (rstore_key rc "rax" (KTmp d)) t /\ lreachable ge lo l next /\
    run (cut last) next last t) -> run false l pc u.
Proof.
  intros lines last first bit Load Lower X Word Unique Here Open Heap Root Link Current End.
  set (site := local_label (rc_cx rc) b idx).
  set (tests := span_paths (site "span0") (site "span1") low high).
  set (tail := tests ++ rstore_key rc "rax" (KTmp d)).
  pose proof (word_load_stays a route rc p "a") as Addr.
  pose proof (lower_stays a route rc p "rcx") as Low.
  destruct Load as (op & suf & args & A & Permit & Step).
  destruct Lower as (op' & suf' & args' & B & Allow & Next).
  change (placed_at code pc (rload rc p L "a" ++ rlower_load rc p "rcx" ++ tail)) in Here.
  rewrite A in Addr,Here. rewrite B in Low,Here. cbn [app] in Here.
  destruct (placed_cons _ _ _ _ Here) as [At Rest]. destruct (placed_cons _ _ _ _ Rest) as [At' Placed].
  destruct (placed_split _ _ _ _ Placed) as [Test Move].
  set (mid := (S (S pc) + List.length tests)%nat) in *.
  assert (Len : last = (mid + List.length (rstore_key rc "rax" (KTmp d)))%nat).
  { unfold last,lines,span_code,mid,tests,site. rewrite A,B,!length_app. cbn [List.length]. lia. }
  assert (Stop : (S (S pc) < mid < last)%nat).
  { assert (Pos : (0 < List.length tests)%nat) by (cbn; lia).
    rewrite Len. unfold mid,rstore_key,slot_store,with_slot. destruct (nm_find d _); [|destruct (slot _ _)]; cbn [List.length todo]; lia. }
  eapply routed_line; [exact At|exact (Addr _ (or_introl eq_refl) u)|exact Permit|]. intro h. rewrite Step.
  exists l. split; [apply rt_refl|]. rewrite Open by lia.
  eapply routed_line; [exact At'|exact (Low _ (or_introl eq_refl) first)|exact Allow|]. intro h'. rewrite Next.
  exists l. split; [apply rt_refl|]. rewrite Open by lia.
  eapply span_segment with (x:=x); [exact Unique|exact Test| |exact Heap|exact Root|exact Link|exact Current| | | |].
  - intros j Range. apply Open. fold tests in Range. lia.
  - split; [reflexivity|]. split; [reflexivity|]. intros q [->|[->|[r ->]]] Ne; try destruct r; reflexivity.
  - unfold first. rewrite get_set_reg_other by discriminate. now rewrite get_set_reg_same by easy.
  - now rewrite get_set_reg_same by easy.
  - intros v Result. fold tests mid. rewrite Open by lia.
    assert (Small : wrap S32 bit = bit).
    { unfold bit,probe,span_bit. destruct (lw =? 0); [reflexivity|]. destruct (_ && _ && _)%bool; reflexivity. }
    destruct (End v Result Small) as (t & next & (o & s & ops & Eq & Safe & Store) & Reach & Done).
    rewrite Eq in Move,Len. destruct (placed_cons _ _ _ _ Move) as [Save _].
    cbn [List.length] in Len. rewrite Nat.add_1_r in Len.
    eapply routed_line; [exact Save| |exact Safe|].
    { apply ordinary_here. unfold rstore_key,slot_store,with_slot in Eq.
      destruct (nm_find d _) in Eq; [|destruct (slot _ _) in Eq]; inversion Eq; discriminate. }
    intro z. rewrite Store. exists next. rewrite <- Len. auto.
Qed.
End Run.
