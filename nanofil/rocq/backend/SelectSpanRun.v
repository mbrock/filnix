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
  address_lines rc p None ++ rlower_load rc (Tmp p) "rcx" ++
    span_paths (site "span0") (site "span1") low high ++ rstore_key rc "rax" (KTmp d).

Lemma span_lines rc b idx low high p d :
  rspan_test_lines rc b idx low high (Tmp p) d = span_code rc b idx low high p d.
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

Lemma span_run w md K ro arrays entry rc b idx low high p d src dst off cap pc u :
  let lines := span_code rc b idx low high p d in let last := (pc + List.length lines)%nat in
  let x := get_reg S64 (home_register src) u in let lw := read_at S64 (bytes u) (get_reg S64 RBP u-off) in
  let bit := probe u lw x low high in
  nm_find p (rc_reg rc) = Some src -> nm_find d (rc_reg rc) = Some dst ->
  slot (rc_cx rc) (KLower (KTmp p)) = Some off -> slot_access rc c entry (lc_mem l) u off S64 Read ->
  unique_labels code = true -> placed_at code pc lines -> (forall j, (pc < j < last)%nat -> cut j = false) ->
  retained_on w md c l u K ro arrays -> lower_on K (lc_mem l) ro u lw cap -> linked_lower rt ro lw cap ->
  SelectTerms.guard_operand lo l lw cap ->
  (forall v, delivered u RAX bit v -> wrap S32 bit = bit -> exists next, lreachable ge lo l next /\
    run (cut last) next last (set_reg S64 (home_register dst) bit v)) -> run false l pc u.
Proof.
  intros lines last x lw bit Reg Dst Slot Access Unique Here Open Heap Root Link Current End.
  set (site := local_label (rc_cx rc) b idx).
  set (tests := span_paths (site "span0") (site "span1") low high).
  set (tail := tests ++ rstore_key rc "rax" (KTmp d)).
  assert (Nonempty : tail <> []) by discriminate.
  refine (setup_segment_by a c lo l entry rc p x None 0 off u route ge cut rep pc tail l
    (address_move a c lo l rc u p src Reg) Slot Access
    (rt_refl _ _ _) Here Nonempty Open _).
  intros Len Placed A C _. destruct (placed_split _ _ _ _ Placed) as [Test Move].
  set (mid := (S (S pc) + List.length tests)%nat) in *.
  change (List.length lines = S (S (List.length tail))) in Len.
  assert (Stop : last = S mid).
  { unfold last,mid. rewrite Len. unfold tail. rewrite length_app. unfold rstore_key. rewrite Dst. cbn [List.length]. lia. }
  assert (Fits : raw_address x 0 = x) by (unfold raw_address; rewrite Z.add_0_r; apply Z.mod_small,get_reg_range).
  eapply span_segment; [exact Unique|exact Test| |exact Heap|exact Root|exact Link|exact Current| |exact (eq_trans A Fits)|exact C|].
  - intros j Range. apply Open. fold tests in Range. lia.
  - split; [reflexivity|]. split; [reflexivity|]. intros q [->|[->|[r ->]]] Ne; try destruct r; reflexivity.
  - intros v Result. fold tests mid. rewrite Open by (unfold mid in *; lia).
    assert (Small : wrap S32 bit = bit).
    { unfold bit,probe,span_bit. destruct (lw =? 0); [reflexivity|]. destruct (_ && _ && _)%bool; reflexivity. }
    destruct (result_move _ _ _ v bit Dst (proj2 Result) Small) as (op & suf & args & Eq & Safe & Step).
    rewrite Eq in Move. destruct (placed_cons _ _ _ _ Move) as [At _].
    eapply routed_line; [exact At|apply ordinary_here; unfold rstore_key in Eq; rewrite Dst in Eq; inversion Eq; discriminate|exact Safe|]. intro h. rewrite Step. rewrite Stop in End. now apply End.
Qed.
End Run.
