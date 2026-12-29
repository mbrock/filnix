(** The caller loads the argument registers before it reads the fast
    entry address. An imported function uses the same registers as a
    local function, but the call ends the local instruction sequence. *)

From Stdlib Require Import String List ZArith Relations Lia.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditCompiler Amd64File
  Amd64StaticUsesLines Amd64LoopGuard Located LocatedAllocation Gimso SelectRep SelectStack SelectCall
  SelectReturn SelectDriver SelectInv SelectLocal SelectFragment SelectFile SelectInvoke SelectPacket
  SelectFastCall SelectRoutes.
From Backend Require SelectRuntime SelectRetained.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma fast_segment {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge hs c s u l pc pl rc off base e R args xs zs
    (after : function_call -> lconfig -> nat -> machine -> Prop) :
  let lo := layout_of md in let f := lf_fn (lc_frame l) in let sy := Abi.module_symbols md in
  let lines := rfast_call rc Plan.Registers (Abi.fast_args args) None in let last := (pc + length lines)%nat in
  let result := FileCall.result (SelectRuntime.function_lower w) in
  let t := prepare_fast (tls s) base (place bank zs u) in
  SelectRuntime.ready w md c -> SelectRetained.resident w md c l u -> active_frame w md os a c s l u ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc -> rc_framed rc = true ->
  slot (rc_cx rc) KAux = Some off -> 8 <= off <= depth rc -> contents s u off = base ->
  packed rc s u e R args xs zs -> (length zs <= length bank)%nat -> placed_at (output_lines os) pc lines ->
  (forall i, (pc < i < last)%nat -> cuts os md i = false) ->
  (forall j, S j = last -> SelectRuntime.represents_memory w t (lc_mem l) ->
    nth_error (output_lines os) j = Some indirect_line -> cuts os md j = false ->
    segment FileCall.owned result a hs ge lo (cuts os md) after c false l j t) ->
  segment FileCall.owned result a hs ge lo (cuts os md) after c false l pc u.
Proof.
  intros lo f sy lines last result t Ready Roots State Plan Ctx Framed Aux Range Word Given Fits Here Inside Next.
  pose proof State as [(p & z & P0 & A & Body) Area _ [ls [Chain Count]] _ Cont Align Limit _].
  change (Abi.lower_function sy f = Some p) in P0. rewrite Plan in P0. injection P0 as <-.
  change (allocated_context sy f pl = Some z) in A. rewrite Ctx in A. injection A as <-.
  specialize (Area _ _ Plan Ctx). pose proof (body_frame _ _ _ _ _ Body) as Frame.
  destruct (exit_link _ _ _ Area Framed) as (_ & d & Slot & Bound).
  destruct (current_call w md os a c s f (lc_callers l) Cont) as (parent & Eq & Borrow).
  set (prefix := loads rc (Abi.fast_args args) bank ++
    [ins "mov" "q" [Layout.mem (-d) "rbp";reg "rdi"];ins "mov" "q" [Layout.mem (-off) "rbp";reg "rsi"]]).
  assert (Lines : lines = prefix ++ [indirect_line]).
  { unfold lines,prefix. rewrite <- app_assoc. exact (fast_lines _ _ _ _ _ _ _ _ _ _ Given Fits Slot Aux). }
  rewrite Lines in Here. destruct (placed_split _ _ _ _ Here) as [Start Call].
  destruct (placed_cons _ _ _ _ Call) as [At _].
  assert (Length : length prefix = (length zs + 2)%nat).
  { unfold prefix. rewrite length_app,(proj1 (load_shapes _ _ _ _ _ _ _ _ bank [] Given Fits)). reflexivity. }
  assert (End : S (pc + length prefix) = last) by (unfold last; rewrite Lines,length_app; cbn [length]; lia).
  set (post := fun (dst : option target) cfg v => dst = None /\ cfg = l /\ v = t).
  assert (Run : fragment result a parent ge lo post prefix pc l u).
  { pose proof (fast_setup (functions:=SelectRuntime.function_lower w) a parent ge lo post pc l rc u e R args xs zs d off base []) as Send.
    cbn zeta in Send. rewrite <- Eq in Send. apply (Send Area Frame Given Fits Slot Bound Aux Range Word). repeat split. }
  assert (Outer : fragment result a c ge lo post prefix pc l u).
  { destruct Borrow as [->|[Borrow [at' Local]]]; [exact Run|]. rewrite Eq in Chain,Local.
    eapply nested_fragment; [exact Chain|exact Borrow|exact Local|exact Run]. }
  assert (Open : cuts os md (pc + length prefix) = false) by (apply Inside; lia).
  destruct prefix; [cbn in Length; lia|].
  refine (placed_continuation FileCall.owned result a hs c ge lo (cuts os md) after post _ l _ _ _ _ _
    (rt_refl _ _ _) Start eq_refl ltac:(intros; apply Inside; lia) Outer).
  intros dst cfg v i _ (-> & -> & ->) To. cbn [destination] in To. subst i. rewrite Open. apply Next; try assumption.
  destruct Roots as (K & ro & arrays & Heap & _).
  destruct (placed u bank zs (incl_refl _)) as (Bytes & Mapped & _).
  refine (proj1 (SelectRuntime.private_stable _ _ _ Ready _ t _ (SelectRetained.history_at _ _ _ _ _ _ _ _ Heap) _)).
  intros x _. split; [exact (f_equal (fun b => b x) Bytes)|exact (f_equal (fun b => b x) Mapped)].
Qed.
