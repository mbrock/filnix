(** The adapter reserves stack space for words that do not fit in
    registers. The body returns to the instruction that releases
    this space, or to the exception test if all words fit. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs EmitObject Amd64Word Amd64Machine Amd64Flow
  Amd64ProcedureLoop Amd64LoopGuard Amd64Labels Amd64File Located Gimso SelectRep SelectFile
  SelectFragment SelectPacket SelectFastCall SelectGenericWords SelectGenericEntry SelectRoutes.
From Backend Require SelectHomes.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition loads name ws := let ts := map (adapter_word false) ws in
  let ls := fst (fst (typed_locations ws Plan.Registers)) in
  adapter_stack ts ls name ++ adapter_registers ts ls name.

Definition prologue name need ws pop := start (name ++ ".short")%string need ++
  [ins "mov" "q" [reg "rdi";reg "rbx"]] ++ reserve_stack pop ++ loads name ws ++ [indirect_line].

Definition epilogue name res pop := tl (generic_entry_call res pop (name ++ ".done")%string) ++
  [ins "pop" "q" [reg "rbx"];ins0 "ret" []].

Lemma split_entry name f tag need ws res :
  let pop := stack_bytes (SelectHomes.stack_words f) in
  Abi.public_object f = Some (FastAndGeneric tag need ws res) ->
  In (fn_ret f) [RVoid; RClass W; RClass L; RClass P; RClass Double] ->
  variadic_func f = false /\ need = 8 * Z.of_nat (List.length (fn_params f)) /\
  ws = Abi.generic_params (map fst (fn_params f)) /\
  Abi.adapter_return (fn_ret f) = Some res /\ ar_return res = Plan.Registers /\
  tl (tl (generic_entry name need ws res)) = prologue name need ws pop ++ epilogue name res pop ++
    short_args (name ++ ".short")%string need.
Proof.
  intros pop Obj Result. unfold Abi.public_object in Obj. cbn zeta in Obj.
  destruct (Abi.adapter_return _) as [r|] eqn:Return; [|discriminate].
  destruct (variadic_func f); [discriminate|]. destruct (Abi.signature _ _) as [sg|]; [|discriminate].
  destruct (Z.eqb sg Abi.never_signature); [discriminate|].
  injection Obj as <- <- <- <-. split; [reflexivity|]. split; [now rewrite Zlength_correct,length_map|]. split; [reflexivity|].
  split; [reflexivity|].
  assert (Reg : ar_return r = Plan.Registers).
  { destruct Result as [E|[E|[E|[E|[E|[]]]]]]; rewrite <- E in Return; injection Return as <-; reflexivity. }
  split; [exact Reg|].
  assert (Call : generic_entry_call r pop (name ++ ".done")%string =
    indirect_line :: tl (generic_entry_call r pop (name ++ ".done")%string)).
  { destruct Result as [E|[E|[E|[E|[E|[]]]]]]; rewrite <- E in Return; injection Return as <-; reflexivity. }
  assert (Same : typed_locations (Abi.generic_params (map fst (fn_params f))) Plan.Registers =
    typed_locations (Abi.fast_params (fn_params f)) Plan.Registers).
  { unfold typed_locations. now rewrite (classes _ 0). }
  unfold generic_entry,prologue,epilogue,loads. rewrite Reg,Same.
  unfold pop,SelectHomes.stack_words in *. destruct (typed_locations _ _) as [[ls ns] nx].
  cbn [fst snd] in Call. rewrite Call at 1. cbn [tl fst snd app start ret_buffer_reservation].
  now rewrite <- !app_assoc.
Qed.
