(** The adapter moves each pointer as two words. When all the words
    fit in registers, the body call follows the last load directly.
    Its return address points at the adapter's exception test. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs EmitObject Amd64Word Amd64Machine Amd64Flow
  Amd64ProcedureLoop Amd64LoopGuard Amd64Labels Amd64File Located Gimso SelectRep SelectFile
  SelectFragment SelectPacket SelectFastCall SelectGenericWords SelectGenericEntry SelectRoutes.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma short_bank ps : Forall (fun p => In (fst p) [W;L;P]) ps ->
  forall i rs, (List.length (Abi.fast_params ps) <= List.length rs)%nat ->
    List.length (params i ps) = List.length (Abi.fast_params ps) /\
    bank_locations (map word_class (params i ps)) (map fst rs) 0 0 =
      (map loc (firstn (List.length (Abi.fast_params ps)) rs),0,0).
Proof.
  intro Types. induction Types as [|[k n] ps K T IH]; [now split|].
  cbn [fst] in K. destruct K as [<-|[<-|[<-|[]]]].
  all: unfold Abi.fast_params in *.
  1,2: intros i [|r rs] Fit; [cbn in Fit; lia|]; destruct (IH (i+1) rs ltac:(cbn in Fit; lia)) as [Eq Bank];
    unfold Abi.fast_params,params in *; cbn; now rewrite Eq,Bank.
  intros i [|r [|q rs]] Fit; try (cbn in Fit; lia).
  destruct (IH (i+1) rs ltac:(cbn in Fit; lia)) as [Eq Bank].
  unfold Abi.fast_params,params in *. cbn. now rewrite Eq,Bank.
Qed.

Definition loads name ws := let ts := map (adapter_word false) ws in
  let ls := fst (fst (typed_locations ws Plan.Registers)) in
  adapter_stack ts ls name ++ adapter_registers ts ls name.

Definition prologue name need ws := start (name ++ ".short")%string need ++
  ins "mov" "q" [reg "rdi";reg "rbx"] :: loads name ws ++ [indirect_line].

Definition epilogue name res := tl (generic_entry_call res 0 (name ++ ".done")%string) ++
  [ins "pop" "q" [reg "rbx"];ins0 "ret" []].

Lemma split_entry name f tag need ws res :
  Abi.public_object f = Some (FastAndGeneric tag need ws res) ->
  Forall (fun p => In (fst p) [W;L;P]) (fn_params f) ->
  (List.length (Abi.fast_params (fn_params f)) <= List.length bank)%nat ->
  In (fn_ret f) [RVoid; RClass W; RClass L; RClass P] ->
  variadic_func f = false /\ need = 8 * Z.of_nat (List.length (fn_params f)) /\
  ws = Abi.generic_params (map fst (fn_params f)) /\ (List.length ws <= List.length bank)%nat /\
  Abi.adapter_return (fn_ret f) = Some res /\ ar_return res = Plan.Registers /\
  tl (tl (generic_entry name need ws res)) = prologue name need ws ++ epilogue name res ++
    short_args (name ++ ".short")%string need.
Proof.
  intros Obj Types Fit Result. unfold Abi.public_object in Obj. cbn zeta in Obj.
  destruct (Abi.adapter_return _) as [r|] eqn:Return; [|discriminate].
  destruct (variadic_func f); [discriminate|]. destruct (Abi.signature _ _) as [sg|]; [|discriminate].
  destruct (Z.eqb sg Abi.never_signature); [discriminate|].
  injection Obj as <- <- <- <-. split; [reflexivity|]. split; [now rewrite Zlength_correct,length_map|]. split; [reflexivity|].
  destruct (short_bank _ Types 0 bank Fit) as [Len Bank].
  split; [exact (eq_ind_r (fun k => (k <= List.length bank)%nat) Fit Len)|]. split; [reflexivity|].
  assert (Reg : ar_return r = Plan.Registers).
  { destruct Result as [E|[E|[E|[E|[]]]]]; rewrite <- E in Return; injection Return as <-; reflexivity. }
  split; [exact Reg|].
  assert (Call : generic_entry_call r 0 (name ++ ".done")%string =
    indirect_line :: tl (generic_entry_call r 0 (name ++ ".done")%string)).
  { destruct Result as [E|[E|[E|[E|[]]]]]; rewrite <- E in Return; injection Return as <-; reflexivity. }
  change (typed_locations (Abi.generic_params (map fst (fn_params f))) Plan.Registers =
    (map loc (firstn (List.length (Abi.fast_params (fn_params f))) bank),0,0)) in Bank.
  unfold generic_entry,prologue,epilogue,loads. rewrite Reg,Bank.
  change (stack_bytes 0) with 0. rewrite Call at 1. cbn [tl fst app start ret_buffer_reservation reserve_stack].
  now rewrite <- !app_assoc.
Qed.
