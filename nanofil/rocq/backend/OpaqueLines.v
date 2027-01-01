(** The generic label skips the whole fast arm. The sentinel omits
    that arm altogether, although the current dynamic decoder excludes it. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Text Plan Layout EmitInst Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64File SelectFastGuard SelectFastCall SelectDriver OpaqueRoute.
From Backend Require SelectAdapterCall SelectIndirectSetup SelectDynamicForm SelectGenericSetup SelectReservation.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma fast rc ws : exists setup,
  SelectIndirectSetup.fast_send rc ws = setup ++ [indirect_line].
Proof.
  unfold SelectIndirectSetup.fast_send,entry_call. rewrite !app_assoc. eexists. reflexivity.
Qed.

Lemma miss rc b idx args d :
  SelectDynamicForm.slow_lines rc b idx args d =
    [ins0 "jmp" [sym (local_label (rc_cx rc) b (decimal idx) "done")];
     label (local_label (rc_cx rc) b (decimal idx) "generic")] ++
    SelectGenericSetup.setup rc args ++ SelectAdapterCall.generic_line :: SelectDynamicForm.return_lines rc b idx d.
Proof. reflexivity. Qed.

Lemma sentinel rc b index r ws ch size cells need results :
  rindirect_call rc b index Abi.never_signature r ws ch size cells need results =
    outline_ensure (rc_cx rc) size (local_label (rc_cx rc) b index "outline") ++
    flat_map (rgeneric_call_arg rc) cells ++ slot_load (rc_cx rc) KThread "rdi" ++
    slot_load (rc_cx rc) KAux "rsi" ++
    [ins "mov" "l" [imm size;reg "edx"];SelectAdapterCall.generic_line;
     ins "test" "b" [imm 1;reg "al"];ins0 "jnz" [sym (special_label (rc_cx rc) "exc")]] ++
    rgeneric_results rc need results (local_label (rc_cx rc) b index "retok") ++
    [label (local_label (rc_cx rc) b index "done")].
Proof. reflexivity. Qed.

Theorem unresolved {rt code} (a:addresses rt code) u b tag sig :
  let p := b + offset tag sig in let target := read_at S64 (bytes u) p in
  16 <= b < 2^48 -> get_reg S64 RSI u = b -> accessible S64 p u = true ->
  line_at a target = None -> external_at a target = None ->
  forall h pc, file_step a h pc (call_line tag sig) u = None.
Proof.
  intros p target Range Base Map Local External h pc.
  set (q := mkAddress RSI (offset tag sig)).
  assert (D : file_decode code (call_line tag sig) = Some (Extra (Indirect q)))
    by (unfold call_line,q,offset; destruct (tag =? sig); reflexivity).
  assert (Addr : effective_address q u = p).
  { change (wrap S64 (get_reg S64 RSI u + offset tag sig) = p). rewrite Base,wrap_small; [reflexivity|].
    change (0 <= b + offset tag sig < 2^64). unfold offset. destruct (tag =? sig); lia. }
  rewrite (extra_decoded a h pc _ _ u D). cbn [extra_step]. unfold target in Local,External. now rewrite Addr,Map,Local,External.
Qed.
