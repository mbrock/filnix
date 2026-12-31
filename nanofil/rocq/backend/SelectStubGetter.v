(** A weak thunk calls a [[getter]] before it checks the callee's
    signature. A label in the same file would turn that call into a
    local jump and bypass the resolver that supplies the function. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Abi Layout Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AuditEffect Amd64AuditRegisters
  Amd64AuditTransfer Amd64File Located Gimso SelectRep SelectFile SelectRuntime SelectSpill.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition external md code ref n := match ref,find_direct n md,find_alias n md,getter_target (module_symbols md) n,
    label_pc code (getter_symbol (name_text n)) with
  | RefStrong,None,None,GetExternal y,None => name_eqb n y &&
      negb (existsb (fun item => match item with
        | IData _ LExternVariadic _ _ => false
        | IData z _ _ _ => name_eqb n z | _ => false end) md)
  | _,_,_,_,_ => false end.

Definition accepts md code ref n := external md code ref n && negb (is_free_name n).

Lemma external_spec md code ref n : external md code ref n = true ->
  ref = RefStrong /\ label_pc code (getter_symbol (name_text n)) = None /\
  find_direct n md = None /\ find_alias n md = None /\ getter_target (module_symbols md) n = GetExternal n /\
  (forall lk align items, In (IData n lk align items) md -> lk = LExternVariadic).
Proof.
  unfold external. destruct ref; try discriminate. destruct (find_direct _ _) eqn:D; [discriminate|].
  destruct (find_alias _ _) eqn:A; [discriminate|]. destruct (getter_target _ _) eqn:Get; try discriminate.
  destruct (label_pc _ _) eqn:L; [discriminate|]. rewrite !andb_true_iff,!negb_true_iff.
  intros [Eq Data]. apply term_eqb_eq in Eq. rewrite <- Eq. repeat split. intros lk align items Member.
  apply not_true_iff_false in Data. rewrite existsb_exists in Data.
  destruct lk; try reflexivity.
  all: exfalso; apply Data; eexists; split; [exact Member|apply term_eqb_refl].
Qed.

Lemma outside md code ref n f b d args : accepts md code ref n = true ->
  In (IFunc f) md -> In b (fn_blocks f) -> In (Call d (Global n) args) (b_insts b) ->
  outside_name md n /\ ref = RefStrong /\ label_pc code (getter_symbol (name_text n)) = None.
Proof.
  unfold accepts. rewrite andb_true_iff,negb_true_iff. intros [Ext Free] F B I.
  destruct (external_spec _ _ _ _ Ext) as (Ref & Label & D & A & Get & Data).
  split; [|now split]. split; [exists f,b,d,args; auto|]. auto 6.
Qed.

(** The file machine hands the helper the state before the push.
    The caller must still own the word where a native call would
    write its return address. *)
Lemma resolve_getter w md {rt code} (a : addresses rt code) c lo l n v m :
  honest w rt -> SelectRuntime.ready w md c -> (imported w n = true /\ exists b, function_lower w n = Some b) ->
  label_pc code (getter_symbol (name_text n)) = None -> represents_memory w v m ->
  stack v mod 16 = 0 -> 8 <= stack v -> accessible S64 (stack v-8) v = true ->
  limit v = limit (call_machine c) -> limit v - stack_slack <= stack v - 8 -> stack v <= stack (call_machine c) ->
  trace a c lo l [ins0 "call" [plt (getter_symbol (name_text n))]] v (fun t =>
    mapped t = mapped v /\ (forall x, ~ (limit v - stack_slack <= x < stack v) -> bytes t x = bytes v x) /\
    kept_regs v t caller_saved /\ represents_memory w t m /\
    exists b, function_lower w n = Some b /\ reg64_at t RAX = b /\ reg64_at t RDX = b).
Proof.
  intros H R (Import & b & Row) Label Hist Aligned Space Access Limit Floor Top.
  destruct (external_get _ _ H n b v m Import Row Hist Aligned Space Access) as (t & Call & Map & Bytes & Kept & X & Y).
  split.
  - exists (Basic (Invoke (getter_symbol (name_text n)))). split.
    + unfold file_decode. change (local_call _ _) with (label_pc code (getter_symbol (name_text n))). now rewrite Label.
    + intros p len need Touch. rewrite file_attempted_basic in Touch. injection Touch as <- <- <-.
      left. left. fold (stack v). rewrite wrap_small; [lia|]. pose proof (get_reg_range S64 RSP v). unfold stack in *. lia.
  - intros h pc. exists t. split.
    + rewrite (external_plt a h pc _ v Label ltac:(discriminate) ltac:(discriminate)).
      change (helper_result rt pc (getter_symbol (name_text n)) v = Some (Go (S pc),t)). unfold helper_result. now rewrite Call.
    + split; [exact Map|]. split; [exact Bytes|]. split; [exact Kept|]. split; [|now exists b].
      apply (proj1 (private_stable _ _ _ R v t m Hist ltac:(intros x Away; split; [apply Bytes; lia|now rewrite Map]))).
Qed.
