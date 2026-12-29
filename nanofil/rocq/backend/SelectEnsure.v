(** A pointer store needs an [[aux]] array even when the object has
    held only integers so far. The processor masks the flags out of
    the header and calls the runtime if the remaining address is zero. *)

From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout EmitInst Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Asm
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64File Amd64Aux Amd64ShadowRead
  Amd64LoopGuard Located Gimso SelectTerms SelectRep SelectFile SelectDriver SelectRuntime SelectPoll.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Ensure.
Context {OutsideStep : OpenIR.effect}.
Context {rt code} (a : addresses rt code) (mode : routing a) (ge : genv) (lo : layout)
  (cut : nat -> bool) (rep : function_call -> lconfig -> nat -> machine -> Prop)
  (c : function_call) (l : lconfig).
Context {result : FileCall.exit_contract}.
Let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut rep c.

Local Ltac row k := let E := fresh in let P := match goal with P : placed_at _ _ _ |- _ => P end in
  pose proof (P k _ eq_refl) as E; rewrite ?Nat.add_succ_r, ?Nat.add_0_r in E; exact E.

(** The helper needs evidence that the processor reached the call.
    Each instruction extends the execution that reached the header
    read, including the choice of flags after the mask. *)
Theorem ensure_test_by pc s base done save :
  let aux := aux_address (bytes s) base in
  reaches mode c pc s -> placed_at code pc (aux_of_lower ++ [ins0 "jnz" [sym done]]) ->
  label_pc code done = Some save -> (forall j, (pc < j < pc+4)%nat -> cut j = false) ->
  get_reg S64 RCX s = base -> 16 <= base < 2^48 -> accessible S64 (base-8) s = true ->
  FileCall.owned c (lc_mem l) s (base-8) 8 Read ->
  (forall j t, (aux <> 0 /\ j = save \/ aux = 0 /\ j = (pc+4)%nat) -> reaches mode c j t ->
    shadow_keeps s t -> get_reg S64 RDX t = aux -> run (cut j) l j t) -> run false l pc s.
Proof.
  intros aux Reach Here Target Inside C Range Map Own Next.
  assert (Addr : effective_address (mkAddress RCX (-8)) s = base-8).
  { unfold effective_address. cbn [address_base address_displacement].
    rewrite C,wrap_small; [ring|change (0 <= base + -8 < 2^64); lia]. }
  eapply advance_by with (i:=Ordinary (ILoad S64 (mkAddress RCX (-8)) RDX));
    [exact Reach|row 0%nat|apply ordinary_here; discriminate|reflexivity|reflexivity| |].
  { intros p n r Touch. injection Touch as <- <- <-. now rewrite Addr. }
  intro h. cbn [audit_step step]. rewrite Addr,Map. do 3 eexists. split; [reflexivity|]. split; [reflexivity|].
  intro R1. exists l. split; [apply rt_refl|rewrite Inside by lia].
  eapply advance_by with (i:=Ordinary (IMov S64 (SImm aux_pointer_mask) RSI));
    [exact R1|row 1%nat|apply ordinary_here; discriminate|reflexivity|reflexivity|discriminate|].
  intro h1. do 3 eexists. split; [reflexivity|]. split; [reflexivity|]. intro R2.
  exists l. split; [apply rt_refl|rewrite Inside by lia].
  eapply advance_by with (i:=Ordinary (IBinary BAnd S64 (SReg RSI) RDX));
    [exact R2|row 2%nat|apply ordinary_here; discriminate|reflexivity|reflexivity|discriminate|].
  intro h2. set (word := read_at S64 (bytes s) (base-8)).
  set (v := set_reg S64 RSI aux_pointer_mask (set_reg S64 RDX word s)).
  set (x := get_reg S64 RDX v). set (y := get_reg S64 RSI v).
  set (t := set_flags h2 (binary_flags BAnd S64 x y) (set_reg S64 RDX (Z.land x y) v)).
  exists None,(S (S (S pc))),t. split; [reflexivity|]. split; [reflexivity|]. intro R3.
  exists l. split; [apply rt_refl|rewrite Inside by lia].
  assert (Mask : Z.land x y = aux).
  { unfold x,y,v. rewrite get_set_reg_other by discriminate. rewrite !get_set_reg_same by reflexivity.
    rewrite (wrap_small S64 word) by apply read_at_range. change (Z.land word aux_pointer_mask = word mod 2^48). apply aux_mask. }
  assert (D : get_reg S64 RDX t = aux).
  { unfold t. rewrite get_reg_set_flags,get_set_reg_same by reflexivity. rewrite Mask. apply wrap_small.
    change (0 <= word mod 2^48 < 2^64). pose proof (Z.mod_pos_bound word (2^48) ltac:(lia)). lia. }
  assert (Keep : shadow_keeps s t).
  { split; [reflexivity|]. split; [reflexivity|]. intros g X Y. unfold t,v.
    now rewrite regs_set_flags,!regs_set_reg_other by assumption. }
  eapply advance_by with (i:=Jump (Some CondNE) done); [exact R3|row 3%nat|apply ordinary_here; discriminate|reflexivity|reflexivity|discriminate|].
  intro h3. cbn [audit_step]. change (condition_holds _ _) with (negb (Z.land x y =? 0)). rewrite Mask.
  destruct (Z.eqb_spec aux 0).
  - do 3 eexists. split; [reflexivity|]. split; [reflexivity|]. intro At. exists l. split; [apply rt_refl|].
    apply Next; [right; split; lia|exact At|exact Keep|exact D].
  - do 3 eexists. split; [reflexivity|]. split; [exact Target|]. intro At. exists l. split; [apply rt_refl|].
    apply Next; [left; auto|exact At|exact Keep|exact D].
Qed.
End Ensure.

(** In a single file every instruction follows the file machine.
    We use its schedule and its original reachability test. *)
Definition ensure_test {OutsideStep : OpenIR.effect} {rt code} (a : addresses rt code) hs ge lo cut rep c l {result : FileCall.exit_contract} :=
  @ensure_test_by OutsideStep rt code a (FileRun a hs) ge lo cut rep c l result.
