(** A function [[getter]] computes a payload address in two registers.
    Only its return reads memory. We charge that read to the eight
    bytes that the caller pushed before the getter started. *)
From Stdlib Require Import List String ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require ImageViews.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Amd64AuditRegisters Amd64AuditTransfer Gimso SelectTerms
  SelectRep SelectRuntime SelectStack SelectReturn SelectCrossEdge SelectFunctionGet FunctionImage FileCuts.
From Backend Require SelectCall.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma popped u k b : 8 <= stack u -> wrap S64 b = b -> limit u - stack_slack <= stack u - 8 ->
  let v := push_address u k in let y := set_reg S64 RDX b (set_reg S64 RAX b v) in
  let t := set_reg S64 RSP (stack u) y in
  mapped t = mapped u /\ (forall x, ~ (limit u - stack_slack <= x < stack u) -> bytes t x = bytes u x) /\
  kept_regs u t caller_saved /\ reg64_at t RAX = b /\ reg64_at t RDX = b.
Proof.
  intros Bound Small Low v y t. split; [reflexivity|]. split.
  - intros x X. unfold t,y,v,push_address. cbn [bytes set_reg set_bytes].
    rewrite wrap_small by (unfold stack in *; pose proof (get_reg_range S64 RSP u); lia).
    apply write_bytes_outside. cbn. lia.
  - split.
    + intros r Safe. unfold t,y,v,push_address. assert (Dec : {r = RSP} + {r <> RSP}) by decide equality.
      destruct Dec as [->|Ne].
      * rewrite get_set_reg_same by reflexivity. apply wrap_small,get_reg_range.
      * repeat rewrite get_set_reg_other by (assumption || (intro Eq; subst r; apply Safe; simpl; auto)). reflexivity.
    + unfold reg64_at,t,y. split; repeat rewrite get_set_reg_other by discriminate;
        rewrite get_set_reg_same by reflexivity; exact Small.
Qed.

Section Getter.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable relocate : id -> string -> option Z.
Variable V : @ImageViews.views count.
Variable i : id.
Variable D : footprint.
Variable c : function_call.
Let A := files i.
Let w := ImageViews.active_world V i D.

Theorem getter : getter_structure files locate relocate V i D c.
Proof.
  intros j q n p u m receive B (_ & _ & (os & Built & Code & Unique) & _) Honest _
    (Ne & Label & _) (_ & Test & _) History Request [Hit Apart] (Bound & Room & Map) _ Limit Low High.
  destruct Request as [b Outside Ok Row].
  destruct (linked_functions _ _ Honest _ _ Row) as [Symbol Header].
  pose proof (Header u m History) as (Range & _).
  assert (Small : wrap S64 b = b) by (apply wrap_small; cbn; lia).
  fold B in Label,Test. rewrite Code in Label,Unique.
  destruct (function_position _ _ _ Built Unique (local_definition _ _ Test)) as (dst & At & Lines & _).
  rewrite Label in At. inversion At; subst dst. rewrite <- Code in Lines.
  pose proof (Lines 0%nat _ eq_refl) as LeaAt. pose proof (Lines 1%nat _ eq_refl) as MovAt.
  pose proof (Lines 2%nat _ eq_refl) as RetAt. rewrite Nat.add_0_r in LeaAt.
  rewrite Nat.add_1_r in MovAt. replace (q+2)%nat with (S (S q)) in RetAt by lia.
  set (k := address_of (addr A) (S p)). set (v := push_address u k).
  set (x := set_reg S64 RAX b v). set (y := set_reg S64 RDX b x). set (t := set_reg S64 RSP (stack u) y).
  assert (SP : stack y = stack u - 8).
  { unfold y,x,stack. rewrite !get_set_reg_other by discriminate. now apply pushed_stack. }
  assert (PC : caller_pc y = k).
  { unfold caller_pc,y,x,stack. rewrite !get_set_reg_other by discriminate. exact (SelectCall.saved_address (addr A) u (S p) Bound). }
  assert (Read : accessible S64 (stack y) y = true) by (rewrite SP; exact Map).
  assert (Lea : forall h, step files locate relocate j q h
    (ins "lea" "q" [ORip (EmitObject.payload_of (function_object_symbol (name_text n)));reg "rax"]) v =
    Some (next j (S q) None,x)).
  { intro h. unfold step. change (foreign _ _ _ _ _ _) with (@None (id * nat)).
    match goal with |- context [file_step ?a ?h ?p ?l ?s] =>
      assert (Run : file_step a h p l s = Some (Go (S q),x)) end.
    { change (option_map (fun header => (Go (S q),set_reg S64 RAX (header+16) v))
        (symbol_address (rt B) (function_object_symbol (name_text n))) = Some (Go (S q),x)).
      rewrite Symbol. cbn [option_map]. now rewrite Z.sub_add. }
    now rewrite Run. }
  assert (Mov : forall h, step files locate relocate j (S q) h (ins "mov" "q" [reg "rax";reg "rdx"]) x =
    Some (next j (S (S q)) None,y)).
  { intro h. change (Some (next j (S (S q)) None,set_reg S64 RDX (get_reg S64 RAX x) x) = Some (next j (S (S q)) None,y)).
    unfold x. rewrite get_set_reg_same by reflexivity. now rewrite Small. }
  assert (Ret : forall h, step files locate relocate j (S (S q)) h (ins0 "ret" []) y =
    Some (next i (S p) (Some (back j i (S p) t)),t)).
  { intro h. unfold step. rewrite pop_address by exact Read. rewrite PC,SP,Z.sub_add.
    unfold k,A. rewrite (Apart j Ne),Hit. reflexivity. }
  exists (fun r s => (r = q /\ s = v) \/ (r = S q /\ s = x) \/ (r = S (S q) /\ s = y)).
  split; [left; now split|]. intros r s [[-> ->]|[[-> ->]|[-> ->]]].
  all: lazymatch goal with H : nth_error _ ?pc = Some _ |- recognised _ ?pc /\ _ =>
    split; [intros op suf args Eq; rewrite H in Eq; inversion Eq; subst; eexists; reflexivity|];
    split; [intros op suf args Eq h; fold B in Eq; rewrite H in Eq; inversion Eq; subst; eexists; eexists; first [apply Lea|apply Mov|apply Ret]|];
    split; [intros ir access (op & suf & args & effect & Eq & Decode & Touch); rewrite H in Eq; inversion Eq; subst;
      injection Decode as <-; try discriminate|split; [do 3 eexists; exact H|intros l h action z Eq Run; rewrite H in Eq; inversion Eq; subst l]] end.
  - rewrite Lea in Run. inversion Run; subst. left. exists (S q). split; [reflexivity|right; left; now split].
  - rewrite Mov in Run. inversion Run; subst. left. exists (S (S q)). split; [reflexivity|right; right; now split].
  - change (Some (effective_address (mkAddress RSP 0) y,8,Syntax.Read) = Some (access_address access,access_size access,access_rights access)) in Touch.
    injection Touch as Address Size Rights. left. left. rewrite <- Address, <- Size, <- Rights.
    change (limit (call_machine c) - stack_slack <= wrap S64 (stack y + 0) /\
      wrap S64 (stack y + 0) + 8 <= stack (call_machine c) + 8 /\
      (Syntax.Read = Write -> wrap S64 (stack y + 0) + 8 <= stack (call_machine c))).
    rewrite Z.add_0_r,wrap_small by apply get_reg_range. lia.
  - rewrite Ret in Run. inversion Run; subst. right. split; [reflexivity|exact (popped u k b Room Small Low)].
Qed.
End Getter.
