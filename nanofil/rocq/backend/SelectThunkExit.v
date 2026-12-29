(** A fast call returns to the thunk before it returns to the caller.
    The thunk uses its frame pointer to find three saved registers.
    The next word holds the caller's continuation. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Emit Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode
  Amd64AuditEffect Amd64AuditDecodeProof Amd64File Located Gimso SelectRep SelectFile
  SelectFragment SelectMoves SelectReturn SelectCall SelectPanic SelectJump.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition epilogue := [ins "lea" "q" [Layout.mem (-16) "rbp"; reg "rsp"];
  ins "pop" "q" [reg "r12"]; ins "pop" "q" [reg "rbx"]; ins "pop" "q" [reg "rbp"]; ins0 "ret" []].

Definition pop r p z v := set_reg S64 r z (set_reg S64 RSP (p+8) v).

Definition unwind entry v := let sp := stack entry in
  let u := set_reg S64 RSP (sp-24) v in
  let t := pop R12 (sp-24) (get_reg S64 R12 entry) u in
  let s := pop RBX (sp-16) (get_reg S64 RBX entry) t in
  set_reg S64 RSP (sp+8) (pop RBP (sp-8) (get_reg S64 RBP entry) s).

Definition saved_words entry v := let sp := stack entry in
  get_reg S64 RBP v = sp-8 /\
  (forall p, sp-24 <= p <= sp -> accessible S64 p v = true) /\
  read_at S64 (bytes v) (sp-24) = get_reg S64 R12 entry /\
  read_at S64 (bytes v) (sp-16) = get_reg S64 RBX entry /\
  read_at S64 (bytes v) (sp-8) = get_reg S64 RBP entry /\
  read_at S64 (bytes v) sp = caller_pc entry.

Section Exit.
Context {rt code} (a : addresses rt code) (c : function_call) (ge : genv) (lo : layout) (l : lconfig).

Lemma pop_word v line r p z : file_decode code line = Some (Extra (PopReg r)) ->
  (exists op suf args, line = Ins op suf args) -> stack v = p ->
  limit (call_machine c) - stack_slack <= p <= stack (call_machine c) ->
  accessible S64 p v = true -> read_at S64 (bytes v) p = z ->
  moves a c lo l v [line] (pop r p z v).
Proof.
  intros Decode (op & suf & args & ->) <- Range Map <-. exists op,suf,args. split; [reflexivity|]. split.
  - exists (Extra (PopReg r)). split; [exact Decode|]. intros x n need Touch.
    change (Some (stack v,8,Read) = Some (x,n,need)) in Touch. injection Touch as <- <- <-.
    left. left. split; [lia|]. split; [lia|discriminate].
  - intros h pc. rewrite (extra_decoded a h pc _ _ v Decode). cbn [extra_step]. fold (stack v). now rewrite Map.
Qed.

(** All four reads use the saved frame, even when the callee has
    changed the heap and overwritten every scratch register. *)
Theorem return_to_caller {functions : FileCall.table} pc resume entry v :
  let sp := stack entry in let base := call_machine c in
  24 <= sp -> limit base - stack_slack + 24 <= sp <= stack base -> saved_words entry v ->
  (resume < List.length code)%nat -> caller_pc entry = address_of a resume ->
  fragment (FileCall.result functions) a c ge lo
    (fun dst next t => dst = Some (Resume resume) /\ next = l /\ t = unwind entry v) epilogue pc l v.
Proof.
  intros sp base Low Range (BP & Map & R12val & BX & Saved & PC) Bound Addr.
  pose proof (get_reg_range S64 RSP entry) as High. fold (stack entry) sp in High.
  fold sp in BP,Map,R12val,BX,Saved,PC. unfold epilogue.
  set (u := set_reg S64 RSP (sp-24) v).
  set (t := pop R12 (sp-24) (get_reg S64 R12 entry) u).
  set (s := pop RBX (sp-16) (get_reg S64 RBX entry) t).
  set (z := pop RBP (sp-8) (get_reg S64 RBP entry) s).
  eapply before_report with (v:=u).
  { eexists _,_,_. split; [reflexivity|]. split.
    - exists (Basic (Lea (mkAddress RBP (-16)) RSP)). split; [reflexivity|].
      intros p n r T. rewrite file_attempted_basic in T. discriminate.
    - intros h j. change (Some (Go (S j),set_reg S64 RSP (wrap S64 (get_reg S64 RBP v + -16)) v) = Some (Go (S j),u)).
      rewrite BP,wrap_small by lia. replace (sp-8 + -16) with (sp-24) by lia. reflexivity. }
  eapply before_report with (v:=t).
  { unfold t. eapply pop_word; [reflexivity|eauto| | |apply Map; lia|exact R12val].
    - unfold u,stack. rewrite get_set_reg_same by reflexivity. apply wrap_small; lia.
    - fold base. lia. }
  eapply before_report with (v:=s).
  { unfold s. eapply pop_word; [reflexivity|eauto| | |apply Map; lia|exact BX].
    - unfold t,pop,stack. rewrite get_set_reg_other,get_set_reg_same by easy. rewrite wrap_small by lia. lia.
    - fold base. lia. }
  eapply before_report with (v:=z).
  { unfold z. eapply pop_word; [reflexivity|eauto| | |apply Map; lia|exact Saved].
    - unfold s,pop,stack. rewrite get_set_reg_other,get_set_reg_same by easy. rewrite wrap_small by lia. lia.
    - fold base. lia. }
  assert (SP : stack z = sp).
  { unfold z,pop,stack. rewrite get_set_reg_other,get_set_reg_same by easy. rewrite wrap_small by lia. lia. }
  eapply return_inside with (entry:=entry) (next:=l); [exact Bound| | |exact SP|fold base sp; lia|apply rt_refl|now repeat split].
  - unfold caller_pc at 1. rewrite SP. exact (eq_trans PC Addr).
  - rewrite SP. apply Map. lia.
Qed.
End Exit.
