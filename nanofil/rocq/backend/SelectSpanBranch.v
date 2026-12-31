(** The processor must report whether a range fits inside an object.
    If the [[span_test]] fails, the processor clears EAX. Otherwise it
    writes one and jumps over the instruction that would clear EAX.
    Both paths then copy the answer into the destination register. *)

From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout EmitInst Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64AuditDecode
  Amd64AuditEffect Amd64File Amd64Labels Located Gimso SelectRep SelectFile SelectFragment
  SelectRoutes SelectALU SelectSpanBounds SelectSpanGuard SelectFootprint SelectRetained SelectScalar.
From Backend Require Import SelectRouting SelectLetRoute SelectInv.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition span_paths zero done low high := span_tests zero low high ++
  [ins "mov" "l" [imm 1;reg "eax"];ins0 "jmp" [sym done];label zero;
   ins "xor" "l" [reg "eax";reg "eax"];label done].

Section Branches.
Context {OutsideStep : OpenIR.effect}.
Context {rt code} (a : addresses rt code) (c : function_call) (ge : genv) (lo : layout) (l : lconfig)
  (route : routing a) (cut : nat -> bool) (rep : function_call -> lconfig -> nat -> machine -> Prop).
Context {result : FileCall.exit_contract}.
Let run := run_by route (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut rep c.

Lemma span_segment w md K ro arrays pc u s x lw cap low high zero done :
  let lines := span_paths zero done low high in let last := pc + List.length lines in
  unique_labels code = true -> placed_at code pc lines -> (forall j, pc < j < last -> cut j = false) ->
  retained_on w md c l u K ro arrays -> lower_on K (lc_mem l) ro u lw cap ->
  linked_lower rt ro lw cap -> SelectTerms.guard_operand lo l lw cap ->
  SelectALU.unchanged u s RAX -> get_reg S64 RAX s = x -> get_reg S64 RCX s = lw ->
  (forall v, delivered u RAX (probe u lw x low high) v -> run (cut last) l last v) -> run false l pc s.
Proof.
  intros lines last Unique Here Open Heap Root Link Current Keep A C End.
  unfold lines,span_paths in Here. destruct (placed_split _ _ _ _ Here) as [Tests Tail].
  set (mid := pc + List.length (span_tests zero low high)) in *.
  assert (Stop : last = S (S (S (S (S mid))))) by
    (unfold last,lines,span_paths,mid; rewrite length_app; cbn [List.length]; lia).
  rewrite Stop in End,Open.
  destruct (placed_cons _ _ _ _ Tail) as [One Rest].
  destruct (placed_cons _ _ _ _ Rest) as [Jump Rest'].
  destruct (placed_cons _ _ _ _ Rest') as [Zero Rest''].
  destruct (placed_cons _ _ _ _ Rest'') as [Clear Rest'''].
  destruct (placed_cons _ _ _ _ Rest''') as [Done _].
  pose proof (local_target _ _ _ Unique Zero) as Fail.
  pose proof (local_target _ _ _ Unique Done) as Exit.
  assert (Less : pc < mid) by (unfold mid,span_tests; cbn [app List.length]; lia).
  pose proof (span_guard (result:=result) a c ge lo l zero _ Fail w md K ro arrays pc u s x lw cap low high Heap Root Link Current Keep A C) as Guard.
  refine (placed_local route c ge lo cut rep _ mid l _
    _ pc l s _ (rt_refl _ _ _) Tests eq_refl _ Guard).
  - intros target next v j _ [-> [Same [[-> Bit]|[-> Bit]]]] Dest.
    + cbn [destination] in Dest. rewrite Fail in Dest. injection Dest as <-. rewrite Open by lia.
      eapply routed_line; [exact Clear|apply ordinary_here; discriminate| |].
      * exists (Basic (Ordinary (IBinary BXor S32 (SReg RAX) RAX))). split; [reflexivity|].
        intros p n r E. rewrite file_attempted_basic in E. discriminate.
      * intro h. set (z := get_reg S32 RAX v).
        set (t := set_flags h (binary_flags BXor S32 z z) (set_reg S32 RAX (Z.lxor z z) v)).
        change (exists next, lreachable ge lo l next /\ run (cut (S (S (S (S mid))))) next (S (S (S (S mid)))) t).
        exists l. split; [apply rt_refl|]. rewrite Open by lia. eapply routed_skip; [exact Done|].
        apply End. rewrite Bit. unfold t. rewrite Z.lxor_nilpotent. exact (delivered_flags true RAX v u h _ 0 Same).
    + cbn [destination] in Dest. subst j. rewrite Open by lia. eapply routed_line; [exact One|apply ordinary_here; discriminate| |].
      * exists (Basic (Ordinary (IMov S32 (SImm 1) RAX))). split; [reflexivity|].
        intros p n r E. rewrite file_attempted_basic in E. discriminate.
      * intro h. set (t := set_reg S32 RAX 1 v).
        change (exists next, lreachable ge lo l next /\ run (cut (S mid)) next (S mid) t).
        exists l. split; [apply rt_refl|]. rewrite Open by lia. eapply routed_line; [exact Jump|apply ordinary_here; discriminate| |].
        -- exists (Basic (Amd64AuditDecode.Jump None done)). split; [reflexivity|].
           intros p n r E. rewrite file_attempted_basic in E. discriminate.
        -- intro h'. assert (Step : file_step a h' (S mid) (ins0 "jmp" [sym done]) t = Some (Go (S (S (S (S (S mid))))),t)).
           { change (option_map (fun j => (Go j,t)) (label_pc code done) = Some (Go (S (S (S (S (S mid))))),t)). now rewrite Exit. }
           unfold ins0 in Step. rewrite Step. exists l. split; [apply rt_refl|]. apply End. rewrite Bit.
           destruct Same as [B [M R]]. split; [split; [exact B|split; [exact M|]]|reflexivity].
           intros r Obs Ne. unfold t. rewrite get_set_reg_other by exact Ne. now apply R.
  - unfold span_tests,span_end. repeat match goal with |- context [if ?b then _ else _] => destruct b end;
      repeat first [apply append_stays | apply ins_stays; [discriminate|] | solve [intros line []]].
  - intros j Range. apply Open. lia.
Qed.
End Branches.
