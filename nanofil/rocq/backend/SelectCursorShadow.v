(** The variadic helper returns zero in RDX when the packet has no
    [[aux]] array. Otherwise RDX addresses the [[lower]] for the
    argument. The processor tests the low bit before following a box.
    A direct entry skips that load and keeps its lower in RCX. *)

From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout EmitInst Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64LoopAttempt
  Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditEffect Amd64File Amd64NativeHeap Amd64Checks
  Amd64Guarded Amd64ProcedureFlow Amd64AuditGuardArrival Amd64Aux Amd64Shadow Amd64ShadowRead
  Amd64Labels Located SelectRep SelectFile SelectGuard SelectRoutes SelectShadowBranch Gimso SelectALU SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition shadow_lines none have :=
  [ins "xor" "l" [reg "ecx"; reg "ecx"];
   ins "test" "q" [reg "rdx"; reg "rdx"];
   ins0 "jz" [sym none];
   ins "mov" "q" [mem 0 "rdx"; reg "rcx"];
   ins "test" "b" [imm 1; reg "cl"];
   ins0 "jz" [sym have];
   ins "and" "q" [imm (-2); reg "rcx"];
   ins "mov" "q" [mem 8 "rcx"; reg "rcx"];
   label have; label none].

Section File.
Context {OutsideStep : OpenIR.effect}.
Context {rt code} (a : addresses rt code) (c : function_call) (lo : layout) (l : lconfig)
  (mode : routing a) (ge : genv) (cut : nat -> bool)
  (rep : function_call -> lconfig -> nat -> machine -> Prop) {result : FileCall.exit_contract}.
Let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut rep c.

Lemma read_lower pc u next slot :
  nth_error code pc = Some (ins "mov" "q" [mem 0 "rdx"; reg "rcx"]) ->
  lstep ge lo l next -> get_reg S64 RDX u = slot -> accessible S64 slot u = true ->
  FileCall.owned c (lc_mem next) u slot 8 Read ->
  run (cut (S pc)) l (S pc) (set_reg S64 RCX (read_at S64 (bytes u) slot) u) -> run false l pc u.
Proof.
  intros Here Step Addr Access Own Done.
  assert (At : effective_address (mkAddress RDX 0) u = slot).
  { unfold effective_address. cbn [address_base address_displacement]. now rewrite Z.add_0_r,wrap_small by apply get_reg_range. }
  assert (Move : forall h, file_step a h pc (ins "mov" "q" [mem 0 "rdx"; reg "rcx"]) u =
      Some (Go (S pc),set_reg S64 RCX (read_at S64 (bytes u) slot) u)).
  { intro h. unfold file_step,ins. cbn [local_call extra_decode helper_form is_ret].
    assert (Decode : audit_decode (Ins "mov" (Some "q") [mem 0 "rdx";reg "rcx"]) =
      Some (Ordinary (ILoad S64 (mkAddress RDX 0) RCX))) by reflexivity.
    rewrite (audit_decode_sound rt h _ _ u Decode). cbn [audit_step Amd64Step.step]. now rewrite At,Access. }
  unfold ins in Move. apply as_tree. eapply SelectRun.local_step; [exact Here| |apply (ordinary_here mode); discriminate| | |].
  - right. exists next. split; [exact Step|]. exists (Basic (Ordinary (ILoad S64 (mkAddress RDX 0) RCX))).
    split; [reflexivity|]. intros p n r Touch. rewrite file_attempted_basic in Touch. injection Touch as <- <- <-. rewrite At. now left.
  - intros tick j t _. rewrite Move. intros [= <- <-]. exists l. split; [apply rt_refl|now apply as_tree].
  - intros tick why t _. rewrite Move. discriminate.
  - intros tick _. rewrite Move. eauto.
Qed.

Lemma shadow pc s none have next lw :
  unique_labels code = true -> placed_at code pc (shadow_lines none have) ->
  (forall j, (pc < j < pc + 10)%nat -> cut j = false) ->
  lstep ge lo l next ->
  (let slot := get_reg S64 RDX s in (slot = 0 /\ lw = 0) \/
    slot <> 0 /\ accessible S64 slot s = true /\ let tag := read_at S64 (bytes s) slot in
    entry_lower s tag lw /\ ((tag mod 2 =? 0) = false -> forall u, bytes u = bytes s -> mapped u = mapped s ->
      FileCall.owned c (lc_mem next) u (tag-1+8) 8 Read) /\
    forall u, bytes u = bytes s -> mapped u = mapped s -> FileCall.owned c (lc_mem next) u slot 8 Read) ->
  (forall t, unchanged s t RCX -> get_reg S64 RAX t = get_reg S64 RAX s -> get_reg S64 RCX t = lw ->
    run (cut (pc+10)%nat) l (pc+10)%nat t) -> run false l pc s.
Proof.
  intros Unique Here Open Step Slot Done. unfold shadow_lines in Here.
  destruct (placed_cons _ _ _ _ Here) as [Clear Rest]. apply placed_cons in Rest as [Test Rest].
  apply placed_cons in Rest as [Jump Rest]. apply placed_cons in Rest as [Load Rest].
  apply placed_cons in Rest as [Bit Rest]. apply placed_cons in Rest as [Branch Rest].
  apply placed_cons in Rest as [Mask Rest]. apply placed_cons in Rest as [Fetch Rest]. apply placed_cons in Rest as [Have Rest].
  apply placed_cons in Rest as [NoneAt _].
  eapply routed_line; [exact Clear|apply ordinary_here; discriminate| |].
  - exists (Basic (Ordinary (IBinary BXor S32 (SReg RCX) RCX))). split; [reflexivity|].
    intros p n r Touch. rewrite file_attempted_basic in Touch. discriminate.
  - intro h. exists l. split; [apply rt_refl|].
    set (y := get_reg S32 RCX s). set (v := set_flags h (binary_flags BXor S32 y y) (set_reg S32 RCX (Z.lxor y y) s)).
    change (run (cut (S pc)) l (S pc) v). rewrite Open by lia. eapply routed_line; [exact Test|apply ordinary_here; discriminate| |].
    + exists (Basic (Ordinary (IBinary BTest S64 (SReg RDX) RDX))). split; [reflexivity|].
      intros p n r Touch. rewrite file_attempted_basic in Touch. discriminate.
    + intro h'. exists l. split; [apply rt_refl|].
      set (x := get_reg S64 RDX s). set (u := set_flags h' (binary_flags BTest S64 x x) v).
      change (run (cut (S (S pc))) l (S (S pc)) u). rewrite Open by lia.
      eapply zero_branch_by; [exact Jump|exact (local_target _ _ _ Unique NoneAt)|].
      assert (ZF0 : flags u ZF = (x =? 0)) by (change ((Z.land x x =? 0) = (x =? 0)); now rewrite Z.land_diag).
      cbn zeta. rewrite ZF0. fold x in Slot. destruct Slot as [[Zero ->]|(NZ & Access & Entry & Box & Own)].
      * rewrite (proj2 (Z.eqb_eq _ _) Zero). replace (pc+10)%nat with (S (S (S (S (S (S (S (S (S (S pc)))))))))) in Done by lia.
        apply Done; [|reflexivity|unfold u,v; rewrite Z.lxor_nilpotent; reflexivity].
        split; [reflexivity|]. split; [reflexivity|]. intros r Obs Ne. unfold get_reg,u,v. now rewrite !regs_set_flags,regs_set_reg_other.
      * rewrite (proj2 (Z.eqb_neq _ _) NZ),Open by lia.
        refine (read_lower _ u next x Load Step eq_refl Access (Own u eq_refl eq_refl) _).
        set (t := set_reg S64 RCX (read_at S64 (bytes u) x) u).
        set (tag := read_at S64 (bytes s) x) in *.
        assert (C : get_reg S64 RCX t = tag).
        { unfold t. now rewrite get_set_reg_same,wrap_small by (try reflexivity; apply read_at_range). }
        rewrite Open by lia. eapply routed_line; [exact Bit|apply ordinary_here; discriminate| |].
        -- exists (Basic (Ordinary (IBinary BTest S8 (SImm 1) RCX))). split; [reflexivity|].
           intros p n r Touch. rewrite file_attempted_basic in Touch. discriminate.
        -- intro h''. exists l. split; [apply rt_refl|]. set (z := set_flags h'' (binary_flags BTest S8 (get_reg S8 RCX t) 1) t).
           match goal with |- context [cut ?j] => change (run (cut j) l j z) end.
           rewrite Open by lia. eapply zero_branch_by; [exact Branch|exact (local_target _ _ _ Unique Have)|].
           assert (Flag : flags z ZF = (tag mod 2 =? 0)).
           { rewrite <- C. unfold get_reg,wrap,size_modulus. change ((Z.land (regs t RCX mod 2^8) (Z.ones 1) =? 0) =
               ((regs t RCX mod 2^64) mod 2^1 =? 0)). rewrite Z.land_ones by lia. now rewrite <- !Z.land_ones,<- !Z.land_assoc by lia. }
           cbn zeta. rewrite Flag. destruct (tag mod 2 =? 0) eqn:Odd; rewrite Open by lia.
           2: { refine (read_box_by a c lo l ge cut rep mode _ z RCX "rcx" tag lw next (or_intror (conj eq_refl eq_refl))
                  Mask Fetch ltac:(apply Open; lia) (or_intror Step) C Odd Entry (Box eq_refl) _).
                intros final B M G Value. rewrite Open by lia. eapply routed_skip; [exact Have|].
                rewrite Open by lia. eapply routed_skip; [exact NoneAt|].
                match goal with |- context [cut ?j] => replace j with (pc+10)%nat by lia end.
                apply Done; [|unfold get_reg; now rewrite G by discriminate|exact Value].
                split; [exact B|]. split; [exact M|]. intros r Obs Ne. unfold get_reg. rewrite G by assumption.
                unfold z,t,u,v. now rewrite !regs_set_flags,regs_set_reg_other,!regs_set_flags,regs_set_reg_other. }
           unfold entry_lower in Entry. rewrite Odd in Entry. eapply routed_skip; [exact NoneAt|].
           match goal with |- context [cut ?j] => replace j with (pc+10)%nat by lia end.
           apply Done; [|reflexivity|now rewrite Entry]. split; [reflexivity|]. split; [reflexivity|]. intros r Obs Ne.
           unfold get_reg,z,t,u,v. now rewrite !regs_set_flags,regs_set_reg_other,!regs_set_flags,regs_set_reg_other.
Qed.
End File.
