(** The variadic adapter loads each address or integer directly into
    an argument register. For a [[lower]] it clears RAX first and
    skips the load if the [[snapshot]] has no auxiliary array. *)

From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import SelectRouting Asm Text Plan Layout EmitObject Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64LoopAttempt
  Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditEffect Amd64File Amd64Labels Located Gimso
  SelectRep SelectFile SelectMoves SelectPacket SelectRoutes SelectShadowBranch SelectSnapshotKeep SelectSnapshotAccess.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition scratch s t := bytes t = bytes s /\ mapped t = mapped s /\
  forall r, r <> RAX -> get_reg S64 r t = get_reg S64 r s.

(** The IR must choose its initial store before the adapter loads
    any argument. The store depends on registers and memory, but
    never on the flags that a test leaves undefined. *)
Definition bare s := mkMachineState (regs s) (fun _ => false) (bytes s) (mapped s) (x87 s) (xmm_bits s).
Definition read_aux s z := let t := set_reg S32 RAX 0 s in
  if get_reg S64 R13 s =? 0 then t else set_reg S64 RAX z t.

Section Load.
Context {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract}.
Context {rt code} (a : addresses rt code) (c : function_call) (lo : layout) (l : lconfig)
  (mode : routing a) (ge : genv) (cut : nat -> bool)
  (rep : function_call -> lconfig -> nat -> machine -> Prop).
Let run := run_by mode FileCall.owned result ge lo cut rep c.
Context (v : machine) (b : Z) (n : nat).
Hypothesis Readable : reads c lo l v b n.
Hypothesis Count : (n <= 32)%nat.

Lemma displacement i : (i < n)%nat -> fits_signed S32 (8*Z.of_nat i) = true.
Proof. intro I. apply fits_signed_iff. change (-2147483648 <= 8*Z.of_nat i < 2147483648). lia. Qed.

Lemma payload u i r : In r (("a",RAX)::bank) -> (i < n)%nat -> bytes u = bytes v -> mapped u = mapped v ->
  get_reg S64 R12 u = b ->
  moves a c lo l u [ins "mov" "q" [mem (8*Z.of_nat i) "r12";reg (reg64 (fst r))]]
    (set_reg S64 (snd r) (read_at S64 (m_bytes (lc_mem l)) (b+8*Z.of_nat i)) u).
Proof.
  intros Lane I Bytes Pages Base. destruct (Readable i I) as (Range & Access & Value & Grant & _).
  pose proof (displacement i I) as Fits. set (d := 8*Z.of_nat i) in *.
  assert (Addr : effective_address (mkAddress R12 d) u = b+d).
  { change (wrap S64 (get_reg S64 R12 u+d) = b+d). rewrite Base. now apply wrap_small. }
  set (line := ins "mov" "q" [mem d "r12";reg (reg64 (fst r))]).
  assert (Decode : audit_decode line = Some (Ordinary (ILoad S64 (mkAddress R12 d) (snd r)))).
  { destruct Lane as [<-|[<-|[<-|[<-|[<-|[]]]]]]; unfold line; lazy -[fits_signed d]; now rewrite Fits. }
  exists "mov",(Some "q"),[mem d "r12";reg (reg64 (fst r))]. split; [reflexivity|]. split.
  - exists (Basic (Ordinary (ILoad S64 (mkAddress R12 d) (snd r)))). split.
    { unfold file_decode,line,ins in *. cbn [local_call extra_decode helper_form]. now rewrite Decode. }
    intros p z rights Touch. rewrite file_attempted_basic in Touch. injection Touch as <- <- <-.
    rewrite Addr. right. right. split; [reflexivity|]. split; [reflexivity|]. right. left. exact Grant.
  - intros h pc. unfold file_step. cbn [local_call extra_decode helper_form is_ret].
    unfold line,ins in Decode. rewrite (audit_decode_sound rt h _ _ u Decode). cbn [audit_step Amd64Step.step].
    assert (Map : accessible S64 (b+d) u = true) by (unfold accessible; rewrite Pages; exact Access).
    now rewrite Addr,Map,Bytes,Value.
Qed.

Lemma shadow pc s g i : (i < n)%nat -> bytes s = bytes v -> mapped s = mapped v ->
  get_reg S64 R13 s = Amd64Aux.aux_address (Amd64Machine.bytes v) b -> unique_labels code = true ->
  placed_at code pc (snapshot_load (AoSnapshotLower (8*Z.of_nat i)) g) ->
  (forall j, (pc < j < pc + 5)%nat -> cut j = false) ->
  (forall t, scratch s t -> get_reg S64 RAX t = lower v b i -> bare t = bare (read_aux s (lower v b i)) ->
    run (cut (pc+5)%nat) l (pc+5)%nat t) ->
  run false l pc s.
Proof.
  intros I Bytes Pages Base Unique Here Open Done.
  destruct (Readable i I) as (_ & _ & _ & _ & Slot). pose proof (displacement i I) as Fits.
  cbn [snapshot_load] in Here. apply placed_cons in Here as [Clear Rest]. apply placed_cons in Rest as [Test Rest].
  apply placed_cons in Rest as [Jump Rest]. apply placed_cons in Rest as [Load Rest]. apply placed_cons in Rest as [Have _].
  eapply routed_line; [exact Clear|apply ordinary_here; discriminate| |].
  - exists (Basic (Ordinary (IBinary BXor S32 (SReg RAX) RAX))). split; [reflexivity|].
    intros p z r Touch. rewrite file_attempted_basic in Touch. discriminate.
  - intro h. exists l. split; [apply rt_refl|].
    set (y := get_reg S32 RAX s). set (t := set_flags h (binary_flags BXor S32 y y) (set_reg S32 RAX (Z.lxor y y) s)).
    change (run (cut (S pc)) l (S pc) t). rewrite Open by lia. eapply routed_line; [exact Test|apply ordinary_here; discriminate| |].
    + exists (Basic (Ordinary (IBinary BTest S64 (SReg R13) R13))). split; [reflexivity|].
      intros p z r Touch. rewrite file_attempted_basic in Touch. discriminate.
    + intro h'. exists l. split; [apply rt_refl|].
      set (x := get_reg S64 R13 s). set (u := set_flags h' (binary_flags BTest S64 x x) t).
      change (run (cut (S (S pc))) l (S (S pc)) u). rewrite Open by lia.
      eapply zero_branch_by; [exact Jump|exact (local_target _ _ _ Unique Have)|].
      assert (ZF0 : flags u ZF = (x =? 0)) by (change ((Z.land x x =? 0) = (x =? 0)); now rewrite Z.land_diag).
      assert (Same : scratch s u).
      { split; [reflexivity|]. split; [reflexivity|]. intros r Ne. unfold get_reg,u,t. now rewrite !regs_set_flags,regs_set_reg_other. }
      replace (pc+5)%nat with (S (S (S (S (S pc))))) in Done by lia.
      cbn zeta. rewrite ZF0. unfold lower,read_aux in Done. fold x in Base,Done. rewrite <- Base in Done.
      destruct (x =? 0) eqn:Zero.
      * apply Done; [exact Same| |]; unfold u,t; rewrite Z.lxor_nilpotent; reflexivity.
      * rewrite Open by lia. apply Z.eqb_neq in Zero. rewrite <- Base in Slot.
        destruct (Slot Zero) as (Range & Access & Own). set (d := 8*Z.of_nat i) in *.
        assert (Addr : effective_address (mkAddress R13 d) u = x+d) by (apply wrap_small; exact Range).
        assert (Move : moves a c lo l u [ins "mov" "q" [mem d "r13";reg "rax"]]
          (set_reg S64 RAX (read_at S64 (bytes v) (x+d)) u)).
        { eapply decoded_move with (i:=ILoad S64 (mkAddress R13 d) RAX); [auto| | |].
          - lazy -[fits_signed d]. now rewrite Fits.
          - intros p z r Touch. cbn [attempted touches ordinary_footprint] in Touch. rewrite Addr in Touch.
            injection Touch as <- <- <-. exact (Own u Bytes Pages).
          - intro h0. cbn [Amd64Step.step]. change (accessible S64 (x+d) v = true) in Access.
            assert (Map : accessible S64 (x+d) u = true) by (change (accessible S64 (x+d) s = true); unfold accessible; now rewrite Pages).
            rewrite Addr,Map. change (bytes u) with (bytes s). now rewrite Bytes. }
        destruct Move as (op & suf & args & Eq & Permit & Step). injection Eq as <- <- <-.
        eapply routed_line; [exact Load|apply ordinary_here; discriminate|exact Permit|]. intro h0. rewrite Step. exists l. split; [apply rt_refl|].
        rewrite Open by lia. eapply routed_skip; [exact Have|]. apply Done.
        -- split; [reflexivity|]. split; [reflexivity|]. intros r Ne. rewrite get_set_reg_other by exact Ne. now apply Same.
        -- rewrite get_set_reg_same by reflexivity. apply wrap_small. apply read_at_range.
        -- unfold u,t. rewrite Z.lxor_nilpotent. reflexivity.
Qed.
End Load.
