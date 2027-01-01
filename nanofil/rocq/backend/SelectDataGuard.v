(** The data return reads the header before it copies any words.
    The first byte test rejects a function. A handle with an even
    type number can reach the second byte test. *)

From Stdlib Require Import List String Bool ZArith Lia Relations.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Asm Layout EmitInst Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64LoopAttempt
  Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditEffect Amd64File Amd64Checks
  Located Gimso SelectRep SelectFile SelectRouting SelectRetained SelectScalar SelectRejected
  SelectFootprint SelectDataTest SelectDataFlags SelectDataDecision SelectTerms HandleHeader.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section Guard.
Context {rt code} (a : addresses rt code) (lo : layout) (c : function_call) (l : lconfig).
Context (w : SelectRuntime.world) (md : Syntax.module) (v : machine) (K : SelectFootprint.tracked)
  (ro : oid -> bool) (arrays : oid -> Z) (b : Z) (cap : Values.cap).
Hypothesis Held : retained_on w md c l v K ro arrays.
Hypothesis Root : lower_on K (lc_mem l) ro v b cap.
Hypothesis Link : linked_lower rt ro b cap.
Hypothesis Current : guard_operand lo l b cap.
Hypothesis NZ : b <> 0.

Lemma header_address u d : get_reg S64 RCX u = b -> -16 <= d <= 0 ->
  effective_address (mkAddress RCX d) u = b+d.
Proof.
  intros C D. destruct (lower_range_on _ _ _ _ _ _ _ (retained_heap _ _ _ _ _ _ _ _ Held) Root)
    as [[Zero _]|[Range _]]; [contradiction|]. unfold effective_address. cbn [address_base address_displacement].
  rewrite C,wrap_small; [reflexivity|change (0 <= b+d < 2^64); lia].
Qed.

Lemma byte_test u pc mask d : (mask = 132 /\ d = 2 \/ mask = 7 /\ d = 1) ->
  (forall f, cap = Fn f -> d = 2) -> (forall x, cap = OpaqueFn x -> d = 2) ->
  bytes u = bytes v -> mapped u = mapped v -> get_reg S64 RCX u = b ->
  let line := ins "test" "b" [imm mask;mem (-d) "rcx"] in
  permitted FileCall.owned a lo c l u line /\
  forall h, file_step a h pc line u = Some (Go (S pc),set_flags h
    (binary_flags BTest S8 (read_at S8 (bytes v) (b-d)) mask) u).
Proof.
  intros Form First OpaqueFirst Bytes Map C line.
  assert (D : 1 <= d <= 2) by lia.
  assert (Addr : effective_address (mkAddress RCX (-d)) u = b-d) by (apply header_address; [exact C|lia]).
  assert (Decode : audit_decode line = Some (TestByte mask (mkAddress RCX (-d)))).
  { unfold line. destruct Form as [[-> ->]|[-> ->]]; reflexivity. }
  split.
  - exists (Basic (TestByte mask (mkAddress RCX (-d)))). split.
    { unfold line. destruct Form as [[-> ->]|[-> ->]]; reflexivity. }
    intros p z r Touch. rewrite file_attempted_basic in Touch. cbn [attempted touches] in Touch.
    rewrite Addr in Touch. injection Touch as <- <- <-.
    destruct (lower_kind _ _ _ _ _ _ Root) as [Data|[(n & Eq & _)|[(Eq & _)|(k & i & Eq & Lower & _)]]].
    + destruct (header_owned rt w md c l v K ro arrays b cap u (b-d) 1 Held Root Link Data NZ Bytes Map
        ltac:(lia) ltac:(lia) ltac:(lia)); [now left|right; left; right; now left].
    + right. left. right. right. right. split; [reflexivity|]. exists n,(b-16).
      split; [exact (proj2 Link n Eq)|]. cbn [access_address]. rewrite (First _ Eq). lia.
    + pose proof (OpaqueFirst b Eq) as Two. rewrite Eq in Current.
      destruct (opaque_read rt lo l b (b-d) 1 Current ltac:(lia)) as [Named|Operand].
      * right. left. right. right. now right.
      * right. right. split; [reflexivity|]. split; [reflexivity|]. right. right. now right.
    + destruct (checked_read rt lo l b cap (b-d) 1 Current ltac:(now exists k,i) ltac:(lia)) as [Named|Operand].
      * right. left. right. right. now right.
      * right. right. split; [reflexivity|]. split; [reflexivity|]. right. right. now right.
  - assert (Aux : accessible S64 (b-8) v = true).
    { destruct (lower_kind _ _ _ _ _ _ Root) as [Data|[(_ & _ & _ & _ & _ & _ & Access & _)|[(_ & _ & _ & _ & _ & Access & _)|(k & i & _ & -> & Handle)]]]; [|exact Access|exact Access|].
      2: { destruct (special_headers _ _ _ _ _ (retained_heap _ _ _ _ _ _ _ _ Held) k i Handle) as [(_ & _ & _ & Access) _]. exact Access. }
      destruct (data_header _ _ _ _ _ _ _ (retained_heap _ _ _ _ _ _ _ _ Held) Root Data NZ) as (obj & flag & H).
      exact (aux_mapped _ _ _ _ H). }
    assert (Access : accessible S8 (b-d) u = true).
    { unfold accessible in *. rewrite Map. apply all_mapped_spec. intros i I. change (0 <= i < 1) in I.
      replace (b-d+i) with (b-8+(8-d+i)) by lia. apply (proj1 (all_mapped_spec _ _ _) Aux).
      change (0 <= 8-d+i < 8). lia. }
    intro h. unfold file_step. change (local_call code line) with (@None nat).
    cbn [line local_call extra_decode helper_form is_ret]. unfold line in Decode.
    rewrite (audit_decode_sound rt h _ _ _ Decode). cbn [audit_step]. rewrite Addr,Access,Bytes.
    destruct Form as [[-> _]|[-> _]]; reflexivity.
Qed.

Lemma upper_test u pc : data_cap cap -> bytes u = bytes v -> mapped u = mapped v ->
  get_reg S64 RCX u = b -> let line := ins "cmp" "q" [mem (-16) "rcx"; reg "rax"] in
  permitted FileCall.owned a lo c l u line /\
  forall h, file_step a h pc line u = Some (Go (S pc),set_flags h
    (binary_flags BCmp S64 (get_reg S64 RAX u) (read_at S64 (bytes v) (b-16))) u).
Proof.
  intros Data Bytes Map C line.
  assert (Addr : effective_address (mkAddress RCX (-16)) u = b-16) by (apply header_address; [exact C|lia]).
  split.
  - exists (Basic (CompareMemory (RegisterLeft S64 RAX) (mkAddress RCX (-16)))). split; [reflexivity|].
    intros p z r Touch. rewrite file_attempted_basic in Touch. cbn [attempted touches] in Touch.
    rewrite Addr in Touch. injection Touch as <- <- <-.
    destruct (header_owned rt w md c l v K ro arrays b cap u (b-16) 8 Held Root Link Data NZ Bytes Map
      ltac:(lia) ltac:(lia) ltac:(lia)); [now left|right; left; right; now left].
  - destruct (data_header _ _ _ _ _ _ _ (retained_heap _ _ _ _ _ _ _ _ Held) Root Data NZ) as (obj & flag & H).
    assert (Access : accessible S64 (b-16) u = true) by (unfold accessible; rewrite Map; exact (end_mapped _ _ _ _ H)).
    intro h. unfold file_step. cbn [line local_call extra_decode helper_form is_ret].
    assert (Decode : audit_decode (ins "cmp" "q" [mem (-16) "rcx";reg "rax"]) =
      Some (CompareMemory (RegisterLeft S64 RAX) (mkAddress RCX (-16)))) by reflexivity.
    rewrite (audit_decode_sound rt h _ _ _ Decode). cbn [audit_step compare_size compare_flags].
    now rewrite Addr,Access,Bytes.
Qed.
End Guard.

Definition prefix empty fail :=
  [ins "test" "q" [reg "rax";reg "rax"]; ins0 "jz" [sym empty];
   ins "test" "q" [reg "rcx";reg "rcx"]; ins0 "jz" [sym fail];
   ins "test" "b" [imm 132;mem (-2) "rcx"]; ins0 "jnz" [sym fail];
   ins "test" "b" [imm 7;mem (-1) "rcx"]; ins0 "jnz" [sym fail]] ++
  align_check 8 fail ++
  [ins "cmp" "q" [reg "rcx";reg "rax"]; ins0 "jb" [sym fail];
   ins "cmp" "q" [mem (-16) "rcx";reg "rax"]; ins0 "jae" [sym empty]].

Local Ltac no_access op :=
  exists (Basic (Ordinary op)); split; [reflexivity|intros p n r Touch; rewrite file_attempted_basic in Touch; discriminate].

(** All seven comparisons preserve the address and lower. The caller
    of this lemma supplies a continuation for the path that the IR
    predicts, including the label for either early exit. *)
Theorem guarded {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt code}
    (a : addresses rt code) (mode : routing a) ge lo cut rep c l w md v K ro arrays b cap u x pc empty fail tail :
  let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut rep c in
  let test := guards a mode (OutsideStep:=OutsideStep) (result:=result) ge lo cut rep c l in
  retained_on w md c l v K ro arrays -> lower_on K (lc_mem l) ro v b cap -> linked_lower rt ro b cap ->
  guard_operand lo l b cap ->
  bytes u = bytes v -> mapped u = mapped v -> get_reg S64 RAX u = x -> get_reg S64 RCX u = b -> tail <> [] ->
  (forall t, bytes t = bytes u -> mapped t = mapped u -> regs t = regs u ->
    match decide v x b with
    | Copy => test (pc+14)%nat t tail
    | other => exists j, label_pc code (match other with Empty => empty | _ => fail end) = Some j /\ run (cut j) l j t
    end) -> test pc u (prefix empty fail ++ tail).
Proof.
  intros run test Held Root Link Current Bytes Map A C More End. unfold decide in End. rewrite split_flags in End.
  unfold prefix. cbn [app align_check].
  eapply test_pair with (cc:=CondE) (effect:=binary_flags BTest S64 (get_reg S64 RAX u) (get_reg S64 RAX u)) (take:=x =? 0);
    [discriminate|discriminate|no_access (IBinary BTest S64 (SReg RAX) RAX)|reflexivity|reflexivity|reflexivity| |discriminate|].
  { intro h. change ((Z.land (get_reg S64 RAX u) (get_reg S64 RAX u) =? 0) = (x =? 0)). now rewrite Z.land_diag,A. }
  intro h. cbn zeta. destruct (x =? 0); [apply End; reflexivity|].
  eapply test_pair with (cc:=CondE) (effect:=binary_flags BTest S64 (get_reg S64 RCX u) (get_reg S64 RCX u)) (take:=b =? 0);
    [discriminate|discriminate|no_access (IBinary BTest S64 (SReg RCX) RCX)|reflexivity|reflexivity|reflexivity| |discriminate|].
  { intro g. change ((Z.land (get_reg S64 RCX u) (get_reg S64 RCX u) =? 0) = (b =? 0)). now rewrite Z.land_diag,C. }
  intro g. cbn zeta. destruct (b =? 0) eqn:Zero; [apply End; reflexivity|]. apply Z.eqb_neq in Zero.
  pose proof (byte_test a lo c l w md v K ro arrays b cap Held Root Link Current Zero) as Byte.
  match goal with |- guards _ _ _ _ _ _ _ _ ?j ?s _ => destruct (Byte s j 132 2 (or_introl (conj eq_refl eq_refl))
    (fun _ _ => eq_refl) (fun _ _ => eq_refl) Bytes Map C) as [Safe Step] end.
  eapply test_pair with (cc:=CondNE) (take:=negb (Z.land (read_at S8 (bytes v) (b-2)) 132 =? 0));
    [discriminate|discriminate|exact Safe|exact Step|reflexivity|reflexivity|reflexivity|discriminate|].
  intro h1. cbn zeta. destruct (Z.land _ 132 =? 0) eqn:First; [|apply End; reflexivity].
  assert (Neither : (forall n, cap <> Fn n) /\ (forall x, cap <> OpaqueFn x)).
  { destruct (lower_kind _ _ _ _ _ _ Root) as [[Data [Outside _]]|[(n & Eq & Header)|[(Eq & Header)|(k & i & -> & _)]]];
      [auto| | |split; discriminate]; rewrite (function_flags _ _ Header) in First; discriminate. }
  destruct Neither as [NotFn NotOpaque].
  cbn [negb]. match goal with |- guards _ _ _ _ _ _ _ _ ?j ?s _ => destruct (Byte s j 7 1 (or_intror (conj eq_refl eq_refl))
    (fun n E => False_rect _ (NotFn n E)) (fun d E => False_rect _ (NotOpaque d E)) Bytes Map C) as [Safe2 Step2] end.
  eapply test_pair with (cc:=CondNE) (take:=negb (Z.land (read_at S8 (bytes v) (b-1)) 7 =? 0));
    [discriminate|discriminate|exact Safe2|exact Step2|reflexivity|reflexivity|reflexivity|discriminate|].
  intro h2. cbn zeta. destruct (Z.land _ 7 =? 0) eqn:Second; [|apply End; reflexivity].
  assert (Data : data_cap cap).
  { destruct (lower_kind _ _ _ _ _ _ Root) as [D|[(n & Eq & _)|[(Eq & _)|(k & i & _ & Lower & Handle)]]];
      [exact D|contradiction (NotFn n Eq)|contradiction (NotOpaque b Eq)|].
    pose proof (flags_reject _ _ _ (special_headers _ _ _ _ _ (retained_heap _ _ _ _ _ _ _ _ Held) k i Handle)) as Reject.
    rewrite <- Lower,First,Second in Reject. discriminate. }
  eapply test_pair with (cc:=CondNE) (effect:=binary_flags BTest S8 (get_reg S8 RAX u) (wrap S8 (8-1))) (take:=negb (x mod 8 =? 0));
    [discriminate|discriminate|no_access (IBinary BTest S8 (SImm 7) RAX)|reflexivity|reflexivity|reflexivity| |discriminate|].
  { intro h3. change (negb (Z.land (get_reg S8 RAX u) (wrap S8 (8-1)) =? 0) = negb (x mod 8 =? 0)).
    now rewrite (alignment_mask u 8 ltac:(auto)),A. }
  intro h3. cbn zeta. destruct (x mod 8 =? 0); [|apply End; reflexivity].
  eapply test_pair with (cc:=CondB) (effect:=binary_flags BCmp S64 (get_reg S64 RAX u) (get_reg S64 RCX u)) (take:=x <? b);
    [discriminate|discriminate|no_access (IBinary BCmp S64 (SReg RCX) RAX)|reflexivity|reflexivity|reflexivity| |discriminate|].
  { intro h4. now rewrite <- A,<- C. }
  intro h4. cbn zeta. destruct (x <? b); [apply End; reflexivity|].
  match goal with |- guards _ _ _ _ _ _ _ _ ?j ?s _ => destruct (upper_test a lo c l w md v K ro arrays b cap Held Root Link Zero
    s j Data Bytes Map C) as [Safe3 Step3] end.
  eapply test_pair with (cc:=CondAE) (take:=negb (x <? read_at S64 (bytes v) (b-16)));
    [discriminate|discriminate|exact Safe3|exact Step3|reflexivity|reflexivity| |exact More|].
  { intro h5. now rewrite <- A. }
  intro h5. cbn zeta. destruct (x <? read_at _ _ _); [replace (pc+14)%nat with (Nat.add 14 pc) in End by lia|];
    apply End; reflexivity.
Qed.
