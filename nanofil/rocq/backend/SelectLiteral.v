(** A store can carry a constant in its instruction. A quadword
    store sign-extends a four-byte field, so a larger constant needs
    a separate move into RDX. Both forms write the same low bytes
    that the IR takes from the constant. *)

From Stdlib Require Import String List ZArith Lia Bool.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Emit EmitOps EmitInst Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AuditDecodeProof
  Amd64AuditEffect Amd64AllocatedHome Amd64File Amd64LoopGuard Amd64RawStore Located LocatedAllocation
  SelectRep SelectFile SelectFootprint Gimso SelectMoves SelectALU SelectSpill.
From Backend Require Amd64AllocatedConst Amd64PatchStore RegsProof.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition suffix z := match z with S8 => "b" | S16 => "w" | S32 => "l" | S64 => "q" end.

Section Store.
Context {rt code} (a : addresses rt code) (c : function_call) (lo : layout) (l : lconfig)
  (p : name) (raw : Z) (cap : Values.cap).

Lemma literal_move u z n :
  let x := get_reg S64 RAX u in
  In p (next_uses (lf_at (lc_frame l))) ->
  lookup p (view (lo_place lo (lf_fn (lc_frame l))) (lf_store (lc_frame l))) = Some (WPtr (mkPtr raw cap)) ->
  accessible z x u = true -> access_res (lc_mem l) x cap (operand_size z) Write 1 = Some ok ->
  immediate_fits z n = true ->
  moves a c lo l u [ins "mov" (suffix z) [imm n; Layout.mem 0 "rax"]]
    (set_bytes (write_at z (bytes u) x n) u).
Proof.
  intros x Use Input Access Allowed Fit.
  assert (Decode : audit_decode (ins "mov" (suffix z) [imm n; Layout.mem 0 "rax"]) =
    Some (Immediate z n (mkAddress RAX 0))).
  { destruct z; lazy -[immediate_fits]; now rewrite Fit. }
  assert (Addr : effective_address (mkAddress RAX 0) u = x).
  { unfold effective_address. rewrite Z.add_0_r. apply wrap_wrap. }
  unfold ins in *. set (i := Ins "mov" (Some (suffix z)) [imm n; Layout.mem 0 "rax"]) in *.
  assert (Extra : extra_decode i = None) by (destruct z; reflexivity).
  assert (Call : local_call code i = None) by reflexivity.
  assert (Ret : is_ret i = false) by reflexivity.
  assert (Normal : helper_form i = i) by reflexivity.
  do 3 eexists. split; [reflexivity|]. fold i. split.
  - exists (Basic (Immediate z n (mkAddress RAX 0))). split; [unfold file_decode; now rewrite Call,Extra,Normal,Decode|].
    intros addr len need A. rewrite file_attempted_basic in A.
    change (Some (effective_address (mkAddress RAX 0) u,operand_size z,Write) = Some (addr,len,need)) in A.
    rewrite Addr in A. injection A as <- <- <-. right. right. split; [reflexivity|]. split; [reflexivity|].
    exists p,raw,cap. auto.
  - intros h pc. unfold file_step. rewrite Call,Extra,Ret,Normal.
    rewrite (audit_decode_sound _ _ _ _ _ Decode). cbn [audit_step]. rewrite Addr, Fit, Access.
    destruct z; try reflexivity. now rewrite (proj2 (Amd64AllocatedConst.immediate_quad_bytes _ Fit)).
Qed.

(** The scratch register holds no temporary. We keep its change
    separate from the write so the frame proof can account for each. *)
Definition stored u z val t := exists v data, unchanged u v RAX /\
  t = set_bytes (write_at z (bytes v) (get_reg S64 RAX u) data) v /\ wrap z data = wrap z val.

Lemma literal_trace rc u z w k n ge env val :
  let x := get_reg S64 RAX u in
  integer_store_size w = Some z -> Semantics.width_value_class w = Some k ->
  value_x ge env k (Const n) = Some (WInt val) ->
  In p (next_uses (lf_at (lc_frame l))) ->
  lookup p (view (lo_place lo (lf_fn (lc_frame l))) (lf_store (lc_frame l))) = Some (WPtr (mkPtr raw cap)) ->
  accessible z x u = true -> access_res (lc_mem l) x cap (operand_size z) Write 1 = Some ok ->
  trace a c lo l (rraw_store rc w (Const n)) u (stored u z val).
Proof.
  intros x Size Kind Eval Use Input Access Allowed.
  assert (Direct : forall iv, immediate_fits z iv = true -> wrap z iv = wrap z val ->
    trace a c lo l [ins "mov" (suffix z) [imm iv; Layout.mem 0 "rax"]] u (stored u z val)).
  { intros iv Fit Eq. eapply trace_move; [exact (literal_move u z iv Use Input Access Allowed Fit)|].
    exists u,iv. repeat split; auto. }
  destruct w; try discriminate; injection Size as <-; injection Kind as <-;
    cbn [value_x modulus] in Eval; injection Eval as <-.
  - apply (Direct (n mod 256) (Amd64PatchStore.byte_fits n)).
    change (wrap S8 (wrap S8 n) = wrap S8 (wrap S32 n)). rewrite wrap_wrap. symmetry. apply wrap_narrower. cbn. lia.
  - apply (Direct (n mod 65536) (Amd64PatchStore.half_fits n)).
    change (wrap S16 (wrap S16 n) = wrap S16 (wrap S32 n)). rewrite wrap_wrap. symmetry. apply wrap_narrower. cbn. lia.
  - apply (Direct _ (Amd64PatchStore.int_fits n)).
    transitivity (wrap S32 n); [exact (RegsProof.imm32_congruent true n _ eq_refl)|symmetry; apply wrap_wrap].
  - cbn [rraw_store EmitInst.width_value_class width_suffix].
    destruct (integer_immediate false n) as [iv|] eqn:Selected.
    + apply (Direct iv).
      * unfold integer_immediate in Selected. destruct ((_ <=? _) && (_ <=? _)) eqn:Fit; [|discriminate].
        injection Selected as <-. rewrite andb_true_iff, !Z.leb_le in Fit. unfold immediate_fits, fits_signed.
        rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. unfold two31 in Fit. cbn in *. lia.
      * transitivity (wrap S64 n); [exact (RegsProof.imm32_congruent false n _ Selected)|symmetry; apply wrap_wrap].
    + set (v := set_reg S64 RDX (wrap S64 n) u).
      refine (trace_app a c lo l _ _ u _ (fun t => t = v) _ _).
      { eapply trace_move; [exact (constant a c lo l u n false "rdx" "edx" RDX eq_refl eq_refl)|reflexivity]. }
      intros t ->. assert (Addr : effective_address (mkAddress RAX 0) v = x).
      { unfold effective_address. rewrite Z.add_0_r. apply wrap_wrap. }
      assert (Move : moves a c lo l v (store_insn Wl "d")
        (set_bytes (write_at S64 (bytes v) x (get_reg S64 RDX v)) v)).
      { do 3 eexists. split; [reflexivity|]. split.
        - exists (Basic (Ordinary (IStore S64 RDX (mkAddress RAX 0)))). split; [reflexivity|].
          intros addr len need A. rewrite file_attempted_basic in A.
          change (Some (effective_address (mkAddress RAX 0) v,operand_size S64,Write) = Some (addr,len,need)) in A.
          rewrite Addr in A. injection A as <- <- <-. right. right. split; [reflexivity|]. split; [reflexivity|].
          exists p,raw,cap. auto.
        - intros h pc. assert (Decode : audit_decode (ins "mov" "q" [reg "rdx"; Layout.mem 0 "rax"]) =
            Some (Ordinary (IStore S64 RDX (mkAddress RAX 0)))) by reflexivity.
          unfold file_step. cbn [local_call extra_decode helper_form is_ret].
          rewrite (audit_decode_sound _ _ _ _ _ Decode). cbn [audit_step].
          cbn [Amd64Step.step]. rewrite Addr. change (accessible S64 x v) with (accessible S64 x u). now rewrite Access. }
      eapply trace_move; [exact Move|]. exists v,(get_reg S64 RDX v). split.
      * split; [reflexivity|]. split; [reflexivity|]. intros r [->|[->|[h ->]]] _; apply get_set_reg_other; try discriminate.
        destruct h; discriminate.
      * split; [reflexivity|]. unfold v. rewrite get_set_reg_same by lia. now rewrite wrap_wrap.
Qed.
End Store.
